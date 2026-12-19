import IxCC.Cfg.Rc.Proof.Array.CellsStepCall
import IxCC.Cfg.Rc.Proof.Array.CellsStage
import IxCC.Cfg.Rc.Proof.Array.CellsCtlSwitch
import IxCC.Cfg.Rc.Proof.Array.CellsCtlFused
import IxCC.Cfg.Rc.Proof.Array.CellsEnvEnter
import IxCC.Cfg.Rc.Proof.Array.CellsPrimDispatch
import IxCC.Cfg.Rc.Proof.Array.CellsPrimPow

/-! # Activations of the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The cells analogues of `ArrActivation`, `ArrReturned`, `ArrResultAt`, `ArrPhysicalAtClock` and
`ArrPhysicalCode`, against which the whole-code induction of the cells route is stated:

* the frame (`CellsFrameState`) is a `CellsCursor` over `Rt.NatCells.instrRaw` with the register
  relation `CellsEnvRel`;
* the shape state (`CellsShapeState`) is `ArrShapeState` at an explicit layout, the cells layout
  `cellsL F P` (whose certificate is `cellsArrL F`'s);
* the heap is `Own.Heap true` with `CellsHeapState`;
* a result is delivered at the callee's result width as a `CellSlot`, and the only stop a run may
  end in is heap exhaustion (`FailsHeap`, `CellsTimeoutOrHeap`).

`CallResultSpec` states the call step of the induction (the analogue of `arr_call_result`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own (RVal Heap Body Cell AllocPol)
open IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## The frame -/

/-- A cell-lowering position of the consumed program: the rest of the source block, consumed, at
a `CellsCursor`. -/
def CellsConsumedCursor (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (lp : Lir.Program) (source : Cfg.Frame) (target : Lir.Frame)
    (uniqSets : ArrayUniq.ProgramUniqSets) : Prop :=
  ∃ rest, source.rest.mapM (fun instr =>
      ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr uniqSets true true) =
        .ok rest ∧
    CellsCursor (cellsTablesOf F P pairs slow) (consumed P pairs) lp { source with rest } target

/-- **The registers of `R.below63 f` hold immediates in `ρ`.** -/
def Below63Env (R : Rt.NatCells.CellTables) (f : Nat) (ρ : Own.Env) : Prop :=
  ∀ x v, R.below63 f x = true → ρ.get? x = some v → ImmVal v

theorem Below63Env.empty (R : Rt.NatCells.CellTables) (f : Nat) : Below63Env R f .leaf :=
  fun _ _ _ h => by simp [Src.NatMap.get?] at h

theorem Below63Env.insert {R : Rt.NatCells.CellTables} {f : Nat} {ρ : Own.Env}
    (h : Below63Env R f ρ) {x : Nat} {v : Own.RVal} (hx : R.below63 f x = true → ImmVal v) :
    Below63Env R f (ρ.insert x v) := by
  intro y u hb hy
  by_cases hyx : y = x
  · subst hyx
    rw [Src.NatMap.get?_insert_self] at hy
    cases hy
    exact hx hb
  · rw [Src.NatMap.get?_insert_ne _ _ hyx] at hy
    exact h y u hb hy

private theorem below63_foldl_mem {α : Type} {xs : List (Nat × α)} {m : Src.NatMap α} {k : Nat}
    {x : α} (h : (xs.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = some x) :
    (k, x) ∈ xs ∨ m.get? k = some x := by
  induction xs generalizing m with
  | nil => exact .inr h
  | cons p xs ih =>
    rcases ih h with hm | hm
    · exact .inl (List.mem_cons_of_mem _ hm)
    · by_cases hkp : k = p.1
      · subst hkp
        rw [Src.NatMap.get?_insert_self] at hm
        cases hm
        exact .inl (List.mem_cons_self ..)
      · rw [Src.NatMap.get?_insert_ne _ _ hkp] at hm
        exact .inr hm

private theorem below63_ofList_mem {α : Type} {xs : List (Nat × α)} {k : Nat} {x : α}
    (h : (Src.NatMap.ofList xs).get? k = some x) : (k, x) ∈ xs := by
  rcases below63_foldl_mem (m := .leaf) h with hm | hm
  · exact hm
  · simp [Src.NatMap.get?] at hm

private theorem below63_natSet_mem {ks : List Nat} {k : Nat}
    (h : (Src.NatSet.ofList ks).contains k = true) : k ∈ ks := by
  simp only [Src.NatMap.contains, Option.isSome_iff_exists] at h
  obtain ⟨_, hu⟩ := h
  obtain ⟨k', hk', he⟩ := List.mem_map.mp (below63_ofList_mem hu)
  cases he
  exact hk'

/-- A register marked `below63` for `f` has certified variable shape below `2^63`. -/
theorem cells_below63_le {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f y : Nat}
    (h : (cellsTablesOf F P pairs slow).below63 f y = true) :
    (((cellsL F P).cert.fn f).var y).le (.natLt (2 ^ 63)) = true := by
  rw [cellsTablesOf_eq] at h
  simp only [NatCells.cellTables, NatCells.boundedRegs63, Src.NatMap.getD] at h
  cases hf : (Src.NatMap.ofList (F.funs.toList.map fun (f, _) =>
      let fs := (cellsArrL F).cert.fn f
      (f, Src.NatSet.ofList ((fs.vars.toList.filter fun (y, _) =>
        (fs.var y).le (.natLt (2 ^ 63))).map (·.1))))).get? f with
  | none =>
    rw [hf] at h
    simp [Src.NatMap.contains, Src.NatMap.get?] at h
  | some s =>
    rw [hf] at h
    simp only [Option.getD_some] at h
    obtain ⟨⟨f0, fd⟩, -, he⟩ := List.mem_map.mp (below63_ofList_mem hf)
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨⟨y', σ⟩, hp, rfl⟩ := List.mem_map.mp (below63_natSet_mem h)
    obtain ⟨-, hb⟩ := List.mem_filter.mp hp
    simp only [cellsL, NatCells.cellsLayout]
    exact hb

/-- A value denoting a logical value certified at `((cellsL F P).cert.fn f).var y` is an immediate
whenever `below63` marks `y` for `f`. -/
theorem cells_below63_immVal {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {H : Own.Heap true} {f y : Nat} {v : Own.RVal} {w : Fir.Val}
    (hden : Own.Proof.Den H v w)
    (hval : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (((cellsL F P).cert.fn f).var y) w)
    (hb : (cellsTablesOf F P pairs slow).below63 f y = true) : ImmVal v := by
  obtain ⟨n, hn, -, hcase⟩ := ValOk_of_den_natLt_cells hden hval (cells_below63_le hb)
  rcases hcase with rfl | ⟨hge, -⟩
  · exact .inl ⟨n, hn, rfl⟩
  · simp only [Own.natCellMin] at hge
    omega

private theorem firBindAll_get?_notin {ρ : Fir.Env} {ps : List Nat} {ws : List Fir.Val}
    {x : Nat} (hx : x ∉ ps) : (Fir.bindAll ρ ps ws).get? x = ρ.get? x := by
  induction ps generalizing ρ ws with
  | nil => cases ws <;> rfl
  | cons p ps ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      have hne : x ≠ p := fun h => hx (h ▸ List.mem_cons_self ..)
      have hx' : x ∉ ps := fun h => hx (List.mem_cons_of_mem p h)
      rw [Fir.bindAll, ih hx', Src.NatMap.get?_insert_ne _ _ hne]

private theorem bindAll_get?_pair {H : Own.Heap true} {ρ : Own.Env} {ρf : Fir.Env}
    {ps : List Nat} {vs : List Own.RVal} {ws : List Fir.Val}
    (hden : Sem.Forall2 (Own.Proof.Den H) vs ws) (hlen : ps.length = vs.length)
    {x : Nat} {v : Own.RVal} (hx : (Own.bindAll ρ ps vs).get? x = some v) :
    (x ∉ ps ∧ ρ.get? x = some v) ∨
      ∃ w, (Fir.bindAll ρf ps ws).get? x = some w ∧ Own.Proof.Den H v w := by
  induction ps generalizing ρ ρf vs ws with
  | nil =>
    cases hden with
    | nil => exact .inl ⟨by simp, hx⟩
    | cons _ _ => cases hlen
  | cons p ps ih =>
    cases hden with
    | nil => cases hlen
    | cons hd hrest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [Own.bindAll] at hx
      rcases ih (ρ := ρ.insert p _) (ρf := ρf.insert p _) hrest hlen hx with
        ⟨hnot, h1⟩ | ⟨w, hw, hdv⟩
      · by_cases hxp : x = p
        · subst hxp
          rw [Src.NatMap.get?_insert_self] at h1
          cases h1
          refine .inr ⟨_, ?_, hd⟩
          rw [Fir.bindAll, firBindAll_get?_notin hnot, Src.NatMap.get?_insert_self]
        · rw [Src.NatMap.get?_insert_ne _ _ hxp] at h1
          exact .inl ⟨by simp [hxp, hnot], h1⟩
      · exact .inr ⟨w, hw, hdv⟩

/-- Binding `ps` to `vs` preserves `Below63Env` whenever the paired logical environment satisfies
`Fir.Shape.EnvOk` at `(cellsL F P).cert.fn f`. -/
theorem below63Env_bindAll_of_envOk {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {H : Own.Heap true}
    {f : Nat} {ρ : Own.Env} {ρf : Fir.Env} {ps : List Nat} {vs : List Own.RVal}
    {ws : List Fir.Val}
    (hprev : Below63Env (cellsTablesOf F P pairs slow) f ρ)
    (hden : Sem.Forall2 (Own.Proof.Den H) vs ws) (hlen : ps.length = vs.length)
    (henv : Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc ((cellsL F P).cert.fn f)
      (Fir.bindAll ρf ps ws)) :
    Below63Env (cellsTablesOf F P pairs slow) f (Own.bindAll ρ ps vs) := by
  intro x v hb hx
  rcases bindAll_get?_pair (ρf := ρf) hden hlen hx with ⟨-, h1⟩ | ⟨w, hw, hd⟩
  · exact hprev x v hb h1
  · exact cells_below63_immVal hd (henv x w hw) hb

/-- **The frame of an activation of the cell lowering**: the consumed function, the lowering
position, the register relation, the bounds and constructor facts of the source env, and for the
block the frame is in, the fused compare's register (`FusedDoneCells`, read in the heap `H`) and,
at the end of the block, the word of a switch tested by a slow compare (`TestedWord`). -/
structure CellsFrameState (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (lp : Lir.Program) (addresses : AddressMap)
    (H : Own.Heap true) (bound : Nat) (function : Cfg.Fun) (source : Cfg.Frame)
    (target : Lir.Frame)
    (uniqSets : ArrayUniq.ProgramUniqSets) : Prop where
  lookup : (consumed P pairs).fun? source.fn = some function
  cursor : CellsConsumedCursor F P pairs slow lp source target uniqSets
  env : CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses bound source
    target.env
  below63 : Below63Env (cellsTablesOf F P pairs slow) source.fn source.env
  bounded : Own.Plain.EnvBounded H.size source.env
  compatible : ArrFusedCtorOk (arrTablesOf P pairs)
    (Rt.Proof.Fused (cellsTablesOf F P pairs slow).base function) source.env
  fused : ∀ block, function.blocks[source.blk]? = some block →
    FusedDoneCells (cellsTablesOf F P pairs slow) function block H source
  tested : ∀ block, function.blocks[source.blk]? = some block →
    TestedWord (cellsTablesOf F P pairs slow) function block addresses source target.env

/-! ## The program -/

/-- **What the call and primitive steps read of the Lir program `lp`**: every user function is
laid out by the cell lowering (`cellsStage_user`); the runtime procedures of the array route
(`cellsSourceStage_arrRuntimeFuncs`); the library entries of the natural primitives
(`EntriesCover`), the `gcd` procedure and the wrappers `natPow`'s slow path calls; and the leaf
allocator of the tables with its array procedures (`FnsOk`) at packed 64-bit elements; and the
wrappers of the array operations (`ArrWrapperOk` at the ids the consumed program calls) with
`ofLimbs`, and the procedure freeing a leaf cell. -/
structure CellsProgramOk (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (lp : Lir.Program) (ok : Own.Body → Prop) : Prop where
  user : ∀ f, f < P.base.size → (cellsTablesOf F P pairs slow).slow.library f = false →
    ∃ fd function starts, (consumed P pairs).fun? f = some fd ∧ lp.funcs[f]? = some function ∧
      LoweredCells (cellsTablesOf F P pairs slow) f fd function starts
  runtime : ArrayInline.ArrRuntimeFuncs (layoutOf P) lp
  reuse : ArrayInline.ArrReuseRuntimeFuncs (layoutOf P) lp
  entries : EntriesCover (cellsTablesOf F P pairs slow).slow lp
    (ownTables (cellsTablesOf F P pairs slow).base) ok
  gcd : lp.funcs[(cellsTablesOf F P pairs slow).base.natGcd]? = some Procs.natGcd
  incWrap : ∀ inc, (cellsTablesOf F P pairs slow).slow.inc = some inc →
    ∃ p, lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p) ∧
      lp.funcs[p]? = some Rt.Rc.Procs.inc
  uniqWrap : ∀ uq, (cellsTablesOf F P pairs slow).slow.unique = some uq →
    ∃ (t : ArrStaticFns) (wrapId : ElemKind → Src.ArrOp → Option Lir.FunId) (ll : ListLayout),
      ArrWrapperOk lp t wrapId ll ∧
      lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64))
  leaf : ∃ t : Rt.Rc.Array.Ops.Fns, (cellsTablesOf F P pairs slow).leafAlloc = some t.alloc ∧
    FnsOk lp t (.packed .w64)
  wrappers : ∃ ll : ListLayout, ll.ok = true ∧
    ListCtorsMatch ll (Fir.listCtors F.ctors F.known) ∧
    ArrWrapperOk lp (ArrayNative.staticFns (layoutOf P))
      (fun k op => ArrayNative.arrStaticOpId (layoutOf P) k op true) ll
  ofLimbs : lp.funcs[ArrayNative.ofLimbsId (layoutOf P)]? =
    some (Rt.Rc.Array.wrapOfLimbs ((ArrayNative.staticFns (layoutOf P)).forKind (.packed .w64)))
  freeLeaf : lp.funcs[ArrayNative.freeLeafId (layoutOf P)]? = some Rt.Rc.Gen.freeLeaf

/-- **`PtrEq` instrumentation facts of a cells program**: every user function is laid out by
`LoweredCells`, unguarded when absent from `cellsPtrEqPlan`, and equal to
`PtrEq.instrumentFuncAtBase` of a non-empty original function with fresh base when present. -/
structure CellsPtrEqOk (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (borrows : Own.Plain.BorrowSigs) (slow : Rt.NatCells.NatSlow) (lp : Lir.Program) : Prop where
  userLayout : ∀ f, f < P.base.size → (cellsTablesOf F P pairs slow).slow.library f = false →
    ∃ fd function starts, (consumed P pairs).fun? f = some fd ∧ lp.funcs[f]? = some function ∧
      LoweredCells (cellsTablesOf F P pairs slow) f fd function starts ∧
      (PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = none →
        LoweredCells.Unguarded function starts) ∧
      (∀ e, PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = some e →
        ∃ orig base,
          orig.blocks.isEmpty = false ∧
          (∀ p ∈ orig.params, p < base) ∧
          (e.hasSelfTail = true → PtrEq.isLoopEntry orig = true) ∧
          function = PtrEq.instrumentFuncAtBase (layoutOf P) e base orig)

/-! ## The shape state -/

/-- `ArrCodeOk` at the layout `L`. -/
def CellsCodeOk (F : Fir.Program) (L : Raw.ArrLayout) (fs : Fir.Shape.FunShapes)
    (sourceEnv : Fir.Env) (code : Fir.Code) : Prop :=
  Fir.Shape.CodeOk F L.cert fs code ∨
    ∃ (b : Fir.Var) (fact : Fir.Shape.NatBoundFact) (alts : List Fir.Alt)
      (d : Option Fir.Code) (rv : Fir.Val),
      code = .case b alts d ∧
      sourceEnv.get? b = some rv ∧
      (∀ key flds, rv.asCtor F.known = some (key, flds) →
        fact.matchesKey F.known key = true →
        ∃ n, sourceEnv.get? fact.var = some (.lit (.nat n)) ∧ n < fact.bound) ∧
      Fir.Shape.AltsOkBound F L.cert fs fact alts ∧
      Fir.Shape.OptOk F L.cert fs d

/-- `ArrShapeState` at the layout `L` (on the cells route, `cellsL F P`). -/
structure CellsShapeState (F : Fir.Program) (L : Raw.ArrLayout) (H : Own.Heap true)
    (addresses : AddressMap) (memory : X86.Memory) (f : Nat) (Γ : Ctx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (sourceJoins : List Fir.JEntry) (ownedJoins : List Own.Plain.JEntry)
    (code : Own.Plain.Code) : Prop where
  codeOk : ∃ fs : Fir.Shape.FunShapes,
    FsRefines fs (L.cert.fn f) ∧
    CellsCodeOk F L fs sourceEnv (Own.Plain.eraseCode code) ∧
    Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc fs sourceEnv
  codeFlows : Fir.ShapeInfer.codeFlowsData F L.cert
    (Fir.ShapeInfer.allBoxedTable L.cert) (L.cert.fn f) (Own.Plain.eraseCode code) = true
  arrCode : Raw.arrCodeConsistent F L.cert (L.cert.fn f) (Own.Plain.eraseCode code) = true
  noSwitchRaw : ∀ x,
    (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode code) .leaf).contains x = true →
    L.varWidth f x = none
  envOk : Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc (L.cert.fn f) sourceEnv
  envRepOk : ∀ x v, Γ.avail x = true → ownedEnv.get? x = some v →
    RawW.ValRepOk L.cert (arrRepModel H addresses memory) ((L.cert.fn f).var x) v
  immEnvRepOk : ∀ x v, ownedEnv.get? x = some v → Own.Plain.ImmVal v →
    RawW.ValRepOk L.cert (arrRepModel H addresses memory) ((L.cert.fn f).var x) v
  joinsOk : ∀ je ∈ sourceJoins,
    ∃ fsJ : Fir.Shape.FunShapes,
      FsRefines fsJ (L.cert.fn f) ∧
      Fir.Shape.ParamsOk fsJ je.params (fsJ.join je.id) ∧
      Fir.Shape.CodeOk F L.cert fsJ je.body ∧
      Fir.ShapeInfer.codeFlowsData F L.cert
        (Fir.ShapeInfer.allBoxedTable L.cert) (L.cert.fn f) je.body = true ∧
      Raw.arrCodeConsistent F L.cert (L.cert.fn f) je.body = true ∧
      (∀ x, (Raw.nonNatSwitchVars F.known je.body .leaf).contains x = true →
        L.varWidth f x = none) ∧
      Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc fsJ je.env
  joinsImmRepOk : ∀ je ∈ ownedJoins, ∀ x v, je.env.get? x = some v → Own.Plain.ImmVal v →
    RawW.ValRepOk L.cert (arrRepModel H addresses memory) ((L.cert.fn f).var x) v

/-! ## The activation -/

/-- **An activation of the cell lowering**: `ArrActivation` at `Heap true` with the cells frame
and shape state, a function of the program's side (`userSet`: no library function runs as an
activation of this induction). -/
structure CellsActivation (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (lp : Lir.Program) (H : Own.Heap true) (addresses : AddressMap)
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
  frame : CellsFrameState F P pairs slow lp addresses H bound function source target
    uniqSets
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
  user : (NatCells.userSet F slow).contains source.fn = true

/-! ## Results -/

/-- **A returned activation of the cell lowering**: `ArrReturned` at `Heap true`, with the cells
heap relation, the result word at the function's result width (`CellSlot`), and, for a function
whose result is word-defined (`retWord`, `WordDefs.ret`), a result below `2^64`. -/
structure CellsReturned (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap true) (originAddresses : AddressMap) (originMem : X86.Memory)
    (external : Nat → Nat) (context base limit : Lir.Word) (regionBytes : Nat)
    (logical : Fir.Val) (ctors : List Lam.CtorInfo) (retUniq : Bool) (priv : Nat → Prop)
    (retW : Option Src.Width) (retWord : Bool) (retShape : Fir.Shape.ShapeCert × Shape.Shape)
    (strictCtor0 retDun : Bool) where
  heap : Own.Heap true
  addresses : AddressMap
  memory : X86.Memory
  bump : Lir.Word
  slots : List Slot
  lists : Nat → List Lir.Word
  frame : Lir.Frame
  value : Own.RVal
  word : Lir.Word
  den : Own.Proof.Den heap value logical
  balance : Balance heap external [value]
  state : CellsHeapState P pairs heap addresses memory external [value]
    context base bump limit regionBytes slots lists
  terminator : Rt.Proof.RetAt lp frame word
  represented : CellSlot addresses retW value word
  wordRet : retWord = true → NatCells.WordLits.IsWord value
  bounded : Own.Plain.Bounded heap.size value
  compatible : ArrValueCtorOk (arrTablesOf P pairs) value
  preserved : Own.Plain.ExternalPreserved origin heap external
  reachable : Own.Plain.ReachablePreserved origin heap external
  history : HeapHistory origin.size originAddresses heap.size addresses
  privPreserved : Own.Plain.PrivPreserved origin heap priv
  retNoPriv : ∀ k, priv k → value ≠ .loc k
  uniqRet : retUniq = true → Own.Plain.UniqVal ctors heap external [value] value strictCtor0
  dunRet : retDun = true → Own.Plain.DeepUniqVal ctors heap external [value] value strictCtor0
  liveBack : LiveBack origin heap
  arrKinds : ArrKindsPreserved origin heap originAddresses addresses originMem memory
  retValOk : Fir.Shape.ValOk retShape.1 Fir.Shape.arrEnc retShape.2 logical
  retRepOk : RawW.ValRepOk retShape.1 (arrRepModel heap addresses memory) retShape.2 value

/-- The run from `s` times out at clock `k` or reaches heap exhaustion. -/
def CellsTimeoutOrHeap (lp : Lir.Program) (s : Lir.State) (k : Nat) : Prop :=
  Sem.Reaches (Lir.semStep lp) s k .timeout ∨ Sem.Reaches (Lir.semStep lp) s k (.resource .heap)

/-- **What a run of an activation of the cell lowering does**, by the source's result: an answer
is returned (`CellsReturned`), a trap is reached, a timeout is matched; each may instead end in
heap exhaustion, and no other stop is allowed. Fir has no resource stop of its own (`Fir.eval`
passes on the `.resource` of a callee or a right-hand side, and none of its primitives returns
one), so the `.resource` arm is not reached by a source result; it is stated as heap exhaustion
like the others. -/
def CellsResultAt (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap true) (originAddresses : AddressMap) (originMem : X86.Memory)
    (external : Nat → Nat) (context base limit : Lir.Word)
    (regionBytes clock : Nat) (initial : Lir.State) (callers : List Lir.Frame)
    (result : Sem.Result Fir.Val) (ctors : List Lam.CtorInfo) (retUniq : Bool)
    (priv : Nat → Prop) (retW : Option Src.Width) (retWord : Bool)
    (retShape : Fir.Shape.ShapeCert × Shape.Shape) (strictCtor0 retDun : Bool) : Prop :=
  match result with
  | .ok logical =>
      (∃ after : CellsReturned P pairs lp origin originAddresses originMem external context base
          limit regionBytes logical ctors retUniq priv retW retWord retShape strictCtor0 retDun,
        ∃ cost, Sem.Star (Lir.semStep lp) initial cost
          { mem := after.memory, ctx := context, stack := after.frame :: callers }) ∨
      FailsHeap lp initial
  | .trap =>
      (∃ cost final, Sem.Star (Lir.semStep lp) initial cost final ∧ Lir.step lp final = .trap) ∨
      FailsHeap lp initial
  | .timeout => CellsTimeoutOrHeap lp initial clock
  | .resource _ => FailsHeap lp initial
  | .stuck => True

/-! ## The induction's statements -/

/-- **Every activation's code at `clock`** has its `CellsResultAt`, in the program `lp`. -/
def CellsPhysicalAtClock (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (lp : Lir.Program) (clock : Nat)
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
    CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv ownedEnv
      roots lex sourceJoins ownedJoins code (funcFirst bodies source.fn sourceFunction) function
      source target borrows uniqs retUniq priv rslots slotVals jUniqs
      (arrUniqSetsOf F bodies borrows uniqs true) uniqVars (!Own.Plain.mapHasEnsureUnique bodies)
      duns retDun jDuns →
    CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun

/-- The single-code slice of `CellsPhysicalAtClock`. -/
def CellsPhysicalCode (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (lp : Lir.Program) (clock : Nat)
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
    CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv ownedEnv
      roots lex sourceJoins ownedJoins code (funcFirst bodies source.fn sourceFunction) function
      source target borrows uniqs retUniq priv rslots slotVals jUniqs
      (arrUniqSetsOf F bodies borrows uniqs true) uniqVars (!Own.Plain.mapHasEnsureUnique bodies)
      duns retDun jDuns →
    CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun

/-- **The entry of a user function** (the analogue of `arr_entry_activation`): in the program
`lp` of a cells compile, a call of a source function `f` of the program's side with values
`values` of the logical arguments `logical`, whose words `words` are at `f`'s parameter widths
(`CellSlots`, as `CellsCursor.step_call` delivers them) and whose word-defined parameters receive
naturals below `2^64`, enters `f`'s first block with an activation of its body over the
parameters bound. -/
def EntryActivationSpec (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (ll : ListLayout)
    (slow : Rt.NatCells.NatSlow) (main : Nat) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (lp : Lir.Program) : Prop :=
  CellsAdmission F bodies P borrows uniqs ll slow main pairs functions →
  CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)) →
  ∀ {f : Nat} {source : Fir.Fun} {H : Own.Heap true} {external : Nat → Nat}
    {addresses : AddressMap} {mem : X86.Memory} {priv : Nat → Prop}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word},
  F.fun? f = some source →
  (NatCells.userSet F slow).contains f = true →
  Sem.Forall2 (Own.Proof.Den H) values logical →
  Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) →
  (∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD f []) values →
    Own.Plain.ReachableFrom H external v) →
  (∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1 values →
    Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v
      (!Own.Plain.mapHasEnsureUnique bodies)) →
  (∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
      (Own.Plain.zipAnd (uniqs.getD f ([], false)).1
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).1) values →
    Own.Plain.DunVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v
      (!Own.Plain.mapHasEnsureUnique bodies)) →
  Own.Plain.IsoClosed H priv →
  (∀ l, priv l → ∀ v, v ∈ values → v ≠ .loc l) →
  CellSlots addresses ((cellsTablesOf F P pairs slow).paramWidths f 0) values words →
  (∀ p v, (p, v) ∈ (source.params.map Prod.fst).zip values → (cellsW F P).mem f p = true →
    NatCells.WordLits.IsWord v) →
  (∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value) →
  Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc ((cellsL F P).cert.fn f).params logical →
  Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses mem))
    ((cellsL F P).cert.fn f).params values →
  values.length = source.params.length →
  (∀ e, PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = some e →
    words[e.prefixLen]? ≠ words[e.prefixLen + 1]?) →
  ∀ (sourceCallers : List (Cfg.Frame × Fir.Var)) (context : Lir.Word) (callers : List Lir.Frame),
  ∃ fd block consumedFd callee targetEnv offset body,
    P.base.fun? f = some fd ∧ fd.blocks[0]? = some block ∧
    Own.Plain.eraseCode body = source.body ∧
    Lir.enter lp f words = some callee ∧
    Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := callee :: callers } 0
      (Lir.atState mem context f offset 0 targetEnv callers) ∧
    Cfg.Rc.step P (.call f values sourceCallers H) =
      .next (.run {
        fn := f
        blk := 0
        rest := block.body
        env := Own.bindAll .leaf (source.params.map Prod.fst) values } sourceCallers H) true ∧
    CellsActivation F P pairs slow lp H addresses mem external (source.params.map Prod.fst)
      (Ctx.entryWith (source.params.map Prod.fst) (borrows.getD f []) (uniqs.getD f ([], false)).1
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).1) .leaf
      (Fir.bindAll .leaf (source.params.map Prod.fst) logical)
      (Own.bindAll .leaf (source.params.map Prod.fst) values)
      (Own.Plain.selectOwnedVals (borrows.getD f []) values) [] [] []
      body (funcFirst bodies f source) consumedFd
      { fn := f, blk := 0, rest := block.body,
        env := Own.bindAll .leaf (source.params.map Prod.fst) values }
      { fn := f, label := offset, pos := 0, env := targetEnv }
      borrows uniqs (uniqs.getD f ([], false)).2 priv .leaf []
      ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD f .leaf)
      (arrUniqSetsOf F bodies borrows uniqs true)
      (ArrayUniq.funEntryUniq (source.params.map Prod.fst) (borrows.getD f [])
        (uniqs.getD f ([], false)).1)
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2
      ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD f .leaf)

/-- **The call step of the cells induction** (the analogue of `arr_call_result`): in a program
`lp` of a cells compile (`CellsAdmission`, `CellsProgramOk`), with every activation's code at
clocks below `clock` (the callee's run) and the code `k` after the call at `clock`, the code
`x := f args; k` has its `CellsResultAt` at `clock`. -/
def CallResultSpec (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (ll : ListLayout)
    (slow : Rt.NatCells.NatSlow) (main : Nat) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (lp : Lir.Program) (clock : Nat) : Prop :=
  CellsAdmission F bodies P borrows uniqs ll slow main pairs functions →
  CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)) →
  (∀ k, k < clock → CellsPhysicalAtClock F P pairs slow lp k borrows bodies uniqs
    (Own.Plain.ownSigs F bodies borrows uniqs true).duns) →
  ∀ (sourceJoins : List Fir.JEntry) (x f : Nat) (args : List Fir.Arg) (k : Own.Plain.Code),
    CellsPhysicalCode F P pairs slow lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns →
    CellsPhysicalCode F P pairs slow lp clock sourceJoins (.bind x (.call f args) k) borrows
      bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns

end IxCC.Cfg.Rc.Proof.Array.Cells
