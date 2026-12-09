import IxCC.Cfg.Rc.Auto
import IxCC.Cfg.Rc.Proof.Deep.ArrStaticFree
import IxCC.Cfg.Rc.Proof.Array.Activation
import IxCC.Cfg.Rc.Proof.Array.Inline
import IxCC.Cfg.Rc.Proof.Native.RawSource
import IxCC.Cfg.Rc.Proof.Native.Split

/-! # Stage & Pass Simulation for Boxed-Array Deep Static-Free Lowering (`ArrStageSim.lean`)

Connects `deepArrStage` (`rawDeepArrSource` → `prunedDeepArrSource` → `rawDeepArrPublicProgram`)
through the full boxed-array static-free LIR pipeline:
1. `funcSim_rewriteArrFunc`, `source_raw_pruned_deepArr`, `source_pruned_split_deepArr`:
   source-function dead-block pruning and per-function critical-edge splitting commute with
   `StaticFree.rewriteArrFunc`.
2. `rawDeepArrPublic_arrRuntimeFuncs` & `arrWrapperOk_of_runtimeEq` / `rawDeepArrPublic_arrWrapperOk`:
   every runtime index `< l.arrStaticFreeBase` agrees verbatim with `Array.rawPublicArrProgram`.
3. `postInline_noArrSfCalls` & `postInline_arrWrapperOnly`: no runtime procedure outside
   `l.freeDeepArrWrapper` ever calls into `[l.arrStaticFreeBase, l.arrStaticFreeBase + 2)`.
4. `inlinedDeepArrPublic_eq`: commuting `Public.dropWrapper l.decProc` through
   `ArrayInline.inlineCoreProgram`, `StaticFree.inlineArrProgram`, and `StaticFree.pruneDeadArrStaticFree`.
5. `sim_rawDeepArr_to_inlinedDeepArr`: end-to-end `Sem.Sim Eq` from `rawDeepArrPublicProgram` to
   `(inlinedDeepArrPublicProgram ...).splitCriticalEdges`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Deep

open IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.ArrayNative IxCC.Cfg.Rc.Proof.Array
open IxCC.Rt.Rc.Array

/-! ## Section 1: Program definitions and exact index lookups -/

def rawDeepArrBase (l : Layout) (funcs : List Lir.Func) (main : Nat) (ll : ListLayout := {}) :
    Lir.Program :=
  { funcs := (funcs ++ ArrayNative.wrappers l ++ ArrayNative.procedures l ++
      [Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] ++
      ArrayNative.arrayProcs l ll ++ arrStaticFreeProcs l).toArray
    main }

def rawDeepArrProgram (l : Layout) (sites : DropDeep.ProgramSites) (funcs : List Lir.Func)
    (main : Nat) (ll : ListLayout := {}) : Lir.Program :=
  StaticFree.rewriteArrProgram l sites (rawDeepArrBase l funcs main ll)

def rawDeepArrPublicProgram (l : Layout) (sites : DropDeep.ProgramSites) (funcs : List Lir.Func)
    (main : Nat) (ll : ListLayout := {}) : Lir.Program :=
  let p := rawDeepArrProgram l sites funcs main ll
  { p with funcs := p.funcs.push (Public.dropWrapper l.decProc) }

def inlinedDeepArrProgram (l : Layout) (sites : DropDeep.ProgramSites) (funcs : List Lir.Func)
    (main : Nat) (ll : ListLayout := {}) : Lir.Program :=
  StaticFree.pruneDeadArrStaticFree l
    (StaticFree.inlineArrProgram l
      (ArrayInline.inlineCoreProgram l (rawDeepArrProgram l sites funcs main ll)))

def inlinedDeepArrPublicProgram (l : Layout) (sites : DropDeep.ProgramSites) (funcs : List Lir.Func)
    (main : Nat) (ll : ListLayout := {}) : Lir.Program :=
  let p := inlinedDeepArrProgram l sites funcs main ll
  { p with funcs := p.funcs.push (Public.dropWrapper l.decProc) }

theorem arrayProcs_length (l : Layout) (ll : ListLayout := {}) :
    (ArrayNative.arrayProcs l ll).length = 128 :=
  IxCC.Cfg.Rc.Proof.Array.arrProcs_length l

theorem arrStaticFreeProcs_length (l : Layout) :
    (arrStaticFreeProcs l).length = 2 := rfl

theorem rawArrPrefix_length (l : Layout) {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (ll : ListLayout := {}) :
    (funcs ++ ArrayNative.wrappers l ++ ArrayNative.procedures l ++
      [Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] ++ ArrayNative.arrayProcs l ll).length =
      l.arrStaticFreeBase := by
  simp only [List.length_append, hlen, ArrayNative.wrappers, ArrayNative.procedures,
    List.length_cons, List.length_nil, List.length_map, List.length_zipIdx, arrayProcs_length]
  simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]
  omega

theorem rawDeepArrBase_size (l : Layout) {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawDeepArrBase l funcs main ll).funcs.size = l.arrStaticFreeBase + 2 := by
  simp only [rawDeepArrBase, List.size_toArray, List.length_append, hlen,
    ArrayNative.wrappers, ArrayNative.procedures, List.length_cons, List.length_nil,
    List.length_map, List.length_zipIdx, arrayProcs_length, arrStaticFreeProcs_length]
  simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]
  omega

theorem rawDeepArrProgram_size (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawDeepArrProgram l sites funcs main ll).funcs.size = l.arrStaticFreeBase + 2 := by
  simp only [rawDeepArrProgram, StaticFree.rewriteArrProgram, Array.size_mapIdx]
  exact rawDeepArrBase_size l hlen main ll

theorem rawDeepArrPublic_get_lt (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) {i : Nat} (hlt : i < l.sourceCount) :
    (rawDeepArrPublicProgram l sites funcs main ll).funcs[i]? =
      (funcs[i]?).map (StaticFree.rewriteArrFunc l (sites.getD i {})) := by
  have hltSz : i < (rawDeepArrProgram l sites funcs main ll).funcs.size := by
    rw [rawDeepArrProgram_size l sites hlen main ll]
    simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
  rw [rawDeepArrPublicProgram, Array.getElem?_push_lt hltSz, ← Array.getElem?_eq_getElem hltSz]
  simp only [rawDeepArrProgram, StaticFree.rewriteArrProgram, Array.getElem?_mapIdx]
  have hbase : (rawDeepArrBase l funcs main ll).funcs[i]? = funcs[i]? := by
    simp only [rawDeepArrBase, List.getElem?_toArray, List.append_assoc]
    rw [List.getElem?_append_left (by omega)]
  rw [hbase]
  cases funcs[i]? with
  | none => simp
  | some F => simp [hlt]

theorem rawDeepArrPublic_get_arrRuntime (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) {i : Nat}
    (hge : l.sourceCount ≤ i) (hlt : i < l.arrStaticFreeBase) :
    (rawDeepArrPublicProgram l sites funcs main ll).funcs[i]? =
      (rawPublicArrProgram l funcs main ll).funcs[i]? := by
  have hlenA := rawArrPrefix_length l hlen ll
  have hlt1 : i < (rawDeepArrProgram l sites funcs main ll).funcs.size := by
    rw [rawDeepArrProgram_size l sites hlen main ll]; omega
  have hlt2 : i < (ArrayNative.rawProgram l funcs main ll).funcs.size := by
    simp only [ArrayNative.rawProgram, List.size_toArray, List.length_append, hlenA]; omega
  rw [rawDeepArrPublicProgram, Array.getElem?_push_lt hlt1, ← Array.getElem?_eq_getElem hlt1]
  rw [rawPublicArrProgram, Array.getElem?_push_lt hlt2, ← Array.getElem?_eq_getElem hlt2]
  simp only [rawDeepArrProgram, StaticFree.rewriteArrProgram, Array.getElem?_mapIdx]
  have hbase : (rawDeepArrBase l funcs main ll).funcs[i]? =
      (ArrayNative.rawProgram l funcs main ll).funcs[i]? := by
    simp only [rawDeepArrBase, ArrayNative.rawProgram, List.getElem?_toArray]
    have hi : i < (funcs ++ ArrayNative.wrappers l ++ ArrayNative.procedures l ++
        [Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] ++ arrayProcs l ll).length := by
      rw [hlenA]; exact hlt
    rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
  rw [hbase]
  cases h : (ArrayNative.rawProgram l funcs main ll).funcs[i]? with
  | none => simp
  | some F => simp [Nat.not_lt.mpr hge]

theorem rawDeepArrPublic_get_freeDeepArrProc (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawDeepArrPublicProgram l sites funcs main ll).funcs[l.freeDeepArrProc]? =
      some Rt.Rc.Gen.freeDeepArr := by
  have hlt1 : l.freeDeepArrProc < (rawDeepArrProgram l sites funcs main ll).funcs.size := by
    rw [rawDeepArrProgram_size l sites hlen main ll]; simp [Layout.freeDeepArrProc]
  have hge : l.sourceCount ≤ l.freeDeepArrProc := by
    simp only [Layout.freeDeepArrProc, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
  rw [rawDeepArrPublicProgram, Array.getElem?_push_lt hlt1, ← Array.getElem?_eq_getElem hlt1]
  simp only [rawDeepArrProgram, StaticFree.rewriteArrProgram, Array.getElem?_mapIdx]
  have hlenA := rawArrPrefix_length l hlen ll
  have hbase : (rawDeepArrBase l funcs main ll).funcs[l.freeDeepArrProc]? = some Rt.Rc.Gen.freeDeepArr := by
    simp only [rawDeepArrBase, List.getElem?_toArray]
    rw [List.getElem?_append_right (by rw [hlenA]; simp [Layout.freeDeepArrProc]), hlenA]
    simp [Layout.freeDeepArrProc, arrStaticFreeProcs]
  rw [hbase]; simp [Nat.not_lt.mpr hge]

theorem rawDeepArrPublic_get_freeDeepArrWrapper (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawDeepArrPublicProgram l sites funcs main ll).funcs[l.freeDeepArrWrapper]? =
      some (freeDeepArrWrapperFunc l.freeDeepArrProc) := by
  have hlt1 : l.freeDeepArrWrapper < (rawDeepArrProgram l sites funcs main ll).funcs.size := by
    rw [rawDeepArrProgram_size l sites hlen main ll]; simp [Layout.freeDeepArrWrapper]
  have hge : l.sourceCount ≤ l.freeDeepArrWrapper := by
    simp only [Layout.freeDeepArrWrapper, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
  rw [rawDeepArrPublicProgram, Array.getElem?_push_lt hlt1, ← Array.getElem?_eq_getElem hlt1]
  simp only [rawDeepArrProgram, StaticFree.rewriteArrProgram, Array.getElem?_mapIdx]
  have hlenA := rawArrPrefix_length l hlen ll
  have hbase : (rawDeepArrBase l funcs main ll).funcs[l.freeDeepArrWrapper]? =
      some (freeDeepArrWrapperFunc l.freeDeepArrProc) := by
    simp only [rawDeepArrBase, List.getElem?_toArray]
    rw [List.getElem?_append_right (by rw [hlenA]; simp [Layout.freeDeepArrWrapper]), hlenA]
    simp [Layout.freeDeepArrWrapper, arrStaticFreeProcs]
  rw [hbase]; simp [Nat.not_lt.mpr hge]

theorem rawDeepArrPublic_get_dropWrapper (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawDeepArrPublicProgram l sites funcs main ll).funcs[l.arrStaticFreeBase + 2]? =
      some (Public.dropWrapper l.decProc) := by
  have hsz := rawDeepArrProgram_size l sites hlen main ll
  unfold rawDeepArrPublicProgram
  rw [← hsz, Array.getElem?_push_size]

/-! ## Section 2: `ArrRuntimeFuncs`, `ArrWrapperOk`, and `ArrStaticFreeRuntime` -/

private theorem arrIdx_lt (l : Layout) {k : Nat} (hk : k < 128) :
    ArrayNative.arrBase l + k < l.arrStaticFreeBase := by
  simp only [Layout.arrStaticFreeBase]; omega

private theorem arrIdx_ge (l : Layout) (k : Nat) :
    l.sourceCount ≤ ArrayNative.arrBase l + k := by
  simp only [ArrayNative.arrBase, Layout.init, Layout.incProc]; omega

theorem rawDeepArrPublic_arrRuntimeFuncs (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    ArrayInline.ArrRuntimeFuncs l (rawDeepArrPublicProgram l sites funcs main ll) := by
  have hr := rawPublicArrProgram_arrRuntimeFuncs hlen main ll
  have heq := fun {i : Nat} (hge : l.sourceCount ≤ i) (hlt : i < l.arrStaticFreeBase) =>
    rawDeepArrPublic_get_arrRuntime l sites hlen main ll hge hlt
  refine {
    incWrap := (heq (by simp [Layout.incWrapper]) (by simp [Layout.incWrapper, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)).trans hr.incWrap
    decWrap := (heq (by simp [Layout.decWrapper]) (by simp [Layout.decWrapper, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)).trans hr.decWrap
    incProc := (heq (by simp only [Layout.incProc]; omega) (by simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)).trans hr.incProc
    decProc := (heq (by simp only [Layout.decProc, Layout.incProc]; omega) (by simp only [Layout.decProc, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)).trans hr.decProc
    allocWrap := fun i c hc =>
      have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
      (heq (by simp only [Layout.allocWrapper]; omega) (by simp only [Layout.allocWrapper, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)).trans (hr.allocWrap i c hc)
    allocProc := fun i c hc =>
      have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
      (heq (by simp only [Layout.allocProc, Layout.incProc]; omega) (by simp only [Layout.allocProc, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)).trans (hr.allocProc i c hc)
    wrapEmpty := (heq (arrIdx_ge l 15) (arrIdx_lt l (by omega))).trans hr.wrapEmpty
    wrapSize := (heq (arrIdx_ge l 17) (arrIdx_lt l (by omega))).trans hr.wrapSize
    opsSize := (heq (arrIdx_ge l 5) (arrIdx_lt l (by omega))).trans hr.opsSize
    wrapGet := fun k => by
      cases k with
      | boxed => exact (heq (arrIdx_ge l 18) (arrIdx_lt l (by omega))).trans (hr.wrapGet .boxed)
      | packed pw =>
        cases pw <;> exact (heq
          (by simp only [ArrayInline.wrapGetId, arrPackedWrapperId, arrPackedWrapperBase, packedKindIndex, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
          (by simp only [ArrayInline.wrapGetId, arrPackedWrapperId, arrPackedWrapperBase, packedKindIndex, Layout.arrStaticFreeBase]; omega)).trans (hr.wrapGet (.packed _))
    wrapSet := fun k => by
      cases k with
      | boxed => exact (heq (arrIdx_ge l 19) (arrIdx_lt l (by omega))).trans (hr.wrapSet .boxed)
      | packed pw =>
        cases pw <;> exact (heq
          (by simp only [ArrayInline.wrapSetId, arrPackedWrapperId, arrPackedWrapperBase, packedKindIndex, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
          (by simp only [ArrayInline.wrapSetId, arrPackedWrapperId, arrPackedWrapperBase, packedKindIndex, Layout.arrStaticFreeBase]; omega)).trans (hr.wrapSet (.packed _))
    wrapPush := fun k => by
      cases k with
      | boxed => exact (heq (arrIdx_ge l 20) (arrIdx_lt l (by omega))).trans (hr.wrapPush .boxed)
      | packed pw =>
        cases pw <;> exact (heq
          (by simp only [ArrayInline.wrapPushId, arrPackedWrapperId, arrPackedWrapperBase, packedKindIndex, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
          (by simp only [ArrayInline.wrapPushId, arrPackedWrapperId, arrPackedWrapperBase, packedKindIndex, Layout.arrStaticFreeBase]; omega)).trans (hr.wrapPush (.packed _))
    opsGet := fun k => by
      cases k with
      | boxed => exact (heq (arrIdx_ge l 6) (arrIdx_lt l (by omega))).trans (hr.opsGet .boxed)
      | packed pw =>
        cases pw <;> exact (heq
          (by simp only [ArrayInline.opsGetId, packedKindFns, arrPackedOpsBase, packedKindIndex, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
          (by simp only [ArrayInline.opsGetId, packedKindFns, arrPackedOpsBase, packedKindIndex, Layout.arrStaticFreeBase]; omega)).trans (hr.opsGet (.packed _))
    opsSet := fun k => by
      cases k with
      | boxed => exact (heq (arrIdx_ge l 7) (arrIdx_lt l (by omega))).trans (hr.opsSet .boxed)
      | packed pw =>
        cases pw <;> exact (heq
          (by simp only [ArrayInline.opsSetId, packedKindFns, arrPackedOpsBase, packedKindIndex, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
          (by simp only [ArrayInline.opsSetId, packedKindFns, arrPackedOpsBase, packedKindIndex, Layout.arrStaticFreeBase]; omega)).trans (hr.opsSet (.packed _))
    opsPush := fun k => by
      cases k with
      | boxed => exact (heq (arrIdx_ge l 8) (arrIdx_lt l (by omega))).trans (hr.opsPush .boxed)
      | packed pw =>
        cases pw <;> exact (heq
          (by simp only [ArrayInline.opsPushId, packedKindFns, arrPackedOpsBase, packedKindIndex, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
          (by simp only [ArrayInline.opsPushId, packedKindFns, arrPackedOpsBase, packedKindIndex, Layout.arrStaticFreeBase]; omega)).trans (hr.opsPush (.packed _))
    wrapSetUniq := fun k => by
      have hk := ArrayUniq.elemKindIndex_lt k
      exact (heq
        (by simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, Layout.init, Layout.incProc]; omega)
        (by simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, ArrayNative.arrBase, Layout.arrStaticFreeBase]; omega)).trans (hr.wrapSetUniq k)
    wrapEnsureUniq := fun k => by
      have hk := ArrayUniq.elemKindIndex_lt k
      exact (heq
        (by simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, Layout.init, Layout.incProc]; omega)
        (by simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayNative.arrBase, Layout.arrStaticFreeBase]; omega)).trans (hr.wrapEnsureUniq k)
    wrapPushUniq := fun pw => by
      cases pw <;> exact (heq
        (by simp only [pushUniqWrapId, packedKindIndex, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
        (by simp only [pushUniqWrapId, packedKindIndex, Layout.arrStaticFreeBase]; omega)).trans (hr.wrapPushUniq _)
    opsPushUniq := fun pw => by
      cases pw <;> exact (heq
        (by simp only [opsPushUniqId, packedKindIndex, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
        (by simp only [opsPushUniqId, packedKindIndex, Layout.arrStaticFreeBase]; omega)).trans (hr.opsPushUniq _)
    sourceBound := by
      simp only [rawDeepArrPublicProgram, Array.size_push, rawDeepArrProgram_size l sites hlen main ll]
      simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega }

/-- Transfer `ArrWrapperOk` across any two programs agreeing on `[l.incProc, l.arrStaticFreeBase)`. -/
theorem arrWrapperOk_of_runtimeEq {p₁ p₂ : Lir.Program} {l : Layout} {ll : ListLayout}
    (hok : ArrWrapperOk p₁ (staticFns l) (arrStaticOpId l) ll)
    (heq : ∀ i, l.incProc ≤ i → i < l.arrStaticFreeBase → p₂.funcs[i]? = p₁.funcs[i]?) :
    ArrWrapperOk p₂ (staticFns l) (arrStaticOpId l) ll := by
  have hgeA : ∀ c, l.incProc ≤ ArrayNative.arrBase l + c := fun c => by
    simp only [ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
  have hltA : ∀ c, c < 128 → ArrayNative.arrBase l + c < l.arrStaticFreeBase := fun c hc =>
    arrIdx_lt l hc
  have hinc : p₂.funcs[l.incProc]? = p₁.funcs[l.incProc]? :=
    heq l.incProc (Nat.le_refl _) (by simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
  have hdec : p₂.funcs[l.decProc]? = p₁.funcs[l.decProc]? :=
    heq l.decProc (by simp only [Layout.decProc, Layout.incProc]; omega)
      (by simp only [Layout.decProc, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
  have hgeP : ∀ (pw : X86.Width) (c : Nat), l.incProc ≤ arrPackedOpsBase l pw + c := fun pw c => by
    simp only [arrPackedOpsBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
  have hltP : ∀ (pw : X86.Width) (c : Nat), c < 10 → arrPackedOpsBase l pw + c < l.arrStaticFreeBase := fun pw c hc => by
    have hi : packedKindIndex pw ≤ 3 := by cases pw <;> decide
    simp only [arrPackedOpsBase, Layout.arrStaticFreeBase]; omega
  refine {
    fns := {
      inc := hinc.trans hok.fns.inc
      dec := hdec.trans hok.fns.dec
      classFor := (heq _ (hgeA 0) (hltA 0 (by omega))).trans hok.fns.classFor
      classWords := (heq _ (hgeA 1) (hltA 1 (by omega))).trans hok.fns.classWords
      alloc := (heq _ (hgeA 2) (hltA 2 (by omega))).trans hok.fns.alloc
      copy := (heq _ (hgeA 3) (hltA 3 (by omega))).trans hok.fns.copy
      incs := (heq _ (hgeA 4) (hltA 4 (by omega))).trans hok.fns.incs }
    dec := hdec.trans hok.dec
    size := (heq _ (hgeA 5) (hltA 5 (by omega))).trans hok.size
    get := (heq _ (hgeA 6) (hltA 6 (by omega))).trans hok.get
    set := (heq _ (hgeA 7) (hltA 7 (by omega))).trans hok.set
    push := (heq _ (hgeA 8) (hltA 8 (by omega))).trans hok.push
    pop := (heq _ (hgeA 9) (hltA 9 (by omega))).trans hok.pop
    extract := (heq _ (hgeA 10) (hltA 10 (by omega))).trans hok.extract
    copySlice := (heq _ (hgeA 11) (hltA 11 (by omega))).trans hok.copySlice
    ofList := (heq _ (hgeA 12) (hltA 12 (by omega))).trans hok.ofList
    consCell := (heq _ (hgeA 13) (hltA 13 (by omega))).trans hok.consCell
    toList := (heq _ (hgeA 14) (hltA 14 (by omega))).trans hok.toList
    packedFns := fun pw => by
      cases pw with
      | w8 =>
        exact {
          inc := hinc.trans (hok.packedFns .w8).inc
          dec := hdec.trans (hok.packedFns .w8).dec
          classFor := (heq _ (hgeA 0) (hltA 0 (by omega))).trans (hok.packedFns .w8).classFor
          classWords := (heq _ (hgeA 1) (hltA 1 (by omega))).trans (hok.packedFns .w8).classWords
          alloc := (heq _ (hgeP .w8 0) (hltP .w8 0 (by omega))).trans (hok.packedFns .w8).alloc
          copy := (heq _ (hgeP .w8 1) (hltP .w8 1 (by omega))).trans (hok.packedFns .w8).copy
          incs := (heq _ (hgeA 4) (hltA 4 (by omega))).trans (hok.packedFns .w8).incs }
      | w16 =>
        exact {
          inc := hinc.trans (hok.packedFns .w16).inc
          dec := hdec.trans (hok.packedFns .w16).dec
          classFor := (heq _ (hgeA 0) (hltA 0 (by omega))).trans (hok.packedFns .w16).classFor
          classWords := (heq _ (hgeA 1) (hltA 1 (by omega))).trans (hok.packedFns .w16).classWords
          alloc := (heq _ (hgeP .w16 0) (hltP .w16 0 (by omega))).trans (hok.packedFns .w16).alloc
          copy := (heq _ (hgeP .w16 1) (hltP .w16 1 (by omega))).trans (hok.packedFns .w16).copy
          incs := (heq _ (hgeA 4) (hltA 4 (by omega))).trans (hok.packedFns .w16).incs }
      | w32 =>
        exact {
          inc := hinc.trans (hok.packedFns .w32).inc
          dec := hdec.trans (hok.packedFns .w32).dec
          classFor := (heq _ (hgeA 0) (hltA 0 (by omega))).trans (hok.packedFns .w32).classFor
          classWords := (heq _ (hgeA 1) (hltA 1 (by omega))).trans (hok.packedFns .w32).classWords
          alloc := (heq _ (hgeP .w32 0) (hltP .w32 0 (by omega))).trans (hok.packedFns .w32).alloc
          copy := (heq _ (hgeP .w32 1) (hltP .w32 1 (by omega))).trans (hok.packedFns .w32).copy
          incs := (heq _ (hgeA 4) (hltA 4 (by omega))).trans (hok.packedFns .w32).incs }
      | w64 =>
        exact {
          inc := hinc.trans (hok.packedFns .w64).inc
          dec := hdec.trans (hok.packedFns .w64).dec
          classFor := (heq _ (hgeA 0) (hltA 0 (by omega))).trans (hok.packedFns .w64).classFor
          classWords := (heq _ (hgeA 1) (hltA 1 (by omega))).trans (hok.packedFns .w64).classWords
          alloc := (heq _ (hgeP .w64 0) (hltP .w64 0 (by omega))).trans (hok.packedFns .w64).alloc
          copy := (heq _ (hgeP .w64 1) (hltP .w64 1 (by omega))).trans (hok.packedFns .w64).copy
          incs := (heq _ (hgeA 4) (hltA 4 (by omega))).trans (hok.packedFns .w64).incs }
    packedDec := hok.packedDec
    packedGet := fun pw => by cases pw with
      | w8 => exact (heq _ (hgeP .w8 2) (hltP .w8 2 (by omega))).trans (hok.packedGet .w8)
      | w16 => exact (heq _ (hgeP .w16 2) (hltP .w16 2 (by omega))).trans (hok.packedGet .w16)
      | w32 => exact (heq _ (hgeP .w32 2) (hltP .w32 2 (by omega))).trans (hok.packedGet .w32)
      | w64 => exact (heq _ (hgeP .w64 2) (hltP .w64 2 (by omega))).trans (hok.packedGet .w64)
    packedSet := fun pw => by cases pw with
      | w8 => exact (heq _ (hgeP .w8 3) (hltP .w8 3 (by omega))).trans (hok.packedSet .w8)
      | w16 => exact (heq _ (hgeP .w16 3) (hltP .w16 3 (by omega))).trans (hok.packedSet .w16)
      | w32 => exact (heq _ (hgeP .w32 3) (hltP .w32 3 (by omega))).trans (hok.packedSet .w32)
      | w64 => exact (heq _ (hgeP .w64 3) (hltP .w64 3 (by omega))).trans (hok.packedSet .w64)
    packedPush := fun pw => by cases pw with
      | w8 => exact (heq _ (hgeP .w8 4) (hltP .w8 4 (by omega))).trans (hok.packedPush .w8)
      | w16 => exact (heq _ (hgeP .w16 4) (hltP .w16 4 (by omega))).trans (hok.packedPush .w16)
      | w32 => exact (heq _ (hgeP .w32 4) (hltP .w32 4 (by omega))).trans (hok.packedPush .w32)
      | w64 => exact (heq _ (hgeP .w64 4) (hltP .w64 4 (by omega))).trans (hok.packedPush .w64)
    packedPop := fun pw => by cases pw with
      | w8 => exact (heq _ (hgeP .w8 5) (hltP .w8 5 (by omega))).trans (hok.packedPop .w8)
      | w16 => exact (heq _ (hgeP .w16 5) (hltP .w16 5 (by omega))).trans (hok.packedPop .w16)
      | w32 => exact (heq _ (hgeP .w32 5) (hltP .w32 5 (by omega))).trans (hok.packedPop .w32)
      | w64 => exact (heq _ (hgeP .w64 5) (hltP .w64 5 (by omega))).trans (hok.packedPop .w64)
    packedExtract := fun pw => by cases pw with
      | w8 => exact (heq _ (hgeP .w8 6) (hltP .w8 6 (by omega))).trans (hok.packedExtract .w8)
      | w16 => exact (heq _ (hgeP .w16 6) (hltP .w16 6 (by omega))).trans (hok.packedExtract .w16)
      | w32 => exact (heq _ (hgeP .w32 6) (hltP .w32 6 (by omega))).trans (hok.packedExtract .w32)
      | w64 => exact (heq _ (hgeP .w64 6) (hltP .w64 6 (by omega))).trans (hok.packedExtract .w64)
    packedCopySlice := fun pw => by cases pw with
      | w8 => exact (heq _ (hgeP .w8 7) (hltP .w8 7 (by omega))).trans (hok.packedCopySlice .w8)
      | w16 => exact (heq _ (hgeP .w16 7) (hltP .w16 7 (by omega))).trans (hok.packedCopySlice .w16)
      | w32 => exact (heq _ (hgeP .w32 7) (hltP .w32 7 (by omega))).trans (hok.packedCopySlice .w32)
      | w64 => exact (heq _ (hgeP .w64 7) (hltP .w64 7 (by omega))).trans (hok.packedCopySlice .w64)
    packedOfList := fun pw => by cases pw with
      | w8 => exact (heq _ (hgeP .w8 8) (hltP .w8 8 (by omega))).trans (hok.packedOfList .w8)
      | w16 => exact (heq _ (hgeP .w16 8) (hltP .w16 8 (by omega))).trans (hok.packedOfList .w16)
      | w32 => exact (heq _ (hgeP .w32 8) (hltP .w32 8 (by omega))).trans (hok.packedOfList .w32)
      | w64 => exact (heq _ (hgeP .w64 8) (hltP .w64 8 (by omega))).trans (hok.packedOfList .w64)
    packedToList := fun pw => by cases pw with
      | w8 => exact (heq _ (hgeP .w8 9) (hltP .w8 9 (by omega))).trans (hok.packedToList .w8)
      | w16 => exact (heq _ (hgeP .w16 9) (hltP .w16 9 (by omega))).trans (hok.packedToList .w16)
      | w32 => exact (heq _ (hgeP .w32 9) (hltP .w32 9 (by omega))).trans (hok.packedToList .w32)
      | w64 => exact (heq _ (hgeP .w64 9) (hltP .w64 9 (by omega))).trans (hok.packedToList .w64)
    wrapperBoxed := fun op hsup => by
      obtain ⟨fn, wf, hwid, hwf, hget⟩ := hok.wrapperBoxed op hsup
      refine ⟨fn, wf, hwid, hwf, (heq fn ?_ ?_).trans hget⟩
      · cases op <;> simp [arrStaticOpId, arrOpIndex, arrOpWrapperId] at hwid <;>
          subst hwid <;> (simp only [ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
      · cases op <;> simp [arrStaticOpId, arrOpIndex, arrOpWrapperId] at hwid <;>
          subst hwid <;> (simp only [Layout.arrStaticFreeBase]; omega)
    wrapperPacked := fun pw op => by
      have hp := hok.wrapperPacked pw op
      cases op with
      | empty | size | ofLimbs => exact hp
      | toLimbs =>
        intro hw
        obtain ⟨fn, hwid, hget⟩ := hp hw
        refine ⟨fn, hwid, (heq fn ?_ ?_).trans hget⟩
        · simp only [arrStaticOpId, toLimbsId, Option.some.injEq] at hwid
          subst hwid
          simp only [ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
        · simp only [arrStaticOpId, toLimbsId, Option.some.injEq] at hwid
          subst hwid
          simp only [Layout.arrStaticFreeBase]; omega
      | replicate | get | set | push | pop | append | extract | copySlice | ofList | toList =>
        obtain ⟨fn, wf, hwid, hwf, hget⟩ := hp
        refine ⟨fn, wf, hwid, hwf, (heq fn ?_ ?_).trans hget⟩
        · have hi : packedKindIndex pw ≤ 3 := by cases pw <;> decide
          simp only [arrStaticOpId, packedOpIndex, Option.map_some, arrPackedWrapperId,
            arrPackedWrapperBase, Option.some.injEq] at hwid
          subst hwid
          simp only [ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
        · have hi : packedKindIndex pw ≤ 3 := by cases pw <;> decide
          simp only [arrStaticOpId, packedOpIndex, Option.map_some, arrPackedWrapperId,
            arrPackedWrapperBase, Option.some.injEq] at hwid
          subst hwid
          simp only [Layout.arrStaticFreeBase]; omega }

theorem rawDeepArrPublic_arrWrapperOk (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    ArrWrapperOk (rawDeepArrPublicProgram l sites funcs main ll) (staticFns l) (arrStaticOpId l) ll :=
  arrWrapperOk_of_runtimeEq (arrRaw_wrapperOk hlen main ll) fun i hge hlt =>
    rawDeepArrPublic_get_arrRuntime l sites hlen main ll
      (Nat.le_trans (by simp only [Layout.incProc]; omega) hge) hlt

theorem postArrayInline_arrSfRuntime (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    StaticFree.ArrStaticFreeRuntime l
      (ArrayInline.inlineCoreProgram l (rawDeepArrPublicProgram l sites funcs main ll)) where
  freeDeepArrProc := by
    have hge : l.sourceCount ≤ l.freeDeepArrProc := by
      simp only [Layout.freeDeepArrProc, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
    rw [ArrayInline.inlineCoreProgram_get_ge l _ hge]
    exact rawDeepArrPublic_get_freeDeepArrProc l sites hlen main ll
  freeDeepArrWrap := by
    have hge : l.sourceCount ≤ l.freeDeepArrWrapper := by
      simp only [Layout.freeDeepArrWrapper, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
    rw [ArrayInline.inlineCoreProgram_get_ge l _ hge]
    exact rawDeepArrPublic_get_freeDeepArrWrapper l sites hlen main ll

/-! ## Section 3: `NoArrStaticFreeCalls` & `pruneDeadArrStaticFree` commutation -/

private theorem noArrStaticFreeCalls_of_funcHasNoCalls {l : Layout} {F : Lir.Func}
    (h : Prune.funcHasNoCalls F = true) :
    StaticFree.NoArrStaticFreeCallsInFunc l F := by
  intro b hb
  simp only [Prune.funcHasNoCalls, List.all_eq_true, Bool.and_eq_true] at h
  have hbi := h b hb
  refine ⟨fun rs g as hc => ?_, fun g as ht => ?_⟩
  · have hnc := hbi.1 _ hc
    cases hnc
  · have hnt := hbi.2
    rw [ht] at hnt
    simp [Prune.termNotTail] at hnt

private theorem flatMap_stmtCalls_map_store {α : Type} (xs : List α)
    (w : α → X86.Width) (ea : α → Lir.Addr) (v : α → Lir.Arg) :
    (xs.map (fun x => Lir.Stmt.store (w x) (ea x) (v x))).flatMap StaticFree.stmtCalls = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [StaticFree.stmtCalls, ih]

private theorem funcCalls_lt_of_opsFns {B : Nat} {t : Ops.Fns} {consCell : Nat} {ll : ListLayout}
    (ht : t.inc < B ∧ t.dec < B ∧ t.classFor < B ∧ t.classWords < B ∧
      t.alloc < B ∧ t.copy < B ∧ t.incs < B ∧ consCell < B) :
    ∀ F ∈ arrBaseProcs t consCell ll, ∀ g ∈ StaticFree.funcCalls F, g < B := by
  rcases ht with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  intro F hF g hg
  simp only [arrBaseProcs, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [StaticFree.funcCalls, StaticFree.blockCalls, StaticFree.stmtCalls, StaticFree.termCalls,
      arrClassFor, arrClassWords, Ops.alloc, Ops.copy, Ops.incs, Ops.size, Ops.get, Ops.set,
      Ops.push, Ops.pop, Ops.extract, Ops.copySlice, Ops.ofList, Ops.allocCell, Ops.toList,
      Ops.keepStmts, ElemKind.isBoxed, ↓reduceIte,
      List.toList_toArray, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    repeat (any_goals rcases hg with rfl | hg)
    all_goals try exact False.elim hg
    all_goals try rw [hg]
    all_goals first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8

private theorem funcCalls_lt_of_wrapperFns {B : Nat} {t : ArrWrapperFns} {ll : ListLayout}
    (ht : t.ops.inc < B ∧ t.ops.dec < B ∧ t.ops.classFor < B ∧ t.ops.classWords < B ∧
      t.ops.alloc < B ∧ t.ops.copy < B ∧ t.ops.incs < B ∧
      t.size < B ∧ t.get < B ∧ t.set < B ∧ t.push < B ∧ t.pop < B ∧
      t.extract < B ∧ t.copySlice < B ∧ t.ofList < B ∧ t.consCell < B ∧ t.toList < B) :
    ∀ F ∈ arrWrapperFuncs t ll, ∀ g ∈ StaticFree.funcCalls F, g < B := by
  rcases ht with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  intro F hF g hg
  simp only [arrWrapperFuncs, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [StaticFree.funcCalls, StaticFree.blockCalls, StaticFree.stmtCalls, StaticFree.termCalls,
      wrapEmpty, wrapReplicate, wrapSize, wrapGet, wrapSet, wrapPush, wrapPop, wrapAppend,
      wrapExtract, wrapCopySlice, wrapOfList, wrapToList,
      List.toList_toArray, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    repeat (any_goals rcases hg with rfl | hg)
    all_goals try exact False.elim hg
    all_goals try rw [hg]
    all_goals first
      | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
      | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14
      | exact h15 | exact h16 | exact h17

private theorem funcCalls_lt_of_packedKindProcs {B : Nat} {t : Ops.Fns} {pw : X86.Width}
    {consCell : Nat} {ll : ListLayout}
    (ht : t.inc < B ∧ t.dec < B ∧ t.classFor < B ∧ t.classWords < B ∧
      t.alloc < B ∧ t.copy < B ∧ t.incs < B ∧ consCell < B) :
    ∀ F ∈ packedKindProcs t (.packed pw) consCell ll, ∀ g ∈ StaticFree.funcCalls F, g < B := by
  rcases ht with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  intro F hF g hg
  simp only [packedKindProcs, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [StaticFree.funcCalls, StaticFree.blockCalls, StaticFree.stmtCalls, StaticFree.termCalls,
      Ops.alloc, Ops.copy, Ops.get, Ops.set, Ops.push, Ops.pop, Ops.extract, Ops.copySlice,
      Ops.ofList, Ops.toList, Ops.keepStmts, ElemKind.isBoxed, Bool.false_eq_true, ↓reduceIte,
      List.toList_toArray, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    repeat (any_goals rcases hg with rfl | hg)
    all_goals try exact False.elim hg
    all_goals try rw [hg]
    all_goals first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8

private theorem funcCalls_lt_of_packedWrapperFuncs {B : Nat} {t : ArrWrapperFns} {pw : X86.Width}
    {ll : ListLayout}
    (ht : t.ops.inc < B ∧ t.ops.dec < B ∧ t.ops.classFor < B ∧ t.ops.classWords < B ∧
      t.ops.alloc < B ∧ t.ops.copy < B ∧ t.ops.incs < B ∧
      t.size < B ∧ t.get < B ∧ t.set < B ∧ t.push < B ∧ t.pop < B ∧
      t.extract < B ∧ t.copySlice < B ∧ t.ofList < B ∧ t.consCell < B ∧ t.toList < B) :
    ∀ F ∈ packedWrapperFuncs t (.packed pw) ll, ∀ g ∈ StaticFree.funcCalls F, g < B := by
  rcases ht with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  intro F hF g hg
  simp only [packedWrapperFuncs, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [StaticFree.funcCalls, StaticFree.blockCalls, StaticFree.stmtCalls, StaticFree.termCalls,
      wrapReplicateRawK, wrapGetRawK, wrapSetRawK, wrapPushRawK, wrapPushK, wrapPopK, wrapAppend,
      wrapExtractRawK, wrapCopySliceRawK, wrapOfList, wrapToList,
      ElemKind.isBoxed, Bool.false_eq_true, ↓reduceIte,
      List.toList_toArray, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    repeat (any_goals rcases hg with rfl | hg)
    all_goals try exact False.elim hg
    all_goals try rw [hg]
    all_goals first
      | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
      | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14
      | exact h15 | exact h16 | exact h17

private theorem funcCalls_lt_of_wrapSetUniq {B : Nat} {decFn : Nat} {k : ElemKind}
    (hd : decFn < B) :
    ∀ g ∈ StaticFree.funcCalls (ArrayUniq.wrapSetUniqFunc decFn k), g < B := by
  intro g hg
  cases k with
  | boxed =>
    simp only [ArrayUniq.wrapSetUniqFunc, ArrayUniq.wrapSetUniqBoxed,
      StaticFree.funcCalls, StaticFree.blockCalls, StaticFree.stmtCalls, StaticFree.termCalls,
      List.toList_toArray, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact hd
  | packed pw =>
    simp only [ArrayUniq.wrapSetUniqFunc, ArrayUniq.wrapSetUniqRawK,
      StaticFree.funcCalls, StaticFree.blockCalls, StaticFree.stmtCalls, StaticFree.termCalls,
      List.toList_toArray, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.not_mem_nil] at hg

private theorem funcCalls_lt_of_wrapEnsureUniq {B : Nat} {t : ArrWrapperFns} {k : ElemKind}
    (ht : t.size < B ∧ t.extract < B ∧ t.ops.dec < B) :
    ∀ g ∈ StaticFree.funcCalls (ArrayUniq.wrapEnsureUniq t k), g < B := by
  rcases ht with ⟨h1, h2, h3⟩
  intro g hg
  simp only [ArrayUniq.wrapEnsureUniq, StaticFree.funcCalls, StaticFree.blockCalls,
    StaticFree.stmtCalls, StaticFree.termCalls,
    List.toList_toArray, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
    List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

private theorem funcCalls_lt_of_arrayProcs (l : Layout) (ll : ListLayout := {}) :
    ∀ F ∈ ArrayNative.arrayProcs l ll, ∀ g ∈ StaticFree.funcCalls F, g < l.arrStaticFreeBase := by
  intro F hF g hg
  have hinc : l.incProc < l.arrStaticFreeBase := by
    simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
  have hdec : l.decProc < l.arrStaticFreeBase := by
    simp only [Layout.decProc, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
  have hbase : ∀ c, c < 128 → arrBase l + c < l.arrStaticFreeBase := fun c hc => arrIdx_lt l hc
  have hpk : ∀ pw : X86.Width,
      (packedOpsFns l pw).inc < l.arrStaticFreeBase ∧ (packedOpsFns l pw).dec < l.arrStaticFreeBase ∧
      (packedOpsFns l pw).classFor < l.arrStaticFreeBase ∧ (packedOpsFns l pw).classWords < l.arrStaticFreeBase ∧
      (packedOpsFns l pw).alloc < l.arrStaticFreeBase ∧ (packedOpsFns l pw).copy < l.arrStaticFreeBase ∧
      (packedOpsFns l pw).incs < l.arrStaticFreeBase ∧ (staticFns l).boxed.consCell < l.arrStaticFreeBase := fun pw => by
    have hi : packedKindIndex pw ≤ 3 := by cases pw <;> decide
    refine ⟨hinc, hdec, hbase 0 (by omega), hbase 1 (by omega), ?_, ?_, hbase 4 (by omega), hbase 13 (by omega)⟩
    · change arrPackedOpsBase l pw + 0 < l.arrStaticFreeBase
      simp only [arrPackedOpsBase, Layout.arrStaticFreeBase]; omega
    · change arrPackedOpsBase l pw + 1 < l.arrStaticFreeBase
      simp only [arrPackedOpsBase, Layout.arrStaticFreeBase]; omega
  have hwf : ∀ pw : X86.Width,
      let t := (staticFns l).forKind (.packed pw)
      t.ops.inc < l.arrStaticFreeBase ∧ t.ops.dec < l.arrStaticFreeBase ∧
      t.ops.classFor < l.arrStaticFreeBase ∧ t.ops.classWords < l.arrStaticFreeBase ∧
      t.ops.alloc < l.arrStaticFreeBase ∧ t.ops.copy < l.arrStaticFreeBase ∧
      t.ops.incs < l.arrStaticFreeBase ∧ t.size < l.arrStaticFreeBase ∧
      t.get < l.arrStaticFreeBase ∧ t.set < l.arrStaticFreeBase ∧
      t.push < l.arrStaticFreeBase ∧ t.pop < l.arrStaticFreeBase ∧
      t.extract < l.arrStaticFreeBase ∧ t.copySlice < l.arrStaticFreeBase ∧
      t.ofList < l.arrStaticFreeBase ∧ t.consCell < l.arrStaticFreeBase ∧
      t.toList < l.arrStaticFreeBase := fun pw => by
    have hpack : ∀ c, c < 10 → arrPackedOpsBase l pw + c < l.arrStaticFreeBase := fun c hc => by
      have hi : packedKindIndex pw ≤ 3 := by cases pw <;> decide
      simp only [arrPackedOpsBase, Layout.arrStaticFreeBase]; omega
    cases pw <;>
      exact ⟨hinc, hdec, hbase 0 (by omega), hbase 1 (by omega),
        hpack 0 (by omega), hpack 1 (by omega), hbase 4 (by omega), hbase 5 (by omega),
        hpack 2 (by omega), hpack 3 (by omega), hpack 4 (by omega), hpack 5 (by omega),
        hpack 6 (by omega), hpack 7 (by omega), hpack 8 (by omega), hbase 13 (by omega),
        hpack 9 (by omega)⟩
  simp only [ArrayNative.arrayProcs, List.mem_append] at hF
  rcases hF with ((hb | hw) | hp) | (((hu | hfl) | hpu) | hlimb)
  · exact funcCalls_lt_of_opsFns ⟨hinc, hdec, hbase 0 (by omega), hbase 1 (by omega),
      hbase 2 (by omega), hbase 3 (by omega), hbase 4 (by omega), hbase 13 (by omega)⟩ F hb g hg
  · exact funcCalls_lt_of_wrapperFns ⟨hinc, hdec, hbase 0 (by omega), hbase 1 (by omega),
      hbase 2 (by omega), hbase 3 (by omega), hbase 4 (by omega), hbase 5 (by omega),
      hbase 6 (by omega), hbase 7 (by omega), hbase 8 (by omega), hbase 9 (by omega),
      hbase 10 (by omega), hbase 11 (by omega), hbase 12 (by omega), hbase 13 (by omega),
      hbase 14 (by omega)⟩ F hw g hg
  · simp only [arrPackedProcs, List.mem_append] at hp
    rcases hp with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
    · exact funcCalls_lt_of_packedKindProcs (hpk .w8) F h1 g hg
    · exact funcCalls_lt_of_packedKindProcs (hpk .w32) F h2 g hg
    · exact funcCalls_lt_of_packedKindProcs (hpk .w64) F h3 g hg
    · exact funcCalls_lt_of_packedKindProcs (hpk .w16) F h4 g hg
    · exact funcCalls_lt_of_packedWrapperFuncs (hwf .w8) F h5 g hg
    · exact funcCalls_lt_of_packedWrapperFuncs (hwf .w32) F h6 g hg
    · exact funcCalls_lt_of_packedWrapperFuncs (hwf .w64) F h7 g hg
    · exact funcCalls_lt_of_packedWrapperFuncs (hwf .w16) F h8 g hg
  · simp only [ArrayUniq.arrUniqProcs, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact funcCalls_lt_of_wrapSetUniq hdec g hg
    · exact funcCalls_lt_of_wrapSetUniq hdec g hg
    · exact funcCalls_lt_of_wrapSetUniq hdec g hg
    · exact funcCalls_lt_of_wrapSetUniq hdec g hg
    · exact funcCalls_lt_of_wrapSetUniq hdec g hg
    · exact funcCalls_lt_of_wrapEnsureUniq ⟨hbase 5 (by omega), hbase 10 (by omega), hdec⟩ g hg
    · exact funcCalls_lt_of_wrapEnsureUniq ⟨(hwf .w8).2.2.2.2.2.2.2.1, (hwf .w8).2.2.2.2.2.2.2.2.2.2.2.2.1, hdec⟩ g hg
    · exact funcCalls_lt_of_wrapEnsureUniq ⟨(hwf .w32).2.2.2.2.2.2.2.1, (hwf .w32).2.2.2.2.2.2.2.2.2.2.2.2.1, hdec⟩ g hg
    · exact funcCalls_lt_of_wrapEnsureUniq ⟨(hwf .w64).2.2.2.2.2.2.2.1, (hwf .w64).2.2.2.2.2.2.2.2.2.2.2.2.1, hdec⟩ g hg
    · exact funcCalls_lt_of_wrapEnsureUniq ⟨(hwf .w16).2.2.2.2.2.2.2.1, (hwf .w16).2.2.2.2.2.2.2.2.2.2.2.2.1, hdec⟩ g hg
  · simp only [List.mem_singleton] at hfl; subst hfl
    simp [StaticFree.funcCalls, StaticFree.blockCalls, StaticFree.stmtCalls, StaticFree.termCalls,
      Rt.Rc.Gen.freeLeaf] at hg
  · simp only [arrPushUniqProcs, List.mem_cons, List.not_mem_nil, or_false] at hpu
    rcases hpu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := hpk .w8
      simp only [Ops.pushUniq, StaticFree.funcCalls, StaticFree.blockCalls, StaticFree.stmtCalls,
        StaticFree.termCalls, List.toList_toArray, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact h1.2.2.2.2.1
      · exact h1.2.2.2.2.2.1
    · have h1 := hpk .w32
      simp only [Ops.pushUniq, StaticFree.funcCalls, StaticFree.blockCalls, StaticFree.stmtCalls,
        StaticFree.termCalls, List.toList_toArray, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact h1.2.2.2.2.1
      · exact h1.2.2.2.2.2.1
    · have h1 := hpk .w64
      simp only [Ops.pushUniq, StaticFree.funcCalls, StaticFree.blockCalls, StaticFree.stmtCalls,
        StaticFree.termCalls, List.toList_toArray, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact h1.2.2.2.2.1
      · exact h1.2.2.2.2.2.1
    · have h1 := hpk .w16
      simp only [Ops.pushUniq, StaticFree.funcCalls, StaticFree.blockCalls, StaticFree.stmtCalls,
        StaticFree.termCalls, List.toList_toArray, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact h1.2.2.2.2.1
      · exact h1.2.2.2.2.2.1
    · simp only [wrapPushUniqRawK, opsPushUniqId, packedKindIndex, StaticFree.funcCalls, StaticFree.blockCalls,
        StaticFree.stmtCalls, StaticFree.termCalls, List.toList_toArray, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact (hwf .w8).2.2.2.2.1
      · exact hbase 118 (by omega)
    · simp only [wrapPushUniqRawK, opsPushUniqId, packedKindIndex, StaticFree.funcCalls, StaticFree.blockCalls,
        StaticFree.stmtCalls, StaticFree.termCalls, List.toList_toArray, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact (hwf .w32).2.2.2.2.1
      · exact hbase 119 (by omega)
    · simp only [wrapPushUniqRawK, opsPushUniqId, packedKindIndex, StaticFree.funcCalls, StaticFree.blockCalls,
        StaticFree.stmtCalls, StaticFree.termCalls, List.toList_toArray, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact (hwf .w64).2.2.2.2.1
      · exact hbase 120 (by omega)
    · simp only [wrapPushUniqRawK, opsPushUniqId, packedKindIndex, StaticFree.funcCalls, StaticFree.blockCalls,
        StaticFree.stmtCalls, StaticFree.termCalls, List.toList_toArray, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact (hwf .w16).2.2.2.2.1
      · exact hbase 121 (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlimb
    rcases hlimb with rfl | rfl <;>
      simp [wrapToLimbs, wrapOfLimbs, StaticFree.funcCalls, StaticFree.blockCalls,
        StaticFree.stmtCalls, StaticFree.termCalls, staticFns, ArrStaticFns.forKind, ArrStaticFns.packed,
        PackedKindFns.toWrapperFns, u64KindFns, packedKindFns,
        packedOpsFns, arrPackedOpsBase, packedKindIndex] at hg <;>
      simp only [Layout.arrStaticFreeBase] <;> omega

theorem postInline_noArrSfCalls (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    StaticFree.NoArrStaticFreeCalls l
      (StaticFree.inlineArrProgram l
        (ArrayInline.inlineCoreProgram l (rawDeepArrPublicProgram l sites funcs main ll))) := by
  intro fi F hge hneW hget
  rw [StaticFree.inlineArrProgram_get_ge l _ hge, ArrayInline.inlineCoreProgram_get_ge l _ hge] at hget
  by_cases hlt : fi < l.arrStaticFreeBase
  · rw [rawDeepArrPublic_get_arrRuntime l sites hlen main ll hge hlt] at hget
    have hlenA := rawArrPrefix_length l hlen ll
    have hltRaw : fi < (ArrayNative.rawProgram l funcs main ll).funcs.size := by
      simp only [ArrayNative.rawProgram, List.size_toArray, List.length_append, hlenA]; omega
    rw [rawPublicArrProgram, Array.getElem?_push_lt hltRaw, ← Array.getElem?_eq_getElem hltRaw,
      ← Array.getElem?_toList] at hget
    simp only [ArrayNative.rawProgram] at hget
    rw [List.getElem?_append_left (by omega)] at hget
    simp only [List.append_assoc] at hget
    rw [List.getElem?_append_right (by omega)] at hget
    have hmem := List.mem_of_getElem? hget
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hw | hp | (rfl | rfl | rfl) | ha
    · apply StaticFree.noArrStaticFreeCalls_of_funcCalls
      simp only [ArrayNative.wrappers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hw
      rcases hw with (rfl | rfl) | ⟨⟨c, i⟩, hci, rfl⟩
      · intro g hg
        simp only [Native.incrementWrapper, StaticFree.funcCalls, StaticFree.blockCalls,
          StaticFree.stmtCalls, StaticFree.termCalls, List.toList_toArray, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hg
        subst hg; simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
      · intro g hg
        simp only [Native.decrementWrapper, StaticFree.funcCalls, StaticFree.blockCalls,
          StaticFree.stmtCalls, StaticFree.termCalls, List.toList_toArray, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hg
        subst hg; simp only [Layout.decProc, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
      · have hi : i < l.ctors.length := by
          have := List.mem_zipIdx hci; omega
        intro g hg
        simp only [Native.allocationWrapper, StaticFree.funcCalls, StaticFree.blockCalls,
          StaticFree.stmtCalls, StaticFree.termCalls, List.toList_toArray, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false, flatMap_stmtCalls_map_store] at hg
        subst hg; simp only [Layout.allocProc, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
    · simp only [ArrayNative.procedures, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hp
      rcases hp with (rfl | rfl) | ⟨c, _, rfl⟩
      · exact noArrStaticFreeCalls_of_funcHasNoCalls (by decide)
      · exact noArrStaticFreeCalls_of_funcHasNoCalls (by decide)
      · unfold Rt.Rc.Gen.alloc
        split
        · exact noArrStaticFreeCalls_of_funcHasNoCalls (by decide)
        · split
          · intro b hb
            simp only [Rt.Rc.Gen.allocFunc, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · exact noArrStaticFreeCalls_of_funcHasNoCalls (by decide)
    · exact noArrStaticFreeCalls_of_funcHasNoCalls (by decide)
    · exact noArrStaticFreeCalls_of_funcHasNoCalls (by decide)
    · exact noArrStaticFreeCalls_of_funcHasNoCalls (by decide)
    · exact StaticFree.noArrStaticFreeCalls_of_funcCalls (funcCalls_lt_of_arrayProcs l ll F ha)
  · by_cases hp : fi = l.freeDeepArrProc
    · subst hp
      rw [rawDeepArrPublic_get_freeDeepArrProc l sites hlen main ll, Option.some.injEq] at hget
      subst F
      exact noArrStaticFreeCalls_of_funcHasNoCalls (by decide)
    · by_cases hd : fi = l.arrStaticFreeBase + 2
      · subst hd
        rw [rawDeepArrPublic_get_dropWrapper l sites hlen main ll, Option.some.injEq] at hget
        subst F
        apply StaticFree.noArrStaticFreeCalls_of_funcCalls
        intro g hg
        simp only [Public.dropWrapper, Native.decrementWrapper, StaticFree.funcCalls,
          StaticFree.blockCalls, StaticFree.stmtCalls, StaticFree.termCalls, List.toList_toArray,
          List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg; simp only [Layout.decProc, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
      · exfalso
        have hgt : l.arrStaticFreeBase + 3 ≤ fi := by
          simp only [Layout.freeDeepArrProc, Layout.freeDeepArrWrapper] at hp hneW; omega
        have hsz : (rawDeepArrPublicProgram l sites funcs main ll).funcs.size = l.arrStaticFreeBase + 3 := by
          simp [rawDeepArrPublicProgram, rawDeepArrProgram_size l sites hlen main ll]
        rw [Array.getElem?_eq_none (by omega)] at hget
        cases hget

theorem postInline_arrWrapperOnly (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    StaticFree.ArrWrapperOnlyCallsFreeDeepArr l
      (StaticFree.inlineArrProgram l
        (ArrayInline.inlineCoreProgram l (rawDeepArrPublicProgram l sites funcs main ll))) := by
  intro F hget b hb
  have hge : l.sourceCount ≤ l.freeDeepArrWrapper := by
    simp only [Layout.freeDeepArrWrapper, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
  rw [StaticFree.inlineArrProgram_get_ge l _ hge, ArrayInline.inlineCoreProgram_get_ge l _ hge,
    rawDeepArrPublic_get_freeDeepArrWrapper l sites hlen main ll, Option.some.injEq] at hget
  subst F
  simp only [freeDeepArrWrapperFunc, Native.decrementWrapper, List.toList_toArray,
    List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb
  exact ⟨fun _ _ _ hc => by simp at hc; exact hc.2.1, fun _ _ ht => by cases ht⟩

private theorem calledArrStaticFree_push (l : Layout) (p : Lir.Program) (fn : Lir.Func)
    (hsrc : l.sourceCount ≤ p.funcs.size)
    (hwrap : l.freeDeepArrWrapper < p.funcs.size) :
    StaticFree.calledArrStaticFree l { p with funcs := p.funcs.push fn } =
      StaticFree.calledArrStaticFree l p := by
  have hfold : ∀ (fs : List Nat) (acc : Src.NatSet),
      (∀ i ∈ fs, i < p.funcs.size) →
      Prune.calledByIndices fs { p with funcs := p.funcs.push fn } acc =
        Prune.calledByIndices fs p acc := by
    intro fs acc hlt
    induction fs generalizing acc with
    | nil => rfl
    | cons fi rest ih =>
      have hfi : fi < p.funcs.size := hlt fi List.mem_cons_self
      simp only [Prune.calledByIndices, List.foldl_cons, Array.getElem?_push_lt hfi,
        ← Array.getElem?_eq_getElem hfi]
      cases p.funcs[fi]? with
      | none => exact ih acc (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
      | some F => exact ih _ (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
  unfold StaticFree.calledArrStaticFree
  have hs1 := hfold (List.range l.sourceCount) .leaf (fun i hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) hsrc)
  rw [hs1]
  dsimp only
  split
  · exact hfold [l.freeDeepArrWrapper] _ (fun i hi => by simp at hi; subst hi; exact hwrap)
  · rfl

theorem inlinedDeepArrPublic_eq (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    inlinedDeepArrPublicProgram l sites funcs main ll =
      StaticFree.pruneDeadArrStaticFree l
        (StaticFree.inlineArrProgram l
          (ArrayInline.inlineCoreProgram l (rawDeepArrPublicProgram l sites funcs main ll))) := by
  have hsz0 : (rawDeepArrProgram l sites funcs main ll).funcs.size = l.arrStaticFreeBase + 2 :=
    rawDeepArrProgram_size l sites hlen main ll
  have hsrc0 : l.sourceCount ≤ (rawDeepArrProgram l sites funcs main ll).funcs.size := by
    rw [hsz0]; simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
  have hpush1 : ArrayInline.inlineCoreProgram l (rawDeepArrPublicProgram l sites funcs main ll) =
      let p1 := ArrayInline.inlineCoreProgram l (rawDeepArrProgram l sites funcs main ll)
      { p1 with funcs := p1.funcs.push (Public.dropWrapper l.decProc) } := by
    simp [rawDeepArrPublicProgram, ArrayInline.inlineCoreProgram, Array.mapIdx_push, Nat.not_lt.mpr hsrc0]
  rw [hpush1]
  have hsrc1 : l.sourceCount ≤ (ArrayInline.inlineCoreProgram l (rawDeepArrProgram l sites funcs main ll)).funcs.size := by
    rw [ArrayInline.inlineCoreProgram_funcs_size]; exact hsrc0
  rw [StaticFree.inlineArrProgram_push l _ _ hsrc1]
  have hsz2 : (StaticFree.inlineArrProgram l (ArrayInline.inlineCoreProgram l (rawDeepArrProgram l sites funcs main ll))).funcs.size =
      l.arrStaticFreeBase + 2 := by
    rw [StaticFree.inlineArrProgram_funcs_size, ArrayInline.inlineCoreProgram_funcs_size, hsz0]
  have hsrc2 : l.sourceCount ≤ (StaticFree.inlineArrProgram l (ArrayInline.inlineCoreProgram l (rawDeepArrProgram l sites funcs main ll))).funcs.size := by
    rw [hsz2]; simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
  have hwrap2 : l.freeDeepArrWrapper < (StaticFree.inlineArrProgram l (ArrayInline.inlineCoreProgram l (rawDeepArrProgram l sites funcs main ll))).funcs.size := by
    rw [hsz2]; simp [Layout.freeDeepArrWrapper]
  have hnpDrop : StaticFree.isPrunableArrStaticFree l (l.arrStaticFreeBase + 2) = false := by
    simp [StaticFree.isPrunableArrStaticFree]
  simp only [inlinedDeepArrPublicProgram, inlinedDeepArrProgram, StaticFree.pruneDeadArrStaticFree]
  rw [calledArrStaticFree_push l _ _ hsrc2 hwrap2]
  simp [Array.mapIdx_push, hsz2, hnpDrop]

theorem assemble_split_deepArr {original : Rt.Lowered} {l : Layout}
    {sites : DropDeep.ProgramSites} {funcs : List Lir.Func} {main : Nat} {ll : ListLayout}
    (hp : original.program = (inlinedDeepArrProgram l sites funcs main ll).splitCriticalEdges) :
    (Public.Spec.assemble original l).runtime.program =
      (inlinedDeepArrPublicProgram l sites funcs main ll).splitCriticalEdges := by
  simp [Public.Spec.assemble, inlinedDeepArrPublicProgram, hp, Lir.Program.splitCriticalEdges_eq,
    Array.map_push, Public.Spec.drop_split]

/-! ## Section 4: Source-stage pruning & per-function edge splitting commute with `rewriteArrFunc` -/

private theorem edgeSim_rewriteArrFunc {l : Layout} {fs : DropDeep.FunSites}
    {F G : Lir.Func} {L : Lir.Label → Lir.Label → Prop} {lbl lbl' : Lir.Label} {e e' : Lir.Edge}
    (h : Lir.EdgeSim F G L lbl lbl' e e') :
    Lir.EdgeSim (StaticFree.rewriteArrFunc l fs F) (StaticFree.rewriteArrFunc l fs G) L lbl lbl' e e' := by
  intro TB' hTB'
  simp only [StaticFree.rewriteArrFunc, List.getElem?_toArray, List.getElem?_map,
    Array.getElem?_toList] at hTB'
  cases hTB : F.blocks[e.target]? with
  | none => simp [hTB] at hTB'
  | some TB =>
    rcases h hTB with hdirect | ⟨hargs, hlt, e'', c, hG, he'', hL, hchg⟩
    · exact .inl hdirect
    · refine .inr ⟨hargs, hlt, e'', c, ?_, he'', hL, hchg⟩
      simp [StaticFree.rewriteArrFunc, StaticFree.rewriteArrBlock, hG]

private theorem termSim_rewriteArrFunc {l : Layout} {fs : DropDeep.FunSites}
    {F G : Lir.Func} {L : Lir.Label → Lir.Label → Prop} {lbl lbl' : Lir.Label} {t t' : Lir.Term}
    (h : Lir.TermSim F G L lbl lbl' t t') :
    Lir.TermSim (StaticFree.rewriteArrFunc l fs F) (StaticFree.rewriteArrFunc l fs G) L lbl lbl' t t' := by
  cases t with
  | jump e =>
    obtain ⟨e', rfl, he⟩ := h
    exact ⟨e', rfl, edgeSim_rewriteArrFunc he⟩
  | br c w a b t1 f1 =>
    obtain ⟨t2, f2, rfl, ht, hf⟩ := h
    exact ⟨t2, f2, rfl, edgeSim_rewriteArrFunc ht, edgeSim_rewriteArrFunc hf⟩
  | brOvf o x a b ok ovf =>
    obtain ⟨ok2, ovf2, rfl, hok, hovf⟩ := h
    exact ⟨ok2, ovf2, rfl, edgeSim_rewriteArrFunc hok, edgeSim_rewriteArrFunc hovf⟩
  | ret _ | tail _ _ | fail _ | trap => exact h

theorem funcSim_rewriteArrFunc {l : Layout} {fs : DropDeep.FunSites}
    {F G : Lir.Func} {L : Lir.Label → Lir.Label → Prop}
    (h : Lir.FuncSim F G L) :
    Lir.FuncSim (StaticFree.rewriteArrFunc l fs F) (StaticFree.rewriteArrFunc l fs G) L where
  params := h.params
  entry := h.entry
  block := by
    intro lbl lbl' B' hL hB'
    simp only [StaticFree.rewriteArrFunc, List.getElem?_toArray, List.getElem?_map,
      Array.getElem?_toList] at hB'
    cases hB : F.blocks[lbl]? with
    | none => simp [hB] at hB'
    | some B =>
      simp only [hB, Option.map_some, Option.some.injEq] at hB'
      subst B'
      obtain ⟨t', c, hG, hterm⟩ := h.block hL hB
      refine ⟨t', c, ?_, termSim_rewriteArrFunc hterm⟩
      simp [StaticFree.rewriteArrFunc, StaticFree.rewriteArrBlock, hG]

def rawDeepArrSource (config : Rt.Config) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (f : Nat) : Lir.Func :=
  match (consumed P pairs).fun? f with
  | none => default
  | some fd => match Rt.Lower.functionRaw (arrTablesOf P pairs) f fd with
    | .error _ => default
    | .ok (params, raw) => {
      name := s!"f{f}", params, results := 1, blocks := raw.toArray
      conv := Rt.Proof.convOf (rootsOf config P) f }

def prunedDeepArrSource (config : Rt.Config) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (f : Nat) : Lir.Func :=
  match (consumed P pairs).fun? f with
  | none => default
  | some fd => match Rt.Lower.functionRaw (arrTablesOf P pairs) f fd with
    | .error _ => default
    | .ok (params, raw) => {
      name := s!"f{f}", params, results := 1
      blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray
      conv := Rt.Proof.convOf (rootsOf config P) f }

def deepArrStage (P : Program) (sites : DropDeep.ProgramSites) (source : Nat → Lir.Func)
    (main : Nat) (ll : ListLayout := {}) : Lir.Program :=
  rawDeepArrPublicProgram (layoutOf P) sites ((List.range P.base.size).map source) main ll

theorem deepArrStage_get_lt (P : Program) (sites : DropDeep.ProgramSites) (source : Nat → Lir.Func)
    (main : Nat) (ll : ListLayout := {}) {f : Nat} (hf : f < P.base.size) :
    (deepArrStage P sites source main ll).funcs[f]? =
      some (StaticFree.rewriteArrFunc (layoutOf P) (sites.getD f {}) (source f)) := by
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
    simp [layoutOf]
  rw [deepArrStage, rawDeepArrPublic_get_lt (layoutOf P) sites hlen main ll hf]
  simp [hf]

theorem rawDeepArrPublic_get_ge_source (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs1 funcs2 : List Lir.Func}
    (hlen1 : funcs1.length = l.sourceCount) (hlen2 : funcs2.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) {f : Nat} (hge : l.sourceCount ≤ f) :
    (rawDeepArrPublicProgram l sites funcs1 main ll).funcs[f]? =
      (rawDeepArrPublicProgram l sites funcs2 main ll).funcs[f]? := by
  by_cases h1 : f < l.arrStaticFreeBase
  · rw [rawDeepArrPublic_get_arrRuntime l sites hlen1 main ll hge h1,
      rawDeepArrPublic_get_arrRuntime l sites hlen2 main ll hge h1,
      rawPublicArrProgram_get, rawPublicArrProgram_get, hlen1, hlen2]
    have hnot : ¬ f < l.sourceCount := Nat.not_lt.mpr hge
    simp [hnot]
  · by_cases h2 : f = l.freeDeepArrProc
    · subst h2
      rw [rawDeepArrPublic_get_freeDeepArrProc l sites hlen1 main ll,
        rawDeepArrPublic_get_freeDeepArrProc l sites hlen2 main ll]
    · by_cases h3 : f = l.freeDeepArrWrapper
      · subst h3
        rw [rawDeepArrPublic_get_freeDeepArrWrapper l sites hlen1 main ll,
          rawDeepArrPublic_get_freeDeepArrWrapper l sites hlen2 main ll]
      · by_cases h4 : f = l.arrStaticFreeBase + 2
        · subst h4
          rw [rawDeepArrPublic_get_dropWrapper l sites hlen1 main ll,
            rawDeepArrPublic_get_dropWrapper l sites hlen2 main ll]
        · have hgt : l.arrStaticFreeBase + 3 ≤ f := by
            simp only [Layout.freeDeepArrProc, Layout.freeDeepArrWrapper] at h2 h3; omega
          have hsz1 : (rawDeepArrPublicProgram l sites funcs1 main ll).funcs.size = l.arrStaticFreeBase + 3 := by
            simp [rawDeepArrPublicProgram, rawDeepArrProgram_size l sites hlen1 main ll]
          have hsz2 : (rawDeepArrPublicProgram l sites funcs2 main ll).funcs.size = l.arrStaticFreeBase + 3 := by
            simp [rawDeepArrPublicProgram, rawDeepArrProgram_size l sites hlen2 main ll]
          rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

def deepArrPruneLabels (P : Program) (pairs : List (Nat × Cfg.Fun)) (f : Nat) :
    Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then
    match (consumed P pairs).fun? f with
    | none => Eq
    | some fd => match Rt.Lower.functionRaw (arrTablesOf P pairs) f fd with
      | .error _ => Eq
      | .ok (_, raw) => Rt.Proof.Kept raw (Rt.Lower.reachable raw)
  else Eq

def deepArrSplitLabels (config : Rt.Config) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (f : Nat) : Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then Lir.splitRel (prunedDeepArrSource config P pairs f) else Eq

theorem source_raw_pruned_deepArr {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func} {sites : DropDeep.ProgramSites}
    (lowered : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (deepArrStage P sites (rawDeepArrSource config P pairs) main ll)
      (deepArrStage P sites (prunedDeepArrSource config P pairs) main ll)
      (deepArrPruneLabels P pairs) where
  main := rfl
  funcs := by
    intro f F hF
    by_cases hf : f < P.base.size
    · rw [deepArrStage_get_lt P sites (rawDeepArrSource config P pairs) main ll hf, Option.some.injEq] at hF
      subst F
      obtain ⟨fd, target, hfd, hfunction, _⟩ :=
        (Rt.Proof.functions_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, closed, _⟩ := Rt.Proof.function_spec hfunction
      have hblocks : (rawDeepArrSource config P pairs f).blocks = raw.toArray := by
        simp [rawDeepArrSource, hfd, hraw]
      have hequal : prunedDeepArrSource config P pairs f =
          { rawDeepArrSource config P pairs f with
            blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray } := by
        simp [rawDeepArrSource, prunedDeepArrSource, hfd, hraw]
      have hsim : Lir.FuncSim (rawDeepArrSource config P pairs f) (prunedDeepArrSource config P pairs f)
          (deepArrPruneLabels P pairs f) := by
        rw [hequal, show deepArrPruneLabels P pairs f = Rt.Proof.Kept raw (Rt.Lower.reachable raw) by
          simp [deepArrPruneLabels, hf, hfd, hraw]]
        exact Rt.Proof.prune_sim hblocks closed (Rt.Proof.reachable_zero raw)
          (Public.Spec.raw_blocks_nonempty hraw)
      exact ⟨StaticFree.rewriteArrFunc (layoutOf P) (sites.getD f {}) (prunedDeepArrSource config P pairs f),
        deepArrStage_get_lt P sites (prunedDeepArrSource config P pairs) main ll hf,
        funcSim_rewriteArrFunc hsim⟩
    · have hge : (layoutOf P).sourceCount ≤ f := Nat.le_of_not_lt hf
      have hlen1 : ((List.range P.base.size).map (rawDeepArrSource config P pairs)).length =
          (layoutOf P).sourceCount := by simp [layoutOf]
      have hlen2 : ((List.range P.base.size).map (prunedDeepArrSource config P pairs)).length =
          (layoutOf P).sourceCount := by simp [layoutOf]
      refine ⟨F, ?_, ?_⟩
      · rw [deepArrStage, ← rawDeepArrPublic_get_ge_source (layoutOf P) sites hlen1 hlen2 main ll hge]
        exact hF
      · simpa [deepArrPruneLabels, hf] using Lir.funcSim_refl F

theorem source_pruned_split_deepArr {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func} {sites : DropDeep.ProgramSites}
    (lowered : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (deepArrStage P sites (prunedDeepArrSource config P pairs) main ll)
      (rawDeepArrPublicProgram (layoutOf P) sites funcs main ll)
      (deepArrSplitLabels config P pairs) where
  main := rfl
  funcs := by
    have hlenF : funcs.length = (layoutOf P).sourceCount := by
      simpa [layoutOf] using (Rt.Proof.functions_spec lowered).1
    intro f F hF
    by_cases hf : f < P.base.size
    · rw [deepArrStage_get_lt P sites (prunedDeepArrSource config P pairs) main ll hf, Option.some.injEq] at hF
      subst F
      obtain ⟨fd, target, hfd, hfunction, index⟩ :=
        (Rt.Proof.functions_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, _, equal⟩ := Rt.Proof.function_spec hfunction
      have hsim : Lir.FuncSim (prunedDeepArrSource config P pairs f) target
          (deepArrSplitLabels config P pairs f) := by
        have hres : target = (prunedDeepArrSource config P pairs f).splitCriticalEdges := by
          simpa [prunedDeepArrSource, hfd, hraw] using equal
        rw [hres]
        simpa [deepArrSplitLabels, hf] using Lir.split_sim (prunedDeepArrSource config P pairs f)
      refine ⟨StaticFree.rewriteArrFunc (layoutOf P) (sites.getD f {}) target, ?_,
        funcSim_rewriteArrFunc hsim⟩
      rw [rawDeepArrPublic_get_lt (layoutOf P) sites hlenF main ll hf, index]; rfl
    · have hge : (layoutOf P).sourceCount ≤ f := Nat.le_of_not_lt hf
      have hlen1 : ((List.range P.base.size).map (prunedDeepArrSource config P pairs)).length =
          (layoutOf P).sourceCount := by simp [layoutOf]
      refine ⟨F, ?_, ?_⟩
      · rw [← rawDeepArrPublic_get_ge_source (layoutOf P) sites hlen1 hlenF main ll hge]
        exact hF
      · simpa [deepArrSplitLabels, hf] using Lir.funcSim_refl F

/-! ## Section 5: Composed pass simulation (`sim_rawDeepArr_to_inlinedDeepArr`) -/

def deepArrClock (l : Layout) (sites : DropDeep.ProgramSites) (funcs : List Lir.Func)
    (main : Nat) (ll : ListLayout) (k : Nat) : Nat :=
  let raw := rawDeepArrPublicProgram l sites funcs main ll
  let inl1 := ArrayInline.inlineCoreProgram l raw
  let inl2 := StaticFree.inlineArrProgram l inl1
  let k2 := k + 2 * Lir.fuelFor inl2 k
  k2 + 4 * Lir.fuelFor inl1 k2

theorem sim_rawDeepArr_to_inlinedDeepArr (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    {main : Nat} (hmain : main < l.sourceCount) (ll : ListLayout := {})
    (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Sem.Sim Eq (deepArrClock l sites funcs main ll)
      (fun k => Lir.eval (rawDeepArrPublicProgram l sites funcs main ll) k args mem ctx)
      (fun k => Lir.eval (inlinedDeepArrPublicProgram l sites funcs main ll).splitCriticalEdges k args mem ctx) := by
  let raw := rawDeepArrPublicProgram l sites funcs main ll
  let inl1 := ArrayInline.inlineCoreProgram l raw
  let inl2 := StaticFree.inlineArrProgram l inl1
  let pruned := StaticFree.pruneDeadArrStaticFree l inl2
  have hprEq : inlinedDeepArrPublicProgram l sites funcs main ll = pruned :=
    inlinedDeepArrPublic_eq l sites hlen main ll
  have h1 : Sem.Sim Eq (fun k => k + 4 * Lir.fuelFor inl1 k)
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval inl1 k args mem ctx) :=
    ArrayInline.inlineCoreProgram_sim (rawDeepArrPublic_arrRuntimeFuncs l sites hlen main ll) args mem ctx
  have h2 : Sem.Sim Eq (fun k => k + 2 * Lir.fuelFor inl2 k)
      (fun k => Lir.eval inl1 k args mem ctx)
      (fun k => Lir.eval inl2 k args mem ctx) :=
    StaticFree.inlineArrProgram_sim (postArrayInline_arrSfRuntime l sites hlen main ll) args mem ctx
  have hnpMain : StaticFree.isPrunableArrStaticFree l main = false := by
    rw [StaticFree.isPrunableArrStaticFree, decide_eq_false_iff_not]
    simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]
    omega
  have h3Eq : ∀ k, Lir.eval pruned k args mem ctx = Lir.eval inl2 k args mem ctx := fun k =>
    StaticFree.pruneDeadArrStaticFree_eval_eq
      (postInline_noArrSfCalls l sites hlen main ll)
      (postInline_arrWrapperOnly l sites hlen main ll)
      (StaticFree.liveArrSfFn_of_not_prunable hnpMain) k args mem ctx
  have h3 : Sem.Sim Eq id
      (fun k => Lir.eval inl2 k args mem ctx)
      (fun k => Lir.eval pruned k args mem ctx) :=
    { forward := fun k _ => ⟨k, by rw [h3Eq k]; exact Sem.Result.Refines.refl (fun _ => rfl)⟩
      timeout := fun k hk => .inl (by rw [h3Eq k]; exact hk) }
  have h4 : Sem.Sim Eq id
      (fun k => Lir.eval pruned k args mem ctx)
      (fun k => Lir.eval pruned.splitCriticalEdges k args mem ctx) :=
    { forward := fun k _ => by
        by_cases hst : Lir.eval pruned k args mem ctx = .stuck
        · exact ⟨k, by rw [hst]; exact .stuck⟩
        · have htr := program_eval_transfer (Public.Spec.program_split pruned) k args mem ctx hst
          exact ⟨k, by rw [htr]; exact Sem.Result.Refines.refl (fun _ => rfl)⟩
      timeout := fun k hk => by
        have hst : Lir.eval pruned k args mem ctx ≠ .stuck := by intro h; cases h.symm.trans hk
        exact .inl ((program_eval_transfer (Public.Spec.program_split pruned) k args mem ctx hst).trans hk) }
  have h12 : Sem.Sim Eq (deepArrClock l sites funcs main ll)
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval inl2 k args mem ctx) :=
    (h1.comp (Lir.eval_mono inl2 args mem ctx) h2).mono (by rintro _ _ ⟨_, rfl, rfl⟩; rfl)
  have h123 : Sem.Sim Eq (deepArrClock l sites funcs main ll)
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval pruned k args mem ctx) :=
    (h12.comp (Lir.eval_mono pruned args mem ctx) h3).mono (by rintro _ _ ⟨_, rfl, rfl⟩; rfl)
  have h1234 : Sem.Sim Eq (deepArrClock l sites funcs main ll)
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval pruned.splitCriticalEdges k args mem ctx) :=
    (h123.comp (Lir.eval_mono pruned.splitCriticalEdges args mem ctx) h4).mono
      (by rintro _ _ ⟨_, rfl, rfl⟩; rfl)
  rw [hprEq]
  exact h1234

end IxCC.Cfg.Rc.Proof.Deep
