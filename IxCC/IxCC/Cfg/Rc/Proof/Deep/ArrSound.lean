import IxCC.Cfg.Rc.Proof.Deep.ArrControlSteps
import IxCC.Cfg.Rc.Proof.Array.Sound
import IxCC.Cfg.Rc.Proof.Physical.PublicInit
import IxCC.Cfg.Rc.Proof.Physical.PublicEval
import IxCC.Backend.Proof.Exports

/-! # End-to-End Soundness for Boxed-Array Deep-Uniqueness Count-Free Static Free (`ArrSound.lean`)

Composes `ArrBasicSteps`, `ArrRhsSteps`, `ArrControlSteps`, and `ArrStageSim` into the complete
end-to-end soundness theorems for `Native.lowerDeepArr` / `Public.lowerDeepArr`:
1. **Whole-code induction** (`deepArr_bind_result`, `deepArr_eval_physical`,
   `deepArr_checked_physical`) over arbitrary checked `Own.Plain.Code` covering all 12 boxed
   `Src.ArrOp`s, count-free `freeDeepArr` on `dun` values, dynamic `decArr` on aliased values,
   and count-free `wrapSetUniq` on `@unique` `set` sites.
2. **Heap initialization & root release** (`deepArr_public_init_heap`,
   `deepArr_public_drop_sound`) preserving `DeepArrHeapState` (including `AllBoxedHeap`).
3. **End-to-end FIR → LIR & x86-64 soundness** (`deepArr_public_entry_eval_sim`,
   `deepArr_public_entry_eval_refines`, `deepArr_numeric_entry`, `deepArr_object_call_sound`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Deep

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.ArrayNative IxCC.Cfg.Rc.Proof.Array
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx DeepCtx JCtx checkDeepCode)

/-! ## Section 1: Whole-Code Induction (`deepArr_eval_physical`, `deepArr_checked_physical`) -/

section BindDispatch
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
  {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
  {sites : DropDeep.ProgramSites} {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}

/-- Dispatches `.bind x rhs k` across all 5 `Fir.Rhs` forms (splitting `prim` on `.arr`). -/
theorem deepArr_bind_result
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    (smaller : ∀ k, k < clock → DeepArrPhysicalAtClock F P config pairs main k borrows bodies uniqs
      duns sites uniqSets ll)
    {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code}
    (next : DeepArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns
      sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.bind x rhs k)
      borrows bodies uniqs duns sites uniqSets ll := by
  cases rhs with
  | arg arg => exact deepArr_argument_result admission arg next
  | ctor ctor args =>
    by_cases zero : ctor.arity = 0
    · exact deepArr_fieldless_result admission ctor args zero next
    · exact deepArr_allocation_result admission (by omega) next
  | proj y key i => exact deepArr_projection_result admission y key i next
  | prim op args =>
    cases op with
    | arr arrOp => exact deepArr_prim_result admission arrOp args next
    | _ => exact deepArr_scalar_prim_result admission _ rfl args next
  | call f args => exact deepArr_call_result admission smaller next

end BindDispatch

/-- **Whole-code physical simulation for boxed-array deep-uniqueness count-free static free**,
by well-founded induction on `((Own.Plain.eraseCode code).size + Fir.jweight sourceJoins, sizeOf code)`. -/
theorem deepArr_eval_physical {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun} {sites : DropDeep.ProgramSites}
    {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    (main clock : Nat)
    (smaller : ∀ next, next < clock →
      DeepArrPhysicalAtClock F P config pairs main next borrows bodies uniqs duns sites uniqSets ll)
    (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins code borrows bodies uniqs duns
      sites uniqSets ll := by
  match code with
  | .act (.inc x n) k =>
    exact deepArr_physical_inc admission (deepArr_eval_physical admission main clock smaller sourceJoins k)
  | .act (.dec x) k =>
    exact deepArr_physical_dec admission (deepArr_eval_physical admission main clock smaller sourceJoins k)
  | .reset s x ctor fields uniq k =>
    exact deepArr_physical_reset
  | .reuse x s ctor args uniq k =>
    exact deepArr_physical_reuse
  | .dropSlot s k =>
    exact deepArr_physical_dropSlot admission (deepArr_eval_physical admission main clock smaller sourceJoins k)
  | .ensureUnique dst src k =>
    exact deepArr_physical_ensureUnique
  | .bind x rhs k =>
    exact deepArr_bind_result admission smaller
      (deepArr_eval_physical admission main clock smaller sourceJoins k)
  | .jp j params captured rec body cont =>
    apply deepArr_physical_declare
    intro sourceEnv
    exact deepArr_eval_physical admission main clock smaller
      ({id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
        isRec := rec} :: sourceJoins) cont
  | .jmp j args =>
    apply deepArr_jump_result admission smaller
    intro entry rest found free body erased
    have := Fir.jump_measure found free
    exact deepArr_eval_physical admission main clock smaller (entry.after rest) body
  | .case x alts dflt =>
    apply deepArr_case_result admission
    intro body smallerBody
    exact deepArr_eval_physical admission main clock smaller sourceJoins body
  | .ret arg => exact deepArr_physical_return admission arg
  | .tcall f args => exact deepArr_tail_result admission smaller
  | .trap => exact deepArr_physical_trap admission
termination_by ((Own.Plain.eraseCode code).size + Fir.jweight sourceJoins, sizeOf code)
decreasing_by
  all_goals simp_wf
  all_goals rw [Prod.lex_def]
  all_goals first
    | (right; refine ⟨rfl, ?_⟩; omega)
    | (right; refine ⟨rfl, ?_⟩; simp only [Own.Plain.Code.dropSlot.sizeOf_spec]; omega)
    | (left; rw [erased]; simp only [Own.Plain.eraseCode, Fir.Code.size] at *; omega)
    | (left; simp only [Own.Plain.eraseCode, Fir.Code.size] at *; omega)
    | (left; simp only [Own.Plain.eraseCode, Fir.Code.size, Fir.jweight, Fir.JEntry.weight,
        Bool.false_eq_true, ↓reduceIte] at *; omega)

/-- **Whole-code physical simulation for `Public.lowerDeepArr` at every clock.** -/
theorem deepArr_checked_physical {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun} {sites : DropDeep.ProgramSites}
    {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    (main : Nat) :
    ∀ clock, DeepArrPhysicalAtClock F P config pairs main clock borrows bodies uniqs duns sites
      uniqSets ll := by
  intro clock
  induction clock using Nat.strongRecOn with
  | ind clock smaller => exact deepArr_eval_physical admission main clock smaller

/-! ## Section 2: Heap Initialization (`deepArr_public_init_heap`) & Root Release (`deepArr_public_drop_sound`) -/

private theorem inlinedDeepArrPublic_get_ge_lt_sf (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout)
    {i : Nat} (hge : l.sourceCount ≤ i) (hlt : i < l.arrStaticFreeBase) :
    (inlinedDeepArrPublicProgram l sites funcs main ll).funcs[i]? =
      (rawDeepArrPublicProgram l sites funcs main ll).funcs[i]? := by
  rw [inlinedDeepArrPublic_eq l sites hlen main ll]
  have hnp : StaticFree.isPrunableArrStaticFree l i = false := by
    rw [StaticFree.isPrunableArrStaticFree, decide_eq_false_iff_not]
    simp only [Layout.arrStaticFreeBase] at hlt ⊢; omega
  have hsz1 : (ArrayInline.inlineCoreProgram l (rawDeepArrPublicProgram l sites funcs main ll)).funcs.size =
      l.arrStaticFreeBase + 3 := by
    rw [ArrayInline.inlineCoreProgram_funcs_size, rawDeepArrPublicProgram, Array.size_push,
      rawDeepArrProgram_size l sites hlen main ll]
  have hsz2 : (StaticFree.inlineArrProgram l (ArrayInline.inlineCoreProgram l
      (rawDeepArrPublicProgram l sites funcs main ll))).funcs.size = l.arrStaticFreeBase + 3 := by
    rw [StaticFree.inlineArrProgram_funcs_size, hsz1]
  have hlt2 : i < (StaticFree.inlineArrProgram l (ArrayInline.inlineCoreProgram l
      (rawDeepArrPublicProgram l sites funcs main ll))).funcs.size := by rw [hsz2]; omega
  rw [StaticFree.pruneDeadArrStaticFree, Array.getElem?_mapIdx]
  simp only [Array.getElem?_eq_getElem hlt2, Option.map_some, hnp, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  rw [← Array.getElem?_eq_getElem hlt2, StaticFree.inlineArrProgram_get_ge l _ hge,
    ArrayInline.inlineCoreProgram_get_ge l _ hge]

private theorem inlinedDeepArrPublic_get_drop (l : Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout) :
    (inlinedDeepArrPublicProgram l sites funcs main ll).funcs[l.arrStaticFreeBase + 2]? =
      some (Public.dropWrapper l.decProc) := by
  have hsz : (inlinedDeepArrProgram l sites funcs main ll).funcs.size = l.arrStaticFreeBase + 2 := by
    simp only [inlinedDeepArrProgram, StaticFree.pruneDeadArrStaticFree, Array.size_mapIdx,
      StaticFree.inlineArrProgram_funcs_size, ArrayInline.inlineCoreProgram_funcs_size,
      rawDeepArrProgram_size l sites hlen main ll]
  simp only [inlinedDeepArrPublicProgram, ← hsz, Array.getElem?_push_size]

private theorem deepArr_prog_split_eq {l : Layout} {sites : DropDeep.ProgramSites}
    {funcs : List Lir.Func} {main : Nat} {ll : ListLayout} :
    ({ (inlinedDeepArrProgram l sites funcs main ll).splitCriticalEdges with
       funcs := (inlinedDeepArrProgram l sites funcs main ll).splitCriticalEdges.funcs.push
         (Public.dropWrapper l.decProc) } : Lir.Program) =
      (inlinedDeepArrPublicProgram l sites funcs main ll).splitCriticalEdges := by
  simp [inlinedDeepArrPublicProgram, Lir.Program.splitCriticalEdges_eq, Array.map_push,
    Public.Spec.drop_split]

/-- The accepted `Public.lowerDeepArr` program keeps `Rt.Procs.cxInit` at `lowered.runtime.init`. -/
theorem deepArr_accepted_init {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : Public.lowerDeepArr config F bodies P borrows uniqs ll = .ok lowered) :
    lowered.runtime.program.funcs[lowered.runtime.init]? = some Rt.Procs.cxInit := by
  obtain ⟨main, pairs, funcs, adm, _, hprog, _, hinit, _⟩ := lowerDeepArr_parts accepted
  have hlen : funcs.length = (layoutOf P).sourceCount := by
    simpa [layoutOf] using (Rt.Proof.functions_spec adm.lowering).1
  have hge : (layoutOf P).sourceCount ≤ (layoutOf P).init := by
    simp only [Layout.init, Layout.incProc]; omega
  have hlt : (layoutOf P).init < (layoutOf P).arrStaticFreeBase := by
    simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega
  have hraw : (rawDeepArrPublicProgram (layoutOf P)
      (DropDeep.collectProgram F bodies borrows uniqs
        (Own.Plain.inferDeepAuto F bodies borrows uniqs).1
        (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.1
        (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.2)
      funcs main ll).funcs[(layoutOf P).init]? = some Rt.Procs.cxInit := by
    rw [rawDeepArrPublic_get_arrRuntime (layoutOf P) _ hlen main ll hge hlt]
    exact arrRaw_init (l := layoutOf P) (funcs := funcs) hlen main ll
  have hinl : (inlinedDeepArrPublicProgram (layoutOf P)
      (DropDeep.collectProgram F bodies borrows uniqs
        (Own.Plain.inferDeepAuto F bodies borrows uniqs).1
        (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.1
        (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.2)
      funcs main ll).funcs[(layoutOf P).init]? = some Rt.Procs.cxInit := by
    rw [inlinedDeepArrPublic_get_ge_lt_sf (layoutOf P) _ hlen main ll hge hlt]
    exact hraw
  have hsplit : lowered.runtime.program =
      (inlinedDeepArrPublicProgram (layoutOf P)
        (DropDeep.collectProgram F bodies borrows uniqs
          (Own.Plain.inferDeepAuto F bodies borrows uniqs).1
          (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.1
          (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.2)
        funcs main ll).splitCriticalEdges := by
    rw [hprog]; exact deepArr_prog_split_eq
  rw [hsplit, hinit, Lir.Program.splitCriticalEdges_eq, Array.getElem?_map, hinl, Option.map_some,
    Public.Spec.cxInit_split]

/-- Executing `cx_init` initializes a `DeepArrHeapState` over the empty unified heap. -/
theorem deepArr_public_init_heap {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : Public.lowerDeepArr config F bodies P borrows uniqs ll = .ok lowered)
    (pairs : List (Nat × Cfg.Fun))
    {size budget context : Lir.Word} {memory : X86.Memory}
    (region : Rt.Proof.RegionOk context size) (readable : Rt.Proof.LirRegion memory context size) :
    ∃ left initialized base limit,
      (∀ clock, Lir.eval { lowered.runtime.program with main := lowered.runtime.init }
        clock [size, budget] memory context = .ok ([left], initialized)) ∧
      Rt.Proof.InitPost context budget memory initialized ∧
      DeepArrHeapState P pairs ({} : Own.Heap) (fun _ => none) initialized (fun _ => 0) []
        context base base limit size.toNat [] (fun _ => []) := by
  obtain ⟨left, initialized, base, limit, execution, post, ready, extent⟩ :=
    Init.cxInit_ready_extent (q := { lowered.runtime.program with main := lowered.runtime.init })
      (deepArr_accepted_init accepted) rfl region readable
  refine ⟨left, initialized, base, limit, execution, post,
    ⟨ready.toUnified (fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc),
      Own.Rc.heapOk_empty, arrHeapCtorOk_empty _, extent⟩,
    AllBoxedHeap.of_empty⟩

private theorem inlinedDeepArrPublicProgram_main_upd (l : Layout) (sites : DropDeep.ProgramSites)
    (funcs : List Lir.Func) (main root : Nat) (ll : ListLayout) :
    inlinedDeepArrPublicProgram l sites funcs root ll =
      { inlinedDeepArrPublicProgram l sites funcs main ll with main := root } := by
  have h0 : rawDeepArrProgram l sites funcs root ll =
      { rawDeepArrProgram l sites funcs main ll with main := root } := rfl
  have h1 : ∀ p m, ArrayInline.inlineCoreProgram l { p with main := m } =
      { ArrayInline.inlineCoreProgram l p with main := m } := fun _ _ => rfl
  have h2 : ∀ p m, StaticFree.inlineArrProgram l { p with main := m } =
      { StaticFree.inlineArrProgram l p with main := m } := fun _ _ => rfl
  have h3 : ∀ p m, StaticFree.pruneDeadArrStaticFree l { p with main := m } =
      { StaticFree.pruneDeadArrStaticFree l p with main := m } := fun _ _ => rfl
  unfold inlinedDeepArrPublicProgram inlinedDeepArrProgram
  rw [h0, h1, h2, h3]

/-- Calling `cx_drop` (`lowered.drop`) on any live root `value` runs unified `Gen.decArr`, drops
`value` via `Own.Rc.dropAll`, and preserves `DeepArrHeapState` (including `AllBoxedHeap`). -/
theorem deepArr_public_drop_sound {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {pairs : List (Nat × Cfg.Fun)}
    (accepted : Public.lowerDeepArr config F bodies P borrows uniqs ll = .ok lowered)
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory} {external : Nat → Nat}
    {value : Own.RVal} {word context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (hvw : valueWord addresses value = some word)
    (heap : DeepArrHeapState P pairs H addresses memory external [value]
      context base bump limit regionBytes slots lists) :
    ∃ H' mem' slots' lists' charges,
      Own.Rc.dropAll H [value] = some H' ∧
      DeepArrHeapState P pairs H' addresses mem' external []
        context base bump limit regionBytes slots' lists' ∧
      ∀ clock, 1 + charges ≤ clock →
        Lir.eval { lowered.runtime.program with main := lowered.drop }
          clock [word] memory context = .ok ([1], mem') := by
  obtain ⟨main', pairs', funcs, adm, _, hprog, hdropEq, _, _⟩ := lowerDeepArr_parts accepted
  have hlen : funcs.length = (layoutOf P).sourceCount := by
    simpa [layoutOf] using (Rt.Proof.functions_spec adm.lowering).1
  let sites := DropDeep.collectProgram F bodies borrows uniqs
    (Own.Plain.inferDeepAuto F bodies borrows uniqs).1
    (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.1
    (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.2
  have hdropIdx : lowered.drop = (layoutOf P).arrStaticFreeBase + 2 := by
    rw [hdropEq]
    simp only [Lir.Program.splitCriticalEdges_eq, Array.size_map,
      inlinedDeepArrProgram, StaticFree.pruneDeadArrStaticFree, Array.size_mapIdx,
      StaticFree.inlineArrProgram_funcs_size, ArrayInline.inlineCoreProgram_funcs_size,
      rawDeepArrProgram_size (layoutOf P) _ hlen main' ll]
  let inlDrop := inlinedDeepArrPublicProgram (layoutOf P) sites funcs lowered.drop ll
  have hdropRaw : inlDrop.funcs[lowered.drop]? = some (Public.dropWrapper (layoutOf P).decProc) := by
    rw [hdropIdx]; exact inlinedDeepArrPublic_get_drop (layoutOf P) sites hlen lowered.drop ll
  have hdecGe : (layoutOf P).sourceCount ≤ (layoutOf P).decProc := by
    simp only [Layout.decProc, Layout.incProc]; omega
  have hdecLt : (layoutOf P).decProc < (layoutOf P).arrStaticFreeBase := by
    simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.decProc, Layout.init, Layout.incProc]; omega
  have hprocRaw : inlDrop.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr := by
    rw [inlinedDeepArrPublic_get_ge_lt_sf (layoutOf P) sites hlen lowered.drop ll hdecGe hdecLt,
      rawDeepArrPublic_get_arrRuntime (layoutOf P) sites hlen lowered.drop ll hdecGe hdecLt]
    exact arrRaw_dec_proc (l := layoutOf P) (funcs := funcs) hlen lowered.drop ll
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun k => external k + refsIn k [value]) context base bump limit slots lists := by
    refine heap.arr.ready.congr_external ?_
    funext k; simp [holdRoots]
  obtain ⟨H', mem', slots', lists', charges, hdrop, hready', _, hltp, hret0⟩ :=
    decArr_release_unified_tags hprocRaw hreadySplit hvw
  have hbal : Balance H external [value] := by
    intro k
    have hb := hreadySplit.idle.balance k
    simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
      Option.toList_none, refsIn, Nat.add_zero] at hb ⊢
    omega
  have hHok' : Own.Rc.HeapOk H' := by
    obtain ⟨H₂, hd₂, _, hok₂⟩ := dropAll_heapOk H [value] hbal heap.arr.ordered
    rw [hdrop] at hd₂; cases hd₂; exact hok₂
  have heap' : DeepArrHeapState P pairs H' addresses mem' external []
      context base bump limit regionBytes slots' lists' :=
    ⟨⟨hready'.congr_external (by funext k; simp [holdRoots, refsIn]), hHok',
      heap.arr.compatible.dropAll H [value] hdrop, heap.arr.extent⟩,
      heap.boxed.of_liveTagPreserved (dropAll_size H [value] hdrop) (LiveBack.of_dropAll H [value] hdrop) hltp⟩
  refine ⟨H', mem', slots', lists', charges, hdrop, heap', ?_⟩
  let wEnv : Lir.Env := ({} : Lir.Env).insert 0 word
  let fDrop0 : Lir.Frame := { fn := lowered.drop, label := 0, pos := 0, env := wEnv }
  let fDrop1 : Lir.Frame := { fn := lowered.drop, label := 0, pos := 1, env := wEnv }
  let fDec : Lir.Frame := { fn := (layoutOf P).decProc, label := 0, pos := 0, env := decArrEnv word }
  have henterWrap : Lir.enter inlDrop lowered.drop [word] = some fDrop0 := by
    simp [Lir.enter, hdropRaw, Public.dropWrapper, decrementWrapper, Lir.bindParams, wEnv, fDrop0]
  have hinitState : Lir.State.initial inlDrop [word] memory context =
      some { mem := memory, ctx := context, stack := [fDrop0] } := by
    simp only [Lir.State.initial]
    rw [show inlDrop.main = lowered.drop from rfl, henterWrap]; rfl
  have henterProc : Lir.enter inlDrop (layoutOf P).decProc [word] = some fDec := by
    simp [Lir.enter, hprocRaw, Rt.Rc.Gen.decArr, Lir.bindParams, decArrEnv, fDec]
  have hw0 : wEnv[0]? = some word := by simp [wEnv]
  have hcall : Lir.step inlDrop { mem := memory, ctx := context, stack := [fDrop0] } =
      .next { mem := memory, ctx := context, stack := [fDec, fDrop1] } true := by
    have hblk : (Public.dropWrapper (layoutOf P).decProc).blocks[0]? =
        some { body := #[.call [] (layoutOf P).decProc [.v 0]], term := .ret [.imm 1] } := rfl
    exact Lir.step_call hdropRaw hblk (by simp [fDrop0]) rfl
      (by simp [Lir.evalArgs, Lir.Arg.eval, fDrop0, hw0]) henterProc
  have hprocStar := hret0 fDrop1 [] rfl
  have hdone : Lir.step inlDrop { mem := mem', ctx := context, stack := [fDrop1] } =
      .done [1] mem' := by
    have hblk : (Public.dropWrapper (layoutOf P).decProc).blocks[0]? =
        some { body := #[.call [] (layoutOf P).decProc [.v 0]], term := .ret [.imm 1] } := rfl
    exact Lir.step_ret_done hdropRaw hblk rfl rfl (by simp [Lir.evalArgs, Lir.Arg.eval])
  have hstar : Sem.Star (Lir.semStep inlDrop)
      { mem := memory, ctx := context, stack := [fDrop0] } (1 + charges)
      { mem := mem', ctx := context, stack := [fDrop1] } :=
    (Sem.Star.single (Lir.semStep_next.mpr hcall)).trans hprocStar
  intro clock hclk
  have hreaches : Sem.Reaches (Lir.semStep inlDrop)
      { mem := memory, ctx := context, stack := [fDrop0] } clock (.ok ([1], mem')) :=
    Sem.Reaches.of_final hstar (Lir.semStep_done.mpr hdone ▸ .done) hclk
  have hinlEval : Lir.eval inlDrop clock [word] memory context = .ok ([1], mem') :=
    (Lir.runs_eval hinitState).eq hreaches
  have hsplit : { lowered.runtime.program with main := lowered.drop } = inlDrop.splitCriticalEdges := by
    have hs0 : lowered.runtime.program =
        (inlinedDeepArrPublicProgram (layoutOf P) sites funcs main' ll).splitCriticalEdges := by
      rw [hprog]; exact deepArr_prog_split_eq
    rw [hs0, show inlDrop = { inlinedDeepArrPublicProgram (layoutOf P) sites funcs main' ll with
      main := lowered.drop } from inlinedDeepArrPublicProgram_main_upd (layoutOf P) sites funcs main' lowered.drop ll]
    simp [Lir.Program.splitCriticalEdges_eq]
  have htr := program_eval_transfer (hsplit ▸ Public.Spec.program_split inlDrop)
    clock [word] memory context (by rw [hinlEval]; intro h; cases h)
  exact htr.trans hinlEval

/-! ## Section 3: End-to-End Entry Simulation & Object-Code Soundness -/

/-- Final return step of a `DeepArrReturned` frame at the top of an empty call stack. -/
theorem DeepArrReturned.finish {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ : Own.Heap} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq retDun : Bool} {iso : Nat → Prop} {strictCtor0 : Bool}
    (after : DeepArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq retDun iso strictCtor0)
    {initial : Lir.State} {cost : Nat}
    (trace : Sem.Star (Lir.semStep lp) initial cost
      { mem := after.memory, ctx := context, stack := [after.frame] }) :
    Sem.Reaches (Lir.semStep lp) initial cost (.ok ([after.word], after.memory)) := by
  obtain ⟨hrun, fnR, blkR, opR, hfnR, hblkR, hposR, htermR, hevalR⟩ := after.terminator
  have hdone : Lir.step lp { mem := after.memory, ctx := context, stack := [after.frame] } =
      .done [after.word] after.memory :=
    Lir.step_ret_done hfnR hblkR hposR htermR (by simp [Lir.evalArgs, hevalR])
  exact Sem.Reaches.of_final trace (Lir.semStep_done.mpr hdone ▸ .done) (Nat.le_refl _)

/-- Complete returned physical output witness on the boxed-array deep-uniqueness route. -/
def DeepArrReturnedOutput (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap) (addresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes : Nat) (logical : Fir.Val)
    (output : List Lir.Word × X86.Memory) : Prop :=
  ∃ returned : DeepArrReturned P pairs lp origin addresses external context base limit regionBytes logical,
    output = ([returned.word], returned.memory)

/-- Drop strictness/uniqueness/isolation metadata from a `DeepArrReturned` witness at entry. -/
def DeepArrReturned.toEntry {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ : Own.Heap} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {ctors : List Lam.CtorInfo} {strictCtor0 : Bool}
    (r : DeepArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors false false (fun _ => False) strictCtor0) :
    DeepArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical :=
  { heap := r.heap
    addresses := r.addresses
    memory := r.memory
    bump := r.bump
    slots := r.slots
    lists := r.lists
    frame := r.frame
    value := r.value
    word := r.word
    den := r.den
    balance := r.balance
    state := r.state
    terminator := r.terminator
    fnLt := r.fnLt
    represented := r.represented
    bounded := r.bounded
    compatible := r.compatible
    preserved := r.preserved
    reachable := r.reachable
    history := r.history
    isoPreserved := r.isoPreserved
    isoClosed := r.isoClosed
    retNoIso := r.retNoIso
    uniqRet := fun h => by cases h
    dunRet := fun h => by cases h }

section EntrySim
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
  {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
  {sites : DropDeep.ProgramSites} {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}

theorem deepArr_entry_result
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    {main clock : Nat}
    (complete : DeepArrPhysicalAtClock F P config pairs main clock borrows bodies uniqs duns
      sites uniqSets ll)
    {f : Nat} {sourceFunction : Fir.Fun} (sourceLookup : F.fun? f = some sourceFunction)
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD f []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD f []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v)
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
        (Own.Plain.zipAnd (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) values →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v)
    (represented : Sem.Forall2 (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (arity : values.length = sourceFunction.params.length)
    {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : DeepArrHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD f []) values)
      context base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    let lpD := deepArrStage P sites (rawDeepArrSource config P pairs) main ll
    ∃ callee, Lir.enter lpD f words = some callee ∧
      DeepArrResultAt P pairs lpD H addresses external context base limit regionBytes clock
        {mem := memory, ctx := context, stack := callee :: callers} callers
        (Fir.evalCall F (clock + 1) f logical) F.ctors false false (fun _ => False)
        (!Own.Plain.mapHasEnsureUnique bodies) := by
  dsimp only
  have huniqW : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v
        (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv; have hu := huniq v hv
    cases v with | loc _ | lit _ | erased => exact hu | ctor0 _ => exact fun _ => hu rfl
  have hdunW : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
        (Own.Plain.zipAnd (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) values →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v
        (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv
    obtain ⟨hu, hreach⟩ := hdun v hv
    refine ⟨?_, fun q hrq => ?_⟩
    · cases v with | loc _ | lit _ | erased => exact hu | ctor0 _ => exact fun _ => hu rfl
    · obtain ⟨b, hc, hext, hleaf⟩ := hreach q hrq
      exact ⟨b, hc, hext, fun c hcm _ => hleaf c hcm rfl⟩
  obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, code, lookup, blockLookup, erased,
    entered, trace, activation⟩ := deepArr_entry_activation admission.gate admission.sitesOk
      admission.setUniqsOk admission.consuming admission.lowering main sourceLookup den balance hbrw
      huniqW hdunW ⟨fun _ h => False.elim h, fun _ _ _ _ _ _ _ h => False.elim h⟩
      (fun _ h => False.elim h) represented compatible arity memory context callers
  have body := complete [] code H addresses external (uniqs.getD f ([], false)).2
    (duns.getD f ([], false)).2 (fun _ => False) .leaf []
    (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
    (sourceFunction.params.map Prod.fst)
    (DeepCtx.entryWith (sourceFunction.params.map Prod.fst) (borrows.getD f [])
      (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) .leaf
    (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
    (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) values)
    (Own.Plain.selectOwnedVals (borrows.getD f []) values) [] [] sourceFunction
    consumedFd
    {fn := f, blk := 0, rest := block.body, env := Own.bindAll .leaf (sourceFunction.params.map Prod.fst) values}
    {fn := f, label := offset, pos := 0, env := targetEnv}
    memory context base bump limit regionBytes slots lists callers sourceLookup activation
    (by simpa only [List.append_nil] using heap)
  rw [erased] at body
  refine ⟨callee, entered, ?_⟩
  have sourceArity : logical.length = sourceFunction.params.length := den.length.symm.trans arity
  rw [Fir.evalCall_of F (clock + 1) sourceLookup, Fir.callFun]
  simp only [sourceArity, ↓reduceIte, Sem.later]
  exact DeepArrResultAt.weaken (ctors' := F.ctors) (strictCtor0' := !Own.Plain.mapHasEnsureUnique bodies)
    (fun h => by cases h) (fun h => by cases h) (fun _ h => False.elim h) rfl
    (DeepArrResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
      (Own.Plain.IsoPreserved.refl H (fun _ => False))
      (HeapHistory.refl _ _) (Nat.le_refl _) body)

/-- Entry simulation on the unsplit deep-array source stage `deepArrStage`. -/
theorem deepArr_entry_eval_sim
    {main : Nat} {sourceFunction : Fir.Fun}
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
    {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    (sourceLookup : F.fun? main = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD main []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD main []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD main []) (uniqs.getD main ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD main []) values) v)
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD main [])
        (Own.Plain.zipAnd (uniqs.getD main ([], false)).1 (duns.getD main ([], false)).1) values →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD main []) values) v)
    (represented : Sem.Forall2 (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : DeepArrHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD main []) values)
      context base bump limit regionBytes slots lists) :
    let lpD := deepArrStage P sites (rawDeepArrSource config P pairs) main ll
    Sem.Sim (DeepArrReturnedOutput P pairs lpD H addresses external context base limit regionBytes)
      Nat.succ (fun clock => Fir.run F clock main logical)
      (fun clock => Lir.eval lpD clock words memory context) := by
  dsimp only
  let lpD := deepArrStage P sites (rawDeepArrSource config P pairs) main ll
  have zero : Fir.run F 0 main logical = .timeout := by
    have sourceArity : logical.length = sourceFunction.params.length := den.length.symm.trans arity
    simp only [Fir.run_eq, Fir.evalCall_of F 0 sourceLookup, Fir.callFun, sourceArity, ↓reduceIte]; rfl
  refine {
    forward := fun clock regular => by
      cases clock with
      | zero => exact False.elim (regular zero)
      | succ k =>
        obtain ⟨callee, entered, execution⟩ := deepArr_entry_result admission
          (deepArr_checked_physical admission main k) sourceLookup den balance hbrw huniq hdun
          represented compatible arity heap []
        have initialized : Lir.State.initial lpD words memory context =
            some {mem := memory, ctx := context, stack := [callee]} := by
          change (Lir.enter lpD main words).bind
            (fun frame => some ({mem := memory, ctx := context, stack := [frame]} : Lir.State)) = _
          rw [entered]; rfl
        have runs := Lir.runs_eval initialized
        have hrun : Fir.run F (k + 1) main logical = Fir.evalCall F (k + 1) main logical :=
          Fir.run_eq F (k + 1) main logical
        rw [hrun] at regular ⊢
        cases hres : Fir.evalCall F (k + 1) main logical with
        | ok resVal =>
          rw [hres] at execution
          rcases execution with ⟨after, cost, trace⟩ | failed
          · refine ⟨cost, ?_⟩
            rw [runs.eq (after.finish trace)]
            exact .ok ⟨after.toEntry, rfl⟩
          · obtain ⟨tc, res, reached⟩ := Sem.Forward.reaches_of_fails failed
            exact ⟨tc, by rw [runs.eq reached]; exact .resource res⟩
        | timeout => exact False.elim (regular hres)
        | resource res =>
          rw [hres] at execution
          obtain ⟨tc, r', reached⟩ := Sem.Forward.reaches_of_fails execution
          exact ⟨tc, by rw [runs.eq reached]; exact .resource r'⟩
        | trap =>
          rw [hres] at execution
          rcases execution with ⟨cost, final, trace, trapped⟩ | failed
          · have finalStep := Lir.semStep_trap.2 trapped
            have reached : Sem.Reaches (Lir.semStep lpD)
                {mem := memory, ctx := context, stack := [callee]} cost .trap :=
              .of_final trace (finalStep ▸ .trap) (Nat.le_refl _)
            exact ⟨cost, by rw [runs.eq reached]; exact .trap⟩
          · obtain ⟨tc, res, reached⟩ := Sem.Forward.reaches_of_fails failed
            exact ⟨tc, by rw [runs.eq reached]; exact .resource res⟩
        | stuck => exact ⟨0, .stuck⟩
    timeout := fun k timedOut => by
      obtain ⟨callee, entered, execution⟩ := deepArr_entry_result admission
        (deepArr_checked_physical admission main k) sourceLookup den balance hbrw huniq hdun
        represented compatible arity heap []
      have initialized : Lir.State.initial lpD words memory context =
          some {mem := memory, ctx := context, stack := [callee]} := by
        change (Lir.enter lpD main words).bind
          (fun frame => some ({mem := memory, ctx := context, stack := [frame]} : Lir.State)) = _
        rw [entered]; rfl
      rw [Fir.run_eq] at timedOut
      rw [timedOut] at execution
      rcases execution with timeout | ⟨res, failed⟩
      · exact .inl ((Lir.runs_eval initialized).eq timeout)
      · exact .inr ⟨res, (Lir.runs_eval initialized).eq failed⟩ }

/-- Stage-transfer simulation from `deepArrStage` to the final accepted `Public.lowerDeepArr`
program at any root function `root < P.base.size`. -/
theorem deepArr_accepted_root_eval_stages
    {lowered : Public.Lowered}
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    (accepted : Public.lowerDeepArr config F bodies P borrows uniqs ll = .ok lowered)
    (hauto : (duns, jUniqsMap, jDunsMap) = Own.Plain.inferDeepAuto F bodies borrows uniqs := by rfl)
    (hsites : sites = DropDeep.collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap := by rfl)
    (huniqSets : uniqSets =
      { sets := DropDeep.collectSetProgram F bodies borrows uniqs duns jUniqsMap jDunsMap
        decs := .leaf } := by rfl) :
    ∀ root, root < P.base.size → ∀ words memory context,
      Sem.Sim Eq (deepArrClock (layoutOf P) sites functions root ll)
        (fun clock => Lir.eval (deepArrStage P sites (rawDeepArrSource config P pairs) root ll)
          clock words memory context)
        (fun clock => Lir.eval {lowered.runtime.program with main := root} clock words memory context) := by
  obtain ⟨main, pairs', functions', adm', _, hprog, _, _, _⟩ := lowerDeepArr_parts accepted
  have hdEq : (Own.Plain.inferDeepAuto F bodies borrows uniqs).1 = duns := by rw [← hauto]
  have hjuEq : (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.1 = jUniqsMap := by rw [← hauto]
  have hjdEq : (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.2 = jDunsMap := by rw [← hauto]
  have hsitesEq : DropDeep.collectProgram F bodies borrows uniqs
      (Own.Plain.inferDeepAuto F bodies borrows uniqs).1
      (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.1
      (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.2 = sites := by
    rw [hdEq, hjuEq, hjdEq, ← hsites]
  have huniqEq : ({
      sets := DropDeep.collectSetProgram F bodies borrows uniqs
        (Own.Plain.inferDeepAuto F bodies borrows uniqs).1
        (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.1
        (Own.Plain.inferDeepAuto F bodies borrows uniqs).2.2
      decs := .leaf } : ArrayUniq.ProgramUniqSets) = uniqSets := by
    rw [hdEq, hjuEq, hjdEq, ← huniqSets]
  have hcons' : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs' := by
    rw [← huniqEq]; exact adm'.consuming
  rw [admission.consuming] at hcons'; cases hcons'
  have hlow' := adm'.lowering
  rw [admission.lowering] at hlow'; cases hlow'
  have hlen : functions.length = (layoutOf P).sourceCount := by
    simpa [layoutOf] using (Rt.Proof.functions_spec admission.lowering).1
  have hprog' : lowered.runtime.program =
      { (inlinedDeepArrProgram (layoutOf P) sites functions main ll).splitCriticalEdges with
        funcs := (inlinedDeepArrProgram (layoutOf P) sites functions main ll).splitCriticalEdges.funcs.push
          (Public.dropWrapper (layoutOf P).decProc) } := by
    rw [← hsitesEq]; exact hprog
  have splitEq : lowered.runtime.program =
      (inlinedDeepArrPublicProgram (layoutOf P) sites functions main ll).splitCriticalEdges := by
    rw [hprog']; exact deepArr_prog_split_eq
  intro root hroot words memory context
  have splitRootEq : {lowered.runtime.program with main := root} =
      (inlinedDeepArrPublicProgram (layoutOf P) sites functions root ll).splitCriticalEdges := by
    rw [splitEq, inlinedDeepArrPublicProgram_main_upd (layoutOf P) sites functions main root ll]
    simp [Lir.Program.splitCriticalEdges_eq]
  have stage12 : ∀ clock,
      Lir.eval (deepArrStage P sites (rawDeepArrSource config P pairs) root ll)
        clock words memory context ≠ .stuck →
      Lir.eval (rawDeepArrPublicProgram (layoutOf P) sites functions root ll)
        clock words memory context =
        Lir.eval (deepArrStage P sites (rawDeepArrSource config P pairs) root ll)
          clock words memory context := by
    intro clock regular
    have first := program_eval_transfer (source_raw_pruned_deepArr (sites := sites) admission.lowering root ll)
      clock words memory context regular
    have second := program_eval_transfer (source_pruned_split_deepArr (sites := sites) admission.lowering root ll)
      clock words memory context (by rw [first]; exact regular)
    exact second.trans first
  have hsimInl := sim_rawDeepArr_to_inlinedDeepArr (layoutOf P) sites hlen hroot ll words memory context
  rw [← splitRootEq] at hsimInl
  exact {
    forward := fun k hk => by
      by_cases hst : Lir.eval (deepArrStage P sites (rawDeepArrSource config P pairs) root ll)
          k words memory context = .stuck
      · exact ⟨0, hst ▸ .stuck⟩
      · have heq := stage12 k hst
        obtain ⟨k', hr'⟩ := hsimInl.forward k (by rw [heq]; exact hk)
        exact ⟨k', heq ▸ hr'⟩
    timeout := fun k hk =>
      hsimInl.timeout k ((stage12 _ (by rw [hk]; intro h; cases h)).trans hk) }

/-- **End-to-end FIR → `Public.lowerDeepArr` LIR simulation** at any function `root` in `F`,
retaining the full `DeepArrReturned` witness (heap, denotation, balanced unified allocator,
`AllBoxedHeap`) and proving zero live `+4` RC operations on deep-unique boxed arrays. -/
theorem deepArr_public_entry_eval_sim
    {lowered : Public.Lowered} {root : Nat} {sourceFunction : Fir.Fun}
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
    {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    (accepted : Public.lowerDeepArr config F bodies P borrows uniqs ll = .ok lowered)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root []) (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (Own.Plain.zipAnd (uniqs.getD root ([], false)).1 (duns.getD root ([], false)).1) values →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (represented : Sem.Forall2 (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : DeepArrHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists)
    (hauto : (duns, jUniqsMap, jDunsMap) = Own.Plain.inferDeepAuto F bodies borrows uniqs := by rfl)
    (hsites : sites = DropDeep.collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap := by rfl)
    (huniqSets : uniqSets =
      { sets := DropDeep.collectSetProgram F bodies borrows uniqs duns jUniqsMap jDunsMap
        decs := .leaf } := by rfl) :
    let lpD := deepArrStage P sites (rawDeepArrSource config P pairs) root ll
    Sem.Sim (DeepArrReturnedOutput P pairs lpD H addresses external context base limit regionBytes)
      (fun k => deepArrClock (layoutOf P) sites functions root ll k + 1)
      (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval {lowered.runtime.program with main := root} clock words memory context) := by
  have hroot : root < P.base.size := by
    rw [generate_size (checkScopedProgramDeep_generate admission.gate)]
    exact checkScopedProgramDeep_dense admission.gate sourceLookup
  have h1 := deepArr_entry_eval_sim admission sourceLookup den balance hbrw huniq hdun represented
    compatible arity heap
  have h2 := deepArr_accepted_root_eval_stages admission accepted hauto hsites huniqSets root hroot
    words memory context
  exact (Sem.Sim.comp (Lir.eval_mono _ words memory context) h1 h2).mono
    (by rintro a c ⟨b, hr, rfl⟩; exact hr)

/-- Behavioral refinement corollary (`Sem.Behaviour.Refines`) for `Public.lowerDeepArr`. -/
theorem deepArr_public_entry_eval_refines
    {lowered : Public.Lowered} {root : Nat} {sourceFunction : Fir.Fun}
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
    {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    (accepted : Public.lowerDeepArr config F bodies P borrows uniqs ll = .ok lowered)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root []) (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (Own.Plain.zipAnd (uniqs.getD root ([], false)).1 (duns.getD root ([], false)).1) values →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (represented : Sem.Forall2 (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : DeepArrHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists)
    (hauto : (duns, jUniqsMap, jDunsMap) = Own.Plain.inferDeepAuto F bodies borrows uniqs := by rfl)
    (hsites : sites = DropDeep.collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap := by rfl)
    (huniqSets : uniqSets =
      { sets := DropDeep.collectSetProgram F bodies borrows uniqs duns jUniqsMap jDunsMap
        decs := .leaf } := by rfl) :
    let lpD := deepArrStage P sites (rawDeepArrSource config P pairs) root ll
    Sem.Behaviour.Refines
      (DeepArrReturnedOutput P pairs lpD H addresses external context base limit regionBytes)
      (Sem.behaviour (fun clock => Fir.run F clock root logical))
      (Sem.behaviour (fun clock => Lir.eval {lowered.runtime.program with main := root} clock words memory context)) :=
  Sem.Sim.refines (Fir.run_mono F root logical) (Lir.eval_mono _ words memory context)
    (deepArr_public_entry_eval_sim admission accepted sourceLookup den balance hbrw huniq hdun
      represented compatible arity heap hauto hsites huniqSets)

/-- **Full end-to-end FIR → x86-64 machine-code soundness** for `Public.lowerDeepArr`,
composing `deepArr_public_entry_eval_sim` with `Backend.call_sim_export`. -/
theorem deepArr_object_call_sound
    {lowered : Public.Lowered} {root : Nat} {sourceFunction : Fir.Fun}
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
    {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    (accepted : Public.lowerDeepArr config F bodies P borrows uniqs ll = .ok lowered)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root []) (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (Own.Plain.zipAnd (uniqs.getD root ([], false)).1 (duns.getD root ([], false)).1) values →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (represented : Sem.Forall2 (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : DeepArrHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists)
    {q : Xv.VProgram} {outs : List Xv.Alloc.Output} {l : Xv.LProgram}
    {bcfg : Backend.Config} {art : Backend.Artifact} {xf : Xv.Func Xv.Loc} {sym : String}
    (hs : Xv.Select.select lowered.runtime.program = .ok q)
    (hv : Xv.Validate.run bcfg.env q outs = .ok l)
    (he : Backend.emit l bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hf : l.funcs[root]? = some xf)
    (hconv : xf.conv = .sysvExport sym)
    {core₀ : X86.Core} {baseAddr retAddr : Lir.Word} {flags : X86.ByteEval.Flags}
    (inv : Xv.Stacking.Proof.EntryInv { l with main := root } bcfg.reps core₀ retAddr words memory context)
    (hout : art.encoded.text.size ≤ (retAddr - baseAddr).toNat)
    (hauto : (duns, jUniqsMap, jDunsMap) = Own.Plain.inferDeepAuto F bodies borrows uniqs := by rfl)
    (hsites : sites = DropDeep.collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap := by rfl)
    (huniqSets : uniqSets =
      { sets := DropDeep.collectSetProgram F bodies borrows uniqs duns jUniqsMap jDunsMap
        decs := .leaf } := by rfl) :
    let lpD := deepArrStage P sites (rawDeepArrSource config P pairs) root ll
    Sem.Sim
      (fun lv objOut => ∃ lirOut,
        DeepArrReturnedOutput P pairs lpD H addresses external context base limit regionBytes lv lirOut ∧
        X86.ObjectEval.Lifted Backend.StackFinal lirOut objOut)
      (fun k => deepArrClock (layoutOf P) sites functions root ll
        ((art.stacked.program.blocks.size + 1) * (2 * k + 1)) + 1)
      (fun clock => Fir.run F clock root logical)
      (X86.ObjectEval.call art.object sym baseAddr core₀ flags) := by
  dsimp only
  have hfront := deepArr_public_entry_eval_sim admission accepted sourceLookup den balance hbrw
    huniq hdun represented compatible arity heap hauto hsites huniqSets
  have hback := Backend.call_sim_export hs hv he hapart hf hconv words memory context core₀
    baseAddr retAddr flags inv hout
  have hcomp := Sem.Sim.comp (X86.ObjectEval.call_mono art.object sym baseAddr core₀ flags) hfront hback
  exact hcomp

end EntrySim

/-- Numeric entry helper for `Public.lowerDeepArr` (mirror of `deep_numeric_entry`): extracts
`DeepArrCodeAdmission`, runs `cx_init`, and establishes `DeepArrHeapState` over `Own.litArgs numbers`. -/
theorem deepArr_numeric_entry {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {config : Rt.Config} {lowered : Public.Lowered} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : Public.lowerDeepArr config F bodies P borrows uniqs ll = .ok lowered)
    {f : Nat} {sourceFunction : Fir.Fun} (_sourceLookup : F.fun? f = some sourceFunction)
    {numbers : List Nat} {words : List Lir.Word} (_encoded : Rt.natWords numbers = some words)
    (_arity : numbers.length = sourceFunction.params.length)
    (_exported : f ∈ P.base.exports)
    {size budget context : Lir.Word} {memory : X86.Memory}
    (region : Rt.Proof.RegionOk context size) (readable : Rt.Proof.LirRegion memory context size) :
    let inf := Own.Plain.inferDeepAuto F bodies borrows uniqs
    let sites := DropDeep.collectProgram F bodies borrows uniqs inf.1 inf.2.1 inf.2.2
    let uniqSets : ArrayUniq.ProgramUniqSets :=
      { sets := DropDeep.collectSetProgram F bodies borrows uniqs inf.1 inf.2.1 inf.2.2
        decs := .leaf }
    ∃ pairs functions left initialized base limit,
      DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs inf.1 inf.2.1 inf.2.2
        sites uniqSets ll ∧
      (∀ clock, Lir.eval {lowered.runtime.program with main := lowered.runtime.init}
        clock [size, budget] memory context = .ok ([left], initialized)) ∧
      Rt.Proof.InitPost context budget memory initialized ∧
      DeepArrHeapState P pairs ({} : Own.Heap) (fun _ => none) initialized (fun _ => 0)
        (Own.litArgs numbers) context base base limit size.toNat [] (fun _ => []) := by
  dsimp only
  obtain ⟨main, pairs, functions, admission, _⟩ := lowerDeepArr_parts accepted
  obtain ⟨left, initialized, base, limit, execution, post, emptyHeap⟩ :=
    deepArr_public_init_heap accepted pairs region readable
  have hsame : holdRoots (fun _ => 0) (Own.litArgs numbers) = holdRoots (fun _ => 0) [] := by
    funext k
    have hzero : ∀ ns : List Nat, refsIn k (Own.litArgs ns) = 0 := by
      intro ns; induction ns with
      | nil => rfl
      | cons _ rest ih => simp only [Own.litArgs, List.map_cons, refsIn, reduceCtorEq, ↓reduceIte, Nat.zero_add] at ih ⊢; exact ih
    simp [holdRoots, hzero numbers, refsIn]
  exact ⟨pairs, functions, left, initialized, base, limit, admission, execution, post,
    ⟨⟨emptyHeap.arr.ready.congr_external hsame.symm, emptyHeap.arr.ordered,
      emptyHeap.arr.compatible, emptyHeap.arr.extent⟩, emptyHeap.boxed⟩⟩

end IxCC.Cfg.Rc.Proof.Deep
