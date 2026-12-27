import IxCC.Cfg.Rc.Proof.Array.ControlSteps
import IxCC.Cfg.Rc.Proof.Array.ReuseSteps
import IxCC.Cfg.Rc.Proof.Array.InlineRuntime
import IxCC.Cfg.Rc.Proof.Array.ReuseInline
import IxCC.Cfg.Rc.Proof.FastDecArr
import IxCC.Cfg.Rc.Proof.Physical.PublicInit
import IxCC.Cfg.Rc.Proof.Physical.PublicEval
import IxCC.Backend.Proof.Exports
import IxCC.Fir.Proof.Mono
import IxCC.Rt.Rc.Proof.Readback.Initial

/-! # End-to-End Soundness for Certified RC Arrays Lowering (`Sound.lean`)

Composes the step lemmas in `BasicSteps.lean` and `ControlSteps.lean` into the complete end-to-end
soundness chain for the certified RC array route (`ArrayPublic.lower`):
* `arr_bind_result`, `eval_physical_arr`, `checked_physical_arr`, `public_physical_arr`:
  well-founded simulation over arbitrary checked `Own.Plain.Code` for all 12/12 `Src.ArrOp`s
  (including boxed `ofList` and `toList`) via `arr_wrapper_spec` and `Gen.decArr` via
  `decArr_release_unified`.
* `arr_public_init_heap`: executing `cx_init` initializes `ArrHeapState` over the empty unified
  heap via `Gen.AllocatorReady.toUnified`.
* `arr_public_drop_sound`: executing `cx_drop` (`Public.dropWrapper (layoutOf P).decProc`) runs
  `FastDecArr.fastDecArr` (which executes as `Gen.decArr`, `FastDecArr.install_forward_eq`), drops the root via `Own.Rc.dropAll`, and preserves `ArrHeapState` with zero leaks.
* `arr_public_entry_eval_sim` / `arr_public_entry_eval_refines`: full `Sem.Sim` and
  `Sem.Behaviour.Refines` from `Fir.run` to `Lir.eval { lowered.runtime.program with main := root }`.
* `arr_object_call_sound`: full composition with `Backend.call_sim_export` into x86-64 machine-code
  execution `X86.ObjectEval.call`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower IxCC.Rt.Proof
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 1: Whole-Code Induction (`eval_physical_arr`) -/

section BindDispatch
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}

/-- A binding, dispatched across all 5 `Fir.Rhs` forms (splitting `prim` on `op.isArr`). -/
theorem arr_bind_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (smaller : ∀ k, k < clock → ArrPhysicalAtClock F P config pairs main k borrows bodies uniqs ll (duns := (Own.Plain.ownSigs F bodies borrows uniqs).duns))
    {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := (Own.Plain.ownSigs F bodies borrows uniqs).duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x rhs k) borrows bodies uniqs ll (duns := (Own.Plain.ownSigs F bodies borrows uniqs).duns) := by
  cases rhs with
  | arg arg => exact arr_argument_result admission arg next
  | ctor ctor args =>
    by_cases zero : ctor.arity = 0
    · exact arr_fieldless_result admission ctor args zero next
    · exact arr_allocation_result admission (by omega) next
  | proj y key i => exact arr_projection_result admission y key i next
  | prim op args =>
    cases op with
    | arr arrOp => exact arr_prim_result admission arrOp args next
    | _ => exact arr_scalar_prim_result admission _ rfl args next
  | call f args => exact arr_call_result admission smaller next

end BindDispatch

/-- **Whole-code physical simulation on the certified RC array route**, by well-founded induction on
`((Own.Plain.eraseCode code).size + Fir.jweight sourceJoins, sizeOf code)`. -/
theorem eval_physical_arr {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout}
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll) (main clock : Nat)
    (smaller : ∀ next, next < clock → ArrPhysicalAtClock F P config pairs main next borrows bodies uniqs ll (duns := (Own.Plain.ownSigs F bodies borrows uniqs).duns))
    (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code) :
    ArrPhysicalCode F P config pairs main clock sourceJoins code borrows bodies uniqs ll (duns := (Own.Plain.ownSigs F bodies borrows uniqs).duns) := by
  match code with
  | .act (.inc x n) k =>
    exact arr_physical_inc admission (eval_physical_arr admission main clock smaller sourceJoins k)
  | .act (.dec x) k =>
    exact arr_physical_dec admission (eval_physical_arr admission main clock smaller sourceJoins k)
  | .reset s x ctor fields uniq k =>
    exact arr_physical_reset admission (eval_physical_arr admission main clock smaller sourceJoins k)
  | .reuse x s ctor args uniq k =>
    exact arr_physical_reuse admission (eval_physical_arr admission main clock smaller sourceJoins k)
  | .dropSlot s k =>
    exact arr_physical_dropSlot admission (eval_physical_arr admission main clock smaller sourceJoins k)
  | .ensureUnique dst src k =>
    exact arr_ensureUnique_result admission (eval_physical_arr admission main clock smaller sourceJoins k)
  | .bind x rhs k =>
    exact arr_bind_result admission smaller
      (eval_physical_arr admission main clock smaller sourceJoins k)
  | .jp j params captured rec body cont =>
    apply arr_physical_declare
    intro sourceEnv
    exact eval_physical_arr admission main clock smaller
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins) cont
  | .jmp j args =>
    apply arr_jump_result admission smaller
    intro entry rest found free body erased
    have := Fir.jump_measure found free
    exact eval_physical_arr admission main clock smaller (entry.after rest) body
  | .case x alts dflt =>
    apply arr_case_result admission
    intro body smallerBody
    exact eval_physical_arr admission main clock smaller sourceJoins body
  | .ret arg => exact arr_physical_return admission arg
  | .tcall f args => exact arr_tail_result admission smaller
  | .trap => exact arr_physical_trap admission
termination_by ((Own.Plain.eraseCode code).size + Fir.jweight sourceJoins, sizeOf code)
decreasing_by
  all_goals simp_wf
  all_goals rw [Prod.lex_def]
  all_goals first
    | (right; refine ⟨rfl, ?_⟩; omega)
    | (right; refine ⟨rfl, ?_⟩; simp only [Own.Plain.Code.reset.sizeOf_spec]; omega)
    | (right; refine ⟨rfl, ?_⟩; simp only [Own.Plain.Code.dropSlot.sizeOf_spec]; omega)
    | (left; rw [erased]; simp only [Own.Plain.eraseCode, Fir.Code.size] at *; omega)
    | (left; simp only [Own.Plain.eraseCode, Fir.Code.size] at *; omega)
    | (left; simp only [Own.Plain.eraseCode, Fir.Code.size, Fir.jweight, Fir.JEntry.weight,
        Bool.false_eq_true, ↓reduceIte] at *; omega)

/-- **Whole-code physical simulation on the certified RC array route, at every clock.** -/
theorem checked_physical_arr {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout}
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll) (main : Nat) :
    ∀ clock, ArrPhysicalAtClock F P config pairs main clock borrows bodies uniqs ll (duns := (Own.Plain.ownSigs F bodies borrows uniqs).duns) := by
  intro clock
  induction clock using Nat.strongRecOn with
  | ind clock smaller => exact eval_physical_arr admission main clock smaller

/-- Extract `ArrCodeAdmission` and all-clock simulation from accepted `ArrayPublic.lower`. -/
theorem public_physical_arr {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (_checked : checkScopedProgram F bodies P borrows uniqs = true)
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered) :
    ∃ main pairs functions,
      ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll ∧
      P.base.exports.head? = some main ∧
      ∀ clock, ArrPhysicalAtClock F P config pairs main clock borrows bodies uniqs ll (duns := (Own.Plain.ownSigs F bodies borrows uniqs).duns) := by
  obtain ⟨main, pairs, functions, adm, entry⟩ := ArrCodeAdmission.of_public accepted
  exact ⟨main, pairs, functions, adm, entry, checked_physical_arr adm main⟩

/-! ## Section 2: Heap Initialization (`arr_public_init_heap`) & Root Release (`arr_public_drop_sound`) -/

/-- The accepted `ArrayPublic.lower` program keeps `Rt.Procs.cxInit` at `lowered.runtime.init`. -/
theorem arr_accepted_init {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered) :
    lowered.runtime.program.funcs[lowered.runtime.init]? = some Rt.Procs.cxInit := by
  obtain ⟨original, native, rfl, _⟩ := arrayPublic_lower_parts accepted
  obtain ⟨main, pairs, funcs, _, _, _, _, _, _, _, _, _, _, _, _, hlen, hprog, hinit, _⟩ :=
    arrayInline_lowerNative_parts native
  have hinstLen : (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs).length = P.base.size := by
    rw [PtrEq.instrumentFuncs_length, hlen]
  generalize PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs = instFuncs at hprog hinstLen
  have lookup : original.program.funcs[original.init]? = some Rt.Procs.cxInit := by
    rw [hprog, hinit]
    have hge : (layoutOf P).sourceCount ≤ (layoutOf P).init := by
      simp only [Layout.init, Layout.incProc]; omega
    have hraw : (ArrayNative.rawProgram (layoutOf P) instFuncs main ll).funcs[(layoutOf P).init]? =
        some Rt.Procs.cxInit := by
      have h1 := arrRaw_init (l := layoutOf P) (funcs := instFuncs) hinstLen main ll
      have hlt : (layoutOf P).init < (ArrayNative.rawProgram (layoutOf P) instFuncs main ll).funcs.size := by
        simp only [ArrayNative.rawProgram, ArrayNative.wrappers, ArrayNative.procedures,
          ArrayNative.arrayProcs, Layout.init, Layout.incProc, List.size_toArray,
          List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_zipIdx]
        have hlen' : instFuncs.length = (layoutOf P).sourceCount := hinstLen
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
    simp only [Lir.Program.splitCriticalEdges_eq, Array.getElem?_map, hinl, Option.map_some,
      Public.Spec.cxInit_split]
  exact (Public.Spec.assemble_existing original (layoutOf P)
    (Array.getElem?_eq_some_iff.mp lookup).1).trans lookup

/-- Executing `cx_init` initializes an `ArrHeapState` over the empty unified heap. -/
theorem arr_public_init_heap {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (pairs : List (Nat × Cfg.Fun))
    {size budget context : Lir.Word} {memory : X86.Memory}
    (region : Rt.Proof.RegionOk context size) (readable : Rt.Proof.LirRegion memory context size) :
    ∃ left initialized base limit,
      (∀ clock, Lir.eval { lowered.runtime.program with main := lowered.runtime.init }
        clock [size, budget] memory context = .ok ([left], initialized)) ∧
      Rt.Proof.InitPost context budget memory initialized ∧
      ArrHeapState P pairs ({} : Own.Heap) (fun _ => none) initialized (fun _ => 0) []
        context base base limit size.toNat [] (fun _ => []) := by
  obtain ⟨left, initialized, base, limit, execution, post, ready, extent⟩ :=
    Init.cxInit_ready_extent (q := { lowered.runtime.program with main := lowered.runtime.init })
      (arr_accepted_init accepted) rfl region readable
  refine ⟨left, initialized, base, limit, execution, post, ?_, Own.Rc.heapOk_empty,
    arrHeapCtorOk_empty _, extent⟩
  exact ready.toUnified (fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc)

/-- Calling `cx_drop` (`lowered.drop`) on any live root `value` runs the release (`fastDecArr`, which
executes as `Gen.decArr`, `FastDecArr.install_forward_eq`), drops
`value` via `Own.Rc.dropAll`, restores `ArrHeapState` over the remaining roots, and changes no
permission and no byte outside the arena `[base, bump)` and the class-head table
(`Gen.ProtectedFrame`). -/
theorem arr_public_drop_protected {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (hca : ArrayNative.consumeAll P (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) = .ok pairs)
    (hfn : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory} {external : Nat → Nat}
    {value : Own.RVal} {word context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (hvw : valueWord addresses value = some word)
    (heap : ArrHeapState P pairs H addresses memory external [value]
      context base bump limit regionBytes slots lists) :
    ∃ H' mem' slots' lists' charges,
      Own.Rc.dropAll H [value] = some H' ∧
      ArrHeapState P pairs H' addresses mem' external []
        context base bump limit regionBytes slots' lists' ∧
      Gen.ProtectedFrame memory mem' context base bump ∧
      ∀ clock, 1 + charges ≤ clock →
        Lir.eval { lowered.runtime.program with main := lowered.drop }
          clock [word] memory context = .ok ([1], mem') := by
  obtain ⟨original, native, hlowEq, _⟩ := arrayPublic_lower_parts accepted
  obtain ⟨main', pairs', funcs', _, _, _, _, _, _, _, _, _, _, hca', hfn', hlen, hprog, _⟩ :=
    arrayInline_lowerNative_parts native
  rw [hca] at hca'; cases hca'
  rw [hfn] at hfn'; cases hfn'
  have hsplit : { lowered.runtime.program with main := lowered.drop } =
      (ArrayInline.finishProgram (layoutOf P)
        (rawPublicArrProgram (layoutOf P)
          (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs) lowered.drop ll)).splitCriticalEdges :=
    ArrayInline.arr_inlined_program_eq accepted hca hfn lowered.drop
  have hinstLen : (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs).length = P.base.size := by
    rw [PtrEq.instrumentFuncs_length, hlen]
  generalize PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs = instFuncs at hprog hsplit hinstLen
  have hdropIdx : lowered.drop = (ArrayNative.rawProgram (layoutOf P) instFuncs main' ll).funcs.size := by
    rw [hlowEq]
    simp [Public.Spec.assemble, hprog, Lir.Program.splitCriticalEdges_eq]
  let rawDrop := rawPublicArrProgram (layoutOf P) instFuncs lowered.drop ll
  let inlDrop := ArrayInline.inlineProgram (layoutOf P) rawDrop
  have hdropGe : (layoutOf P).sourceCount ≤ lowered.drop := by
    rw [hdropIdx]; simp only [layoutOf, ArrayNative.rawProgram, List.size_toArray, List.length_append, hinstLen]; omega
  have hdecGe : (layoutOf P).sourceCount ≤ (layoutOf P).decProc := by
    simp only [Layout.decProc, Layout.incProc]; omega
  have hdropRaw : inlDrop.funcs[lowered.drop]? = some (Public.dropWrapper (layoutOf P).decProc) := by
    rw [ArrayInline.inlineProgram_get_ge (layoutOf P) rawDrop hdropGe, hdropIdx]
    exact arrRaw_drop hinstLen lowered.drop ll
  have hprocRaw : inlDrop.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr := by
    rw [ArrayInline.inlineProgram_get_ge (layoutOf P) rawDrop hdecGe]
    exact arrRaw_dec_proc hinstLen lowered.drop ll
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun k => external k + refsIn k [value]) context base bump limit slots lists := by
    refine heap.ready.congr_external ?_
    funext k; simp [holdRoots]
  obtain ⟨H', mem', slots', lists', charges, hdrop, hready', hprot, hret0⟩ :=
    decArr_release_unified hprocRaw hreadySplit hvw
  have hbal : Balance H external [value] := by
    intro k
    have hb := hreadySplit.idle.balance k
    simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
      Option.toList_none, refsIn, Nat.add_zero] at hb ⊢
    omega
  have hHok' : Own.Rc.HeapOk H' := by
    obtain ⟨H₂, hd₂, _, hok₂⟩ := dropAll_heapOk H [value] hbal heap.ordered
    rw [hdrop] at hd₂; cases hd₂; exact hok₂
  have heap' : ArrHeapState P pairs H' addresses mem' external []
      context base bump limit regionBytes slots' lists' :=
    ⟨hready'.congr_external (by funext k; simp [holdRoots, refsIn]), hHok',
      heap.compatible.dropAll H [value] hdrop, heap.extent⟩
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
  have hreaches : Sem.Reaches (Lir.semStep inlDrop)
      { mem := memory, ctx := context, stack := [fDrop0] } (1 + charges) (.ok ([1], mem')) :=
    Sem.Reaches.of_final hstar (Lir.semStep_done.mpr hdone ▸ .done) (Nat.le_refl _)
  have hinlEval : Lir.eval inlDrop (1 + charges) [word] memory context = .ok ([1], mem') :=
    (Lir.runs_eval hinitState).eq hreaches
  let instDrop := ArrayInline.finishProgram (layoutOf P) rawDrop
  obtain ⟨clock', hinstEval⟩ : ∃ clock', Lir.eval instDrop clock' [word] memory context =
      .ok ([1], mem') := by
    obtain ⟨clock', h⟩ := FastDecArr.install_forward_eq (p := inlDrop) hprocRaw
      (by rw [hinlEval]; intro h; cases h) (by rw [hinlEval]; intro h; cases h)
    exact ⟨clock', h.trans hinlEval⟩
  refine ⟨H', mem', slots', lists', clock', hdrop, heap', hprot, ?_⟩
  intro clock hclk
  have hinstClock : Lir.eval instDrop clock [word] memory context = .ok ([1], mem') := by
    have hmono : Lir.eval instDrop clock [word] memory context =
        Lir.eval instDrop clock' [word] memory context :=
      Lir.eval_mono instDrop [word] memory context (k := clock') (k' := clock) (by omega)
        (show Lir.eval instDrop clock' [word] memory context ≠ _ by
          rw [hinstEval]; intro h; cases h)
    exact hmono.trans hinstEval
  have htr := program_eval_transfer (hsplit ▸ Public.Spec.program_split instDrop)
    clock [word] memory context (by rw [hinstClock]; intro h; cases h)
  exact htr.trans hinstClock

/-- `arr_public_drop_protected` without the frame-protection conjunct. -/
theorem arr_public_drop_sound {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (hca : ArrayNative.consumeAll P (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) = .ok pairs)
    (hfn : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory} {external : Nat → Nat}
    {value : Own.RVal} {word context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (hvw : valueWord addresses value = some word)
    (heap : ArrHeapState P pairs H addresses memory external [value]
      context base bump limit regionBytes slots lists) :
    ∃ H' mem' slots' lists' charges,
      Own.Rc.dropAll H [value] = some H' ∧
      ArrHeapState P pairs H' addresses mem' external []
        context base bump limit regionBytes slots' lists' ∧
      ∀ clock, 1 + charges ≤ clock →
        Lir.eval { lowered.runtime.program with main := lowered.drop }
          clock [word] memory context = .ok ([1], mem') := by
  obtain ⟨H', mem', slots', lists', charges, hdrop, heap', _, heval⟩ :=
    arr_public_drop_protected accepted hca hfn hvw heap
  exact ⟨H', mem', slots', lists', charges, hdrop, heap', heval⟩

/-! ## Section 3: Entry Simulation (`arr_public_entry_eval_sim`) & Object Soundness (`arr_object_call_sound`) -/

/-- Final return step of an `ArrReturned` frame at the top of an empty call stack. -/
theorem ArrReturned.finish {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ : Own.Heap} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    (after : ArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq priv)
    {initial : Lir.State} {cost : Nat}
    (trace : Sem.Star (Lir.semStep lp) initial cost
      { mem := after.memory, ctx := context, stack := [after.frame] }) :
    Sem.Reaches (Lir.semStep lp) initial cost (.ok ([after.word], after.memory)) := by
  obtain ⟨hrun, fnR, blkR, opR, hfnR, hblkR, hposR, htermR, hevalR⟩ := after.terminator
  have hdone : Lir.step lp { mem := after.memory, ctx := context, stack := [after.frame] } =
      .done [after.word] after.memory :=
    Lir.step_ret_done hfnR hblkR hposR htermR (by simp [Lir.evalArgs, hevalR])
  exact Sem.Reaches.of_final trace (Lir.semStep_done.mpr hdone ▸ .done) (Nat.le_refl _)

/-- Complete returned physical output witness on the certified RC array route. -/
def ArrReturnedOutput (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap) (addresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes : Nat) (logical : Fir.Val)
    (output : List Lir.Word × X86.Memory) : Prop :=
  ∃ returned : ArrReturned P pairs lp origin addresses external context base limit regionBytes logical,
    output = ([returned.word], returned.memory)

theorem ArrResultAt.eval_forward {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {origin : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory} {initial : Lir.State}
    (initialized : Lir.State.initial lp words memory context = some initial)
    {clock : Nat} {result : Sem.Result Fir.Val}
    (execution : ArrResultAt P pairs lp origin addresses external context base limit regionBytes
      clock initial [] result) (regular : result ≠ .timeout) :
    ∃ targetClock, Sem.Result.Refines
      (ArrReturnedOutput P pairs lp origin addresses external context base limit regionBytes)
      result (Lir.eval lp targetClock words memory context) := by
  have runs := Lir.runs_eval initialized
  have failed : Sem.Fails (Lir.semStep lp) initial →
      ∃ targetClock, Sem.Result.Refines
        (ArrReturnedOutput P pairs lp origin addresses external context base limit regionBytes)
        result (Lir.eval lp targetClock words memory context) := by
    intro failure
    obtain ⟨targetClock, resource, reached⟩ := Sem.Forward.reaches_of_fails failure
    exact ⟨targetClock, by rw [runs.eq reached]; exact .resource resource⟩
  cases result with
  | ok logical =>
    rcases execution with ⟨returned, cost, trace⟩ | failure
    · exact ⟨cost, by rw [runs.eq (returned.finish trace)]; exact .ok ⟨returned, rfl⟩⟩
    · exact failed failure
  | timeout => exact False.elim (regular rfl)
  | resource resource => exact failed execution
  | trap =>
    rcases execution with ⟨cost, final, trace, trapped⟩ | failure
    · have finalStep := Lir.semStep_trap.2 trapped
      have reached : Sem.Reaches (Lir.semStep lp) initial cost .trap :=
        .of_final trace (finalStep ▸ .trap) (Nat.le_refl _)
      exact ⟨cost, by rw [runs.eq reached]; exact .trap⟩
    · exact failed failure
  | stuck => exact ⟨0, .stuck⟩

theorem ArrResultAt.eval_timeout {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {origin : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory} {initial : Lir.State}
    (initialized : Lir.State.initial lp words memory context = some initial)
    {clock : Nat}
    (execution : ArrResultAt P pairs lp origin addresses external context base limit regionBytes
      clock initial [] .timeout) :
    Lir.eval lp clock words memory context = .timeout ∨
      ∃ resource, Lir.eval lp clock words memory context = .resource resource := by
  rcases execution with timeout | ⟨resource, failure⟩
  · exact .inl ((Lir.runs_eval initialized).eq timeout)
  · exact .inr ⟨resource, (Lir.runs_eval initialized).eq failure⟩

theorem arrResultAt_eval_sim_scaled {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {origin : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes S : Nat}
    {words : List Lir.Word} {memory : X86.Memory}
    {source : Nat → Sem.Result Fir.Val} (hS : 1 ≤ S) (zero : source 0 = .timeout)
    (physical : ∀ clock, ∃ initial,
      Lir.State.initial lp words memory context = some initial ∧
      ArrResultAt P pairs lp origin addresses external context base limit regionBytes
        (clock / S) initial [] (source (clock + 1))) :
    Sem.Sim (ArrReturnedOutput P pairs lp origin addresses external context base limit regionBytes)
      (fun k => S * (k + 1)) source (fun clock => Lir.eval lp clock words memory context) where
  forward clock regular := by
    cases clock with
    | zero => exact False.elim (regular zero)
    | succ clock =>
      obtain ⟨initial, initialized, execution⟩ := physical clock
      exact ArrResultAt.eval_forward initialized execution regular
  timeout clock timedOut := by
    have hmul : S * (clock + 1) = S * clock + S := Nat.mul_succ S clock
    have hsub : S * clock + (S - 1) + 1 = S * (clock + 1) := by omega
    have hdiv : (S * clock + (S - 1)) / S = clock := by
      rw [Nat.mul_add_div (by omega : 0 < S), Nat.div_eq_of_lt (by omega : S - 1 < S), Nat.add_zero]
    obtain ⟨initial, initialized, execution⟩ := physical (S * clock + (S - 1))
    rw [hsub, timedOut, hdiv] at execution
    exact ArrResultAt.eval_timeout initialized execution

def arrPtrEqEntryClock (F : Fir.Program) (regionBytes : Nat) (p : Lir.Program) (k : Nat) : Nat :=
  PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes * (ArrayInline.arrLoweredClock p k + 1)

theorem arrPtrEqEntryClock_pos (F : Fir.Program) (regionBytes : Nat) (p : Lir.Program) (k : Nat) :
    0 < arrPtrEqEntryClock F regionBytes p k := by
  unfold arrPtrEqEntryClock
  exact Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (PtrEq.ptrClockScale_pos F (arrLayoutOf F).cert regionBytes))
    (Nat.succ_pos _)

theorem arrResultAt_eval_sim_succ {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {origin : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat}
    {words : List Lir.Word} {memory : X86.Memory}
    {source : Nat → Sem.Result Fir.Val} (zero : source 0 = .timeout)
    (physical : ∀ clock, ∃ initial,
      Lir.State.initial lp words memory context = some initial ∧
      ArrResultAt P pairs lp origin addresses external context base limit regionBytes
        clock initial [] (source (clock + 1))) :
    Sem.Sim (ArrReturnedOutput P pairs lp origin addresses external context base limit regionBytes)
      Nat.succ source (fun clock => Lir.eval lp clock words memory context) where
  forward clock regular := by
    cases clock with
    | zero => exact False.elim (regular zero)
    | succ clock =>
      obtain ⟨initial, initialized, execution⟩ := physical clock
      exact ArrResultAt.eval_forward initialized execution regular
  timeout clock timedOut := by
    obtain ⟨initial, initialized, execution⟩ := physical clock
    rw [timedOut] at execution
    exact ArrResultAt.eval_timeout initialized execution

section EntrySim
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {lowered : Public.Lowered} {root : Nat} {sourceFunction : Fir.Fun}
  {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
  {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
  {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
  {slots : List Slot} {lists : Nat → List Lir.Word}

private theorem slotsRelW_of_tagged_listRel {addresses : AddressMap} :
    ∀ {ws : List (Option Src.Width)} {vs : List Own.RVal} {words : List Lir.Word},
      (∀ w ∈ ws, w = none) →
      Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) vs words →
      RawW.SlotsRelW addresses ws vs words
  | ws, [], [], _, .nil => .nil ws
  | ws, _ :: _, _ :: _, hall, .cons h1 hrest => by
    have hhd : ws.headD none = none := by
      cases ws with
      | nil => rfl
      | cons w ws' => exact hall w List.mem_cons_self
    have htl : ∀ w ∈ ws.tail, w = none := by
      intro w hw
      cases ws with
      | nil => cases hw
      | cons _ ws' => exact hall w (List.mem_cons_of_mem _ hw)
    exact .cons (by rw [hhd]; exact h1) (slotsRelW_of_tagged_listRel htl hrest)

private theorem export_valsOk_of_paramsOk {cert : Fir.Shape.ShapeCert} {fs : Fir.Shape.FunShapes} :
    ∀ {ps : List Fir.Var} {σs : List Shape.Shape} {logical : List Fir.Val},
      Fir.Shape.ParamsOk fs ps σs → (∀ p ∈ ps, fs.var p = .any) → logical.length = ps.length →
      Fir.Shape.ValsOk cert Fir.Shape.arrEnc σs logical
  | [], [], [], .nil, _, _ => .nil
  | p :: ps, _ :: σs, w :: ws, .cons hps, hall, hlen => by
    have hp : fs.var p = .any := hall p List.mem_cons_self
    rw [hp]
    exact .cons (.any w) (export_valsOk_of_paramsOk hps (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      (by simpa using hlen))
  | _ :: _, _, [], .cons _, _, hlen => by simp at hlen
  | [], [], _ :: _, .nil, _, hlen => by simp at hlen

private theorem export_repsOk_of_paramsOk {cert : Fir.Shape.ShapeCert} {rep : RawW.RepModel Own.RVal}
    {fs : Fir.Shape.FunShapes} :
    ∀ {ps : List Fir.Var} {σs : List Shape.Shape} {values : List Own.RVal},
      Fir.Shape.ParamsOk fs ps σs → (∀ p ∈ ps, fs.var p = .any) → values.length = ps.length →
      (∀ v ∈ values, RawW.AllBoxed rep v) →
      Sem.Forall2 (RawW.ValRepOk cert rep) σs values
  | [], [], [], .nil, _, _, _ => .nil
  | p :: ps, _ :: σs, v :: vs, .cons hps, hall, hlen, hbox => by
    have hp : fs.var p = .any := hall p List.mem_cons_self
    rw [hp]
    exact .cons (.any (hbox v List.mem_cons_self))
      (export_repsOk_of_paramsOk hps (fun q hq => hall q (List.mem_cons_of_mem _ hq))
        (by simpa using hlen) (fun u hu => hbox u (List.mem_cons_of_mem _ hu)))
  | _ :: _, _, [], .cons _, _, hlen, _ => by simp at hlen
  | [], [], _ :: _, .nil, _, hlen, _ => by simp at hlen

/-- Root `f` with source function `fd` has the boxed entry interface in the verified layout of
`F` under the uniqueness signatures `uniqs`: a tagged (non-raw) result, every parameter a tagged
register with the unconstrained shape `.any`, and no parameter marked unique. Every export has it
(`ArrBoxedEntry.of_export`); an internal function has it when the layout did not specialise its
parameters or result and its signature marks no parameter unique. -/
def ArrBoxedEntry (F : Fir.Program) (uniqs : Own.Plain.UniqSigs) (f : Nat) (fd : Fir.Fun) :
    Prop :=
  (arrLayoutOf F).retWidth f = none ∧
    (∀ p ∈ fd.params, (arrLayoutOf F).varWidth f p.1 = none ∧
      ((arrLayoutOf F).cert.fn f).var p.1 = .any) ∧
    ((uniqs.getD f ([], false)).1).all (!·) = true

theorem ArrBoxedEntry.of_export
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (exported : root ∈ F.exports) (sourceLookup : F.fun? root = some sourceFunction) :
    ArrBoxedEntry F uniqs root sourceFunction :=
  have layout := admission.arrLayoutParts.exportsOk exported sourceLookup
  ⟨layout.1, layout.2, Own.Plain.uniqsValid_export
    (checkScopedProgram_ownedParts admission.scopedProgram).2.2.2.2 exported⟩

/-- Entry simulation on the unsplit source stage `arrSourceStage`, at any root with the boxed
entry interface. -/
theorem arr_entry_eval_sim_boxed
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (entry : ArrBoxedEntry F uniqs root sourceFunction)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (allBoxed : ∀ value ∈ values, RawW.AllBoxed (arrRepModel H addresses memory) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : ArrHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll
    Sem.Sim (ArrReturnedOutput P pairs lp H addresses external context base limit regionBytes)
      (fun k => PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes * (k + 1))
      (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval lp clock words memory context) := by
  dsimp only
  have hparts := admission.arrLayoutParts
  obtain ⟨hretNone, hparamsExp, hnoUniq⟩ := entry
  obtain ⟨hpsOk, _⟩ := hparts.checked.funs root sourceFunction sourceLookup
  have hrepW : RawW.SlotsRelW addresses
      ((sourceFunction.params.map Prod.fst).map ((arrLayoutOf F).varWidth root)) values words := by
    apply slotsRelW_of_tagged_listRel ?_ represented
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (hparamsExp p hp).1
  have hparamsAny : ∀ p ∈ sourceFunction.params.map Prod.fst,
      ((arrLayoutOf F).cert.fn root).var p = .any := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (hparamsExp p hp).2
  have hvalsOk : Fir.Shape.ValsOk (arrLayoutOf F).cert Fir.Shape.arrEnc
      ((arrLayoutOf F).cert.fn root).params logical :=
    export_valsOk_of_paramsOk hpsOk hparamsAny (by simpa using den.length.symm.trans arity)
  have hrepsOk : Sem.Forall2 (RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory))
      ((arrLayoutOf F).cert.fn root).params values :=
    export_repsOk_of_paramsOk hpsOk hparamsAny (by simpa using arity) allBoxed
  by_cases hfast : ∃ e w, PtrEq.lookupEntry (arrPtrEqPlan F borrows) root = some e ∧
      words[e.prefixLen]? = some w ∧ words[e.prefixLen + 1]? = some w
  · obtain ⟨e, w, he, hwa, hwb⟩ := hfast
    refine { forward := ?_, timeout := ?_ }
    · intro clock regular
      obtain ⟨callee, trueInfo, entered, houtcome, returned, cost, traceFast⟩ :=
        arr_ptrEq_fastPath_result (clock := clock) (main := root)
          (retU := (uniqs.getD root ([], false)).2)
          (retD := ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD root ([], false)).2)
          admission sourceLookup he den (Own.Plain.IsoClosed.empty _) (fun _ h => False.elim h)
          hrepW compatible hvalsOk arity (by simpa only [List.append_nil] using heap) hwa hwb []
      have hinit : Lir.State.initial (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll)
          words memory context = some { mem := memory, ctx := context, stack := [callee] } := by
        simp only [Lir.State.initial]
        rw [show (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll).main = root from rfl, entered]
        rfl
      rw [Fir.run_eq] at regular ⊢
      rcases houtcome with hok | ⟨hto, _⟩ | hst
      · have hret0 : ArrResultAt P pairs
            (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll) H addresses external
            context base limit regionBytes 0
            { mem := memory, ctx := context, stack := [callee] } [] (Fir.evalCall F clock root logical)
            F.ctors (uniqs.getD root ([], false)).2 (fun _ => False) none (some memory)
            (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn root).ret))
            (!Own.Plain.mapHasEnsureUnique bodies)
            ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD root ([], false)).2 := by
          rw [hok, ← hretNone]
          exact .inl ⟨returned, cost, traceFast⟩
        exact ArrResultAt.eval_forward hinit
          (ArrResultAt.weaken (fun h => by cases h) (fun h => by cases h)
            (fun _ h => False.elim h) hret0 (.inl rfl) (.inl rfl)) regular
      · exact False.elim (regular hto)
      · have hst0 : ArrResultAt P pairs
            (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll) H addresses external
            context base limit regionBytes 0
            { mem := memory, ctx := context, stack := [callee] } [] (Fir.evalCall F clock root logical)
            F.ctors (uniqs.getD root ([], false)).2 (fun _ => False) none (some memory)
            (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn root).ret))
            (!Own.Plain.mapHasEnsureUnique bodies)
            ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD root ([], false)).2 := by
          rw [hst]; trivial
        exact ArrResultAt.eval_forward hinit
          (ArrResultAt.weaken (fun h => by cases h) (fun h => by cases h)
            (fun _ h => False.elim h) hst0 (.inl rfl) (.inl rfl)) regular
    · intro clock timedOut
      let S := PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes
      obtain ⟨_, _, _, houtcome, _, _, _⟩ :=
        arr_ptrEq_fastPath_result (clock := S * (clock + 1)) (main := root)
          (retU := (uniqs.getD root ([], false)).2)
          (retD := ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD root ([], false)).2)
          admission sourceLookup he den (Own.Plain.IsoClosed.empty _) (fun _ h => False.elim h)
          hrepW compatible hvalsOk arity (by simpa only [List.append_nil] using heap) hwa hwb []
      rw [Fir.run_eq] at timedOut
      rcases houtcome with hok | ⟨_, hlt⟩ | hst
      · rw [timedOut] at hok; cases hok
      · have hge : S ≤ S * (clock + 1) := Nat.le_mul_of_pos_right S (Nat.succ_pos clock)
        omega
      · rw [timedOut] at hst; cases hst
  · apply arrResultAt_eval_sim_scaled (PtrEq.ptrClockScale_pos F (arrLayoutOf F).cert regionBytes)
    · have sourceArity : logical.length = sourceFunction.params.length := den.length.symm.trans arity
      simp only [Fir.run_eq, Fir.evalCall_of F 0 sourceLookup, Fir.callFun, sourceArity, ↓reduceIte]
      rfl
    · intro clock
      have hguardSlow : ∀ e, PtrEq.lookupEntry (arrPtrEqPlan F borrows) root = some e →
          words[e.prefixLen]? ≠ words[e.prefixLen + 1]? := by
        intro e he hEq
        obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
        obtain ⟨hfid', hpfx', _, _, _, _, _, fd', _, _, _, _, _, _, hfdLkp, hlenFd, _⟩ :=
          PtrEq.buildEntry?_spec hbuild
        have hcfEq : cand.fid = root := hfid'.symm.trans hfidEq
        have hfdSame : fd' = sourceFunction :=
          Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans sourceLookup)
        subst fd'
        have hwaLen : words.length = e.prefixLen + 2 := by
          rw [hrepW.length_eq.symm, arity, hlenFd, hpfx']
        obtain ⟨wa, _, _, hwa, _⟩ := PtrEq.drop_eq_pair_getElem? hwaLen
        exact hfast ⟨e, wa, he, hwa, hEq.symm.trans hwa⟩
      have huniq' : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
          (uniqs.getD root ([], false)).1 values →
        Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v
          (!Own.Plain.mapHasEnsureUnique bodies) := by
        intro v hv
        have hu0 := huniq v hv
        cases v with
        | loc _ | lit _ | erased => exact hu0
        | ctor0 _ => intro _; exact hu0 rfl
      have hdunRoot : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
          (Own.Plain.zipAnd (uniqs.getD root ([], false)).1
            ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD root ([], false)).1) values →
          Own.Plain.DunVal F.ctors H external
            (Own.Plain.selectOwnedVals (borrows.getD root []) values) v
            (!Own.Plain.mapHasEnsureUnique bodies) := by
        intro v hv
        have hall := Own.Plain.zipAnd_all_false_left _
          ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD root ([], false)).1 hnoUniq
        rw [Own.Plain.selectUniqueVals_all_false _ _ _ hall] at hv
        cases hv
      obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, code, lookup, blockLookup, erased,
        entered, trace, _, activation⟩ := arr_entry_activation admission.scopedProgram hparts
        admission.consuming admission.lowering root sourceLookup den balance hbrw huniq' hdunRoot
        (Own.Plain.IsoClosed.empty _) (fun _ h => False.elim h)
        hrepW compatible hvalsOk hrepsOk arity [] context [] ll hguardSlow
      have body := checked_physical_arr admission root clock [] code H addresses external
        (uniqs.getD root ([], false)).2 (fun _ => False) .leaf []
        ((Own.Plain.ownSigs F bodies borrows uniqs).jUniqs.getD root .leaf)
        ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD root ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs).jDuns.getD root .leaf)
        (ArrayUniq.funEntryUniq (sourceFunction.params.map Prod.fst) (borrows.getD root [])
          (uniqs.getD root ([], false)).1)
        (sourceFunction.params.map Prod.fst)
        (Ctx.entryWith (sourceFunction.params.map Prod.fst) (borrows.getD root [])
          (uniqs.getD root ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD root ([], false)).1) .leaf
        (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
        (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) values)
        (Own.Plain.selectOwnedVals (borrows.getD root []) values) [] [] sourceFunction
        consumedFd
        { fn := root, blk := 0, rest := block.body,
          env := Own.bindAll .leaf (sourceFunction.params.map Prod.fst) values }
        { fn := root, label := offset, pos := 0, env := targetEnv }
        memory context base bump limit regionBytes slots lists [] sourceLookup activation
        (by simpa only [List.append_nil] using heap)
      rw [erased, hretNone] at body
      have hinit : Lir.State.initial (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll)
          words memory context = some { mem := memory, ctx := context, stack := [callee] } := by
        simp only [Lir.State.initial]
        rw [show (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll).main = root from rfl, entered]
        rfl
      have sourceArity : logical.length = sourceFunction.params.length := den.length.symm.trans arity
      refine ⟨_, hinit, ?_⟩
      rw [Fir.run_eq, Fir.evalCall_of F (clock + 1) sourceLookup, Fir.callFun, ite_eq_left sourceArity]
      simp only [Sem.later]
      exact ArrResultAt.weaken (fun h => by cases h) (fun h => by cases h) (fun _ h => False.elim h)
        (ArrResultAt.prefix (originMem₀ := some memory) trace
          (Own.Plain.ReachablePreserved.refl H external)
          Own.Plain.PrivPreserved.refl
          (HeapHistory.refl _ _) (LiveBack.refl H)
          ⟨memory, rfl, arrKindsPreserved_refl H addresses memory⟩ (by omega) body)
        (.inl rfl) (.inl rfl)

private theorem result_refines_refl {α : Type} (r : Sem.Result α) : Sem.Result.Refines Eq r r := by
  cases r with
  | ok _ => exact .ok rfl
  | trap => exact .trap
  | timeout => exact .timeout
  | resource _ => exact .resource _
  | stuck => exact .stuck

/-- Full simulation from `arrSourceStage` (with `PtrEq` entry guards) to
`{ lowered.runtime.program with main := root }`
(composing pruning, source critical-edge split, `ArrayInline.inlineProgram_sim_clock`,
`FastDecArr.install_sim_clock`, and final critical-edge split). -/
theorem arr_inlined_eval_sim {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (hca : ArrayNative.consumeAll P (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) = .ok pairs)
    (hfn : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (root : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word) :
    Sem.Sim Eq (ArrayInline.arrLoweredClock lowered.runtime.program)
      (fun clock => Lir.eval (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll)
        clock words memory context)
      (fun clock => Lir.eval { lowered.runtime.program with main := root }
        clock words memory context) := by
  have hlen : (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs).length =
      (layoutOf P).sourceCount := by
    rw [PtrEq.instrumentFuncs_length]
    simpa [layoutOf] using (functionsRaw_spec hfn).1
  let raw := rawPublicArrProgram (layoutOf P)
    (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs) root ll
  let inl := ArrayInline.inlineProgram (layoutOf P) raw
  let inst := ArrayInline.finishProgram (layoutOf P) raw
  have hrt : ArrayInline.ArrRuntimeFuncs (layoutOf P) raw :=
    rawPublicArrProgram_arrRuntimeFuncs hlen root ll
  have hrtReuse : ArrayInline.ArrReuseRuntimeFuncs (layoutOf P) raw :=
    rawPublicArrProgram_arrReuseRuntimeFuncs hlen root ll
  have hdecGe : (layoutOf P).sourceCount ≤ (layoutOf P).decProc := by
    simp only [Layout.decProc, Layout.incProc]; omega
  have hdecInl : inl.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr := by
    rw [ArrayInline.inlineProgram_get_ge (layoutOf P) raw hdecGe]
    exact hrt.decProc
  have hsplitEq : { lowered.runtime.program with main := root } = inst.splitCriticalEdges :=
    arr_inlined_program_eq accepted hca hfn root
  have hleInst : ∀ n, Lir.fuelFor inst n ≤ Lir.fuelFor lowered.runtime.program n := fun n => by
    have h1 := Inline.fuelFor_le_split inst n
    have hsame : Lir.fuelFor inst.splitCriticalEdges n = Lir.fuelFor lowered.runtime.program n := by
      rw [← hsplitEq]; rfl
    omega
  have hle : ∀ n, Lir.fuelFor inl n ≤ Lir.fuelFor lowered.runtime.program n := fun n =>
    Nat.le_trans (FastDecArr.fuelFor_le_install hdecInl n) (hleInst n)
  have hmono : ∀ {a b}, a ≤ b → Lir.fuelFor lowered.runtime.program a ≤ Lir.fuelFor lowered.runtime.program b :=
    fun hab => by unfold Lir.fuelFor; exact Nat.mul_le_mul_right _ (by omega)
  have hfuel : ∀ k, ArrayInline.arrInlineClock inl k ≤ ArrayInline.arrInlineClock lowered.runtime.program k := by
    intro k
    unfold ArrayInline.arrInlineClock
    dsimp only
    have h0 := hle k
    have hk1 : k + 4 * Lir.fuelFor inl k ≤ k + 4 * Lir.fuelFor lowered.runtime.program k := by omega
    have h1 := Nat.le_trans (hle (k + 4 * Lir.fuelFor inl k)) (hmono hk1)
    omega
  have hsimInl := ArrayInline.inlineProgram_sim_clock hrt hrtReuse words memory context hfuel
  have hsimInst : Sem.Sim Eq (fun k => k + 3 * Lir.fuelFor lowered.runtime.program k)
      (fun clock => Lir.eval inl clock words memory context)
      (fun clock => Lir.eval inst clock words memory context) :=
    FastDecArr.install_sim_clock hdecInl words memory context (fun k => by
      have := hleInst k
      change k + 3 * Lir.fuelFor inst k ≤ k + 3 * Lir.fuelFor lowered.runtime.program k
      omega)
  obtain ⟨origNative, native, _, _⟩ := arrayPublic_lower_parts accepted
  obtain ⟨_, _, _, hchecked, _⟩ := arrayInline_lowerNative_parts native
  have hloop : ∀ f e, f < P.base.size → PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
      e.hasSelfTail = true → PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true :=
    fun _ _ hf he hst => arr_ptrEq_isLoopEntry hchecked hca hfn hf he hst
  have hsim1 : Sem.Sim Eq id
      (fun clock => Lir.eval (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll)
        clock words memory context)
      (fun clock => Lir.eval raw clock words memory context) := {
    forward := fun k _ => by
      by_cases hst : Lir.eval (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll) k words memory context = .stuck
      · exact ⟨k, by rw [hst]; exact .stuck⟩
      · exact ⟨k, by rw [arr_raw_eval_transfer (borrows := borrows) hfn hloop root words memory context k hst]; exact result_refines_refl _⟩
    timeout := fun k hto => by
      have hst : Lir.eval (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll) k words memory context ≠ .stuck := by
        intro h; cases h.symm.trans hto
      exact .inl ((arr_raw_eval_transfer (borrows := borrows) hfn hloop root words memory context k hst).trans hto) }
  have hsim2 : Sem.Sim Eq id
      (fun clock => Lir.eval inst clock words memory context)
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory context) := {
    forward := fun k _ => by
      by_cases hst : Lir.eval inst k words memory context = .stuck
      · exact ⟨k, by rw [hst]; exact .stuck⟩
      · have htr := program_eval_transfer (hsplitEq ▸ Public.Spec.program_split inst) k words memory context hst
        exact ⟨k, by rw [htr]; exact result_refines_refl _⟩
    timeout := fun k hto => by
      have hst : Lir.eval inst k words memory context ≠ .stuck := by
        intro h; cases h.symm.trans hto
      exact .inl ((program_eval_transfer (hsplitEq ▸ Public.Spec.program_split inst) k words memory context hst).trans hto) }
  have hcomp12 := Sem.Sim.comp (Lir.eval_mono inl words memory context) hsim1 hsimInl
  have hcomp123 := Sem.Sim.comp (Lir.eval_mono inst words memory context) hcomp12 hsimInst
  have hcomp := Sem.Sim.comp (Lir.eval_mono { lowered.runtime.program with main := root } words memory context) hcomp123 hsim2
  exact hcomp.mono (by rintro _ _ ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩; rfl)


/-- **End-to-end FIR → `ArrayPublic.lower` LIR simulation** at any root with the boxed entry
interface (`ArrBoxedEntry`; every export has it), retaining the complete physical `ArrReturned`
witness (heap, denotation, balanced unified allocator), covering all 12/12 `Src.ArrOp`s
(including boxed `ofList` and `toList`). -/
theorem arr_public_entry_eval_sim_boxed
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (entry : ArrBoxedEntry F uniqs root sourceFunction)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (allBoxed : ∀ value ∈ values, RawW.AllBoxed (arrRepModel H addresses memory) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : ArrHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let raw := arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll
    Sem.Sim (ArrReturnedOutput P pairs raw H addresses external context base limit regionBytes)
      (arrPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory context) :=
  (Sem.Sim.comp (Lir.eval_mono _ words memory context)
    (arr_entry_eval_sim_boxed admission entry sourceLookup den balance hbrw huniq represented compatible allBoxed arity heap)
    (arr_inlined_eval_sim accepted admission.consuming admission.lowering root words memory context)).mono
    (by rintro _ _ ⟨_, hret, rfl⟩; exact hret)

/-- **End-to-end FIR → `ArrayPublic.lower` LIR simulation** at any exported root, retaining the
complete physical `ArrReturned` witness (heap, denotation, balanced unified allocator), covering
all 12/12 `Src.ArrOp`s (including boxed `ofList` and `toList`). -/
theorem arr_public_entry_eval_sim
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (allBoxed : ∀ value ∈ values, RawW.AllBoxed (arrRepModel H addresses memory) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : ArrHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let raw := arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll
    Sem.Sim (ArrReturnedOutput P pairs raw H addresses external context base limit regionBytes)
      (arrPtrEqEntryClock F regionBytes lowered.runtime.program)
      (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory context) :=
  arr_public_entry_eval_sim_boxed admission accepted
    (ArrBoxedEntry.of_export admission exported sourceLookup) sourceLookup den balance hbrw huniq
    represented compatible allBoxed arity heap

/-- Behavioral refinement corollary (`Sem.Behaviour.Refines`) for `ArrayPublic.lower`. -/
theorem arr_public_entry_eval_refines
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (allBoxed : ∀ value ∈ values, RawW.AllBoxed (arrRepModel H addresses memory) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : ArrHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let raw := arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll
    Sem.Behaviour.Refines
      (ArrReturnedOutput P pairs raw H addresses external context base limit regionBytes)
      (Sem.behaviour (fun clock => Fir.run F clock root logical))
      (Sem.behaviour (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory context)) :=
  Sem.Sim.refines (Fir.run_mono F root logical) (Lir.eval_mono _ words memory context)
    (arr_public_entry_eval_sim admission accepted exported sourceLookup den balance hbrw huniq represented compatible allBoxed arity heap)

/-- **Full end-to-end FIR → x86-64 object soundness** on the certified RC array route: composes
`arr_public_entry_eval_sim` with `Backend.call_sim_export` into `X86.ObjectEval.call`. -/
theorem arr_object_call_sound
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (allBoxed : ∀ value ∈ values, RawW.AllBoxed (arrRepModel H addresses memory) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : ArrHeapState P pairs H addresses memory external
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
    (hout : art.encoded.text.size ≤ (retAddr - baseAddr).toNat) :
    let raw := arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll
    Sem.Sim
      (fun lv objOut => ∃ lirOut,
        ArrReturnedOutput P pairs raw H addresses external context base limit regionBytes lv lirOut ∧
        X86.ObjectEval.Lifted Backend.StackFinal lirOut objOut)
      (fun k => arrPtrEqEntryClock F regionBytes lowered.runtime.program
        ((art.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun clock => Fir.run F clock root logical)
      (X86.ObjectEval.call art.object sym baseAddr core₀ flags) := by
  have hfront := arr_public_entry_eval_sim admission accepted exported sourceLookup den balance hbrw huniq
    represented compatible allBoxed arity heap
  have hback := Backend.call_sim_export hs hv he hapart hf hconv words memory context core₀
    baseAddr retAddr flags inv hout
  exact Sem.Sim.comp (X86.ObjectEval.call_mono art.object sym baseAddr core₀ flags) hfront hback

end EntrySim

end IxCC.Cfg.Rc.Proof.Array

namespace IxCC.Cfg.Rc.ArrayInline

/-- Alias exporting `arr_public_entry_eval_sim` under `IxCC.Cfg.Rc.ArrayInline` for
`ArrayInline.lowerPublic` (`= ArrayPublic.lower`). -/
abbrev arr_inlined_entry_eval_sim := @IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim

/-- Alias exporting `arr_object_call_sound` under `IxCC.Cfg.Rc.ArrayInline` for
`ArrayInline.lowerPublic` (`= ArrayPublic.lower`). -/
abbrev arr_inlined_object_call_sound := @IxCC.Cfg.Rc.Proof.Array.arr_object_call_sound

end IxCC.Cfg.Rc.ArrayInline

namespace IxCC.Cfg.Rc.ArrayInline

abbrev arr_inlined_eval_sim := @IxCC.Cfg.Rc.Proof.Array.arr_inlined_eval_sim

end IxCC.Cfg.Rc.ArrayInline
