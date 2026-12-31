import IxCC.Cfg.Rc.Proof.Array.CellsLibraryRowsA
import IxCC.Cfg.Rc.Proof.Array.CellsRcResult
import IxCC.Cfg.Rc.Proof.Array.CellsRcResetResult
import IxCC.Cfg.Rc.Proof.Array.CellsRcReuseResult
import IxCC.Cfg.Rc.Proof.Array.CellsRcSlot
import IxCC.Cfg.Rc.Proof.Array.CellsRcUniqResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlJumpResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlCaseResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlTailResult

/-! # RC and control rows of the library simulation (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The remaining rows of the `LibPhysicalCode` induction over `LibActivation`:
* Join declaration: `LibActivation.declare`, `lib_declare_result`;
* Reference counting and reuse: `lib_inc_result`, `lib_dec_result`, `lib_dropSlot_result`,
  `lib_reset_result`, `lib_reuse_result`, `lib_ensureUnique_result`;
* Control terminators: `lib_trap_result`, `lib_ret_result`, `lib_jump_result`, `lib_case_result`,
  `lib_tail_result`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## `LibStopped` return transfer and `LibActivation` helpers -/

private theorem libTablesOf_varWidth (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow) (f x : Nat) :
    (libTablesOf F P pairs slow).varWidth f x = (cellsL F P).varWidth f x :=
  cellsTablesOf_varWidth F P pairs slow f x

/-- `RetAt` is invariant under `LibStopped` (`libStopBlock` only rewrites `fail .natOverflow`). -/
theorem RetAt.libStopped_iff {lp' lp : Lir.Program} {lib : Nat → Bool}
    (h : LibStopped lp' lp lib) {fr : Lir.Frame} {w : Lir.Word} :
    Rt.Proof.RetAt lp' fr w ↔ Rt.Proof.RetAt lp fr w := by
  constructor
  · intro hret
    obtain ⟨hdsts, F, lb, la, hF, hlb, hpos, hterm, hla⟩ := hret
    have hfunc := h.funcs fr.fn
    rw [hF, Option.map_some] at hfunc
    cases hlib : lib fr.fn with
    | false =>
      simp only [hlib, Bool.false_eq_true, ↓reduceIte] at hfunc
      exact ⟨hdsts, F, lb, la, hfunc, hlb, hpos, hterm, hla⟩
    | true =>
      simp only [hlib, ↓reduceIte] at hfunc
      have hlbEq : libStopBlock lb = lb := by
        cases lb with
        | mk ps bd tm cl =>
          simp only at hterm
          rw [hterm]
          rfl
      have hlb' : (libStopFunc F).blocks[fr.label]? = some lb := by
        simp [libStopFunc, hlb, hlbEq]
      exact ⟨hdsts, libStopFunc F, lb, la, hfunc, hlb', hpos, hterm, hla⟩
  · intro hret
    obtain ⟨hdsts, F, lb, la, hF, hlb, hpos, hterm, hla⟩ := hret
    have hfunc := h.funcs fr.fn
    rw [hF] at hfunc
    cases hF' : lp'.funcs[fr.fn]? with
    | none => simp [hF'] at hfunc
    | some F' =>
      rw [hF', Option.map_some] at hfunc
      cases hlib : lib fr.fn with
      | false =>
        simp only [hlib, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfunc
        subst hfunc
        exact ⟨hdsts, F, lb, la, hF', hlb, hpos, hterm, hla⟩
      | true =>
        simp only [hlib, ↓reduceIte, Option.some.injEq] at hfunc
        subst hfunc
        simp only [libStopFunc, Array.getElem?_map] at hlb
        cases hlb' : F'.blocks[fr.label]? with
        | none => simp [hlb'] at hlb
        | some lb' =>
          rw [hlb', Option.map_some, Option.some.injEq] at hlb
          have hlbEq : lb' = lb := by
            unfold libStopBlock at hlb
            split at hlb
            · rw [← hlb] at hterm; cases hterm
            · exact hlb
          subst hlbEq
          exact ⟨hdsts, F', lb', la, hF', hlb', hpos, hterm, hla⟩

/-- The block's end after a consumed non-primitive binding in a library function is not fused. -/
theorem LibConsumedCursor.last_notFusable {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {lp' : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    {fd : Cfg.Fun} (lookup : (consumed P pairs).fun? source.fn = some fd)
    (cursor : LibConsumedCursor F P pairs slow lp' source target uniqSets)
    {i : Cfg.Instr} (head : source.rest = [i]) {d : Nat} {rhs : Own.Rhs}
    (hc : ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn i uniqSets true true =
      .ok (.bind d rhs))
    (hnp : ∀ op as, rhs ≠ .fir (.prim op as)) :
    ∀ block, fd.blocks[source.blk]? = some block →
      fusable (libTablesOf F P pairs slow).base (useCounts fd) block = none := by
  obtain ⟨rest, hmap, cur⟩ := cursor
  rw [head] at hmap
  obtain ⟨b, r', hb, hr', rfl⟩ := rcMapM_cons_ok hmap
  rw [hc] at hb; cases hb
  have hnil : r' = [] := by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hr'
    exact hr'.symm
  subst hnil
  exact CellsCursor.last_notFusable (source := { source with rest := [.bind d rhs] }) lookup cur
    rfl hnp

private theorem libFrame_rest {source : Cfg.Frame} (h : source.rest = []) :
    { source with rest := [] } = source := by
  cases source; simp_all

/-- What the `ret` step reads of the returned operand in a library activation. -/
theorem LibActivation.ret_operand {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow}
    {lp' : Lir.Program} {H : Own.Heap true} {addresses : AddressMap}
    {memory : X86.Memory} {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {code : Own.Plain.Code} {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqSets : ArrayUniq.ProgramUniqSets}
    {uniqVars : Src.NatSet} {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool}
    {jDuns : Own.Plain.JDun}
    (facts : CellsFunFacts F bodies P pairs slow)
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins code bound function source target borrows uniqs
      retUniq priv rslots slotVals jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFunction)
    {b : Cfg.Block} (consumedBlock : function.blocks[source.blk]? = some b) {arg : Fir.Arg}
    (hb : b.term = .ret arg) (nativeRange : source.fn < P.base.size) {value : Own.RVal}
    {logical : Fir.Val} (frameValue : Own.evalArg source.env arg = some value)
    (den : Own.Proof.Den H value logical) (sourceValue : Fir.Arg.eval sourceEnv arg = some logical)
    (retValOk : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn source.fn).ret logical) :
    ArrValueCtorOk (arrTablesOf P pairs) value ∧
      ((cellsW F P).ret source.fn = true → NatCells.WordLits.IsWord value) ∧
      ArgFit (libTablesOf F P pairs slow) source.fn
        ((libTablesOf F P pairs slow).retWidth source.fn) arg value := by
  have blockMem : b ∈ function.blocks := List.mem_of_getElem? consumedBlock
  have argLive : Rt.Proof.LiveArg
      (Rt.Proof.Fused (libTablesOf F P pairs slow).base function) arg :=
    fused_term_live consumedBlock (args := [arg]) (fun x member => by
      simp only [Rt.Proof.otherUses, List.mem_append]
      exact .inr (by simpa [hb, Cfg.Check.termVars] using Rt.Proof.argVars_of_mem member))
      arg (by simp)
  have compatible : ArrValueCtorOk (arrTablesOf P pairs) value := by
    cases arg with
    | var y => exact before.frame.compatible y value frameValue (argLive y rfl)
    | lit _ | erased =>
      simp only [Own.evalArg, Option.some.injEq] at frameValue; subst frameValue; trivial
  have wordRet : (cellsW F P).ret source.fn = true → NatCells.WordLits.IsWord value :=
    fun hw => NatCells.WordLits.wordArg_word before.frame.env.wl
      ((facts.funOk source.fn function nativeRange before.frame.lookup).ret _ blockMem arg hb hw)
      frameValue
  exact ⟨compatible, wordRet, cells_ret_fit facts hb
    (facts.boxTerm source.fn function sourceFunction nativeRange before.frame.lookup sourceLookup _
      blockMem) nativeRange den before.shape.envOk sourceValue retValOk wordRet⟩

/-! ## Reference-counting and reuse rows -/

section LibRc
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp' lp : Lir.Program} {clock : Nat}

/-- Release of a tagged register `x` inside a library function on `lp'`. -/
theorem lib_release_step
    (prog : LibProgramOk F P pairs slow lp' lp)
    {U : ArrayUniq.ProgramUniqSets} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : (consumed P pairs).fun? source.fn = some fd)
    (cursor : CellsCursor (libTablesOf F P pairs slow) (consumed P pairs) lp' source target)
    {d x : Nat} {out : Cfg.Instr} {tail : List Cfg.Instr} (head : source.rest = out :: tail)
    (hform : ((cellsL F P).varWidth source.fn x = none ∧
        ArrayNative.isImmShape P (cellsL F P).cert (((cellsL F P).cert.fn source.fn).var x) = false ∧
        ArrayNative.staticDrop (cellsL F P) U source.fn x = false ∧
        out = marker P.base.size d (.dec x)) ∨
      ((cellsL F P).varWidth source.fn x = none ∧
        ArrayNative.isImmShape P (cellsL F P).cert (((cellsL F P).cert.fn source.fn).var x) = false ∧
        ArrayNative.staticDrop (cellsL F P) U source.fn x = true ∧
        out = .bind d (.fir (.call (ArrayNative.freeLeafId (layoutOf P)) [.var x]))))
    (dummy : (libTablesOf F P pairs slow).varWidth source.fn d = none)
    {H : Own.Heap true} {value : Own.RVal} (frameLookup : source.env.get? x = some value)
    (hleaf : ArrayNative.staticDrop (cellsL F P) U source.fn x = true →
      ∀ l, value = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
        ∀ kk, Own.Rc.refsIn kk body.fields = 0)
    (absent : source.env.get? d = none)
    {addresses : AddressMap} {mem : X86.Memory} {ext : Nat → Nat} {ctx base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem (fun l => ext l + Own.Rc.refsIn l [value]) ctx
      base bump limit slots lists)
    {bound : Nat}
    (env : CellsEnvRel (libTablesOf F P pairs slow) (cellsW F P) fd addresses bound source
      target.env)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    ∃ (H₂ : Own.Heap true) (mem' : X86.Memory) (slots' : List Slot)
      (lists' : Nat → List Lir.Word) (cost : Nat) (afterF : Lir.Frame),
      afterF.dsts = [] ∧ Own.Rc.dropAll H [value] = some H₂ ∧
      UnifiedAllocatorReady H₂ addresses mem' ext ctx base bump limit slots' lists' ∧
      ArrKindsPreserved H H₂ addresses addresses mem mem' ∧ LiveBack H H₂ ∧
      Sem.Star (Lir.semStep lp') { mem := mem, ctx := ctx, stack := target :: callers }
        cost { mem := mem', ctx := ctx, stack := afterF :: callers } ∧
      CellsCursor (libTablesOf F P pairs slow) (consumed P pairs) lp'
        { source with rest := tail } afterF ∧
      CellsEnvRel (libTablesOf F P pairs slow) (cellsW F P) fd addresses bound
        { source with rest := tail } afterF.env := by
  have tagged : (libTablesOf F P pairs slow).varWidth source.fn x = none := by
    rw [libTablesOf_varWidth]; rcases hform with ⟨hw, _⟩ | ⟨hw, _⟩ <;> exact hw
  rcases hform with ⟨_, _, _, rfl⟩ | ⟨_, _, hsd, rfl⟩
  · exact cells_dec_step (d := d) (x := x) (g := P.base.size + 1)
      (tail := tail) lookup cursor head (cellsTablesOf_dec_abi F P pairs slow).1
      (cellsTablesOf_dec_abi F P pairs slow).2 tagged dummy prog.runtime.decWrap
      prog.runtime.decProc frameLookup (fun h => by rcases h with h | h <;> cases h)
      absent ready env running callers
  · exact cells_free_step lookup cursor head
      (cellsTablesOf_freeLeaf_abi F P pairs slow).1 (cellsTablesOf_freeLeaf_abi F P pairs slow).2
      tagged dummy prog.freeLeaf frameLookup (fun h => by rcases h with h | h <;> cases h)
      (hleaf hsd) absent ready env running callers

/-- **`inc x n; k`** inside a library function. -/
theorem lib_inc_result (facts : CellsFunFacts F bodies P pairs slow)
    (x : Fir.Var) (n : Nat)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp) (sourceJoins : List Fir.JEntry)
    (k : Own.Plain.Code)
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.act (.inc x n) k) borrows bodies
      uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hinc, typed⟩ := Own.Plain.checkCode_inc before.typed
  obtain ⟨value, H', owned', rfl, ownLookup, permission, ownAction, state, -, hreach, refs,
    hpriv⟩ := Own.Plain.inc_step_refs before.owned hinc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have frameLookup : source.env.get? x = some value := sub x value ownLookup
  have hbnd : Own.Plain.EnvBounded H.size ownedEnv := fun z v hz =>
    before.frame.bounded z v (sub z v hz)
  have layout : At F P source ownedEnv ownedJoins (Own.Plain.actionPrefix [.inc x 1] k) rslots :=
    before.layout
  have words0 : FusedWords addresses (fun _ => True) (funcFirst bodies source.fn sourceFunction)
      source.env target.env :=
    { dom := before.frame.env.words.dom, word := fun _ hD => (hD trivial).elim }
  obtain ⟨first, tail, head, after, hfirst, absent⟩ :=
    cells_prefix_marker adm.scopedProgram layout sourceLookup words0
  have hsingle : Own.Plain.evalActions ownedEnv H [.inc x 1] = .ok H' := by
    simp [Own.Plain.evalActions, ownAction, Sem.Result.bind]
  have hsize : H'.size = H.size := actions_size hsingle
  have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (value :: (roots ++ slotVals)) := by
    intro l; have h1 := refs l; simp only [refsIn_append, refsIn] at h1 ⊢; omega
  have hdummy : (libTablesOf F P pairs slow).varWidth source.fn first = none := by
    rw [libTablesOf_varWidth]; exact adm.dummyTagged _ _ _ sourceLookup hfirst
  have hcons := before.frame.cursor
  obtain ⟨rest, hmap, cursor⟩ := hcons
  rw [head] at hmap
  obtain ⟨out, rest', hout, hrest', rfl⟩ := rcMapM_cons_ok hmap
  have nf : tail = [] → ∀ block, function.blocks[source.blk]? = some block →
      fusable (libTablesOf F P pairs slow).base (useCounts function) block = none := by
    intro ht
    rcases cellsConsume_inc hout with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact LibConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
    · exact LibConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
  rcases cellsConsume_inc hout with ⟨hw, _, rfl⟩ | ⟨hw, rfl⟩
  · have tagged : (libTablesOf F P pairs slow).varWidth source.fn x = none := by
      rw [libTablesOf_varWidth]; exact hw
    rcases cells_inc_step (W := cellsW F P)
        (source := { source with rest := marker P.base.size first (.inc x 1) :: rest' })
        before.frame.lookup cursor rfl
        (cellsTablesOf_inc_abi F P pairs slow).1 (cellsTablesOf_inc_abi F P pairs slow).2 tagged
        hdummy prog.runtime.incWrap prog.runtime.incProc frameLookup (fun h => nomatch h)
        permission (absent first (Nat.le_refl _)) heap.arr.ready
        (before.frame.env.withRest _) before.running callers with
      ⟨H₂, mem', cost, afterF, hrun, hincH, ready', kinds, hlb, trace, cursor', env'⟩ |
        failed
    · have heq : H' = H₂ := by
        simp only [Own.Plain.evalAction, ownLookup, hincH, Sem.Result.ofOption,
          Sem.Result.ok.injEq] at ownAction
        exact ownAction.symm
      subst heq
      have heap' : CellsHeapState P pairs H' addresses mem' external (owned' ++ slotVals) context
          base bump limit regionBytes slots lists :=
        CellsHeapState.of_heap heap
          (ready'.congr_external (funext fun l => by
            have h1 := refsAll l
            simp only [holdRoots, refsIn] at h1 ⊢; omega))
          kinds (actions_heapOk heap.arr.ordered hsingle)
          (heap.arr.compatible.changeCount hincH) (ArrBodiesBack.of_liveBack hlb hsize)
      have shape' := CellsShapeState.keep (code' := k) (Γ' := Γ') before.shape rfl heap.arr.ready
        heap.arr.ordered kinds hlb hbnd (rcCtx_inc_avail_sub hinc)
        (fun z v ha hz => by
          obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
          have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
          exact ⟨w', hdw⟩)
      have frame' : LibFrameState F P pairs slow lp' addresses H'
          (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
          (arrUniqSetsOf F bodies borrows uniqs true) :=
        { lookup := before.frame.lookup
          cursor := ⟨rest', hrest', cursor'⟩
          env := env'.withRest tail
          bounded := by rw [hsize]; exact before.frame.bounded
          compatible := before.frame.compatible
          fused := fun block hb init c a a' hf hr => by
            rw [nf hr block hb] at hf; cases hf
          tested := fun block hb init c a a' hf _ _ hr => by
            rw [nf hr block hb] at hf; cases hf }
      have activation : LibActivation F P pairs slow lp' H' addresses mem' external live Γ' Δ
          sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
          borrows uniqs retUniq priv rslots slotVals jUniqs
          (arrUniqSetsOf F bodies borrows uniqs true)
          (uniqVars.erase x) (!Own.Plain.mapHasEnsureUnique bodies)
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns :=
        { owned := state
          typed := typed
          layout := after
          frame := frame'
          shape := shape'
          scope := before.scope
          running := hrun
          noToList := before.noToList
          joinsNoToList := before.joinsNoToList
          uok := before.uok.inc hinc
          uniqSetsOk := before.uniqSetsOk
          joinsUniqOk := before.joinsUniqOk
          uniqDecsOk := before.uniqDecsOk
          joinsDecsOk := before.joinsDecsOk
          projNotIn := before.projNotIn.of_inc hinc
          slotsNonArr := before.slotsNonArr.of_liveBack_owned before.owned hlb
            (fun s hs => by rw [rset_inc hinc] at hs; exact hs)
          inLib := before.inLib
          primOk := before.primOk
          joinsPrimOk := before.joinsPrimOk }
      exact CellsResultAt.prefix (Star.libStopped prog.libStopped trace) hreach hpriv
        ⟨by omega, fun _ _ => rfl⟩ hlb kinds (Nat.le_add_right _ _)
        (next H' addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
          (uniqVars.erase x) live Γ' Δ sourceEnv ownedEnv owned' lex ownedJoins sourceFunction
          function { source with rest := tail } afterF mem' context base bump limit regionBytes
          slots lists callers sourceLookup activation heap')
    · exact CellsResultAt.of_failsHeap (FailsHeap.libStopped prog.libStopped failed)
  · have hnoLoc : ∀ l, value ≠ .loc l := by
      rcases hw with hw | himm
      · obtain ⟨sw, hsw⟩ := Option.isSome_iff_exists.mp hw
        have hraw : (libTablesOf F P pairs slow).varWidth source.fn x = some sw := by
          rw [libTablesOf_varWidth]; exact hsw
        obtain ⟨_, _, hrv⟩ := before.frame.env.raws.word frameLookup hraw
        obtain ⟨nv, rfl, _, _⟩ := RawW.RawValW.lit hrv
        intro l h; cases h
      · have hav : Γ.avail x = true := by
          unfold Own.Plain.Ctx.inc at hinc
          split at hinc
          · cases hinc
          · split at hinc
            · rename_i hi; simp [Own.Plain.Ctx.avail_eq, hi]
            · split at hinc
              · rename_i hp; simp [Own.Plain.Ctx.avail_eq, hp]
              · split at hinc
                · rename_i hp; simp [Own.Plain.Ctx.avail_eq, hp]
                · split at hinc
                  · rename_i hb; simp [Own.Plain.Ctx.avail_eq, hb]
                  · split at hinc <;> cases hinc
        obtain ⟨v', w', hv', hfw', hden'⟩ := before.owned.den x hav
        have hveq : v' = value := Option.some.inj (hv'.symm.trans ownLookup)
        subst hveq
        exact isImmShape_no_loc himm hden' (before.shape.envOk x w' hfw') heap.arr.compatible
    have hH : H' = H := by
      cases hv : value with
      | loc l => exact absurd hv (hnoLoc l)
      | lit _ | ctor0 _ | erased =>
        simp only [Own.Plain.evalAction, ownLookup, hv, Own.Rc.inc, Own.Rc.changeCount,
          Sem.Result.ofOption, Sem.Result.ok.injEq] at ownAction
        exact ownAction.symm
    subst H'
    have hlt : source.fn < P.base.size := by
      rw [generate_size (checkScopedProgramN_generate adm.scopedProgram)]
      exact checkScopedProgramN_dense adm.scopedProgram sourceLookup
    have hsupply := facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup
    have hreal : first < supOf function := CellsCursor.bind_lt_supOf
      (source := { source with rest := .bind first (.fir (.arg (.lit (.nat 0)))) :: rest' })
      before.frame.lookup cursor rfl
    have envSup : CellsEnvRel (libTablesOf F P pairs slow) (cellsW F P) function addresses
        (supOf function) { source with rest := .bind first (.fir (.arg (.lit (.nat 0)))) :: rest' }
        target.env :=
      { words := { dom := fun h => Nat.lt_of_lt_of_le (before.frame.env.words.dom h) hsupply
                   word := before.frame.env.words.word }
        raws := before.frame.env.raws
        imm := before.frame.env.imm
        wl := before.frame.env.wl }
    have hbal : Own.Rc.Balance H external (roots ++ slotVals) :=
      (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
        (balance_of_ready heap.arr.ready)
    obtain ⟨-, stepped | failed⟩ := CellsCursor.step_arg
      (source := { source with rest := .bind first (.fir (.arg (.lit (.nat 0)))) :: rest' })
      before.frame.lookup cursor rfl
      (facts.funOk source.fn function hlt before.frame.lookup)
      (facts.defs source.fn function hlt before.frame.lookup)
      (facts.immT source.fn function before.frame.lookup)
      envSup (Nat.le_refl _) hreal (H' := H) (v := .lit (.nat 0)) rfl
      (by rw [hdummy]; intro _ h; cases h) (heap.slowHeap hbal) callers
    · obtain ⟨afterF, c, mem', bump', slots', lists', w, hrun, trace, cursor', -, slowStep,
        -, -, hkeep, -, -⟩ := stepped
      have hsame : Own.Rc.holdRoots external (roots ++ slotVals) =
          Own.Rc.holdRoots external (owned' ++ slotVals) := funext fun l => by
        have h1 := refsAll l
        have hrv0 : refsIn l [value] = 0 := by
          cases hv : value with
          | loc l' => exact absurd hv (hnoLoc l')
          | lit _ | ctor0 _ | erased => simp [refsIn]
        simp only [holdRoots, refsIn, refsIn_append] at h1 hrv0 ⊢; omega
      have heap' : CellsHeapState P pairs H addresses mem' external (owned' ++ slotVals) context
          base bump' limit regionBytes slots' lists' :=
        (CellsHeapState.of_slowHeap slowStep.inv).1.congr_roots hsame
      have shape' := CellsShapeState.keep (code' := k) (Γ' := Γ') before.shape rfl heap.arr.ready
        heap.arr.ordered slowStep.kinds (LiveBack.refl H) hbnd (rcCtx_inc_avail_sub hinc)
        (fun z v ha hz => by
          obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
          have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
          exact ⟨w', hdw⟩)
      have env' : CellsEnvRel (libTablesOf F P pairs slow) (cellsW F P) function addresses
          (funcFirst bodies source.fn sourceFunction) { source with rest := tail } afterF.env :=
        ((before.frame.env.of_keep fun y hy =>
            hkeep y (Nat.lt_of_lt_of_le hy hsupply)
              (Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hfirst))).mono
          (fun _ _ _ => rfl)).withRest tail
      have frame' : LibFrameState F P pairs slow lp' addresses H
          (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
          (arrUniqSetsOf F bodies borrows uniqs true) :=
        { lookup := before.frame.lookup
          cursor := ⟨rest', hrest', cursor'.withEnvs source.env afterF.env afterF.dsts⟩
          env := env'
          bounded := before.frame.bounded
          compatible := before.frame.compatible
          fused := fun block hb init c a a' hf hr => by
            rw [nf hr block hb] at hf; cases hf
          tested := fun block hb init c a a' hf _ _ hr => by
            rw [nf hr block hb] at hf; cases hf }
      have activation : LibActivation F P pairs slow lp' H addresses mem' external live Γ' Δ
          sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
          borrows uniqs retUniq priv rslots slotVals jUniqs
          (arrUniqSetsOf F bodies borrows uniqs true)
          (uniqVars.erase x) (!Own.Plain.mapHasEnsureUnique bodies)
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns :=
        { owned := state
          typed := typed
          layout := after
          frame := frame'
          shape := shape'
          scope := before.scope
          running := hrun
          noToList := before.noToList
          joinsNoToList := before.joinsNoToList
          uok := before.uok.inc hinc
          uniqSetsOk := before.uniqSetsOk
          joinsUniqOk := before.joinsUniqOk
          uniqDecsOk := before.uniqDecsOk
          joinsDecsOk := before.joinsDecsOk
          projNotIn := before.projNotIn.of_inc hinc
          slotsNonArr := before.slotsNonArr.of_liveBack_owned before.owned (LiveBack.refl H)
            (fun s hs => by rw [rset_inc hinc] at hs; exact hs)
          inLib := before.inLib
          primOk := before.primOk
          joinsPrimOk := before.joinsPrimOk }
      exact CellsResultAt.prefix
        (Star.libStopped prog.libStopped (by rw [arr_state_eq before.running]; exact trace))
        hreach hpriv ⟨Nat.le_refl _, fun _ _ => rfl⟩ (LiveBack.refl H) slowStep.kinds
        (Nat.le_add_right _ _)
        (by
          rw [← arr_state_eq hrun]
          exact next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
            (uniqVars.erase x) live Γ' Δ sourceEnv ownedEnv owned' lex ownedJoins sourceFunction
            function { source with rest := tail } afterF mem' context base bump' limit regionBytes
            slots' lists' callers sourceLookup activation heap')
    · exact CellsResultAt.of_failsHeap
        (FailsHeap.libStopped prog.libStopped (by rw [arr_state_eq before.running]; exact failed))

/-- **`dec x; k`** inside a library function. -/
theorem lib_dec_result (facts : CellsFunFacts F bodies P pairs slow)
    (x : Fir.Var)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp) (sourceJoins : List Fir.JEntry)
    (k : Own.Plain.Code)
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.act (.dec x) k) borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdec, typed⟩ := Own.Plain.checkCode_dec before.typed
  obtain ⟨value, H', owned', ownLookup, refs, ownAction, state, -, hreach, hpriv⟩ :=
    Own.Plain.dec_step_refs before.owned hdec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have frameLookup : source.env.get? x = some value := sub x value ownLookup
  have hbnd : Own.Plain.EnvBounded H.size ownedEnv := fun z v hz =>
    before.frame.bounded z v (sub z v hz)
  have layout : At F P source ownedEnv ownedJoins (Own.Plain.actionPrefix [.dec x] k) rslots :=
    before.layout
  have words0 : FusedWords addresses (fun _ => True) (funcFirst bodies source.fn sourceFunction)
      source.env target.env :=
    { dom := before.frame.env.words.dom, word := fun _ hD => (hD trivial).elim }
  obtain ⟨first, tail, head, after, hfirst, absent⟩ :=
    cells_prefix_marker adm.scopedProgram layout sourceLookup words0
  have hsingle : Own.Plain.evalActions ownedEnv H [.dec x] = .ok H' := by
    simp [Own.Plain.evalActions, ownAction, Sem.Result.bind]
  have hsize : H'.size = H.size := actions_size hsingle
  have hdummy : (libTablesOf F P pairs slow).varWidth source.fn first = none := by
    rw [libTablesOf_varWidth]; exact adm.dummyTagged _ _ _ sourceLookup hfirst
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => Own.Rc.holdRoots external (owned' ++ slotVals) l + refsIn l [value])
      context base bump limit slots lists := by
    refine heap.arr.ready.congr_external ?_
    funext l; have h1 := refs l; simp only [holdRoots, refsIn_append, refsIn] at h1 ⊢; omega
  have hcons := before.frame.cursor
  obtain ⟨rest, hmap, cursor⟩ := hcons
  rw [head] at hmap
  obtain ⟨out, rest', hout, hrest', rfl⟩ := rcMapM_cons_ok hmap
  have nf : tail = [] → ∀ block, function.blocks[source.blk]? = some block →
      fusable (libTablesOf F P pairs slow).base (useCounts function) block = none := by
    intro ht
    rcases cellsConsume_dec hout with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
    · exact LibConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
    · exact LibConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
    · exact LibConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
  have hden : ∀ z v, Γ'.avail z = true → ownedEnv.get? z = some v →
      ∃ w, Own.Proof.Den H' v w := fun z v ha hz => by
    obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
    have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
    exact ⟨w', hdw⟩
  rcases or_assoc.mpr (cellsConsume_dec hout) with hcounted | ⟨hw, rfl⟩
  · have hleaf : ArrayNative.staticDrop (cellsL F P) (arrUniqSetsOf F bodies borrows uniqs true)
        source.fn x = true → ∀ l, value = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
          ∀ kk, refsIn kk body.fields = 0 := by
      intro hsd l hl
      have hsd' := hsd
      simp only [ArrayNative.staticDrop, Bool.and_eq_true, Bool.not_eq_true'] at hsd'
      obtain ⟨⟨huniqDec, harr⟩, hnb⟩ := hsd'
      have hcls := DropUniq.isUniqDec_get? huniqDec
      rcases DropUniq.UniqDecsOkSome.classified before.uniqDecsOk before.uok hcls with
        himm | huniq
      · obtain ⟨v', hv', himmV⟩ := before.owned.immOk x himm
        have hvv : v' = value := Option.some.inj (hv'.symm.trans ownLookup)
        rw [hvv] at himmV
        exact absurd hl (himmV l)
      · obtain ⟨_, v', hv', hvu⟩ := before.owned.uniqOk x huniq
        have hvv : v' = .loc l :=
          Option.some.inj (hv'.symm.trans (ownLookup.trans (congrArg some hl)))
        rw [hvv] at hvu
        obtain ⟨b, hcb, _, _, _⟩ := hvu
        refine ⟨b, hcb, ?_⟩
        obtain ⟨Γ₁, ht, _⟩ := Own.Plain.Ctx.dec_ok hdec
        have hrep := before.shape.envRepOk x value (rcCtx_take_avail ht) ownLookup
        rw [hl] at hrep
        cases hs : ((cellsL F P).cert.fn source.fn).var x with
        | arr e len =>
          rw [hs] at hrep
          have hpk : (Raw.shapeElemKindToRt e.elemKind).isBoxed = false := by
            simpa [Raw.ArrLayout.arrKind, Raw.ArrLayout.shapeArrKind, hs] using hnb
          exact ValRepOk_packed_noRefs heap.arr.ready heap.arr.ordered hrep hpk l 1 b rfl hcb
        | _ => simp [ArrayUniq.isArrVar, ArrayUniq.isArrShape, hs] at harr
    obtain ⟨H₂, mem', slots', lists', cost, afterF, hrun, hdrop, ready', kinds,
      hlb, trace, cursor', env'⟩ :=
      lib_release_step (source := { source with rest := out :: rest' }) prog
        before.frame.lookup cursor rfl hcounted hdummy frameLookup hleaf
        (absent first (Nat.le_refl _)) hreadySplit
        (before.frame.env.withRest _) before.running callers
    have heq : H' = H₂ := by
      simp only [Own.Plain.evalAction, ownLookup, hdrop, Sem.Result.ofOption,
        Sem.Result.ok.injEq] at ownAction
      exact ownAction.symm
    subst heq
    have heap' : CellsHeapState P pairs H' addresses mem' external (owned' ++ slotVals) context
        base bump limit regionBytes slots' lists' :=
      CellsHeapState.of_heap heap ready' kinds
        (actions_heapOk heap.arr.ordered hsingle) (heap.arr.compatible.dropAll H [value] hdrop)
        (ArrBodiesBack.of_liveBack hlb hsize)
    have shape' := CellsShapeState.keep (code' := k) (Γ' := Γ') before.shape rfl heap.arr.ready
      heap.arr.ordered kinds hlb hbnd (rcCtx_dec_avail_sub before.owned.pre.epochs hdec) hden
    have frame' : LibFrameState F P pairs slow lp' addresses H'
        (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
        (arrUniqSetsOf F bodies borrows uniqs true) :=
      { lookup := before.frame.lookup
        cursor := ⟨rest', hrest', cursor'⟩
        env := env'.withRest tail
        bounded := by rw [hsize]; exact before.frame.bounded
        compatible := before.frame.compatible
        fused := fun block hb init c a a' hf hr => by
          rw [nf hr block hb] at hf; cases hf
        tested := fun block hb init c a a' hf _ _ hr => by
          rw [nf hr block hb] at hf; cases hf }
    have activation : LibActivation F P pairs slow lp' H' addresses mem' external live Γ' Δ
        sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
        borrows uniqs retUniq priv rslots slotVals jUniqs
        (arrUniqSetsOf F bodies borrows uniqs true)
        (uniqVars.erase x) (!Own.Plain.mapHasEnsureUnique bodies)
        (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns :=
      { owned := state
        typed := typed
        layout := after
        frame := frame'
        shape := shape'
        scope := before.scope
        running := hrun
        noToList := before.noToList
        joinsNoToList := before.joinsNoToList
        uok := before.uok.dec hdec
        uniqSetsOk := before.uniqSetsOk
        joinsUniqOk := before.joinsUniqOk
        uniqDecsOk := before.uniqDecsOk.dec
        joinsDecsOk := before.joinsDecsOk
        projNotIn := before.projNotIn.of_dec hdec
        slotsNonArr := before.slotsNonArr.of_liveBack_owned before.owned hlb
          (fun s hs => by rw [rset_dec hdec] at hs; exact hs)
        inLib := before.inLib
        primOk := before.primOk
        joinsPrimOk := before.joinsPrimOk }
    exact CellsResultAt.prefix (Star.libStopped prog.libStopped trace) hreach hpriv
      ⟨by omega, fun _ _ => rfl⟩ hlb kinds (Nat.le_add_right _ _)
      (next H' addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
        (uniqVars.erase x) live Γ' Δ sourceEnv ownedEnv owned' lex ownedJoins sourceFunction
        function { source with rest := tail } afterF mem' context base bump limit regionBytes
        slots' lists' callers sourceLookup activation heap')
  · have hnoLoc : ∀ l, value ≠ .loc l := by
      rcases hw with hw | himm
      · obtain ⟨sw, hsw⟩ := Option.isSome_iff_exists.mp hw
        have hraw : (libTablesOf F P pairs slow).varWidth source.fn x = some sw := by
          rw [libTablesOf_varWidth]; exact hsw
        obtain ⟨_, _, hrv⟩ := before.frame.env.raws.word frameLookup hraw
        obtain ⟨nv, rfl, _, _⟩ := RawW.RawValW.lit hrv
        intro l h; cases h
      · obtain ⟨Γ₁, ht, _⟩ := Own.Plain.Ctx.dec_ok hdec
        obtain ⟨v', w', hv', hfw', hden'⟩ := before.owned.den x (rcCtx_take_avail ht)
        have hveq : v' = value := Option.some.inj (hv'.symm.trans ownLookup)
        subst hveq
        exact isImmShape_no_loc himm hden' (before.shape.envOk x w' hfw') heap.arr.compatible
    have hd0 : Own.Rc.dropAll H [value] = some H := by
      cases hv : value with
      | loc l => exact absurd hv (hnoLoc l)
      | lit _ | ctor0 _ | erased => simp [Own.Rc.dropAll, Own.Rc.releaseOne]
    have hH : H' = H := by
      simp only [Own.Plain.evalAction, ownLookup, hd0, Sem.Result.ofOption,
        Sem.Result.ok.injEq] at ownAction
      exact ownAction.symm
    subst H'
    have hlt : source.fn < P.base.size := by
      rw [generate_size (checkScopedProgramN_generate adm.scopedProgram)]
      exact checkScopedProgramN_dense adm.scopedProgram sourceLookup
    have hsupply := facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup
    have hreal : first < supOf function := CellsCursor.bind_lt_supOf
      (source := { source with rest := .bind first (.fir (.arg (.lit (.nat 0)))) :: rest' })
      before.frame.lookup cursor rfl
    have envSup : CellsEnvRel (libTablesOf F P pairs slow) (cellsW F P) function addresses
        (supOf function) { source with rest := .bind first (.fir (.arg (.lit (.nat 0)))) :: rest' }
        target.env :=
      { words := { dom := fun h => Nat.lt_of_lt_of_le (before.frame.env.words.dom h) hsupply
                   word := before.frame.env.words.word }
        raws := before.frame.env.raws
        imm := before.frame.env.imm
        wl := before.frame.env.wl }
    have hbal : Own.Rc.Balance H external (roots ++ slotVals) :=
      (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
        (balance_of_ready heap.arr.ready)
    obtain ⟨-, stepped | failed⟩ := CellsCursor.step_arg
      (source := { source with rest := .bind first (.fir (.arg (.lit (.nat 0)))) :: rest' })
      before.frame.lookup cursor rfl
      (facts.funOk source.fn function hlt before.frame.lookup)
      (facts.defs source.fn function hlt before.frame.lookup)
      (facts.immT source.fn function before.frame.lookup)
      envSup (Nat.le_refl _) hreal (H' := H) (v := .lit (.nat 0)) rfl
      (by rw [hdummy]; intro _ h; cases h) (heap.slowHeap hbal) callers
    · obtain ⟨afterF, c, mem', bump', slots', lists', w, hrun, trace, cursor', -, slowStep,
        -, -, hkeep, -, -⟩ := stepped
      have hsame : Own.Rc.holdRoots external (roots ++ slotVals) =
          Own.Rc.holdRoots external (owned' ++ slotVals) := funext fun l => by
        have h1 := refs l
        have hrv0 : refsIn l [value] = 0 := by
          cases hv : value with
          | loc l' => exact absurd hv (hnoLoc l')
          | lit _ | ctor0 _ | erased => simp [refsIn]
        simp only [holdRoots, refsIn, refsIn_append] at h1 hrv0 ⊢; omega
      have heap' : CellsHeapState P pairs H addresses mem' external (owned' ++ slotVals) context
          base bump' limit regionBytes slots' lists' :=
        (CellsHeapState.of_slowHeap slowStep.inv).1.congr_roots hsame
      have shape' := CellsShapeState.keep (code' := k) (Γ' := Γ') before.shape rfl heap.arr.ready
        heap.arr.ordered slowStep.kinds (LiveBack.refl H) hbnd
        (rcCtx_dec_avail_sub before.owned.pre.epochs hdec) hden
      have env' : CellsEnvRel (libTablesOf F P pairs slow) (cellsW F P) function addresses
          (funcFirst bodies source.fn sourceFunction) { source with rest := tail } afterF.env :=
        ((before.frame.env.of_keep fun y hy =>
            hkeep y (Nat.lt_of_lt_of_le hy hsupply)
              (Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hfirst))).mono
          (fun _ _ _ => rfl)).withRest tail
      have frame' : LibFrameState F P pairs slow lp' addresses H
          (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
          (arrUniqSetsOf F bodies borrows uniqs true) :=
        { lookup := before.frame.lookup
          cursor := ⟨rest', hrest', cursor'.withEnvs source.env afterF.env afterF.dsts⟩
          env := env'
          bounded := before.frame.bounded
          compatible := before.frame.compatible
          fused := fun block hb init c a a' hf hr => by
            rw [nf hr block hb] at hf; cases hf
          tested := fun block hb init c a a' hf _ _ hr => by
            rw [nf hr block hb] at hf; cases hf }
      have activation : LibActivation F P pairs slow lp' H addresses mem' external live Γ' Δ
          sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
          borrows uniqs retUniq priv rslots slotVals jUniqs
          (arrUniqSetsOf F bodies borrows uniqs true)
          (uniqVars.erase x) (!Own.Plain.mapHasEnsureUnique bodies)
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns :=
        { owned := state
          typed := typed
          layout := after
          frame := frame'
          shape := shape'
          scope := before.scope
          running := hrun
          noToList := before.noToList
          joinsNoToList := before.joinsNoToList
          uok := before.uok.dec hdec
          uniqSetsOk := before.uniqSetsOk
          joinsUniqOk := before.joinsUniqOk
          uniqDecsOk := before.uniqDecsOk.dec
          joinsDecsOk := before.joinsDecsOk
          projNotIn := before.projNotIn.of_dec hdec
          slotsNonArr := before.slotsNonArr.of_liveBack_owned before.owned (LiveBack.refl H)
            (fun s hs => by rw [rset_dec hdec] at hs; exact hs)
          inLib := before.inLib
          primOk := before.primOk
          joinsPrimOk := before.joinsPrimOk }
      exact CellsResultAt.prefix
        (Star.libStopped prog.libStopped (by rw [arr_state_eq before.running]; exact trace))
        hreach hpriv ⟨Nat.le_refl _, fun _ _ => rfl⟩ (LiveBack.refl H) slowStep.kinds
        (Nat.le_add_right _ _)
        (by
          rw [← arr_state_eq hrun]
          exact next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
            (uniqVars.erase x) live Γ' Δ sourceEnv ownedEnv owned' lex ownedJoins sourceFunction
            function { source with rest := tail } afterF mem' context base bump' limit regionBytes
            slots' lists' callers sourceLookup activation heap')
    · exact CellsResultAt.of_failsHeap
        (FailsHeap.libStopped prog.libStopped (by rw [arr_state_eq before.running]; exact failed))

/-- **`dropSlot s; k`** inside a library function. -/
theorem lib_dropSlot_result (s : Nat)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp) (sourceJoins : List Fir.JEntry)
    (k : Own.Plain.Code)
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.dropSlot s k) borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdrop, typed⟩ := Own.Plain.checkCode_dropSlot before.typed
  have hdropInv : Γ.rset.contains s = true ∧ Γ'.rset = Γ.rset.erase s ∧
      (∀ z, Γ'.avail z = true → Γ.avail z = true) ∧ ArrayUniq.UOk Γ' uniqVars ∧
      ProjNotIn Γ' uniqVars := by
    unfold Own.Plain.Ctx.dropSlot at hdrop
    cases hc : Γ.rset.contains s with
    | false =>
      simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hdrop
    | true =>
      simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hdrop
      subst hdrop
      exact ⟨rfl, rfl, fun z hz => rcCtx_release_avail_sub before.owned.pre.epochs hz, before.uok,
        before.projNotIn⟩
  obtain ⟨hscont, hΓ'rset, hΓ'avail, huok', hpnu'⟩ := hdropInv
  obtain ⟨sv, H', slotVals', hsv, hev, state, hreach, hpriv⟩ :=
    Own.Plain.dropSlot_step before.owned hdrop
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have hbnd : Own.Plain.EnvBounded H.size ownedEnv := fun z v hz =>
    before.frame.bounded z v (sub z v hz)
  have words0 : FusedWords addresses (fun _ => True) (funcFirst bodies source.fn sourceFunction)
      source.env target.env :=
    { dom := before.frame.env.words.dom, word := fun _ hD => (hD trivial).elim }
  obtain ⟨first, slotBase, tail, head, after, slotSub, hslotGe, hfirst, absent⟩ :=
    cells_dropSlot_marker adm.scopedProgram before.layout sourceLookup words0
  have frameLookup : source.env.get? (slotBase + s) = some sv := slotSub sv hsv
  have hdropH : Own.Rc.dropAll H [sv] = some H' := by
    unfold Own.Plain.evalDropVal at hev
    cases hd : Own.Rc.dropAll H [sv] with
    | none => simp [hd, Sem.Result.ofOption] at hev
    | some H₂ => simp only [hd, Sem.Result.ofOption, Sem.Result.ok.injEq] at hev; subst hev; rfl
  have hsize : H'.size = H.size := dropAll_size H [sv] hdropH
  have hsrSlots :=
    rcSlotVals_erase_sameRefs before.owned.slotRoots state.slotRoots hsv hscont hΓ'rset
  have hsrAll : Own.Plain.SameRefs (roots ++ slotVals) (sv :: (roots ++ slotVals')) := by
    intro l; have h1 := hsrSlots l; simp only [refsIn_append, refsIn] at h1 ⊢; omega
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => holdRoots external (roots ++ slotVals') l + refsIn l [sv])
      context base bump limit slots lists := by
    refine heap.arr.ready.congr_external ?_
    funext l; have h1 := hsrAll l; simp only [holdRoots, refsIn] at h1 ⊢; omega
  have hdummy : (libTablesOf F P pairs slow).varWidth source.fn first = none := by
    rw [libTablesOf_varWidth]; exact adm.dummyTagged _ _ _ sourceLookup hfirst
  obtain ⟨cls, u, hget⟩ : ∃ cls u, Γ.rset.get? s = some (cls, u) := by
    cases h : Γ.rset.get? s with
    | none => simp [Src.NatMap.contains, h] at hscont
    | some p => exact ⟨p.1, p.2, rfl⟩
  obtain ⟨sv', hsv', hcases⟩ := before.owned.rsetOk s cls u hget
  have hsvEq : sv' = sv := Option.some.inj (hsv'.symm.trans hsv)
  rw [hsvEq] at hcases
  have notLit : ∀ kk, sv ≠ .lit kk := by
    intro kk hl
    rw [hl] at hcases
    rcases hcases with ⟨hbad, _⟩ | ⟨_, _, hbad, _⟩ <;> cases hbad
  have hleaf : ∀ l, sv = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
      ∀ kk, refsIn kk body.fields = 0 := by
    intro l hl
    rw [hl] at hcases
    rcases hcases with ⟨hbad, _⟩ | ⟨l', b, hll, hcb, _, hfields, _, _, _⟩
    · cases hbad
    · cases hll
      exact ⟨b, hcb, fun kk => by
        rw [hfields]; exact Own.Plain.refsIn_replicate_erased _ kk⟩
  obtain ⟨rest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨out, rest', hout, hrest', rfl⟩ := rcMapM_cons_ok hmap
  rcases or_assoc.mpr (cellsConsume_dec hout) with hcounted | ⟨hw, -⟩
  · have nf : tail = [] → ∀ block, function.blocks[source.blk]? = some block →
        fusable (libTablesOf F P pairs slow).base (useCounts function) block = none := by
      intro ht
      rcases hcounted with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact LibConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
          (by rw [head, ht]) hout (fun _ _ h => by cases h)
      · exact LibConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
          (by rw [head, ht]) hout (fun _ _ h => by cases h)
    obtain ⟨H₂, mem', slots', lists', cost, afterF, hrun, hdrop2, ready', kinds,
      hlb, trace, cursor', env'⟩ :=
      lib_release_step (source := { source with rest := out :: rest' }) prog
        before.frame.lookup cursor rfl hcounted hdummy frameLookup (fun _ => hleaf)
        (absent first (Nat.le_refl _)) hreadySplit
        (before.frame.env.withRest _) before.running callers
    rw [hdropH] at hdrop2; cases hdrop2
    have hbalSplit : Balance H (holdRoots external (roots ++ slotVals')) [sv] :=
      balance_hold.mp (hsrAll.balance before.owned.counts)
    have hdropOk : Own.Rc.HeapOk H' := by
      obtain ⟨H₃, hda₃, _, hok₃⟩ := dropAll_heapOk H [sv] hbalSplit heap.arr.ordered
      rw [hdropH] at hda₃; cases hda₃; exact hok₃
    have heap' : CellsHeapState P pairs H' addresses mem' external (roots ++ slotVals') context
        base bump limit regionBytes slots' lists' :=
      CellsHeapState.of_heap heap ready' kinds hdropOk
        (heap.arr.compatible.dropAll H [sv] hdropH) (ArrBodiesBack.of_liveBack hlb hsize)
    have hden : ∀ z v, Γ'.avail z = true → ownedEnv.get? z = some v →
        ∃ w, Own.Proof.Den H' v w := fun z v ha hz => by
      obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
      have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
      exact ⟨w', hdw⟩
    have shape' := CellsShapeState.keep (code' := k) (Γ' := Γ') before.shape rfl heap.arr.ready
      heap.arr.ordered kinds hlb hbnd hΓ'avail hden
    have frame' : LibFrameState F P pairs slow lp' addresses H'
        (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
        (arrUniqSetsOf F bodies borrows uniqs true) :=
      { lookup := before.frame.lookup
        cursor := ⟨rest', hrest', cursor'⟩
        env := env'.withRest tail
        bounded := by rw [hsize]; exact before.frame.bounded
        compatible := before.frame.compatible
        fused := fun block hb init c a a' hf hr => by
          rw [nf hr block hb] at hf; cases hf
        tested := fun block hb init c a a' hf _ _ hr => by
          rw [nf hr block hb] at hf; cases hf }
    have activation : LibActivation F P pairs slow lp' H' addresses mem' external live Γ' Δ
        sourceEnv ownedEnv roots lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
        borrows uniqs retUniq priv (rslots.erase s) slotVals' jUniqs
        (arrUniqSetsOf F bodies borrows uniqs true) uniqVars (!Own.Plain.mapHasEnsureUnique bodies)
        (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns :=
      { owned := state
        typed := typed
        layout := after
        frame := frame'
        shape := shape'
        scope := before.scope
        running := hrun
        noToList := before.noToList
        joinsNoToList := before.joinsNoToList
        uok := huok'
        uniqSetsOk := before.uniqSetsOk
        joinsUniqOk := before.joinsUniqOk
        uniqDecsOk := before.uniqDecsOk.dropSlot
        joinsDecsOk := before.joinsDecsOk
        projNotIn := hpnu'
        slotsNonArr := before.slotsNonArr.of_erase before.owned hlb (fun s' hne hs' => by
          rw [hΓ'rset, Src.NatMap.contains, Src.NatMap.get?_erase, ite_eq_right hne] at hs'
          exact hs')
        inLib := before.inLib
        primOk := before.primOk
        joinsPrimOk := before.joinsPrimOk }
    exact CellsResultAt.prefix (Star.libStopped prog.libStopped trace) hreach hpriv
      ⟨by omega, fun _ _ => rfl⟩ hlb kinds (Nat.le_add_right _ _)
      (next H' addresses external retUniq priv (rslots.erase s) slotVals' jUniqs retDun jDuns
        uniqVars live Γ' Δ sourceEnv ownedEnv roots lex ownedJoins sourceFunction function
        { source with rest := tail } afterF mem' context base bump limit regionBytes slots' lists'
        callers sourceLookup activation heap')
  · rcases hw with hw | himm
    · obtain ⟨sw, hsw⟩ := Option.isSome_iff_exists.mp hw
      have hraw : (libTablesOf F P pairs slow).varWidth source.fn (slotBase + s) = some sw := by
        rw [libTablesOf_varWidth]; exact hsw
      obtain ⟨_, _, hrv⟩ := before.frame.env.raws.word frameLookup hraw
      obtain ⟨nv, hnv, _, _⟩ := RawW.RawValW.lit hrv
      exact absurd hnv (notLit _)
    · have hany : (((cellsL F P).cert.fn source.fn).var (slotBase + s)) = .any := by
        rw [cellsL_cert]
        exact (arrLayoutOk_parts adm.arrLayoutOk).shapeVarsOk sourceLookup (by omega)
      rw [hany] at himm
      cases himm

/-- **`reset s x ctor fields uniq; k`** inside a library function. -/
theorem lib_reset_result (facts : CellsFunFacts F bodies P pairs slow)
    (s : Nat) (x : Fir.Var) (ctor : Fir.CtorInfo) (fields : List (Option Fir.Var)) (uniq : Bool)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp) (sourceJoins : List Fir.JEntry)
    (k : Own.Plain.Code)
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.reset s x ctor fields uniq k)
      borrows bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨hallow, Γ', hreset, typed⟩ := Own.Plain.checkCode_reset_full before.typed
  obtain ⟨hct, hnz, hns, cls, hvc, hsfree, hco, hfl, hnimm, huq, Γ₁, Γ₂, ht, hprom, hΓ'eq⟩ :=
    arr_reset_inv hreset
  obtain ⟨hpos, h61, hmaxF, htag, hnsc, hnobj, hfk, _, _, hclsLay, _, _⟩ := validReuseCtor_full hvc
  obtain ⟨sv, H', owned', slotVals', hev, state, hreach, hpriv⟩ :=
    Own.Plain.reset_step before.owned hreset hallow
  obtain ⟨vx, _, owned₁, hvx, _, _, _, hrefsX, hweaker₁⟩ :=
    Own.Plain.take_sem before.owned.takeInv ht
  obtain ⟨slotBase, tail, head, slotReal, continuation⟩ :=
    cells_reset_continuation adm.scopedProgram before.layout sourceLookup
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have frameLookup : source.env.get? x = some vx := sub x vx hvx
  have hbnd : Own.Plain.EnvBounded H.size ownedEnv := fun z v hz =>
    before.frame.bounded z v (sub z v hz)
  have hlt : source.fn < P.base.size := by
    rw [generate_size (checkScopedProgramN_generate adm.scopedProgram)]
    exact checkScopedProgramN_dense adm.scopedProgram sourceLookup
  have hctors : P.base.ctors = F.ctors :=
    generate_ctors (checkScopedProgramN_generate adm.scopedProgram)
  have hneArr : ctor.key ≠ .arr := arr_ctor_ne_arrN adm.scopedProgram
    (by simpa using adm.noArrCtor) hct
  have hnotfl : ctor.fieldless = false := evalResetMask_fieldless hev
  obtain ⟨row, hrow, htagRow, harityRow⟩ := layout_ctor_at_indexN adm.scopedProgram hct hpos
  obtain ⟨rest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨out, rest', hout, hrest', rfl⟩ := rcMapM_cons_ok hmap
  obtain ⟨c, hci, -, -, -, hwSlot, hwX, -, rfl⟩ := cellsConsume_reset hout
  rw [hrow] at hci
  cases hci
  have tagged : (libTablesOf F P pairs slow).varWidth source.fn x = none := by
    rw [libTablesOf_varWidth]; exact hwX
  have slotTagged : (libTablesOf F P pairs slow).varWidth source.fn (slotBase + s) = none := by
    rw [libTablesOf_varWidth]; exact hwSlot
  have hge : ArrayNative.arrReuseBase (layoutOf P) ≤ (if uniq
      then ArrayNative.arrResetUWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key)
      else ArrayNative.arrResetWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key)) := by
    cases uniq <;> simp only [↓reduceIte, Bool.false_eq_true,
      ArrayNative.arrResetUWrapper, ArrayNative.arrResetWrapper, Lir.FunId] <;> omega
  have hfn : lp'.funcs[(if uniq
      then ArrayNative.arrResetUWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key)
      else ArrayNative.arrResetWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key))]? =
      some (if uniq
        then mkResetUWrapper (layoutOf P).decProc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag)
          cls
        else mkResetWrapper (ArrayNative.arrIsUniqueProc (layoutOf P)) (layoutOf P).incProc
          (layoutOf P).decProc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls) := by
    have hcls' : (Rt.Rc.CellLayout.ofFields row.arity row.tag).cls? = some cls := by
      rw [harityRow, htagRow]; exact hclsLay
    have h1 := prog.reuse.resetWrap _ row cls hrow hcls'
    have h2 := prog.reuse.resetUWrap _ row cls hrow hcls'
    rw [harityRow, htagRow] at h1 h2
    cases uniq
    · exact h1
    · exact h2
  have hmask : Own.Plain.fieldsMask fields < 2 ^ 61 :=
    Nat.lt_of_lt_of_le (fieldsMask_lt fields) (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨blk, hblk, hinstr⟩ := CellsCursor.instr_mem (R := libTablesOf F P pairs slow)
    (source := { source with rest := .bind (slotBase + s) (.fir (.call (if uniq
      then ArrayNative.arrResetUWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key)
      else ArrayNative.arrResetWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key))
        [.var x, .lit (.nat (Own.Plain.fieldsMask fields))])) :: rest' })
    before.frame.lookup cursor rfl
  have notWord := cells_reuseCall_notWord adm facts hlt before.frame.lookup hblk hge hinstr
  have havailX : Γ.avail x = true := by
    rcases Own.Plain.Ctx.take_ok ht with ⟨hi, _⟩ | ⟨_, m, hm, _⟩
    · simp [Own.Plain.Ctx.avail_eq, hi]
    · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hm]
  obtain ⟨vx', _, hvx', hac⟩ := before.owned.ctorOfOk x ctor.key havailX hco
  have hvxEq : vx' = vx := Option.some.inj (hvx'.symm.trans hvx)
  subst hvxEq
  have hctor := reset_cell_ctor hctors hct hneArr hnz hns heap.arr.compatible hac
  have hconsX : ∀ j, refsIn j [vx'] ≤ Own.Rc.holdRoots external (roots ++ slotVals) j := by
    intro j; have h1 := hrefsX j
    simp only [Own.Rc.holdRoots, refsIn_append, refsIn] at h1 ⊢; omega
  have hready : UnifiedAllocatorReady H addresses memory
      (fun j => (Own.Rc.holdRoots external (roots ++ slotVals) j - refsIn j [vx']) +
        refsIn j [vx']) context base bump limit slots lists :=
    heap.arr.ready.congr_external (funext fun j => by have := hconsX j; omega)
  have hev' := evalResetMask_sub sub hev
  rcases cells_reset_step (R := libTablesOf F P pairs slow)
      (source := { source with rest := .bind (slotBase + s) (.fir (.call (if uniq
        then ArrayNative.arrResetUWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key)
        else ArrayNative.arrResetWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key))
          [.var x, .lit (.nat (Own.Plain.fieldsMask fields))])) :: rest' })
      before.frame.lookup cursor rfl (isElidedRcCall_libraryTables _ _ _ _)
      (cellsTablesOf_reuse_abi F P pairs slow hge).1 (cellsTablesOf_reuse_abi F P pairs slow hge).2
      tagged slotTagged hfn prog.reuse.isUniqueProc prog.reuse.incProc prog.reuse.decProc
      hneArr hvc hmask (facts.defs source.fn function hlt before.frame.lookup) notWord
      (fun h => by
        simp only [libTablesOf, libraryTables, cellsTablesOf_eq, NatCells.cellTables,
          ArrayNative.arrOpWrapperId, Option.some.injEq] at h
        have : ArrayNative.arrReuseBase (layoutOf P) ≤ ArrayNative.arrBase (layoutOf P) + 15 + 2 :=
          h ▸ hge
        simp only [ArrayNative.arrReuseBase] at this; omega)
      frameLookup hctor hev' before.frame.bounded hready heap.arr.ordered
      (before.frame.env.withRest _) slotReal before.running callers
      with
    ⟨addresses', mem', slots', lists', cost, after, hd, hlb, ready', hkeep, kinds, star, cur,
      rel⟩ | failed
  · have hshell : ArrBodyCtorOk (arrTablesOf P pairs) (Own.Plain.resetShell ctor) :=
      ⟨.inl ⟨arr_ctorOk_of_validReuseN (pairs := pairs) adm.scopedProgram hct hnz hns hvc,
        hnotfl⟩, fun u hu => by
          simp only [Own.Plain.resetShell, List.mem_replicate] at hu
          rw [hu.2]; trivial⟩
    obtain ⟨hHok', hcok', hsvCtor, hshellAt⟩ :=
      evalResetMask_heap heap.arr.ordered heap.arr.compatible hpos hshell hev
    have hbalOwned : Balance H' (holdRoots external (owned' ++ slotVals')) [] := by
      intro l'; have := state.counts l'
      simp only [holdRoots, refsIn, Nat.add_zero] at this ⊢; omega
    have hextEq : (fun j => (holdRoots external (roots ++ slotVals) j - refsIn j [vx']) +
        refsIn j (sv :: resetKept H vx' (Own.Plain.fieldsMask fields))) =
        holdRoots external (owned' ++ slotVals') :=
      arr_balance_ext_eq (by simpa [unifiedCursorTokens] using ready'.idle.balance) hbalOwned
    have heap' : CellsHeapState P pairs H' addresses' mem' external (owned' ++ slotVals')
        context base bump limit regionBytes slots' lists' :=
      ⟨⟨ready'.congr_external hextEq, hHok', hcok', heap.arr.extent⟩,
        PackedLitsAt.of_newBodies heap.packed heap.arr.ready (evalResetMask_new hev) kinds
          (fun _ _ _ _ _ _ harr _ _ hq => by
            subst hq; exact absurd (congrArg Fir.CtorInfo.key harr) hneArr)⟩
    have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert (slotBase + s) sv) :=
      arr_envBounded_insert (before.frame.bounded.mono hlb.1) (evalResetMask_bounded hev)
    have nf : tail = [] → ∀ block, function.blocks[source.blk]? = some block →
        fusable (libTablesOf F P pairs slow).base (useCounts function) block = none := by
      intro ht
      exact LibConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
    have frame' : LibFrameState F P pairs slow lp' addresses' H'
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail, env := source.env.insert (slotBase + s) sv } after
        (arrUniqSetsOf F bodies borrows uniqs true) :=
      { lookup := before.frame.lookup
        cursor := ⟨rest', hrest', cur⟩
        env := rel.withRest tail
        bounded := hbound'
        compatible := before.frame.compatible.bind (slotBase + s) hsvCtor
        fused := fun block hb init c a a' hf hr => by
          rw [nf hr block hb] at hf; cases hf
        tested := fun block hb init c a a' hf _ _ hr => by
          rw [nf hr block hb] at hf; cases hf }
    obtain ⟨hproj2, hrset2, himm2, hep2, hav2, hbrw2, hu2⟩ :=
      arr_promoteResetFields_props (fun z hz => Bool.eq_false_iff.mpr (fun hc => by
          have h1 := ProjNotIn.erase_sub hc; rw [before.projNotIn z hz] at h1; cases h1))
        (before.uok.take ht) hprom
    have huok' : ArrayUniq.UOk Γ' (uniqVars.erase x) := by
      rw [hΓ'eq]; exact hu2
    have hpnu' : ProjNotIn Γ' (uniqVars.erase x) := by
      rw [hΓ'eq]
      exact before.projNotIn.of_sub (hproj2.trans hweaker₁.projOf)
        (fun _ hz => ProjNotIn.erase_sub hz)
    have havailSub : ∀ z, Γ'.avail z = true → Γ.avail z = true := fun z hz => by
      rw [hΓ'eq] at hz
      have he2 : ∀ y e, Γ₂.brw.get? y = some e → e ≤ Γ₂.epoch := fun y e hy => by
        rw [hep2, hweaker₁.epoch]
        exact before.owned.epochs y e (by rw [← hweaker₁.brw]; exact hbrw2 y e hy)
      have hz2 := arr_ctx_release_avail_sub he2 hz
      rcases hav2 z hz2 with h0 | h1
      · exact h0
      · exact hweaker₁.avail h1
    have hrsetSub : ∀ t, t ≠ s → Γ'.rset.contains t = true → Γ.rset.contains t = true :=
      fun t hts ht' => by
        rw [hΓ'eq] at ht'
        simp only [hrset2, hweaker₁.rset, Src.NatMap.contains, Src.NatMap.get?_insert,
          ite_eq_right hts] at ht'
        exact ht'
    have shape' : CellsShapeState F (cellsL F P) H' addresses' mem' source.fn Γ' sourceEnv
        ownedEnv sourceJoins ownedJoins k :=
      CellsShapeState.keep before.shape rfl heap.arr.ready heap.arr.ordered kinds hlb hbnd
        havailSub (fun z u ha hz => by
          obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
          have : v' = u := Option.some.inj (hv'.symm.trans hz); subst this
          exact ⟨w', hdw⟩)
    have activation : LibActivation F P pairs slow lp' H' addresses' mem' external live Γ' Δ
        sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail, env := source.env.insert (slotBase + s) sv } after
        borrows uniqs retUniq priv (rslots.insert s sv) slotVals' jUniqs
        (arrUniqSetsOf F bodies borrows uniqs true) (uniqVars.erase x)
        (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
        retDun jDuns :=
      { owned := state
        typed := typed
        layout := continuation sv
        frame := frame'
        shape := shape'
        scope := before.scope
        running := hd
        noToList := before.noToList
        joinsNoToList := before.joinsNoToList
        uok := huok'
        uniqSetsOk := before.uniqSetsOk
        joinsUniqOk := before.joinsUniqOk
        uniqDecsOk := before.uniqDecsOk
        joinsDecsOk := before.joinsDecsOk
        projNotIn := hpnu'
        slotsNonArr := SlotsNonArr.insert_slot before.slotsNonArr before.owned hlb hrsetSub
          (fun l r m b h hc => by rw [hshellAt l r m b h hc]; exact hneArr)
        inLib := before.inLib
        primOk := before.primOk
        joinsPrimOk := before.joinsPrimOk }
    exact CellsResultAt.prefix (Star.libStopped prog.libStopped star) hreach hpriv ⟨hlb.1, hkeep⟩
      hlb kinds (Nat.le_add_right _ _)
      (next H' addresses' external retUniq priv (rslots.insert s sv) slotVals' jUniqs retDun
        jDuns (uniqVars.erase x) live Γ' Δ sourceEnv ownedEnv owned' lex ownedJoins
        sourceFunction function
        { source with rest := tail, env := source.env.insert (slotBase + s) sv } after mem'
        context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
  · exact CellsResultAt.of_failsHeap (FailsHeap.libStopped prog.libStopped failed)

/-- **`x := reuse s ctor args uniq; k`** inside a library function. -/
theorem lib_reuse_result (facts : CellsFunFacts F bodies P pairs slow)
    (x : Fir.Var) (s : Nat) (ctor : Fir.CtorInfo) (args : List Fir.Arg) (uniq : Bool)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp) (sourceJoins : List Fir.JEntry)
    (k : Own.Plain.Code)
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.reuse x s ctor args uniq k) borrows
      bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  rw [show Own.Plain.eraseCode (.reuse x s ctor args uniq k) =
      .bind x (.ctor ctor args) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_ctor]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.ctor ctor args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  obtain ⟨Γ', hreuse, typed⟩ := Own.Plain.checkCode_reuse before.typed
  obtain ⟨_, hct, hnz, hns, cls, slotUniq, hvc, halen, hrs, huq, Γ₂, ht, hΓ'eq⟩ :=
    arr_reuse_inv hreuse
  obtain ⟨hpos, _, _, htag, hnsc, hnobj, hfk, _, _, hclsLay, _, _⟩ := validReuseCtor_full hvc
  let Γ₁ : Ctx := { Γ with rset := Γ.rset.erase s }
  have htinv₁ : Own.Plain.TakeInv H Γ₁ sourceEnv ownedEnv roots := by
    obtain ⟨toks0, htok0, hroots0⟩ := before.owned.roots
    exact ⟨before.owned.den, ⟨toks0, htok0.same rfl rfl, hroots0⟩, before.owned.immOk⟩
  obtain ⟨vs, logical, owned₁, ownArgs, sourceArgs, den, _, hrefsOwned, hweaker₂⟩ :=
    Own.Plain.takeArgs_sem htinv₁ ht
  have hvlen : vs.length = ctor.arity := (Own.evalArgs_length ownedEnv ownArgs).trans halen
  have hllen : logical.length = ctor.arity := den.length.symm.trans hvlen
  have evaluation : Fir.evalRhs F sourceEnv (.ctor ctor args) = .ok (.ctor ctor logical) := by
    rw [Fir.evalRhs_ctor, sourceArgs]; simp [Sem.Result.ofOption, hllen]
  rw [evaluation, Sem.Result.bind_ok]
  obtain ⟨sv, v, H', owned', slotVals', hsv, hev, state, hreach, hpriv⟩ :=
    Own.Plain.reuse_step before.owned fresh hreuse evaluation
  obtain ⟨slotBase, tail, head, xReal, slotSub, continuation⟩ :=
    cells_reuse_continuation adm.scopedProgram before.layout sourceLookup
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have slotLookup : source.env.get? (slotBase + s) = some sv := slotSub sv hsv
  have frameArgs : Own.evalArgs source.env args = some vs := Cfg.Proof.evalArgs_sub sub ownArgs
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hdefs := facts.defs source.fn function hrange before.frame.lookup
  have himmT := facts.immT source.fn function before.frame.lookup
  have supply := facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup
  have hneArr : ctor.key ≠ .arr := arr_ctor_ne_arrN adm.scopedProgram
    (by simpa using adm.noArrCtor) hct
  obtain ⟨row, hrow, htagRow, harityRow⟩ := layout_ctor_at_indexN adm.scopedProgram hct hpos
  obtain ⟨rest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨out, rest', hout, hrest', rfl⟩ := rcMapM_cons_ok hmap
  obtain ⟨c, hci, -, -, -, -, hwDst, hwSlot, rfl⟩ := cellsConsume_reuse hout
  rw [hrow] at hci
  cases hci
  let ci := heapCtorIndex F.ctors ctor.key
  let callee := if uniq then ArrayNative.arrReuseUWrapper (layoutOf P) ci
    else ArrayNative.arrReuseWrapper (layoutOf P) ci
  have dstTagged : (libTablesOf F P pairs slow).varWidth source.fn x = none := by
    rw [libTablesOf_varWidth]; exact hwDst
  have slotTagged : (libTablesOf F P pairs slow).varWidth source.fn (slotBase + s) = none := by
    rw [libTablesOf_varWidth]; exact hwSlot
  have hge : ArrayNative.arrReuseBase (layoutOf P) ≤ callee := by
    cases uniq <;> simp only [callee, ↓reduceIte, Bool.false_eq_true,
      ArrayNative.arrReuseUWrapper, ArrayNative.arrReuseWrapper, Lir.FunId] <;> omega
  have habi := cellsTablesOf_reuse_abi_nil F P pairs slow hge
  have hfn : lp'.funcs[callee]? = some (if uniq
      then mkReuseUWrapper (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkReuseWrapper ((layoutOf P).allocProc ci)
        (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls) := by
    have hcls' : (Rt.Rc.CellLayout.ofFields row.arity row.tag).cls? = some cls := by
      rw [harityRow, htagRow]; exact hclsLay
    have h1 := prog.reuse.reuseWrap ci row cls hrow hcls'
    have h2 := prog.reuse.reuseUWrap ci row cls hrow hcls'
    rw [harityRow, htagRow] at h1 h2
    cases uniq
    · exact h1
    · exact h2
  have halloc : lp'.funcs[(layoutOf P).allocProc ci]? =
      some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag)) := by
    have h1 := prog.runtime.allocProc ci row hrow
    rw [harityRow, htagRow] at h1
    exact h1
  obtain ⟨block, pre, blockLookup, hbody⟩ :=
    CellsCursor.body_at (R := libTablesOf F P pairs slow)
      (source := { source with
        rest := .bind x (.fir (.call callee (.var (slotBase + s) :: args))) :: rest' })
      before.frame.lookup cursor
  have hb : block ∈ function.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.fir (.call callee (.var (slotBase + s) :: args))) ∈ block.body := by
    rw [← hbody]; simp
  have notWord := cells_reuseCall_notWord adm facts hrange before.frame.lookup hb hge hi
  have hkeeps : ∀ y w, (libTablesOf F P pairs slow).varWidth source.fn y = some w →
      NatCells.keepsRaw w (((cellsArrL F).cert.fn source.fn).var y)
        ((cellsW F P).mem source.fn y) = true := fun y w h =>
    facts.keepsVar source.fn y w ((cellsTablesOf_varWidth F P pairs slow source.fn y).symm.trans h)
  have hden : ∀ y v', Fir.Arg.var y ∈ args → source.env.get? y = some v' →
      ∃ w, sourceEnv.get? y = some w ∧ Own.Proof.Den H v' w := by
    intro y v' hy hv'
    obtain ⟨v0, w0, hv0, hw0, hd0⟩ := before.owned.den y (arr_takeArgs_avail ht y hy)
    rw [sub y v0 hv0] at hv'
    cases hv'
    exact ⟨w0, hw0, hd0⟩
  have hwfArgs : ∀ a ∈ args, ¬ NatCells.WordOperand (cellsW F P) source.fn a := fun a ha =>
    (facts.boxOk source.fn function sourceFunction hrange before.frame.lookup sourceLookup
      block hb _ hi).1.wordFree_of_nil habi.1 a (List.mem_cons_of_mem _ ha)
  obtain ⟨sv0, hsv0, hsvCase⟩ := before.owned.rsetOk s cls slotUniq hrs
  have hEqSv : sv0 = sv := Option.some.inj (hsv0.symm.trans hsv)
  subst hEqSv
  have hscont : Γ.rset.contains s = true := by simp [Src.NatMap.contains, hrs]
  have hslot : ∀ l, sv0 = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) ∧ b.ctor.key ≠ .arr ∧
      (∀ k', Own.Rc.refsIn k' b.fields = 0) ∧ Rt.Rc.Gen.classOf b.ctor = cls := by
    intro l hl
    rcases hsvCase with ⟨rfl, _⟩ | ⟨l', b, hlv, hcl, hvcb, hbfErased, _, _, _⟩
    · cases hl
    · rw [hlv] at hl; cases hl
      refine ⟨b, hcl, before.slotsNonArr s l 1 .dyn b hscont (hlv ▸ hsv) hcl, ?_,
        (validReuseCtor_full hvcb).2.2.2.2.2.2.2.2.2.2.1⟩
      intro j; rw [hbfErased]
      induction b.ctor.arity with
      | zero => rfl
      | succ m ih => simp [List.replicate, refsIn, ih]
  have hsrSlots := reuse_slotVals_erase_sameRefs before.owned.slotRoots state.slotRoots hsv hscont
    (by rw [hΓ'eq]; simpa [Γ₁, Ctx.markDun, Ctx.addUniqOwn] using hweaker₂.rset)
  have balance : Own.Rc.Balance H external (roots ++ slotVals) :=
    (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
      (balance_of_ready heap.arr.ready)
  have inv := heap.slowHeap balance
  have hext : (fun j => Own.Rc.holdRoots external (owned₁ ++ slotVals') j +
      Own.Rc.refsIn j (sv0 :: vs)) = Own.Rc.holdRoots external (roots ++ slotVals) := by
    funext j
    have h1 := hrefsOwned j
    have h2 := hsrSlots j
    simp only [Own.Rc.holdRoots, Own.Rc.refsIn_append, Own.Rc.refsIn] at h1 h2 ⊢
    omega
  rw [← hext] at inv
  have hliveOnlyArgs : ∀ a ∈ args,
      LiveArg (Fused (libTablesOf F P pairs slow).base function) a := fun a ha =>
    liveArgs_of (Rt.Proof.instr_live blockLookup hbody) a (List.mem_cons_of_mem _ ha)
  have hnotfl : ctor.fieldless = false := by simp [Fir.CtorInfo.fieldless]; omega
  have hbodyOk : ArrBodyCtorOk (arrTablesOf P pairs) { ctor, fields := vs } :=
    ⟨.inl ⟨arr_ctorOk_of_validReuseN (pairs := pairs) adm.scopedProgram hct hnz hns hvc, hnotfl⟩,
      before.frame.compatible.args hliveOnlyArgs frameArgs⟩
  have hev' : Own.Plain.evalReuseVal source.env H sv0 ctor args uniq = .ok (v, H') := by
    rw [evalReuseVal_congr (frameArgs.trans ownArgs.symm)]; exact hev
  rcases cells_reuse_call_step (R := libTablesOf F P pairs slow) (W := cellsW F P)
      (source := source) (dst := x) (slotReg := slotBase + s) (g := callee) (args := args)
      (rest' := rest') (cert := (cellsArrL F).cert) (certL := (cellsL F P).cert)
      (sourceEnv := sourceEnv) (H := H)
      before.frame.lookup cursor (isElidedRcCall_libraryTables _ _ _ _) habi.1 habi.2 slotTagged
      dstTagged hfn halloc hneArr hvc hdefs
      himmT notWord
      (fun h => by
        simp only [libTablesOf, libraryTables, cellsTablesOf_eq, NatCells.cellTables,
          ArrayNative.arrOpWrapperId, Option.some.injEq] at h
        have : ArrayNative.arrReuseBase (layoutOf P) ≤ ArrayNative.arrBase (layoutOf P) + 15 + 2 :=
          h ▸ hge
        simp only [ArrayNative.arrReuseBase] at this; omega)
      slotLookup frameArgs (cellsL_cert F P) hkeeps before.shape.envOk hwfArgs hden
      hbodyOk hslot hev' before.frame.bounded inv supply before.frame.env xReal before.running
      callers with
    ⟨addresses', mem', bump', slots', lists', cost, after, hd, hlb, hstep, star, cur, rel⟩ |
      failed
  rotate_left
  · exact CellsResultAt.of_failsHeap (FailsHeap.libStopped prog.libStopped failed)
  obtain ⟨hvEq, hsize, hcellNew⟩ := evalReuseVal_cell ownArgs hev
  subst hvEq
  have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert x (.loc H.size)) :=
    arr_envBounded_insert (before.frame.bounded.mono hlb.1) (by show H.size < H'.size; omega)
  have nf : tail = [] → ∀ blk, function.blocks[source.blk]? = some blk →
      fusable (libTablesOf F P pairs slow).base (useCounts function) blk = none := by
    intro htail
    exact LibConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
      (by rw [head, htail]) hout (fun _ _ h => by cases h)
  have frame' : LibFrameState F P pairs slow lp' addresses' H'
      (funcFirst bodies source.fn sourceFunction) function
      { source with rest := tail, env := source.env.insert x (.loc H.size) } after
      (arrUniqSetsOf F bodies borrows uniqs true) :=
    { lookup := before.frame.lookup
      cursor := ⟨rest', hrest', cur⟩
      env := rel.withRest tail
      bounded := hbound'
      compatible := before.frame.compatible.bind x trivial
      fused := fun blk hb0 init c a a' hf hr => by rw [nf hr blk hb0] at hf; cases hf
      tested := fun blk hb0 init c a a' hf _ _ hr => by rw [nf hr blk hb0] at hf; cases hf }
  have hbalOwned : Balance H' (holdRoots external (owned' ++ slotVals')) [] := by
    intro l'; have := state.counts l'
    simp only [holdRoots, refsIn, Nat.add_zero] at this ⊢; omega
  have hextEq : (fun j => holdRoots external (owned₁ ++ slotVals') j +
      refsIn j [.loc H.size]) = holdRoots external (owned' ++ slotVals') :=
    arr_balance_ext_eq (balance_of_ready hstep.inv.ready) hbalOwned
  have inv' := hstep.inv
  rw [hextEq] at inv'
  have heap' := (CellsHeapState.of_slowHeap inv').1
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hwf : (cellsL F P).cert.WF := by rw [cellsL_cert]; exact hparts.checked.wf
  have hdenNew : Own.Proof.Den H' (.loc H.size) (.ctor ctor logical) := by
    have hxAv : Γ'.avail x = true := by
      rw [hΓ'eq]; simp [Ctx.avail_eq, Ctx.markDun, Ctx.addUniqOwn, Ctx.addOwn, Ctx.tokens,
        Src.NatMap.getD, Src.NatMap.get?_insert_self]
    obtain ⟨v', w', hv', hw', hd'⟩ := state.den x hxAv
    rw [Src.NatMap.get?_insert_self] at hv' hw'
    cases hv'; cases hw'; exact hd'
  have hdenFields : Sem.Forall2 (Own.Proof.Den H') vs logical := by
    obtain ⟨_, _, b', hc', hcase⟩ := Own.Proof.den_locN hdenNew
    rw [hcellNew] at hc'; cases hc'
    rcases hcase with ⟨_, _, hEq⟩ | ⟨_, ws', hctorEq, hfl'⟩
    · cases hEq
    · cases hctorEq
      exact toFirList_to_dens
        (Own.Proof.toFirList_ext (Own.Proof.Ext.refl H') (Nat.le_succ H'.size) hfl')
  have hargRep : ∀ a u, a ∈ args → Own.evalArg ownedEnv a = some u →
      RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        (Fir.Shape.argShape ((cellsL F P).cert.fn source.fn) a) u := fun a u ha hu => by
    have h0 := cellsShape_arg_valRepOk before.shape hu (fun y hy => by
      subst hy; exact arr_takeArgs_avail ht y ha)
    have hbu : Own.Plain.Bounded H.size u := by
      cases a with
      | var y => exact before.frame.bounded y u (sub y u hu)
      | lit _ | erased => cases hu; trivial
    exact ValRepOk_preserve heap.arr.ready heap.arr.ordered hstep.kinds hlb.2 h0
      (arr_evalArgs_mem_den ownArgs hdenFields a u ha hu) hbu
  have hne : ctor ≠ Fir.arrInfo vs.length := fun heq => hneArr (by rw [heq]; rfl)
  have hnoArrNew : (arrRepModel H' addresses' mem').asArr (.loc H.size) = none := by
    simp [arrRepModel, hcellNew, hne]
  have hctorNew : (arrRepModel H' addresses' mem').asCtor (.loc H.size) =
      some (ctor.key, vs) := by
    simp [arrRepModel, hcellNew, hne]
  have hshapeAsBind := before.shape.withCode (code' := .bind x (.ctor ctor args) k) rfl
  obtain ⟨hnextCode, hvalOk, hresRep⟩ := cellsShape_ctor_bind hshapeAsBind hwf
    (by rw [cellsL_cert]; exact hparts.allBoxedOk) evaluation halen hpos ownArgs
    hnoArrNew hctorNew hargRep
  have havailSub : ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true := fun z hneZ hz => by
    rw [hΓ'eq] at hz
    exact hweaker₂.avail (arr_ctx_addUniqOwn_avail_ne hneZ hz)
  have hshape' := CellsShapeState.bind_update hshapeAsBind heap.arr.ready heap.arr.ordered
    hstep.kinds hlb (fun z u hz => before.frame.bounded z u (sub z u hz)) hnextCode hvalOk
    hresRep havailSub (fun z u hneZ ha hz => by
      obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
      rw [Src.NatMap.get?_insert_ne _ _ hneZ] at hv'
      have : v' = u := Option.some.inj (hv'.symm.trans hz)
      subst this
      exact ⟨w', hdw⟩)
  have huok' : ArrayUniq.UOk Γ' ((ArrayUniq.eraseArgs uniqVars args).insert x) := by
    rw [hΓ'eq]
    exact (before.uok.takeArgs ht).addUniqOwn x
  have hpnu' : ProjNotIn Γ' ((ArrayUniq.eraseArgs uniqVars args).insert x) := by
    rw [hΓ'eq]
    have hpnu1 : ProjNotIn Γ₁ uniqVars := before.projNotIn
    exact hpnu1.of_insert hweaker₂.projOf (projOf_none_of_fresh before.owned fresh).1
      (fun _ hz => (ProjNotIn.insert_sub hz).imp_left ProjNotIn.eraseArgs_sub)
  have hprimK : NatCells.AllBinds NatCells.PrimOk (Own.Plain.eraseCode k) := by
    cases before.primOk with | bind _ hk => exact hk
  have activation : LibActivation F P pairs slow lp' H' addresses' mem' external (live ++ [x])
      Γ' Δ (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x (.loc H.size)) owned' lex
      sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
      { source with rest := tail, env := source.env.insert x (.loc H.size) } after
      borrows uniqs retUniq priv (rslots.erase s) slotVals' jUniqs
      (arrUniqSetsOf F bodies borrows uniqs true) ((ArrayUniq.eraseArgs uniqVars args).insert x)
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns :=
    { owned := state
      typed := typed
      layout := continuation (.loc H.size)
      frame := frame'
      shape := hshape'
      scope := bodyScope
      running := hd
      noToList := fun hno => (code_hasToList_bind (before.noToList hno)).2
      joinsNoToList := before.joinsNoToList
      uok := huok'
      uniqSetsOk := before.uniqSetsOk
      joinsUniqOk := before.joinsUniqOk
      uniqDecsOk := before.uniqDecsOk
      joinsDecsOk := before.joinsDecsOk
      projNotIn := hpnu'
      slotsNonArr := before.slotsNonArr.of_erase before.owned hlb (fun s' hneS hs' => by
        rw [hΓ'eq] at hs'
        simp only [Ctx.markDun, Ctx.addUniqOwn, Ctx.addOwn, hweaker₂.rset, Γ₁,
          Src.NatMap.contains, Src.NatMap.get?_erase, ite_eq_right hneS] at hs'
        exact hs')
      inLib := before.inLib
      primOk := hprimK
      joinsPrimOk := before.joinsPrimOk }
  exact CellsResultAt.prefix (Star.libStopped prog.libStopped star) hreach hpriv
    ⟨hlb.1, hstep.retained⟩ hlb hstep.kinds (Nat.le_add_right _ _)
    (next H' addresses' external retUniq priv (rslots.erase s) slotVals' jUniqs retDun jDuns
      ((ArrayUniq.eraseArgs uniqVars args).insert x) (live ++ [x]) Γ' Δ
      (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x (.loc H.size)) owned' lex
      ownedJoins sourceFunction function
      { source with rest := tail, env := source.env.insert x (.loc H.size) } after mem' context
      base bump' limit regionBytes slots' lists' callers sourceLookup activation heap')

/-- **`dst := ensureUnique src; k`** inside a library function. -/
theorem lib_ensureUnique_result (facts : CellsFunFacts F bodies P pairs slow)
    (dst src : Fir.Var)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp) (sourceJoins : List Fir.JEntry)
    (k : Own.Plain.Code)
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.ensureUnique dst src k) borrows
      bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  rw [show Own.Plain.eraseCode (.ensureUnique dst src k) =
    .bind dst (.arg (.var src)) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_arg]
  have htypedEU := before.typed
  simp only [Own.Plain.checkCode] at htypedEU
  have hstrictF : (!Own.Plain.mapHasEnsureUnique bodies) = false := by
    cases hs : (!Own.Plain.mapHasEnsureUnique bodies) with
    | false => rfl
    | true =>
      simp only [hs, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at htypedEU
      cases htypedEU
  simp only [hstrictF, Bool.false_eq_true, ↓reduceIte] at htypedEU
  obtain ⟨Γ', hEU, typed⟩ :
      ∃ Γ', Γ.ensureUnique dst src = .ok Γ' ∧
        checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs false true
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns = .ok () := by
    cases h1 : Γ.ensureUnique dst src with
    | error e => simp [h1, bind, Except.bind] at htypedEU
    | ok Γ' => simp only [h1, bind, Except.bind] at htypedEU; exact ⟨Γ', rfl, htypedEU⟩
  have scope : dst ∉ live ∧ Own.Plain.argIn live (.var src) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [dst])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true,
      and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  have hownedF := before.owned
  rw [hstrictF] at hownedF
  obtain ⟨logical, res, H', owned', hfirOk, hevalEU, st'F, hreach, hpriv⟩ :=
    Own.Plain.ensureUnique_step hownedF fresh hEU rfl
  have st' : Own.Plain.OwnedState (Own.Plain.signatures F) H' external (live ++ [dst]) Γ'
      (sourceEnv.insert dst logical) (ownedEnv.insert dst res) owned' lex Δ sourceJoins
      ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns := by
    rw [hstrictF]; exact st'F
  rw [hfirOk, Sem.Result.bind_ok]
  obtain ⟨hsrcAvail, havailSub⟩ := rcCtx_ensureUnique_avail_sub before.owned.pre.epochs hEU
  obtain ⟨aVal, wSrc, haOwn, hwSrc, -⟩ := before.owned.den src hsrcAvail
  have hlogEq : wSrc = logical := by
    simp only [Fir.evalRhs, Fir.Arg.eval, hwSrc, Sem.Result.ofOption,
      Sem.Result.ok.injEq] at hfirOk
    exact hfirOk
  subst wSrc
  obtain ⟨tail, head, continuation⟩ := cells_ensureUnique_continuation before.layout
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have frameLookup : source.env.get? src = some aVal := sub src aVal haOwn
  have hbnd : Own.Plain.EnvBounded H.size ownedEnv := fun z v hz =>
    before.frame.bounded z v (sub z v hz)
  have hreal : dst < funcFirst bodies source.fn sourceFunction :=
    checked_ensureUniq_realN adm.scopedProgram before.layout sourceLookup
  have hlt : source.fn < P.base.size := by
    rw [generate_size (checkScopedProgramN_generate adm.scopedProgram)]
    exact checkScopedProgramN_dense adm.scopedProgram sourceLookup
  obtain ⟨rest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨out, rest', hout, hrest', rfl⟩ := rcMapM_cons_ok hmap
  have hout' := hout
  obtain ⟨hisArr, -, rfl⟩ := cellsConsume_ensureUnique hout'
  have hcert : (cellsL F P).cert = (cellsArrL F).cert := by
    simp only [cellsL, NatCells.cellsLayout]
  obtain ⟨e, len, hvarSrc⟩ : ∃ e len, ((cellsL F P).cert.fn source.fn).var src = .arr e len := by
    cases hs : ((cellsL F P).cert.fn source.fn).var src with
    | arr e len => exact ⟨e, len, rfl⟩
    | _ => simp [ArrayUniq.isArrVar, ArrayUniq.isArrShape, hs] at hisArr
  have hkKind : (cellsL F P).arrKind source.fn src =
      Cfg.Rc.Raw.shapeElemKindToRt e.elemKind := by
    simp [Raw.ArrLayout.arrKind, Raw.ArrLayout.shapeArrKind, hvarSrc]
  have hrepSrc := before.shape.envRepOk src aVal hsrcAvail haOwn
  rw [hvarSrc] at hrepSrc
  obtain ⟨⟨fsA, hasA⟩, hc0A⟩ := arrRep_facts hrepSrc
  have hkA : ∀ l, aVal = .loc l →
      LiveArrKind addresses memory l ((cellsL F P).arrKind source.fn src) := by
    rw [hkKind]; exact ValRepOk_liveArrKind heap.arr.ready heap.arr.ordered hrepSrc
  have tagged : (libTablesOf F P pairs slow).varWidth source.fn src = none :=
    cells_aboveArr_tagged facts (by rw [← hcert, hvarSrc]; exact .inr ⟨e, len, rfl⟩)
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk : Fir.Shape.CodeOk F (cellsL F P).cert fs
      (.bind dst (.arg (.var src)) (Own.Plain.eraseCode k)) :=
    cellsCodeOk_of_nonCase hco0 (fun _ _ _ h => by cases h)
  obtain ⟨hrhsOk, hkOk⟩ := codeOk_bindArg_inv hcodeOk
  have hfsSrc : fs.var src = .arr e len := (href.var_arr_iff src e len).mpr hvarSrc
  have dstTagged : (libTablesOf F P pairs slow).varWidth source.fn dst = none := by
    refine cells_aboveArr_tagged facts ?_
    rw [← hcert]
    exact (rhsOk_argVar_aboveArr (by rw [hfsSrc]; exact .inr ⟨e, len, rfl⟩) hrhsOk rfl).le
      (href.var_le dst)
  obtain ⟨blk, hblk, hinstr⟩ := CellsCursor.instr_mem (R := libTablesOf F P pairs slow)
    (source := { source with rest := .bind dst (.fir (.call (ArrayUniq.ensureUniqId (layoutOf P)
      ((cellsL F P).arrKind source.fn src)) [.var src])) :: rest' })
    before.frame.lookup cursor rfl
  have notWord := cells_ensureUniq_notWord adm facts hlt before.frame.lookup hblk hinstr
  obtain ⟨_, -, -, hok⟩ := prog.wrappers
  have hconsA := ensureUnique_operand_refs before.owned hEU haOwn
  have hready : UnifiedAllocatorReady H addresses memory
      (fun l => (Own.Rc.holdRoots external (roots ++ slotVals) l - refsIn l [aVal]) +
        refsIn l [aVal]) context base bump limit slots lists :=
    heap.arr.ready.congr_external (funext fun l => by have := hconsA l; omega)
  have heval0 : Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 aVal) H 0 =
      .ok (res, H') := by
    simpa [Own.Plain.evalEnsureUnique, haOwn, Src.NatMap.get?_insert_self] using hevalEU
  rcases cells_ensureUniq_arrK_step (R := libTablesOf F P pairs slow)
      (source := { source with rest := .bind dst (.fir (.call (ArrayUniq.ensureUniqId
        (layoutOf P) ((cellsL F P).arrKind source.fn src)) [.var src])) :: rest' })
      before.frame.lookup cursor rfl (isElidedRcCall_libraryTables _ _ _ _)
      (cellsTablesOf_ensureUniq_abi F P pairs slow _).1
      (cellsTablesOf_ensureUniq_abi F P pairs slow _).2 tagged dstTagged hok
      (prog.runtime.wrapEnsureUniq _) (facts.defs source.fn function hlt before.frame.lookup)
      notWord
      (fun h => by
        simp only [libTablesOf, libraryTables, cellsTablesOf_eq, NatCells.cellTables,
          ArrayNative.arrOpWrapperId, ArrayNative.arrBase, Option.some.injEq] at h
        cases (cellsL F P).arrKind source.fn src with
        | boxed =>
          simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase,
            ArrayUniq.elemKindIndex] at h
          omega
        | packed pw =>
          cases pw <;> simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase,
            ArrayUniq.elemKindIndex] at h <;> omega)
      frameLookup hasA hc0A hkA heval0 before.frame.bounded hready heap.arr.ordered
      (before.frame.env.withRest _) hreal before.running callers with
    ⟨addresses', mem', bump', slots', lists', cost, after, hd, ready', hkeep,
      kinds, hresK, star, cur, rel⟩ | failed
  · have hlb : LiveBack H H' := liveBack_evalEnsureUnique hevalEU
    obtain ⟨hHok', hgrow, hresBnd⟩ :=
      Own.Plain.evalEnsureUnique_shape heap.arr.ordered hbnd hevalEU
    have hbalOwned : Balance H' (holdRoots external (owned' ++ slotVals)) [] := by
      intro l'; have := st'.counts l'
      simp only [holdRoots, refsIn, Nat.add_zero] at this ⊢; omega
    have hextEq : (fun l => (Own.Rc.holdRoots external (roots ++ slotVals) l - refsIn l [aVal]) +
        refsIn l [res]) = holdRoots external (owned' ++ slotVals) :=
      arr_balance_ext_eq (by simpa [unifiedCursorTokens] using ready'.idle.balance) hbalOwned
    obtain ⟨hctor', hresCtor⟩ :=
      ensureUnique_ctorOk heap.arr.compatible (arrValueCtorOk_of_asArr hasA hc0A) heval0
    have heap' : CellsHeapState P pairs H' addresses' mem' external (owned' ++ slotVals) context
        base bump' limit regionBytes slots' lists' :=
      ⟨⟨ready'.congr_external hextEq, hHok', hctor', heap.arr.extent⟩,
        PackedLitsAt.of_ensureUnique heap.packed heap.arr.ready kinds hlb heval0 hkA hresK⟩
    have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert dst res) := by
      intro y v hy
      by_cases hyd : y = dst
      · subst hyd; rw [Src.NatMap.get?_insert_self] at hy; cases hy; exact hresBnd
      · rw [Src.NatMap.get?_insert_ne _ _ hyd] at hy
        exact (before.frame.bounded y v hy).mono hgrow
    have nf : tail = [] → ∀ block, function.blocks[source.blk]? = some block →
        fusable (libTablesOf F P pairs slow).base (useCounts function) block = none := by
      intro ht
      exact LibConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
    have frame' : LibFrameState F P pairs slow lp' addresses' H'
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail, env := source.env.insert dst res } after
        (arrUniqSetsOf F bodies borrows uniqs true) :=
      { lookup := before.frame.lookup
        cursor := ⟨rest', hrest', cur⟩
        env := rel.withRest tail
        bounded := hbound'
        compatible := before.frame.compatible.bind dst hresCtor
        fused := fun block hb init c a a' hf hr => by
          rw [nf hr block hb] at hf; cases hf
        tested := fun block hb init c a a' hf _ _ hr => by
          rw [nf hr block hb] at hf; cases hf }
    have hparts := arrLayoutOk_parts adm.arrLayoutOk
    have hwf : (cellsL F P).cert.WF :=
      (congrArg (fun c : Fir.Shape.ShapeCert => c.WF) hcert).mpr hparts.checked.wf
    have hbox : Fir.ShapeInfer.allBoxedTableOk (cellsL F P).cert
        (Fir.ShapeInfer.allBoxedTable (cellsL F P).cert) = true :=
      (congrArg (fun c : Fir.Shape.ShapeCert =>
        Fir.ShapeInfer.allBoxedTableOk c (Fir.ShapeInfer.allBoxedTable c) = true) hcert).mpr
        hparts.allBoxedOk
    have hvalOkFs : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (fs.var dst) logical :=
      Fir.Proof.Shape.rhsSound hwf henvFs hrhsOk hfirOk
    have hvalOk : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
        (((cellsL F P).cert.fn source.fn).var dst) logical :=
      Fir.Proof.Shape.leSound Fir.Shape.arrEnc (cellsL F P).cert _ _ _ (href.var_le dst)
        hvalOkFs
    have hdenRes : Own.Proof.Den H' res logical := by
      obtain ⟨v', w', hv', hw', hd⟩ := st'.den dst (rcCtx_ensureUnique_avail_self hEU)
      rw [Src.NatMap.get?_insert_self] at hv' hw'
      cases hv'; cases hw'; exact hd
    have hresArrRep : RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        (.arr e len) res :=
      ensureUnique_resRep heap.arr.ready heap.arr.ordered kinds hlb hrepSrc
        (hbnd src aVal haOwn) heval0 ⟨logical, hdenRes⟩ (by rw [← hkKind]; exact hresK)
    have hresRep : RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        (((cellsL F P).cert.fn source.fn).var dst) res :=
      copy_resRep hbox href hrhsOk hfsSrc
        (codeFlows_bindVar (F := F) (cert := (cellsL F P).cert) before.shape.codeFlows) hvarSrc
        hresArrRep
    have hshapeAsBind : CellsShapeState F (cellsL F P) H addresses memory source.fn Γ sourceEnv
        ownedEnv sourceJoins ownedJoins (.bind dst (.arg (.var src)) k) :=
      ⟨before.shape.codeOk, before.shape.codeFlows, before.shape.arrCode,
        before.shape.noSwitchRaw, before.shape.envOk, before.shape.envRepOk,
        before.shape.immEnvRepOk, before.shape.joinsOk, before.shape.joinsImmRepOk⟩
    have shape' : CellsShapeState F (cellsL F P) H' addresses' mem' source.fn Γ'
        (sourceEnv.insert dst logical) (ownedEnv.insert dst res) sourceJoins ownedJoins k :=
      CellsShapeState.bind_update hshapeAsBind heap.arr.ready heap.arr.ordered kinds hlb hbnd
        ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩ hvalOk hresRep
        havailSub (fun z v hne ha hz => by
          obtain ⟨v', w', hv', _, hdw⟩ := st'.den z ha
          rw [Src.NatMap.get?_insert_ne _ _ hne] at hv'
          have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
          exact ⟨w', hdw⟩)
    have hprimK : NatCells.AllBinds NatCells.PrimOk (Own.Plain.eraseCode k) := by
      cases before.primOk with | bind _ hk => exact hk
    have activation : LibActivation F P pairs slow lp' H' addresses' mem' external
        (live ++ [dst]) Γ' Δ (sourceEnv.insert dst logical) (ownedEnv.insert dst res) owned' lex
        sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail, env := source.env.insert dst res } after
        borrows uniqs retUniq priv rslots slotVals jUniqs
        (arrUniqSetsOf F bodies borrows uniqs true)
        (Src.NatSet.insert (uniqVars.erase src) dst) (!Own.Plain.mapHasEnsureUnique bodies)
        (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns :=
      { owned := st'
        typed := by rw [hstrictF]; exact typed
        layout := continuation res
        frame := frame'
        shape := shape'
        scope := bodyScope
        running := hd
        noToList := fun hno => (code_hasToList_bind (before.noToList hno)).2
        joinsNoToList := before.joinsNoToList
        uok := before.uok.ensureUnique hEU
        uniqSetsOk := before.uniqSetsOk
        joinsUniqOk := before.joinsUniqOk
        uniqDecsOk := before.uniqDecsOk
        joinsDecsOk := before.joinsDecsOk
        projNotIn := before.projNotIn.of_ensureUnique (projOf_none_of_fresh before.owned fresh).1
          hEU
        slotsNonArr := before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
          rw [rset_ensureUnique hEU] at hs; exact hs)
        inLib := before.inLib
        primOk := hprimK
        joinsPrimOk := before.joinsPrimOk }
    exact CellsResultAt.prefix (Star.libStopped prog.libStopped star) hreach hpriv ⟨hgrow, hkeep⟩
      hlb kinds (Nat.le_add_right _ _)
      (next H' addresses' external retUniq priv rslots slotVals jUniqs retDun jDuns
        (Src.NatSet.insert (uniqVars.erase src) dst) (live ++ [dst]) Γ' Δ
        (sourceEnv.insert dst logical) (ownedEnv.insert dst res) owned' lex ownedJoins
        sourceFunction function { source with rest := tail, env := source.env.insert dst res }
        after mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
        activation heap')
  · exact CellsResultAt.of_failsHeap (FailsHeap.libStopped prog.libStopped failed)

end LibRc

/-! ## Control rows: `trap` and `ret` -/

section LibTrapRet
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp' lp : Lir.Program} {clock : Nat}

/-- **`.trap`** inside a library function. -/
theorem lib_trap_result
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp) (sourceJoins : List Fir.JEntry) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins .trap borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers _ before _
  show CellsResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins .trap)
    _ _ _ _ _ _ _ _
  rw [Fir.eval_trap]
  obtain ⟨fd, scopeNames, params, acc, next, supply, lower, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let block : Cfg.Block := { params, body := acc.reverse, term := .trap }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  obtain ⟨body, -, targetBlock⟩ := before.consumedBlock adm lookup blockLookup
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  have hsrc : { source with rest := [] } = source := libFrame_rest finished
  rw [hsrc] at position
  exact .inl ⟨0, _, .refl _, by
    rw [step_libStopped prog.libStopped, CellsCursor.trap before.frame.lookup targetBlock position
      finished rfl before.running memory context callers]
    split <;> rfl⟩

/-- **`.ret arg`** inside a library function. -/
theorem lib_ret_result (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp) (sourceJoins : List Fir.JEntry) (arg : Fir.Arg) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.ret arg) borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨value, logical, ownValue, sourceValue, den, balance, heap', retNoPriv, uniqRet, dunRet,
    hretValOk, hretRepOk0⟩ := before.ret_value adm heap
  obtain ⟨b, consumedBlock, hb, finished, position, nativeRange, sub⟩ :=
    before.term_site adm (term := .ret arg)
      (fun _ _ _ _ _ _ _ layout cursor =>
        ⟨by simpa only [skeleton, Cfg.Proof.spine] using cursor,
          by simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout⟩)
  have frameValue := Cfg.Proof.evalArg_sub sub ownValue
  obtain ⟨compatible, wordRet, hfit1⟩ := before.ret_operand facts sourceLookup consumedBlock hb
    nativeRange frameValue den sourceValue hretValOk
  rcases CellsCursor.ret before.frame.lookup consumedBlock position finished hb before.frame.env
      (facts.immT source.fn function before.frame.lookup)
      (facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup)
      frameValue (.cons hfit1 (.nil _)) (heap'.slowHeap balance) before.running callers with
    ⟨cost, after, word, mem', bump', slots', lists', trace, hslot, ret, step⟩ | failure
  · have hres : Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode (.ret arg)) =
        .ok logical := by
      simp only [Own.Plain.eraseCode, Fir.eval_ret, sourceValue, Sem.Result.ofOption]
    exact cellsResultAt_of_ret hres (facts.retWidth source.fn nativeRange) den balance step hslot
      ((RetAt.libStopped_iff prog.libStopped).mp ret) (Star.libStopped prog.libStopped trace)
      wordRet compatible retNoPriv uniqRet dunRet hretValOk heap'.arr.ready heap'.arr.ordered
      hretRepOk0
  · exact CellsResultAt.of_failsHeap (FailsHeap.libStopped prog.libStopped failure)

end LibTrapRet

/-! ## Control row: `jump` -/

section LibJump
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp' lp : Lir.Program}

/-- The machine side of `.jmp j args` inside a library function on `lp'`. -/
theorem lib_jump_entry {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx}
    {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {j : Fir.JoinId}
    {args : List Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (facts : CellsFunFacts F bodies P pairs slow)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.jmp j args)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      strictCtor0 duns retDun jDuns)
    {eo : Own.Plain.JEntry} {resto : List Own.Plain.JEntry}
    (found : Own.Plain.lookupJ j ownedJoins = some (eo, resto))
    {vs : List Own.RVal} (arguments : Own.evalArgs ownedEnv args = some vs)
    (arity : vs.length = eo.params.length)
    (hfit : (∀ (i : Nat) p v, eo.params[i]? = some p → vs[i]? = some v →
        (cellsW F P).mem source.fn p = true → NatCells.WordLits.IsWord v) →
      NatCells.TaggedArgsOk (cellsW F P) source.fn
        (eo.params.map ((libTablesOf F P pairs slow).varWidth source.fn)) args →
      ArgsFit (libTablesOf F P pairs slow) source.fn
        (eo.params.map ((libTablesOf F P pairs slow).varWidth source.fn)) args vs)
    {ext : Nat → Nat} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (inv : SlowHeap (ArrBodyCtorOk (arrTablesOf P pairs)) H addresses memory ext context base
      bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ (after : Cfg.Frame) (final : Lir.Frame) (cost : Nat) (mem' : X86.Memory)
        (bump' : Lir.Word) (slots' : List Slot) (lists' : Nat → List Lir.Word),
      At F P after (Own.bindAll eo.env eo.params vs) (eo.after resto) eo.body .leaf ∧
      LibFrameState F P pairs slow lp' addresses H (funcFirst bodies source.fn sourceFunction)
        function after final (arrUniqSetsOf F bodies borrows uniqs true) ∧
      Sem.Star (Lir.semStep lp') { mem := memory, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context, stack := final :: callers } ∧
      eo.charged.toNat ≤ cost ∧ final.dsts = [] ∧ after.fn = source.fn ∧
      SlowStep (ArrBodyCtorOk (arrTablesOf P pairs)) H addresses memory H addresses mem' ext
        context base bump' limit regionBytes slots' lists') ∨
    FailsHeap lp' { mem := memory, ctx := context, stack := target :: callers } := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, sourceRange, sourceLayout,
    cursor, sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  obtain ⟨bj, scope', ps, loEntry, loBody, bodyFirst, label, idEq, previous, lower,
    paramsEq, chargeRec, bodyLayout, savedSub, savedBelow, psLower, bodyLower, bodySlot, psUpper,
    bodyNames, bodyVb, bodyRc, hbj⟩ := joins.lookup found
  let edge : Cfg.Edge := { target := bj, args, back := eo.charged }
  let block : Cfg.Block := { params, body := acc.reverse, term := .jump edge }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.jumpTerm, Cfg.Fun.block?, label, edge, block]
      using sourceLayout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  obtain ⟨terminal, targetLookup⟩ := Cfg.Proof.impl_head bodyLayout
  let targetBlock : Cfg.Block := {
    params := ps
    body := Cfg.Proof.spine (skeleton P.base.size bodyFirst eo.body F.ctors slotBase)
    term := terminal }
  have targetLookup' : fd.blocks[bj]? = some targetBlock := by
    simpa only [Cfg.Fun.block?, List.reverse_nil, List.nil_append] using targetLookup
  obtain ⟨blockBody, -, consumedBlock⟩ := before.consumedBlock admission lookup blockLookup
  obtain ⟨targetBody, targetMapping, consumedTarget⟩ :=
    consumed_blockAt admission lookup before.frame.lookup targetLookup'
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  rw [libFrame_rest finished] at position
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramN_generate admission.scopedProgram)
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
  have frameArgs : Own.evalArgs source.env args = some vs :=
    Cfg.Proof.evalArgs_sub sub arguments
  have member : edge ∈ ({ block with body := blockBody } : Cfg.Block).term.edges := by
    simp [block, Cfg.Term.edges]
  have blockMem : ({ block with body := blockBody } : Cfg.Block) ∈ function.blocks :=
    List.mem_of_getElem? consumedBlock
  have hwordT := cells_edgeWord
    (facts.funOk source.fn function nativeRange before.frame.lookup) blockMem member
    consumedTarget frameArgs before.frame.env.wl
  have hpsEq : ({ targetBlock with body := targetBody } : Cfg.Block).params.map Prod.fst =
      eo.params := paramsEq.symm
  have hword : ∀ (i : Nat) p v, eo.params[i]? = some p → vs[i]? = some v →
      (cellsW F P).mem source.fn p = true → NatCells.WordLits.IsWord v := by
    intro i p v hp hv hm
    exact hwordT i p v (by rw [hpsEq]; exact hp) hv hm
  have hargsLen : args.length ≤
      ({ targetBlock with body := targetBody } : Cfg.Block).params.length :=
    Nat.le_of_eq (by rw [← Own.evalArgs_length ownedEnv arguments, arity, ← hpsEq,
      List.length_map])
  have htag : NatCells.TaggedArgsOk (cellsW F P) source.fn
      (eo.params.map ((libTablesOf F P pairs slow).varWidth source.fn)) args := by
    rw [← hpsEq]
    exact taggedArgs_of_params ((facts.boxTerm source.fn function sourceFunction nativeRange
      before.frame.lookup sourceLookup _ blockMem).1 edge member _ consumedTarget) hargsLen
  have hpw : (libTablesOf F P pairs slow).paramWidths source.fn edge.target =
      (({ targetBlock with body := targetBody } : Cfg.Block).params.map Prod.fst).map
        ((libTablesOf F P pairs slow).varWidth source.fn) :=
    cellsTablesOf_paramWidths_block (F := F) (slow := slow) nativeRange
      before.frame.lookup consumedTarget
  have hfit' : ArgsFit (libTablesOf F P pairs slow) source.fn
      ((libTablesOf F P pairs slow).paramWidths source.fn edge.target) args vs := by
    rw [hpw, hpsEq]
    exact hfit hword htag
  have hlen : ({ targetBlock with body := targetBody } : Cfg.Block).params.length =
      vs.length := by
    dsimp only [targetBlock]; rw [arity, paramsEq]; simp
  have hps : ∀ p ∈ ({ targetBlock with body := targetBody } : Cfg.Block).params,
      p.1 < funcFirst bodies source.fn sourceFunction := fun p hp =>
    checked_block_paramsN admission.scopedProgram sourceRange sourceLookup lookup targetLookup'
      p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hdefs : (function.blocks.flatMap Cfg.Check.blockDefs).Nodup :=
    WordDefs.defsNodup_sound
      (WordDefs.programDefsNodup_fun (lowerFunctions_defsNodup admission.lowering) nativeRange
        before.frame.lookup)
  have imm' := ImmEnv.bindAll (values := vs) before.frame.env.imm
    (fun x hx => immVarsOf_param hdefs consumedTarget hx)
  have wl' : NatCells.WordLits.FrameWL (cellsW F P)
      { fn := source.fn, blk := edge.target,
        rest := ({ targetBlock with body := targetBody } : Cfg.Block).body,
        env := Own.bindAll source.env
          (({ targetBlock with body := targetBody } : Cfg.Block).params.map Prod.fst) vs } :=
    FrameWL.bindAll before.frame.env.wl hwordT rfl rfl
  rcases CellsCursor.jump_step before.frame.lookup consumedBlock position finished rfl
      consumedTarget before.frame.env (facts.immT source.fn function before.frame.lookup)
      (facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup)
      frameArgs hfit' hpw hlen hps imm' wl'
      (fun _ _ _ _ h0 => absurd h0 (Nat.ne_of_gt hbj)) inv before.running callers with
    ⟨cost, offset, env', mem', bump', slots', lists', costBound, trace, nextCursor, nextEnv,
      step⟩ | failure
  · let after : Cfg.Frame := { source with
      blk := bj
      rest := targetBlock.body
      env := Own.bindAll source.env (ps.map Prod.fst) vs }
    let final : Lir.Frame := { fn := source.fn, label := offset, pos := 0, env := env' }
    have restored : At F P after (Own.bindAll eo.env eo.params vs) (eo.after resto) eo.body
        .leaf := by
      refine ⟨fd, _, ps, [], bj + 1, bodyFirst, loBody, slotBase, lookup, sourceRange, bodyLayout,
        rfl, ?_, ?_, ⟨bodySlot, loSlot.2.1, Nat.zero_lt_succ _⟩, SlotSub.leaf slotBase _, bodyNames,
        bodyVb, bodyRc, ?_⟩
      · rw [paramsEq]; exact Cfg.Proof.Sub.bindAll savedSub _ _
      · apply Cfg.Proof.below_bindAll
          (fun y value hy => Nat.lt_of_lt_of_le (savedBelow y value hy) bodyLower) ?_ vs
        intro y hy; rw [paramsEq] at hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; exact psUpper p hp
      · have agree : ∀ y, y < loEntry →
            (Own.bindAll source.env (ps.map Prod.fst) vs).get? y = source.env.get? y := by
          intro y hy
          apply Cfg.Proof.bindAll_get_notin
          intro memberY
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp memberY
          exact (Nat.not_lt_of_ge (psLower p hp)) hy
        have tail := (previous.agree agree).mono bodyLower
        unfold Own.Plain.JEntry.after
        cases recCase : eo.isRec with
        | false => simpa [recCase] using tail
        | true =>
          simp only [↓reduceIte]
          have self := Joins.cons (e := { eo with charged := true }) (ps := ps) (bj := bj)
            (previous.agree agree) bodyLower paramsEq (fun _ => recCase)
            (by simpa [recCase] using bodyLayout)
            (fun y value hy => by rw [agree y (savedBelow y value hy)]; exact savedSub y value hy)
            savedBelow psLower bodyLower bodySlot psUpper bodyNames bodyVb bodyRc hbj
          simpa [recCase] using self
    have compatible := before.frame.compatible.args (edge_live consumedBlock member) frameArgs
    have bounded := before.frame.bounded.args args frameArgs
    have emptyBody : targetBlock.body = [] → targetBody = [] := fun hnil => by
      rw [hnil] at targetMapping
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at targetMapping
      exact targetMapping.symm
    have frame : LibFrameState F P pairs slow lp' addresses H
        (funcFirst bodies source.fn sourceFunction) function after final
        (arrUniqSetsOf F bodies borrows uniqs true) :=
      { lookup := before.frame.lookup
        cursor := ⟨targetBody, targetMapping, nextCursor⟩
        env := nextEnv.withRest targetBlock.body
        bounded := before.frame.bounded.bindAll _ bounded
        compatible := before.frame.compatible.bindAll _ _ compatible
        fused := fun blk hb0 init c a a' hf hr => by
          rw [consumedTarget] at hb0; cases hb0
          exact absurd (emptyBody hr) (fusable_body_ne_nil hf)
        tested := fun blk hb0 init c a a' hf _ _ hr => by
          rw [consumedTarget] at hb0; cases hb0
          exact absurd (emptyBody hr) (fusable_body_ne_nil hf) }
    exact .inl ⟨after, final, cost, mem', bump', slots', lists', restored, frame, trace,
      costBound, rfl, rfl, step⟩
  · exact .inr failure

/-- **`.jmp j args`** inside a library function. -/
theorem lib_jump_result {clock : Nat} (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    (smaller : ∀ k, k < clock → LibPhysicalAtClock F P pairs slow lp' lp k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    (sourceJoins : List Fir.JEntry) (j : Fir.JoinId) (args : List Fir.Arg)
    (next : ∀ (entry : Fir.JEntry) (rest : List Fir.JEntry),
      Fir.lookupJ j sourceJoins = some (entry, rest) → entry.charged = false →
      ∀ body : Own.Plain.Code, Own.Plain.eraseCode body = entry.body →
      LibPhysicalCode F P pairs slow lp' lp clock (entry.after rest) body borrows bodies uniqs
        (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.jmp j args) borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  show CellsResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.jmp j args)) _ _ _ _ _ _ _ _
  rw [Fir.eval_jmp]
  obtain ⟨captured, Γ₁, Γ₂, hΔ, h1, h2, h3⟩ := Own.Plain.checkCode_jmp_with before.typed
  cases found : Fir.lookupJ j sourceJoins with
  | none => simp only [Sem.Result.ofOption, Sem.Result.bind]; trivial
  | some pair =>
    obtain ⟨entry, rest⟩ := pair
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    obtain ⟨vs, ws, eo, resto, ownArgs, sourceArgs, lengths, ownedLookup, params, charged, hds,
      havArgs, body⟩ := arr_jump_body_refs before.owned hΔ h1 h2 h3
        (Own.Plain.checkCode_jmp_dun before.typed) found
    obtain ⟨skeys, hsk, hsr⟩ := before.owned.slotRoots
    have hw1 : Γ₁.Weaker Γ := by
      split at h1
      · exact Own.Plain.Ctx.takeArgs_weaker h1
      · exact Own.Plain.Ctx.takeOwnedUniqueArgs_weaker h1
    have hsnil := (hsk.same ((Own.Plain.Ctx.takeVars_weaker h2).rset.trans
      hw1.rset)).closed_nil (Own.Plain.closed_rset h3)
    subst hsnil
    have hsv := Own.Plain.EnvRoots.nil_inv hsr
    subst hsv
    simp only [sourceArgs, Sem.Result.bind_ok]
    by_cases length : ws.length = entry.params.length
    · obtain ⟨Δb, Γb, lexd, lexb, owned', state, typed, erased, scope, refs,
        hΓbCases, hLexAgree, hLexFresh, hparamU, hpnuJ⟩ := body length
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, sub, -⟩ := before.layout
      have arity : vs.length = eo.params.length := by rw [params, lengths]; exact length
      obtain ⟨fsJ, hrefJ, hpsOkJ, hvalsOk, shapeJ⟩ := cells_jump_shape before.shape
        ((congrArg (fun c : Fir.Shape.ShapeCert =>
          Fir.ShapeInfer.allBoxedTableOk c (Fir.ShapeInfer.allBoxedTable c) = true)
          (cellsL_cert F P)).mpr (arrLayoutOk_parts adm.arrLayoutOk).allBoxedOk)
        found ownedLookup params ownArgs sourceArgs havArgs hΓbCases hLexAgree hLexFresh
        state.immOk erased
      have hfit := cells_jump_fit facts (H := H) before.shape.envOk hrefJ hpsOkJ hvalsOk
        (Cfg.Proof.evalArgs_sub sub ownArgs) sourceArgs hds
        (by rw [← Own.evalArgs_length ownedEnv ownArgs, lengths]; exact length)
      have heap' : CellsHeapState P pairs H addresses memory external owned'
          context base bump limit regionBytes slots lists :=
        ⟨⟨by rw [← holdRoots_sameRefs refs]; simpa using heap.arr.ready, heap.arr.ordered,
          heap.arr.compatible, heap.arr.extent⟩, heap.packed⟩
      have balance : Balance H external owned' :=
        refs.balance (by simpa using before.owned.counts)
      rcases lib_jump_entry adm facts sourceLookup before ownedLookup ownArgs arity
          (by rw [params]; exact fun hw ht => argsFit_toLib (hfit hw ht)) (heap'.slowHeap balance)
          callers with entered | failure
      · obtain ⟨⟨afn, ablk, arest, aenv⟩, final, cost, mem', bump', slots', lists',
          afterLayout, afterFrame, trace, costBound, running, sameFn, step⟩ := entered
        dsimp only at sameFn
        subst sameFn
        have hmemE := lookupJ_mem found
        have hmemO := lookupJ_own_mem ownedLookup
        have shape' := shapeJ.move heap'.arr.ready heap'.arr.ordered step.kinds
          (fun x v hx hv => by
            obtain ⟨v', w, hv', -, hd⟩ := state.den x hx
            exact ⟨w, (Option.some.inj (hv'.symm.trans hv)) ▸ hd⟩)
        have hprimE : NatCells.AllBinds NatCells.PrimOk entry.body :=
          before.joinsPrimOk entry hmemE.1
        have activation : LibActivation F P pairs slow lp' H addresses mem' external
            (lexd ++ entry.params) Γb Δb (Fir.bindAll entry.env entry.params ws)
            (Own.bindAll eo.env eo.params vs) owned' lexb (entry.after rest) (eo.after resto)
            eo.body (funcFirst bodies source.fn sourceFunction) function
            ⟨source.fn, ablk, arest, aenv⟩ final borrows uniqs retUniq priv .leaf [] jUniqs
            (arrUniqSetsOf F bodies borrows uniqs true)
            (ArrayUniq.joinEntryUniq eo.params (jUniqs.getD eo.id []))
            (!Own.Plain.mapHasEnsureUnique bodies)
            (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns := {
          owned := state
          typed := typed
          layout := afterLayout
          frame := afterFrame
          shape := shape'
          scope := by rw [erased]; exact scope
          running := running
          noToList := fun hno => by
            rw [erased]; exact (lookupJ_hasToList (before.joinsNoToList hno) found).1
          joinsNoToList := fun hno => (lookupJ_hasToList (before.joinsNoToList hno) found).2
          uok := by rw [params, hmemO.2.1]; exact ArrayUniq.UOk.joinEntry hparamU
          uniqSetsOk := before.joinsUniqOk eo hmemO.1
          joinsUniqOk := fun je hje => by
            rcases hmemO.2.2 je hje with hmem | rfl
            · exact before.joinsUniqOk je hmem
            · exact before.joinsUniqOk eo hmemO.1
          uniqDecsOk := before.joinsDecsOk eo hmemO.1
          joinsDecsOk := fun je hje => by
            rcases hmemO.2.2 je hje with hmem | rfl
            · exact before.joinsDecsOk je hmem
            · exact before.joinsDecsOk eo hmemO.1
          projNotIn := hpnuJ _
          slotsNonArr := SlotsNonArr.empty
          inLib := before.inLib
          primOk := by rw [erased]; exact hprimE
          joinsPrimOk := fun je hje => by
            rcases hmemE.2 je hje with hmem | rfl
            · exact before.joinsPrimOk je hmem
            · exact hprimE }
        have heapAfter : CellsHeapState P pairs H addresses mem' external (owned' ++ [])
            context base bump' limit regionBytes slots' lists' := by
          rw [List.append_nil]; exact (CellsHeapState.of_slowHeap step.inv).1
        have hreach : Own.Plain.ReachablePreserved H H external :=
          Own.Plain.ReachablePreserved.refl H external
        have hpriv : Own.Plain.PrivPreserved H H priv := Own.Plain.PrivPreserved.refl
        have history : HeapHistory H.size addresses H.size addresses :=
          ⟨Nat.le_refl _, fun _ _ => rfl⟩
        have traceLp := Star.libStopped prog.libStopped trace
        simp only [Fir.jumpTo, ite_eq_left length]
        rw [← erased]
        cases isCharged : entry.charged with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnext := next entry rest found isCharged eo.body erased H addresses external
            retUniq priv .leaf [] jUniqs retDun jDuns
            (ArrayUniq.joinEntryUniq eo.params (jUniqs.getD eo.id [])) (lexd ++ entry.params) Γb
            Δb _ _ owned' lexb _ sourceFunction function
            ⟨source.fn, ablk, arest, aenv⟩ final mem' context base bump' limit
            regionBytes slots' lists' callers sourceLookup activation heapAfter
          exact CellsResultAt.prefix traceLp hreach hpriv history (LiveBack.refl H) step.kinds
            (by omega) hnext
        | true =>
          simp only [↓reduceIte]
          have hcost1 : 1 ≤ cost := by
            simpa only [charged, isCharged, Bool.toNat_true] using costBound
          cases clock with
          | zero =>
            simp only [Sem.later_zero]
            exact CellsTimeoutOrHeap.star traceLp (fun h => by omega)
          | succ k =>
            simp only [Sem.later_succ]
            have hnext := smaller k (Nat.lt_succ_self _) (entry.after rest) eo.body H addresses
              external retUniq priv .leaf [] jUniqs retDun jDuns
              (ArrayUniq.joinEntryUniq eo.params (jUniqs.getD eo.id [])) (lexd ++ entry.params)
              Γb Δb _ _ owned' lexb _ sourceFunction function
              ⟨source.fn, ablk, arest, aenv⟩ final mem' context base bump'
              limit regionBytes slots' lists' callers sourceLookup activation heapAfter
            exact CellsResultAt.prefix traceLp hreach hpriv history (LiveBack.refl H) step.kinds
              (by omega) hnext
      · exact CellsResultAt.of_failsHeap (FailsHeap.libStopped prog.libStopped failure)
    · simp only [Fir.jumpTo, ite_eq_right length]; trivial

end LibJump

/-! ## Control row: `case` -/

section LibCase

private theorem libCase_firCase_primOk {P : Fir.Var → Fir.Rhs → Prop} {key : Key.CtorKey}
    {alts : List Fir.Alt} {d : Option Fir.Code} {body : Fir.Code}
    (hal : ∀ a ∈ alts, NatCells.AllBinds P a.body)
    (hd : ∀ c, d = some c → NatCells.AllBinds P c)
    (hsel : firCase key alts d = some body) : NatCells.AllBinds P body := by
  induction alts with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel
      subst hsel
      exact hd c rfl
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel
        subst hsel
        exact hal ⟨k, b⟩ (List.mem_cons_self ..)
      · exact ih (fun a' ha' => hal a' (List.mem_cons_of_mem _ ha')) hsel

private theorem libCase_ownCase_erase (x : Fir.Var) (key : Key.CtorKey) {Δ : JCtx} {Γ : Ctx}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : Own.Plain.JUniq} {allowUniqReset natCells : Bool}
    {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun} :
    ∀ (alts : List Own.Plain.Alt) (d : Option Own.Plain.Code),
    Own.Plain.checkAlts Δ Γ x alts borrows uniqs retUniq ctors known jUniqs allowUniqReset
      natCells duns retDun jDuns = .ok () →
    Own.Plain.checkOpt Δ Γ d borrows uniqs retUniq ctors known jUniqs allowUniqReset
      natCells duns retDun jDuns = .ok () →
    ∀ fbody, firCase key (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt d) = some fbody →
    ∃ body Γb, ownCase key alts d = some body ∧ Own.Plain.eraseCode body = fbody ∧
      checkCode Δ Γb body borrows uniqs retUniq ctors known jUniqs allowUniqReset
        natCells duns retDun jDuns = .ok () ∧
      (Γb = Γ ∨ Γb = Γ.setCtor x key)
  | [], none, _, _, fbody, h => by simp [Own.Plain.eraseAlts, Own.Plain.eraseOpt, firCase] at h
  | [], some c, _, ho, fbody, h => by
    simp only [Own.Plain.eraseAlts, Own.Plain.eraseOpt, firCase, Option.some.injEq] at h
    exact ⟨c, Γ, rfl, h, by simpa [Own.Plain.checkOpt] using ho, Or.inl rfl⟩
  | .mk tag b :: rest, d, ha, ho, fbody, h => by
    obtain ⟨tb, tr⟩ := Own.Plain.checkAlts_cons ha
    simp only [Own.Plain.eraseAlts, firCase] at h
    by_cases ht : tag = key
    · subst ht
      simp only [↓reduceIte, Option.some.injEq] at h
      exact ⟨b, Γ.setCtor x tag, by simp [ownCase], h, tb, Or.inr rfl⟩
    · simp only [ht, ↓reduceIte] at h
      obtain ⟨body, Γb, chosen, erased, typed, hΓb⟩ :=
        libCase_ownCase_erase x key rest d tr ho fbody h
      exact ⟨body, Γb, by simp [ownCase, ht, chosen], erased, typed, hΓb⟩

private theorem libCase_firCase_hasToList {key : Key.CtorKey} {alts : List Fir.Alt}
    {d : Option Fir.Code} {body : Fir.Code}
    (hal : Fir.altsHaveToList alts = false) (hd : Fir.optHasToList d = false)
    (hsel : firCase key alts d = some body) : body.hasToList = false := by
  induction alts with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel
      subst hsel; simpa [Fir.optHasToList] using hd
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [Fir.altsHaveToList, Bool.or_eq_false_iff] at hal
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hal.1
      · exact ih hal.2 hsel

private theorem libCase_firCase_codeFlows {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {tbl : Array Bool} {fs : Fir.Shape.FunShapes} {key : Key.CtorKey} {alts : List Fir.Alt}
    {d : Option Fir.Code} {body : Fir.Code}
    (hal : Fir.ShapeInfer.altsFlowsData F cert tbl fs alts = true)
    (hd : Fir.ShapeInfer.optFlowsData F cert tbl fs d = true)
    (hsel : firCase key alts d = some body) :
    Fir.ShapeInfer.codeFlowsData F cert tbl fs body = true := by
  induction alts with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel
      subst hsel; simpa [Fir.ShapeInfer.optFlowsData] using hd
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [Fir.ShapeInfer.altsFlowsData, Bool.and_eq_true] at hal
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hal.1
      · exact ih hal.2 hsel

private theorem libCase_firCase_arrCode {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {key : Key.CtorKey} {alts : List Fir.Alt}
    {d : Option Fir.Code} {body : Fir.Code}
    (hal : Raw.arrAltsConsistent F cert fs alts = true)
    (hd : Raw.arrOptConsistent F cert fs d = true)
    (hsel : firCase key alts d = some body) :
    Raw.arrCodeConsistent F cert fs body = true := by
  induction alts with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel
      subst hsel; simpa [Raw.arrOptConsistent] using hd
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [Raw.arrAltsConsistent, Bool.and_eq_true] at hal
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hal.1
      · exact ih hal.2 hsel

private theorem libCase_firCase_codeOk {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {key : Key.CtorKey} {alts : List Fir.Alt} {d : Option Fir.Code}
    {body : Fir.Code}
    (hal : Fir.Shape.AltsOk F cert fs alts) (hd : Fir.Shape.OptOk F cert fs d)
    (hsel : firCase key alts d = some body) : Fir.Shape.CodeOk F cert fs body := by
  induction alts with
  | nil =>
    cases hd with
    | absent => simp [firCase] at hsel
    | present hc => simp only [firCase, Option.some.injEq] at hsel; subst hsel; exact hc
  | cons a rest ih =>
    cases hal with
    | cons hb hrest =>
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hb
      · exact ih hrest hsel

private theorem libCase_firCase_codeOkBound {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {fact : Fir.Shape.NatBoundFact}
    {key : Key.CtorKey} {alts : List Fir.Alt} {d : Option Fir.Code} {body : Fir.Code}
    (hal : Fir.Shape.AltsOkBound F cert fs fact alts) (hd : Fir.Shape.OptOk F cert fs d)
    (hsel : firCase key alts d = some body) :
    Fir.Shape.CodeOk F cert fs body ∨
      (fact.matchesKey F.known key = true ∧
        Fir.Shape.CodeOk F cert (fs.refineVar fact.var fact.bound) body) := by
  induction alts with
  | nil =>
    cases hd with
    | absent => simp [firCase] at hsel
    | present hc => simp only [firCase, Option.some.injEq] at hsel; subst hsel; exact .inl hc
  | cons a rest ih =>
    cases a with
    | mk k b =>
      cases hal with
      | cons hb hrest =>
        simp only [firCase] at hsel
        split at hsel
        · rename_i hkeq
          simp only [Option.some.injEq] at hsel; subst hsel; subst hkeq
          cases hm : fact.matchesKey F.known k with
          | false => simp only [hm, Bool.false_eq_true, ↓reduceIte] at hb; exact .inl hb
          | true => simp only [hm, ↓reduceIte] at hb; exact .inr ⟨rfl, hb⟩
        · exact ih hrest hsel

private theorem libCase_firCase_nonNatSwitchVars {K : Lam.Known} {key : Key.CtorKey}
    {alts : List Fir.Alt} {d : Option Fir.Code} {body : Fir.Code}
    (hsel : firCase key alts d = some body) {s : Src.NatSet} {y : Nat}
    (hy : (Raw.nonNatSwitchVars K body .leaf).contains y = true) :
    (Raw.nonNatSwitchOpt K d (Raw.nonNatSwitchAlts K alts s)).contains y = true := by
  induction alts generalizing s with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel; subst hsel
      exact nonNatSwitchVars_of_leaf K c s y hy
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel
        exact nonNatSwitchOpt_mono K d _ y
          (nonNatSwitchAlts_mono K rest _ y (nonNatSwitchVars_of_leaf K b s y hy))
      · exact ih hsel

private theorem libCase_uniqSetsOk {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    {jUniqs : Own.Plain.JUniq} {umap : ArrayUniq.UniqSetMap} {U : Src.NatSet}
    {key : Key.CtorKey} {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code}
    {body : Own.Plain.Code}
    (hal : ArrayUniq.UniqSetsOkAlts uniqs ctors jUniqs umap U alts)
    (hd : ArrayUniq.UniqSetsOkOpt uniqs ctors jUniqs umap U dflt)
    (hch : ownCase key alts dflt = some body) :
    ArrayUniq.UniqSetsOk uniqs ctors jUniqs umap U body := by
  induction alts with
  | nil =>
    cases dflt with
    | none => simp [ownCase] at hch
    | some c => simp only [ownCase, Option.some.injEq] at hch; subst hch; exact hd
  | cons a rest ih =>
    cases a with | mk k b =>
    simp only [ownCase] at hch
    split at hch
    · cases hch; exact hal.1
    · exact ih hal.2 hch

private theorem libCase_uniqDecsOk {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    {jUniqs : Own.Plain.JUniq} {umap : DropUniq.UniqDecMap} {U : Src.NatSet}
    {x : Fir.Var} {key : Key.CtorKey} {alts : List Own.Plain.Alt}
    {dflt : Option Own.Plain.Code} {body : Own.Plain.Code}
    (h : DropUniq.UniqDecsOkSome uniqs ctors jUniqs umap U (.case x alts dflt))
    (hch : ownCase key alts dflt = some body) :
    DropUniq.UniqDecsOkSome uniqs ctors jUniqs umap U body := by
  obtain ⟨sb, hal, hd⟩ := h.alts
  refine ⟨sb, ?_⟩
  clear h
  induction alts with
  | nil =>
    cases dflt with
    | none => simp [ownCase] at hch
    | some c => simp only [ownCase, Option.some.injEq] at hch; subst hch; exact hd
  | cons a rest ih =>
    cases a with | mk k b =>
    simp only [ownCase] at hch
    split at hch
    · cases hch; exact hal.1
    · exact ih hch hal.2

private theorem libCase_armEdges_args_nil (alts : List Own.Alt) :
    ∀ (next : Nat) (ke : Key.CtorKey × Cfg.Edge),
      ke ∈ Cfg.Lower.armEdges next alts → ke.2.args = [] := by
  induction alts with
  | nil => intro _ _ hm; cases hm
  | cons a rest ih =>
    cases a with
    | mk _ body =>
      intro next ke hm
      simp only [Cfg.Lower.armEdges, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · rfl
      · exact ih _ ke hm'

private theorem libCase_armEdges_keys (n first : Nat) (ctors : List Lam.CtorInfo)
    (sb : Nat) (alts : List Own.Plain.Alt) (next : Nat) :
    (Cfg.Lower.armEdges next (skeletonAlts n first alts ctors sb)).map Prod.fst =
      (Own.Plain.eraseAlts alts).map (·.key) := by
  induction alts generalizing first next with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | mk key body =>
      simp only [skeletonAlts, Own.Plain.eraseAlts, Cfg.Lower.armEdges, List.map_cons]
      exact congrArg (key :: ·) (ih _ _)

private theorem libCase_edges {F : Fir.Program} {P : Program} {source : Cfg.Frame}
    {ρ : Own.Env} {saved : List Own.Plain.JEntry} {x : Fir.Var} {alts : List Own.Plain.Alt}
    {default : Option Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (sourceState : At F P source ρ saved (.case x alts default) rslots)
    {fd : Cfg.Fun} {block : Cfg.Block} {edges : List (Key.CtorKey × Cfg.Edge)}
    {fallback : Option Cfg.Edge}
    (sourceLookup : P.base.fun? source.fn = some fd)
    (blockLookup : fd.blocks[source.blk]? = some block)
    (terminal : block.term = .switch x edges fallback) :
    (∀ ke ∈ edges, ke.2.args = []) ∧
      edges.map Prod.fst = (Own.Plain.eraseAlts alts).map (·.key) ∧
      (∀ e, fallback = some e → e.args = []) := by
  obtain ⟨fd0, scope0, ps0, acc0, next0, first0, lo0, sb0, lkp0, _, lay0, _⟩ := sourceState
  have hfdEq : fd0 = fd := Option.some.inj (lkp0.symm.trans sourceLookup)
  subst fd0
  simp only [skeleton, Cfg.Proof.Impl] at lay0
  let edges0 := Cfg.Lower.armEdges next0 (skeletonAlts P.base.size first0 alts F.ctors sb0)
  let count0 := Cfg.Lower.countAlts (skeletonAlts P.base.size first0 alts F.ctors sb0)
  let fallback0 := default.map fun _ => ({ target := next0 + count0 } : Cfg.Edge)
  let block0 : Cfg.Block :=
    { params := ps0, body := acc0.reverse, term := .switch x edges0 fallback0 }
  have h1 : fd.blocks[source.blk]? = some block0 := by
    cases default <;>
      simpa only [Cfg.Fun.block?, Cfg.Proof.caseTerm, skeletonOpt, edges0, fallback0,
        count0, block0, Option.map_none, Option.map_some] using lay0.1
  have hblkEq : block0 = block := Option.some.inj (h1.symm.trans blockLookup)
  have htermEq : block0.term = .switch x edges fallback := hblkEq ▸ terminal
  simp only [block0, Cfg.Term.switch.injEq] at htermEq
  obtain ⟨-, hE, hD⟩ := htermEq
  refine ⟨?_, ?_, ?_⟩
  · rw [← hE]; exact libCase_armEdges_args_nil _ next0
  · rw [← hE]; exact libCase_armEdges_keys _ _ _ _ _ next0
  · rw [← hD]
    intro e' he'
    cases default with
    | none => simp [fallback0] at he'
    | some _ =>
      simp only [fallback0, Option.map_some, Option.some.injEq] at he'
      subst he'; rfl

private theorem libCase_hxOk {F : Fir.Program} {P : Program} {H : Own.Heap true}
    {addresses : AddressMap} {memory : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x : Fir.Var} {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code}
    (shape : CellsShapeState F (cellsL F P) H addresses memory f Γ sourceEnv ownedEnv
      sourceJoins ownedJoins (.case x alts dflt)) :
    (cellsL F P).varWidth f x = none ∨
      (F.known.natZero ≠ F.known.natSucc ∧ Own.Plain.eraseAlts alts ≠ [] ∧
        ∀ a ∈ Own.Plain.eraseAlts alts,
          F.known.natZero = some a.key ∨ F.known.natSucc = some a.key) := by
  by_cases hnat : Raw.isNatCaseAlts F.known (Own.Plain.eraseAlts alts) = true
  · right
    simp only [Raw.isNatCaseAlts, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hnat
    exact ⟨hnat.1.1, hnat.1.2, hnat.2⟩
  · left
    apply shape.noSwitchRaw x
    simp only [Own.Plain.eraseCode, Raw.nonNatSwitchVars, hnat, Bool.false_eq_true,
      ↓reduceIte]
    exact nonNatSwitchOpt_mono F.known _ _ x
      (nonNatSwitchAlts_mono F.known _ _ x
        (by simp [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]))

private theorem libCase_useCounts_ge_two {fd : Cfg.Fun} {i j : Nat} {bi bj : Cfg.Block}
    {x : Nat} (hi : fd.blocks[i]? = some bi) (hj : fd.blocks[j]? = some bj) (hne : i ≠ j)
    (h1 : x ∈ blockUses bi) (h2 : x ∈ blockUses bj) :
    2 ≤ (useCounts fd).getD x 0 := by
  rw [useCounts_getD, List.count_flatMap]
  have hsum := two_le_sum_map (fun b => (blockUses b).count x) hne hi hj
  have hc1 : 1 ≤ (blockUses bi).count x := List.count_pos_iff.mpr h1
  have hc2 : 1 ≤ (blockUses bj).count x := List.count_pos_iff.mpr h2
  change _ ≤ (fd.blocks.map fun b => (blockUses b).count x).sum
  omega

private theorem libCase_notFused {T : Rt.Lower.Tables} {fd : Cfg.Fun} {i : Nat} {block : Cfg.Block}
    {x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    (blockLookup : fd.blocks[i]? = some block) (hterm : block.term = .switch x alts d)
    (hf : fusable T (useCounts fd) block = none) : ¬ Fused T fd x := by
  intro hfx
  obtain ⟨blk', b', pre', c', a', b'', alts', d', hbl', hfus', htm'⟩ := hfx
  have huniq : blk' = i := by
    obtain ⟨y', op', alts'', d'', hbody', _, htm'', hcnt, _⟩ := fusable_some hfus'
    have hyx : y' = x := by rw [htm'] at htm''; cases htm''; rfl
    subst y'
    by_cases hne : blk' = i
    · exact hne
    · exfalso
      have huse1 : x ∈ blockUses b' := by
        simp only [blockUses, List.mem_append, htm']; right; simp [Cfg.Check.termVars]
      have huse2 : x ∈ blockUses block := by
        simp only [blockUses, List.mem_append, hterm]; right; simp [Cfg.Check.termVars]
      have hge2 : 2 ≤ (useCounts fd).getD x 0 :=
        libCase_useCounts_ge_two hbl' blockLookup hne huse1 huse2
      omega
  subst huniq; rw [blockLookup] at hbl'; cases hbl'; rw [hf] at hfus'; cases hfus'

/-- The machine's side of `.case x alts dflt` inside a library function: enters the selected block
in `lp'`, or stops with `.heap` in `lp` (if a fused comparison fails tag-testing on a cell). -/
theorem lib_case_entry {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' lp : Lir.Program}
    (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {x : Fir.Var}
    {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet} {strictCtor0 : Bool}
    {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.case x alts dflt) bound function source target
      borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true)
      uniqVars strictCtor0 duns retDun jDuns)
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word}
    (heap : CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists)
    (supply : bound ≤ supOf function)
    {key : Key.CtorKey} {body : Own.Plain.Code} (chosen : ownCase key alts dflt = some body)
    {value : Own.RVal} (ownedLookup : ownedEnv.get? x = some value) {fields : List Own.RVal}
    (ctor : value.asCtor F.known H = some (key, fields)) (callers : List Lir.Frame) :
    (∃ (t : Nat) (rest : List Cfg.Instr) (final : Lir.Frame) (cost : Nat),
      At F P { source with blk := t, rest } ownedEnv ownedJoins body rslots ∧
      LibFrameState F P pairs slow lp' addresses H bound function
        { source with blk := t, rest } final (arrUniqSetsOf F bodies borrows uniqs true) ∧
      Sem.Star (Lir.semStep lp') { mem := memory, ctx := context, stack := target :: callers }
        cost { mem := memory, ctx := context, stack := final :: callers } ∧
      final.dsts = []) ∨
    FailsHeap lp { mem := memory, ctx := context, stack := target :: callers } := by
  obtain ⟨fd0, _, _, _, _, _, _, _, lkp0, range0, _, _, lexical, -⟩ := before.layout
  obtain ⟨fd, block, edges, fallback, edge, tb, sourceLookup, blockLookup, finished, terminal,
    choice, -, -, targetLookup, noParams, enteredLayout⟩ := case_layout before.layout chosen
  have hfd : fd0 = fd := Option.some.inj (lkp0.symm.trans sourceLookup)
  subst fd0
  obtain ⟨haltsNil, hkeys, hdNil⟩ := libCase_edges before.layout sourceLookup blockLookup terminal
  obtain ⟨original, originalLookup, receipt⟩ :=
    consumeAll_fun adm.consuming before.frame.lookup
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans sourceLookup)
  subst original
  obtain ⟨cbody, -, cblock⟩ := consumeFunction_blockAt receipt blockLookup
  obtain ⟨tbody, tmapping, ctarget⟩ := consumeFunction_blockAt receipt targetLookup
  obtain ⟨rest0, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest0
  rw [libFrame_rest finished] at position
  have cterm : ({ block with body := cbody } : Cfg.Block).term = .switch x edges fallback :=
    terminal
  have hval : source.env.get? x = some value := lexical x value ownedLookup
  have hbase : (libTablesOf F P pairs slow).base = arrTablesOf P pairs := by
    rw [libTablesOf, libraryTables]; rw [cellsTablesOf_eq]; rfl
  have hknown : (libTablesOf F P pairs slow).base.known = F.known := by
    rw [hbase, arrTablesOf_known]
    exact congrArg Own.Tables.known
      (generate_tables (checkScopedProgramN_generate adm.scopedProgram))
  have hctor : value.asCtor (libTablesOf F P pairs slow).base.known H = some (key, fields) := by
    rw [hknown]; exact ctor
  have hxOk : (libTablesOf F P pairs slow).varWidth source.fn x = none ∨
      ((libTablesOf F P pairs slow).base.known.natZero ≠
          (libTablesOf F P pairs slow).base.known.natSucc ∧ edges ≠ [] ∧
        ∀ ke ∈ edges, (libTablesOf F P pairs slow).base.known.natZero = some ke.1 ∨
          (libTablesOf F P pairs slow).base.known.natSucc = some ke.1) := by
    rw [libTablesOf_varWidth, hknown]
    rcases libCase_hxOk before.shape with hnone | ⟨hdisj, hneNil, hnatAlts⟩
    · exact .inl hnone
    · refine .inr ⟨hdisj, ?_, ?_⟩
      · intro hempty
        subst hempty
        exact hneNil (List.map_eq_nil_iff.mp hkeys.symm)
      · intro ke hke
        have hmemK : ke.1 ∈ (Own.Plain.eraseAlts alts).map (·.key) := by
          rw [← hkeys]; exact List.mem_map.mpr ⟨ke, hke, rfl⟩
        obtain ⟨a, ha, hkeyEq⟩ := List.mem_map.mp hmemK
        rw [← hkeyEq]
        exact hnatAlts a ha
  obtain ⟨pins, accepted⟩ :=
    arr_admitted_switch_checks pairs adm.switches sourceLookup blockLookup terminal
  have pinsR : pinsApart (libTablesOf F P pairs slow).base.known = true := by
    rw [hbase]; exact pins
  have acceptedR : switchOk (libTablesOf F P pairs slow).base edges fallback = true := by
    rw [hbase]; exact accepted
  have heapR : ArrHeapCtorOk (libTablesOf F P pairs slow).base H := by
    rw [hbase]; exact heap.arr.compatible
  have arrNone : keyKind (libTablesOf F P pairs slow).base .arr = none := by
    rw [hbase]
    exact arr_keyKind_arr_none (by simpa using adm.noArrCtor) adm.noArrNatZero adm.noArrNatSucc
  have emptyTarget : tb.body = [] → tbody = [] := fun hnil => by
    rw [hnil] at tmapping
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at tmapping
    exact tmapping.symm
  have finish : (∃ cost targetEnv offset,
      edge.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp') { mem := memory, ctx := context, stack := target :: callers } cost
        (Lir.atState memory context source.fn offset 0 targetEnv callers) ∧
      CellsCursor (libTablesOf F P pairs slow) (consumed P pairs) lp'
        { fn := source.fn, blk := edge.target, rest := tbody, env := source.env }
        { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
      CellsEnvRel (libTablesOf F P pairs slow) (cellsW F P) function addresses bound
        { fn := source.fn, blk := edge.target, rest := tbody, env := source.env }
        targetEnv) →
      ∃ (t : Nat) (rest : List Cfg.Instr) (final : Lir.Frame) (cost : Nat),
        At F P { source with blk := t, rest } ownedEnv ownedJoins body rslots ∧
        LibFrameState F P pairs slow lp' addresses H bound function
          { source with blk := t, rest } final (arrUniqSetsOf F bodies borrows uniqs true) ∧
        Sem.Star (Lir.semStep lp') { mem := memory, ctx := context, stack := target :: callers }
          cost { mem := memory, ctx := context, stack := final :: callers } ∧
        final.dsts = [] := by
    rintro ⟨cost, targetEnv, offset, -, trace, nextCursor, nextEnv⟩
    exact ⟨edge.target, tb.body, { fn := source.fn, label := offset, pos := 0, env := targetEnv },
      cost, enteredLayout,
      { lookup := before.frame.lookup
        cursor := ⟨tbody, tmapping, nextCursor⟩
        env := nextEnv.withRest tb.body
        bounded := before.frame.bounded
        compatible := before.frame.compatible
        fused := fun blk hb0 init c a a' hf hr => by
          rw [ctarget] at hb0; cases hb0
          exact absurd (emptyTarget hr) (fusable_body_ne_nil hf)
        tested := fun blk hb0 init c a a' hf _ _ hr => by
          rw [ctarget] at hb0; cases hb0
          exact absurd (emptyTarget hr) (fusable_body_ne_nil hf) },
      trace, rfl⟩
  cases hf : fusable (libTablesOf F P pairs slow).base (useCounts function)
      { block with body := cbody } with
  | none =>
    have hnotFused := libCase_notFused cblock cterm hf
    refine .inl (finish (CellsCursor.switch_step before.frame.lookup cblock position finished cterm
      hxOk haltsNil hdNil (fun _ _ _ _ h => by rw [hf] at h; cases h) before.frame.env
      (before.frame.tested _ cblock) supply hval hctor choice ctarget noParams before.running
      memory context callers (fun hF held hrun hl ho hC hfresh hword _ =>
        let ⟨_, hw, hx⟩ := hword
        cells_switch_dispatch hF held hrun hl ho hC heap.arr.ready hfresh hw hx hctor choice
          pinsR acceptedR (before.frame.compatible x value hval hnotFused) heapR
          (arr_selectEdge_ne_arr hrun arrNone acceptedR choice))))
  | some q =>
    obtain ⟨init, c, a, a'⟩ := q
    have hrangeP : source.fn < P.base.size := by
      rw [generate_size (checkScopedProgramN_generate adm.scopedProgram)]; exact range0
    have hlibFn : cellsLib (cellsTablesOf F P pairs slow) P.base.size source.fn = true :=
      cellsLib_true_of_lib hrangeP before.inLib
    rcases CellsCursor.fused_step_lib prog.libStopped hlibFn before.frame.lookup cblock position
        finished cterm haltsNil hdNil hf (facts.immT source.fn function before.frame.lookup)
        before.frame.env supply (heap.slowHeap before.owned.counts) (before.frame.fused _ cblock)
        hval hctor choice ctarget noParams before.running callers with
      stepped | hfail
    · exact .inl (finish stepped)
    · exact .inr hfail

private theorem libCase_activation {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {slow : Rt.NatCells.NatSlow} {pairs : List (Nat × Cfg.Fun)} {lp' : Lir.Program}
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {x : Fir.Var}
    {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet} {strictCtor0 : Bool}
    {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.case x alts dflt) bound function source target
      borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true)
      uniqVars strictCtor0 duns retDun jDuns)
    {key : Key.CtorKey} {body : Own.Plain.Code} {Γb : Ctx}
    (chosen : ownCase key alts dflt = some body)
    (selected : firCase key (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt) =
      some (Own.Plain.eraseCode body))
    (typed : checkCode Δ Γb body borrows uniqs retUniq F.ctors F.known jUniqs strictCtor0 true
      duns retDun jDuns = .ok ())
    (hΓb : Γb = Γ ∨ Γb = Γ.setCtor x key)
    {logical : Fir.Val} {fields : List Fir.Val} (lookup : sourceEnv.get? x = some logical)
    (constructor : logical.asCtor F.known = some (key, fields))
    {value : Own.RVal} {ownFields : List Own.RVal} (ownedLookup : ownedEnv.get? x = some value)
    (ownCtor : value.asCtor F.known H = some (key, ownFields))
    {t : Nat} {rest : List Cfg.Instr} {final : Lir.Frame}
    (layout : At F P { source with blk := t, rest } ownedEnv ownedJoins body rslots)
    (frame : LibFrameState F P pairs slow lp' addresses H bound function
      { source with blk := t, rest } final (arrUniqSetsOf F bodies borrows uniqs true))
    (running : final.dsts = []) :
    LibActivation F P pairs slow lp' H addresses memory external live Γb Δ sourceEnv ownedEnv
      roots lex sourceJoins ownedJoins body bound function { source with blk := t, rest } final
      borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true)
      uniqVars strictCtor0 duns retDun jDuns := by
  have parts : x ∈ live ∧ Own.Plain.scopeAlts (Own.Plain.signatures F) live
      (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseAlts alts) = true ∧
      Own.Plain.scopeOpt (Own.Plain.signatures F) live (Own.Plain.stackArities sourceJoins)
        (Own.Plain.eraseOpt dflt) = true := by
    have caseScope : Own.Plain.scopeOk (Own.Plain.signatures F) live
        (Own.Plain.stackArities sourceJoins)
        (.case x (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt)) = true := before.scope
    simpa [Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using caseScope
  have ownedB : Own.Plain.OwnedState (Own.Plain.signatures F) H external live Γb sourceEnv
      ownedEnv roots lex Δ sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known
      priv rslots slotVals jUniqs strictCtor0 duns retDun jDuns := by
    rcases hΓb with rfl | rfl
    · exact before.owned
    · exact before.owned.setCtor parts.1 ownedLookup ownCtor
  have huokB : ArrayUniq.UOk Γb uniqVars := by
    rcases hΓb with rfl | rfl
    · exact before.uok
    · exact before.uok.setCtor x key
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hnextCode : ∃ fs' : Fir.Shape.FunShapes,
      FsRefines fs' ((cellsL F P).cert.fn source.fn) ∧
      CellsCodeOk F (cellsL F P) fs' sourceEnv (Own.Plain.eraseCode body) ∧
      Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc fs' sourceEnv := by
    rcases hco0 with hcodeOk | ⟨b, fact, alts', d', rv, hEq, hgetB, hbound, haltsB, hdB⟩
    · cases hcodeOk with | case haltsOk hoptOk =>
      exact ⟨fs, href, .inl (libCase_firCase_codeOk haltsOk hoptOk selected), henvFs⟩
    · simp only [Own.Plain.eraseCode, Fir.Code.case.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      have hrvEq : rv = logical := Option.some.inj (hgetB.symm.trans lookup)
      subst hrvEq
      rcases libCase_firCase_codeOkBound haltsB hdB selected with hplain | ⟨hmatch, hrefBody⟩
      · exact ⟨fs, href, .inl hplain, henvFs⟩
      · obtain ⟨n, hgetVar, hltN⟩ := hbound key fields constructor hmatch
        exact ⟨fs.refineVar fact.var fact.bound, href.refineVar fact.var fact.bound,
          .inl hrefBody, Fir.Proof.Shape.envOk_refineVar henvFs hgetVar hltN⟩
  have hflows := before.shape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Bool.and_eq_true] at hflows
  have harrC := before.shape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  have hΓbAvail : ∀ z, Γb.avail z = true → Γ.avail z = true := by
    intro z hz
    rcases hΓb with rfl | rfl
    · exact hz
    · simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setCtor, Own.Plain.Ctx.tokens_eq,
        Own.Plain.Ctx.borrowed_eq] at hz ⊢
      exact hz
  have hshapeB : CellsShapeState F (cellsL F P) H addresses memory source.fn Γb sourceEnv
      ownedEnv sourceJoins ownedJoins body := {
    codeOk := hnextCode
    codeFlows := libCase_firCase_codeFlows hflows.1 hflows.2 selected
    arrCode := libCase_firCase_arrCode harrC.1 harrC.2 selected
    noSwitchRaw := fun y hy => by
      apply before.shape.noSwitchRaw y
      simp only [Own.Plain.eraseCode, Raw.nonNatSwitchVars]
      exact libCase_firCase_nonNatSwitchVars selected hy
    envOk := before.shape.envOk
    envRepOk := fun z v hz hv => before.shape.envRepOk z v (hΓbAvail z hz) hv
    immEnvRepOk := before.shape.immEnvRepOk
    joinsOk := before.shape.joinsOk
    joinsImmRepOk := before.shape.joinsImmRepOk }
  have hprimB : NatCells.AllBinds NatCells.PrimOk (Own.Plain.eraseCode body) := by
    cases before.primOk with | case hal hd =>
    exact libCase_firCase_primOk hal hd selected
  exact {
    owned := ownedB
    typed := typed
    layout := layout
    frame := frame
    shape := hshapeB
    scope := firCase_scope parts.2.1 parts.2.2 selected
    running := running
    noToList := fun hno => by
      obtain ⟨hal, hd⟩ := code_hasToList_case (before.noToList hno)
      exact libCase_firCase_hasToList hal hd selected
    joinsNoToList := before.joinsNoToList
    uok := huokB
    uniqSetsOk := libCase_uniqSetsOk before.uniqSetsOk.1 before.uniqSetsOk.2 chosen
    joinsUniqOk := before.joinsUniqOk
    uniqDecsOk := libCase_uniqDecsOk before.uniqDecsOk chosen
    joinsDecsOk := before.joinsDecsOk
    projNotIn := by
      rcases hΓb with rfl | ⟨_, rfl⟩
      · exact before.projNotIn
      · exact before.projNotIn
    slotsNonArr := by
      rcases hΓb with rfl | ⟨_, rfl⟩
      · exact before.slotsNonArr
      · exact before.slotsNonArr
    inLib := before.inLib
    primOk := hprimB
    joinsPrimOk := before.joinsPrimOk }

/-- **`.case x alts dflt`** inside a library function. -/
theorem lib_case_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp) (sourceJoins : List Fir.JEntry)
    (x : Fir.Var) (alts : List Own.Plain.Alt) (dflt : Option Own.Plain.Code)
    (next : ∀ body : Own.Plain.Code,
      (Own.Plain.eraseCode body).size < (Own.Plain.eraseCode (.case x alts dflt)).size →
      LibPhysicalCode F P pairs slow lp' lp clock sourceJoins body borrows bodies uniqs
        (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.case x alts dflt) borrows bodies
      uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  show CellsResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins
    (.case x (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt))) _ _ _ _ _ _ _ _
  rw [Fir.eval_case]
  obtain ⟨hneed, typedAlts, typedOpt⟩ := Own.Plain.checkCode_case before.typed
  cases lookup : sourceEnv.get? x with
  | none => simp only [Sem.Result.ofOption, Sem.Result.bind]; trivial
  | some logical =>
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    cases constructor : logical.asCtor F.known with
    | none => trivial
    | some pair =>
      obtain ⟨key, fields⟩ := pair
      simp only []
      rw [firCase_eval]
      cases selected : firCase key (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt) with
      | none => trivial
      | some fbody =>
        simp only []
        obtain ⟨body, Γb, chosen, erased, typed, hΓb⟩ :=
          libCase_ownCase_erase x key alts dflt typedAlts typedOpt fbody selected
        subst erased
        obtain ⟨value, actualLogical, ownedLookup, logicalLookup, den⟩ :=
          before.owned.den x (Own.Plain.Ctx.need_avail hneed)
        have equal : actualLogical = logical := Option.some.inj (logicalLookup.symm.trans lookup)
        subst actualLogical
        obtain ⟨ownFields, ownCtor, _⟩ :=
          (Own.Plain.Values.asCtor_den F.known den).1 key fields constructor
        rcases lib_case_entry facts adm prog before heap
            (facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup)
            chosen ownedLookup ownCtor callers with
          ⟨t, rest, final, cost, layout, frame, trace, running⟩ | hfail
        · have activation := libCase_activation before chosen selected typed hΓb lookup
            constructor ownedLookup ownCtor layout frame running
          have smaller : (Own.Plain.eraseCode body).size <
              (Own.Plain.eraseCode (.case x alts dflt)).size := by
            have size := firCase_size selected
            simp only [Own.Plain.eraseCode, Fir.Code.size]
            omega
          have hnext := next body smaller H addresses external retUniq priv rslots slotVals
            jUniqs retDun jDuns uniqVars live Γb Δ sourceEnv ownedEnv roots lex ownedJoins
            sourceFunction function { source with blk := t, rest } final memory context base bump
            limit regionBytes slots lists callers sourceLookup activation heap
          exact CellsResultAt.prefix (Star.libStopped prog.libStopped trace)
            (Own.Plain.ReachablePreserved.refl H external) Own.Plain.PrivPreserved.refl
            (HeapHistory.refl _ _) (LiveBack.refl H) (arrKindsPreserved_refl H addresses memory)
            (by omega) hnext
        · exact CellsResultAt.of_failsHeap hfail

end LibCase

/-! ## Control row: `tcall` -/

section LibTail
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp' lp : Lir.Program}

/-- The machine side of a self tail call inside a library function on `lp'`. -/
theorem lib_self_entry {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx}
    {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {args : List Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet}
    {retDun : Bool} {jDuns : Own.Plain.JDun}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    (facts : CellsFunFacts F bodies P pairs slow)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.tcall source.fn args)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    {fields : List Own.RVal} {logical : List Fir.Val}
    (arguments : Own.evalArgs ownedEnv args = some fields)
    (sourceArgs : Fir.evalArgs sourceEnv args = some logical)
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (balance : Balance H external
      (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD source.fn []) fields →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD source.fn [])
        (uniqs.getD source.fn ([], false)).1 fields →
      Own.Plain.UniqVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD source.fn [])
        (Own.Plain.zipAnd (uniqs.getD source.fn ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).1)
        fields →
      Own.Plain.DunVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn source.fn).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory))
      ((cellsL F P).cert.fn source.fn).params fields)
    (arity : fields.length = sourceFunction.params.length)
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word}
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) context base bump limit
      regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ (after : Cfg.Frame) (final : Lir.Frame) (cost : Nat) (body : Own.Plain.Code)
        (mem' : X86.Memory) (bump' : Lir.Word) (slots' : List Slot)
        (lists' : Nat → List Lir.Word),
      Own.Plain.eraseCode body = sourceFunction.body ∧
      LibActivation F P pairs slow lp' H addresses mem' external
        (sourceFunction.params.map Prod.fst)
        (Ctx.entryWith (sourceFunction.params.map Prod.fst) (borrows.getD source.fn [])
          (uniqs.getD source.fn ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).1)
        .leaf (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
        (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) fields)
        (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) [] [] [] body
        (funcFirst bodies source.fn sourceFunction) function after final borrows uniqs
        (uniqs.getD source.fn ([], false)).2 priv .leaf []
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD source.fn .leaf)
        (arrUniqSetsOf F bodies borrows uniqs true)
        (ArrayUniq.funEntryUniq (sourceFunction.params.map Prod.fst) (borrows.getD source.fn [])
          (uniqs.getD source.fn ([], false)).1)
        (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD source.fn .leaf) ∧
      after.fn = source.fn ∧
      Sem.Star (Lir.semStep lp') { mem := memory, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context, stack := final :: callers } ∧ 1 ≤ cost ∧
      SlowStep (ArrBodyCtorOk (arrTablesOf P pairs)) H addresses memory H addresses mem'
        (holdRoots external (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields))
        context base bump' limit regionBytes slots' lists') ∨
    FailsHeap lp' { mem := memory, ctx := context, stack := target :: callers } := by
  obtain ⟨fd, names0, params, acc, next, first, lo, slotBase, lookup, sourceRange, sourceLayout,
    cursor, sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  let edge : Cfg.Edge := { target := 0, args, back := true }
  let block : Cfg.Block := { params, body := acc.reverse, term := .jump edge }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.tcallTerm, ↓reduceIte, Cfg.Fun.block?]
      using sourceLayout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  obtain ⟨body, range, bodyLookup, erased, fresh, entryScope⟩ :=
    checked_body_shape admission.scopedProgram sourceLookup
  obtain ⟨_, _, checkedBodies, _⟩ := checkScopedProgramN_ownedParts admission.scopedProgram
  obtain ⟨body0, bodyLookup0, _, typed⟩ := checkedBodies source.fn sourceFunction range
    sourceLookup
  have sameBody : body0 = body := Option.some.inj (bodyLookup0.symm.trans bodyLookup)
  subst body0
  obtain ⟨entryFd, entryBlock, entryLookup, entryBlockLookup, entryParams, entryLength, -,
    bounds⟩ := checked_entry_blockN admission.scopedProgram range sourceLookup bodyLookup
  have sameEntry : entryFd = fd := Option.some.inj (entryLookup.symm.trans lookup)
  subst entryFd
  obtain ⟨blockBody, -, consumedBlock⟩ := before.consumedBlock admission lookup blockLookup
  obtain ⟨entryBody, entryMapping, consumedEntry⟩ :=
    consumed_blockAt admission lookup before.frame.lookup entryBlockLookup
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  rw [libFrame_rest finished] at position
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramN_generate admission.scopedProgram)
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
  have frameArgs : Own.evalArgs source.env args = some fields :=
    Cfg.Proof.evalArgs_sub sub arguments
  have member : edge ∈ ({ block with body := blockBody } : Cfg.Block).term.edges := by
    simp [block, Cfg.Term.edges]
  have blockMem : ({ block with body := blockBody } : Cfg.Block) ∈ function.blocks :=
    List.mem_of_getElem? consumedBlock
  have hwordT := cells_edgeWord
    (facts.funOk source.fn function nativeRange before.frame.lookup) blockMem member
    consumedEntry frameArgs before.frame.env.wl
  have psEq : ({ entryBlock with body := entryBody } : Cfg.Block).params.map Prod.fst =
      sourceFunction.params.map Prod.fst := entryParams
  have hpsOk : Fir.Shape.ParamsOk ((cellsL F P).cert.fn source.fn)
      (sourceFunction.params.map Prod.fst) ((cellsL F P).cert.fn source.fn).params :=
    (congrArg (fun c : Fir.Shape.ShapeCert => Fir.Shape.ParamsOk (c.fn source.fn)
      (sourceFunction.params.map Prod.fst) (c.fn source.fn).params) (cellsL_cert F P)).mpr
      ((arrLayoutOk_parts admission.arrLayoutOk).checked.funs source.fn sourceFunction
        sourceLookup).1
  have hfit0 := cells_jump_fit facts (H := H) before.shape.envOk (FsRefines.refl _) hpsOk
    hvalsOk frameArgs sourceArgs den
    (by rw [← Own.evalArgs_length ownedEnv arguments, arity]; simp)
  have hword : ∀ (i : Nat) p v, (sourceFunction.params.map Prod.fst)[i]? = some p →
      fields[i]? = some v → (cellsW F P).mem source.fn p = true →
      NatCells.WordLits.IsWord v := by
    intro i p v hp hv hm
    exact hwordT i p v (by rw [psEq]; exact hp) hv hm
  have hlen : ({ entryBlock with body := entryBody } : Cfg.Block).params.length =
      fields.length := entryLength.trans arity.symm
  have htag : NatCells.TaggedArgsOk (cellsW F P) source.fn
      ((sourceFunction.params.map Prod.fst).map
        ((libTablesOf F P pairs slow).varWidth source.fn)) args := by
    rw [← psEq]
    exact taggedArgs_of_params ((facts.boxTerm source.fn function sourceFunction nativeRange
      before.frame.lookup sourceLookup _ blockMem).1 edge member _ consumedEntry)
      (Nat.le_of_eq (by rw [← Own.evalArgs_length ownedEnv arguments, ← hlen]))
  have hpw : (libTablesOf F P pairs slow).paramWidths source.fn edge.target =
      (({ entryBlock with body := entryBody } : Cfg.Block).params.map Prod.fst).map
        ((libTablesOf F P pairs slow).varWidth source.fn) :=
    cellsTablesOf_paramWidths_block (F := F) (slow := slow) nativeRange
      before.frame.lookup consumedEntry
  have hfit : ArgsFit (libTablesOf F P pairs slow) source.fn
      ((libTablesOf F P pairs slow).paramWidths source.fn edge.target) args fields := by
    rw [hpw, psEq]
    exact argsFit_toLib (hfit0 hword htag)
  have hps : ∀ p ∈ ({ entryBlock with body := entryBody } : Cfg.Block).params,
      p.1 < funcFirst bodies source.fn sourceFunction := fun p hp =>
    functionBounds_params bounds entryBlockLookup p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hdefs : (function.blocks.flatMap Cfg.Check.blockDefs).Nodup :=
    WordDefs.defsNodup_sound
      (WordDefs.programDefsNodup_fun (lowerFunctions_defsNodup admission.lowering) nativeRange
        before.frame.lookup)
  have imm' := ImmEnv.bindAll (values := fields) before.frame.env.imm
    (fun x hx => immVarsOf_param hdefs consumedEntry hx)
  have wl' : NatCells.WordLits.FrameWL (cellsW F P)
      { fn := source.fn, blk := edge.target,
        rest := ({ entryBlock with body := entryBody } : Cfg.Block).body,
        env := Own.bindAll source.env
          (({ entryBlock with body := entryBody } : Cfg.Block).params.map Prod.fst) fields } :=
    FrameWL.bindAll before.frame.env.wl hwordT rfl rfl
  have hloopGuard : ∀ fnLir starts,
      lp'.funcs[source.fn]? = some fnLir →
      LoweredCells (libTablesOf F P pairs slow) source.fn function fnLir starts →
      edge.target = 0 → LoopGuardAt function fnLir { entryBlock with body := entryBody } starts →
      ∀ (pfx : Nat) (wds : List Lir.Word),
        CellSlots addresses
          ((({ entryBlock with body := entryBody } : Cfg.Block).params.map Prod.fst).map
            ((libTablesOf F P pairs slow).varWidth source.fn))
          fields wds →
        wds.length = pfx + 2 →
        ∃ wa wb, wds[pfx]? = some wa ∧ wds[pfx + 1]? = some wb ∧ wa ≠ wb := by
    intro fnLir starts hfnLkp _ _ hlg
    obtain ⟨cfd, fn0, starts0, hcfd, hfn0, hlay0, hung0⟩ :=
      prog.libFun source.fn nativeRange (library_true_of_lib before.inLib)
    have hcfdEq : cfd = function := Option.some.inj (hcfd.symm.trans before.frame.lookup)
    subst cfd
    have hfnEq : fn0 = fnLir := Option.some.inj (hfn0.symm.trans hfnLkp)
    subst fn0
    exact False.elim (hung0.2 function _ consumedEntry
      (loopGuardAt_of_lowered consumedEntry hlay0 hlg))
  rcases CellsCursor.jump_step before.frame.lookup consumedBlock position finished rfl
      consumedEntry before.frame.env (facts.immT source.fn function before.frame.lookup)
      (facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup)
      frameArgs hfit hpw hlen hps imm' wl' hloopGuard (heap.slowHeap balance)
      before.running callers with
    ⟨cost, offset, env', mem', bump', slots', lists', costBound, trace, nextCursor, nextEnv,
      step⟩ | failure
  · rw [psEq] at nextCursor nextEnv
    let after : Cfg.Frame := {
      fn := source.fn
      blk := 0
      rest := entryBlock.body
      env := Own.bindAll source.env (sourceFunction.params.map Prod.fst) fields }
    let final : Lir.Frame := { fn := source.fn, label := offset, pos := 0, env := env' }
    have compatible := before.frame.compatible.args (edge_live consumedBlock member) frameArgs
    have emptyEntry : entryBlock.body = [] → entryBody = [] := fun hnil => by
      rw [hnil] at entryMapping
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at entryMapping
      exact entryMapping.symm
    have frame : LibFrameState F P pairs slow lp' addresses H
        (funcFirst bodies source.fn sourceFunction) function after final
        (arrUniqSetsOf F bodies borrows uniqs true) :=
      { lookup := before.frame.lookup
        cursor := ⟨entryBody, entryMapping, nextCursor⟩
        env := nextEnv.withRest entryBlock.body
        bounded := before.frame.bounded.bindAll _ (before.frame.bounded.args args frameArgs)
        compatible := before.frame.compatible.bindAll _ _ compatible
        fused := fun blk hb0 init c a a' hf hr => by
          rw [consumedEntry] at hb0; cases hb0
          exact absurd (emptyEntry hr) (fusable_body_ne_nil hf)
        tested := fun blk hb0 init c a a' hf _ _ hr => by
          rw [consumedEntry] at hb0; cases hb0
          exact absurd (emptyEntry hr) (fusable_body_ne_nil hf) }
    obtain ⟨-, entryAt⟩ := checked_entry_atN admission.scopedProgram range sourceLookup
      bodyLookup lookup entryBlockLookup fields arity [] H
    have hrepsOk' : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses mem'))
        ((cellsL F P).cert.fn source.fn).params fields :=
      valRepOks_preserve heap.arr.ready heap.arr.ordered step.kinds (LiveBack.refl H) hrepsOk
        (fun v hv => by
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
          obtain ⟨w, -, hd⟩ := den.get hi
          exact ⟨⟨w, hd⟩, Own.Plain.dens_bounded den v hv⟩)
    have shape := cellsShape_entry (P := P) (bs := borrows.getD source.fn [])
      (us := (uniqs.getD source.fn ([], false)).1)
      (ds := ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn
        ([], false)).1)
      (arrLayoutOk_parts admission.arrLayoutOk) (fun x w h => admission.varWidth_sub h)
      sourceLookup erased hvalsOk hrepsOk'
    have hprimOk : NatCells.AllBinds NatCells.PrimOk (Own.Plain.eraseCode body) := by
      rw [erased]
      exact admission.libraryOk.1.prim source.fn sourceFunction before.inLib sourceLookup
    refine .inl ⟨after, final, cost, body, mem', bump', slots', lists', erased, ?_, rfl,
      trace, by simpa [edge] using costBound, step⟩
    exact {
      owned := Own.Plain.ownedState_entryDun_exact (Own.Plain.signatures F) H external _
        (borrows.getD source.fn []) (uniqs.getD source.fn ([], false)).1
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).1
        fields logical den (by simpa using arity) fresh balance hbrw borrows uniqs
        (uniqs.getD source.fn ([], false)).2 F.ctors F.known priv
        (!Own.Plain.mapHasEnsureUnique bodies) huniq hdun before.owned.privClosed hprivArgs
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD source.fn .leaf)
        (Own.Plain.ownSigs F bodies borrows uniqs true).duns
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD source.fn .leaf)
      typed := typed
      layout := entryAt.extend (Cfg.Proof.Sub.bindAll (Cfg.Proof.sub_leaf source.env)
        (sourceFunction.params.map Prod.fst) fields)
      frame := frame
      shape := shape
      scope := entryScope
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
      inLib := before.inLib
      primOk := hprimOk
      joinsPrimOk := fun _ h => nomatch h }
  · exact .inr failure

/-- A self tail call inside a library function. -/
theorem lib_self_tail {clock : Nat}
    (smaller : ∀ k, k < clock → LibPhysicalAtClock F P pairs slow lp' lp k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx}
    {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {args : List Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet}
    {retDun : Bool} {jDuns : Own.Plain.JDun}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    (facts : CellsFunFacts F bodies P pairs slow)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.tcall source.fn args)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    {fields : List Own.RVal} {logical : List Fir.Val}
    (arguments : Own.evalArgs ownedEnv args = some fields)
    (sourceArgs : Fir.evalArgs sourceEnv args = some logical)
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (balance : Balance H external
      (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD source.fn []) fields →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD source.fn [])
        (uniqs.getD source.fn ([], false)).1 fields →
      Own.Plain.UniqVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD source.fn [])
        (Own.Plain.zipAnd (uniqs.getD source.fn ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).1)
        fields →
      Own.Plain.DunVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn source.fn).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory))
      ((cellsL F P).cert.fn source.fn).params fields)
    (arity : fields.length = sourceFunction.params.length)
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word}
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) context base bump limit
      regionBytes slots lists)
    (hretU : retUniq = true → (uniqs.getD source.fn ([], false)).2 = true)
    (hretD : retDun = true →
      ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).2 = true)
    (callers : List Lir.Frame) :
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes clock
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Sem.later clock fun k => Fir.eval F k
        (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical) [] sourceFunction.body)
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun := by
  rcases lib_self_entry admission prog facts sourceLookup before arguments sourceArgs den balance
      hbrw huniq hdun hprivArgs hvalsOk hrepsOk arity heap callers with
    ⟨⟨afn, ablk, arest, aenv⟩, final, cost, body, mem', bump', slots', lists', erased,
      activation, sameFn, trace, cost1, step⟩ | failure
  · dsimp only at sameFn
    subst sameFn
    have traceLp := Star.libStopped prog.libStopped trace
    cases clock with
    | zero =>
      simp only [Sem.later_zero]
      exact CellsTimeoutOrHeap.star traceLp (fun h => by omega)
    | succ k =>
      simp only [Sem.later_succ]
      have heapAfter : CellsHeapState P pairs H addresses mem' external
          (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields ++ []) context base bump'
          limit regionBytes slots' lists' := by
        rw [List.append_nil]; exact (CellsHeapState.of_slowHeap step.inv).1
      have hnext := smaller k (Nat.lt_succ_self _) [] body H addresses external
        (uniqs.getD source.fn ([], false)).2 priv .leaf []
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD source.fn .leaf)
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD source.fn .leaf)
        (ArrayUniq.funEntryUniq (sourceFunction.params.map Prod.fst) (borrows.getD source.fn [])
          (uniqs.getD source.fn ([], false)).1)
        (sourceFunction.params.map Prod.fst) _ .leaf _ _ _ [] [] sourceFunction function
        ⟨source.fn, ablk, arest, aenv⟩ final mem' context base bump' limit regionBytes slots' lists'
        callers sourceLookup activation heapAfter
      rw [erased] at hnext
      exact CellsResultAt.prefix traceLp (Own.Plain.ReachablePreserved.refl H external)
        Own.Plain.PrivPreserved.refl ⟨Nat.le_refl _, fun _ _ => rfl⟩ (LiveBack.refl H)
        step.kinds (by omega)
        (CellsResultAt.retMap hnext fun _ r => .inl ⟨{ r with
          uniqRet := fun hr => r.uniqRet (hretU hr)
          dunRet := fun hr => r.dunRet (hretD hr) }, 0, .refl _⟩)
  · exact CellsResultAt.of_failsHeap (FailsHeap.libStopped prog.libStopped failure)

/-- A tail call of another library function inside a library function (closed in `libSet` by
`admission.libraryOk.2.1`). -/
private theorem lib_tail_ret_wrapped {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp' lp : Lir.Program} {lib : Nat → Bool} (hLS : LibStopped lp' lp lib)
    {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {retUniq retUniq₁ : Bool} {priv : Nat → Prop} {ws wf : Option Src.Width}
    {wordS wordF : Bool} {cert : Fir.Shape.ShapeCert} {σs σf : Shape.Shape}
    {strictCtor0 retDun retDun₁ : Bool} {callerFrame : Lir.Frame} {callers : List Lir.Frame}
    (hpost : ∀ {addresses' : AddressMap} {mem'' : X86.Memory} {res : Own.RVal}
        {retW : Lir.Word} {afterCallee : Lir.Frame},
      Rt.Proof.RetAt lp' afterCallee retW →
      CellSlot addresses' wf res retW →
      (∀ w, ws = some w → wf = none →
        ∃ n, res = .lit (.nat n) ∧ n < w.size ∧ NatRep mem'' n retW) →
      (ws = none → wf = some .w64 → ∀ n, res = .lit (.nat n) → n < 2 ^ 63) →
      ∃ finalFrame finalW,
        Sem.Star (Lir.semStep lp')
          { mem := mem'', ctx := context, stack := afterCallee :: callerFrame :: callers } 0
          { mem := mem'', ctx := context, stack := finalFrame :: callers } ∧
        Rt.Proof.RetAt lp' finalFrame finalW ∧
        CellSlot addresses' ws res finalW)
    (hfit : ∀ sw, ws = some sw → ∀ (H' : Own.Heap true) (v : Own.RVal),
      Own.Proof.Den H' v logical → Fir.Shape.ValOk cert Fir.Shape.arrEnc σs logical →
      (wordS = true → NatCells.WordLits.IsWord v) → ∃ n, v = .lit (.nat n) ∧ n < sw.size)
    (h63 : ws = none → wf = some .w64 → ∀ (H' : Own.Heap true) (v : Own.RVal),
      Own.Proof.Den H' v logical → Fir.Shape.ValOk cert Fir.Shape.arrEnc σf logical →
      (wordF = true → NatCells.WordLits.IsWord v) → ∀ n, v = .lit (.nat n) → n < 2 ^ 63)
    (hretLe : σf.le σs = true)
    (hrep : ∀ (H' : Own.Heap true) (addresses' : AddressMap) (mem' : X86.Memory) v,
      RawW.ValRepOk cert (arrRepModel H' addresses' mem') σf v →
      RawW.ValRepOk cert (arrRepModel H' addresses' mem') σs v)
    (hwordRet : wordS = true → wordF = true)
    (hretU : retUniq = true → retUniq₁ = true) (hretD : retDun = true → retDun₁ = true)
    (r : CellsReturned P pairs lp H addresses mem external context base limit regionBytes
      logical F.ctors retUniq₁ priv wf wordF (cert, σf) strictCtor0 retDun₁) :
    (∃ (r' : CellsReturned P pairs lp H addresses mem external context base limit regionBytes
        logical F.ctors retUniq priv ws wordS (cert, σs) strictCtor0 retDun) (cost : Nat),
      Sem.Star (Lir.semStep lp)
        { mem := r.memory, ctx := context, stack := r.frame :: callerFrame :: callers }
        cost { mem := r'.memory, ctx := context, stack := r'.frame :: callers }) ∨
    FailsHeap lp
      { mem := r.memory, ctx := context, stack := r.frame :: callerFrame :: callers } :=
  cells_tail_ret_wrapped (F := F)
    (fun hret hslot hnat h63 =>
      let ⟨finalFrame, finalW, post, retAt, slot⟩ :=
        hpost ((RetAt.libStopped_iff hLS).mpr hret) hslot hnat h63
      ⟨finalFrame, finalW, Star.libStopped hLS post, (RetAt.libStopped_iff hLS).mp retAt, slot⟩)
    hfit h63 hretLe hrep hwordRet hretU hretD r

theorem lib_other_tail {clock : Nat}
    (smaller : ∀ k, k < clock → LibPhysicalAtClock F P pairs slow lp' lp k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    {f : Nat} {calleeSource : Fir.Fun}
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx}
    {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {args : List Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet}
    {retDun : Bool} {jDuns : Own.Plain.JDun}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    (facts : CellsFunFacts F bodies P pairs slow)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.tcall f args)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    {fields : List Own.RVal} {logical : List Fir.Val}
    (arguments : Own.evalArgs ownedEnv args = some fields)
    (sourceArgs : Fir.evalArgs sourceEnv args = some logical)
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (balance : Balance H external
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD f []) fields →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
        (uniqs.getD f ([], false)).1 fields →
      Own.Plain.UniqVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD f []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
        (Own.Plain.zipAnd (uniqs.getD f ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).1)
        fields →
      Own.Plain.DunVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD f []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory))
      ((cellsL F P).cert.fn f).params fields)
    (arity : fields.length = calleeSource.params.length)
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word}
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields) context base bump limit
      regionBytes slots lists)
    (self : f ≠ source.fn) (calleeLookup : F.fun? f = some calleeSource)
    (hretLe : (((cellsL F P).cert.fn f).ret).le ((cellsL F P).cert.fn source.fn).ret = true)
    (hrep : ∀ (H' : Own.Heap true) (addresses' : AddressMap) (mem' : X86.Memory) v,
      RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        ((cellsL F P).cert.fn f).ret v →
      RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        ((cellsL F P).cert.fn source.fn).ret v)
    (hretU : retUniq = true → (uniqs.getD f ([], false)).2 = true)
    (hretD : retDun = true →
      ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2 = true)
    (callers : List Lir.Frame) :
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes clock
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Sem.later clock fun k => Fir.eval F k
        (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) [] calleeSource.body)
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun := by
  obtain ⟨fd, names0, params, acc, next, first, lo, slotBase, lookup, sourceRange, sourceLayout,
    cursor, sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  let block : Cfg.Block := { params, body := acc.reverse, term := .tcall f args }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.tcallTerm, self, ↓reduceIte, Cfg.Fun.block?]
      using sourceLayout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  obtain ⟨blockBody, -, consumedBlock⟩ := before.consumedBlock admission lookup blockLookup
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  rw [libFrame_rest finished] at position
  have terminal : ({ block with body := blockBody } : Cfg.Block).term = .tcall f args := rfl
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramN_generate admission.scopedProgram)
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
  have frameArgs : Own.evalArgs source.env args = some fields :=
    Cfg.Proof.evalArgs_sub sub arguments
  have blockMem : ({ block with body := blockBody } : Cfg.Block) ∈ function.blocks :=
    List.mem_of_getElem? consumedBlock
  obtain ⟨calleeBody, calleeRangeF, -⟩ := checked_body_shape admission.scopedProgram calleeLookup
  have calleeRange : f < P.base.size := by simpa only [programSize] using calleeRangeF
  have hlibF : (NatCells.libSet F slow).contains f = true :=
    admission.libraryOk.2.1 source.fn sourceFunction f before.inLib sourceLookup
      (((consumedFromFir_of_admission admission) source.fn function sourceFunction
        before.frame.lookup sourceLookup _ blockMem).2.1 f args terminal calleeRangeF)
  obtain ⟨gd, -, -, calleeConsumed, -, -⟩ :=
    prog.libFun f calleeRange (library_true_of_lib hlibF)
  have hfit : ArgsFit (libTablesOf F P pairs slow) source.fn
      ((libTablesOf F P pairs slow).paramWidths f 0) args fields :=
    argsFit_toLib (cells_tail_fit admission facts nativeRange before.frame.lookup sourceLookup
      blockMem terminal calleeLookup calleeConsumed before.shape.envOk frameArgs sourceArgs den
      before.frame.env.wl hvalsOk arity)
  have hwordI := cells_paramWord
    ((facts.funOk source.fn function nativeRange before.frame.lookup).tcall _ blockMem f args
      terminal).1 calleeConsumed frameArgs before.frame.env.wl
  rw [consumed_params admission calleeLookup calleeConsumed] at hwordI
  have hword : ∀ p v, (p, v) ∈ (calleeSource.params.map Prod.fst).zip fields →
      (cellsW F P).mem f p = true → NatCells.WordLits.IsWord v := by
    intro p v hm hw
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    rw [List.getElem?_zip_eq_some] at hi
    exact hwordI i p v hi.1 hi.2 hw
  have argsLive : ∀ a ∈ args,
      LiveArg (Fused (libTablesOf F P pairs slow).base function) a := fun a ha =>
    fused_term_live consumedBlock (args := args) (fun y hy => by
      simp only [otherUses, List.mem_append]; right
      rw [terminal]; simpa [Cfg.Check.termVars] using argVars_of_mem hy) a ha
  have compatible := before.frame.compatible.args argsLive frameArgs
  rcases cells_tail_dispatch (R := libTablesOf F P pairs slow) before.frame.lookup
      consumedBlock position finished terminal before.frame.env
      (facts.immT source.fn function before.frame.lookup)
      (facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup)
      frameArgs hfit (facts.retWidth source.fn nativeRange) (facts.retWidth f calleeRange)
      (heap.slowHeap balance) before.running callers with
    ⟨cost, wds, mem', bump', slots', lists', represented, step, hdispatch⟩ | failure
  · have hrepsOk' : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses mem'))
        ((cellsL F P).cert.fn f).params fields :=
      valRepOks_preserve heap.arr.ready heap.arr.ordered step.kinds (LiveBack.refl H) hrepsOk
        (fun v hv => by
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
          obtain ⟨w, -, hd⟩ := den.get hi
          exact ⟨⟨w, hd⟩, Own.Plain.dens_bounded den v hv⟩)
    have heapAfter : CellsHeapState P pairs H addresses mem' external
        (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ []) context base bump' limit
        regionBytes slots' lists' := by
      rw [List.append_nil]; exact (CellsHeapState.of_slowHeap step.inv).1
    have hwordRet : (cellsW F P).ret source.fn = true → (cellsW F P).ret f = true :=
      ((facts.funOk source.fn function nativeRange before.frame.lookup).tcall _ blockMem f args
        terminal).2
    have hbox := facts.boxTerm source.fn function sourceFunction nativeRange before.frame.lookup
      sourceLookup _ blockMem
    rw [terminal] at hbox
    obtain ⟨-, block0, consumedFd, callee, targetEnv, offset, body, -, -, erased, entered,
      traceE, -, activation⟩ := lib_entry_activation admission prog calleeLookup hlibF den balance
        hbrw huniq hdun before.owned.privClosed hprivArgs represented hword compatible hvalsOk
        hrepsOk' arity [] context callers
    rcases hdispatch entered with ⟨hsame, traceT⟩ | ⟨callerFrame, traceT, hpost⟩
    · have trace := Star.libStopped prog.libStopped (traceT.trans traceE)
      cases clock with
      | zero =>
        simp only [Sem.later_zero]
        exact CellsTimeoutOrHeap.star trace (fun h => by omega)
      | succ k =>
        simp only [Sem.later_succ]
        have hnext := smaller k (Nat.lt_succ_self _) [] body H addresses external
          (uniqs.getD f ([], false)).2 priv .leaf []
          ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD f .leaf)
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2
          ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD f .leaf)
          (ArrayUniq.funEntryUniq (calleeSource.params.map Prod.fst) (borrows.getD f [])
            (uniqs.getD f ([], false)).1)
          (calleeSource.params.map Prod.fst) _ .leaf _ _ _ [] [] calleeSource consumedFd
          { fn := f, blk := 0, rest := block0.body,
            env := Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields }
          { fn := f, label := offset, pos := 0, env := targetEnv }
          mem' context base bump' limit regionBytes slots' lists' callers calleeLookup
          activation heapAfter
        rw [erased] at hnext
        exact CellsResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
          Own.Plain.PrivPreserved.refl ⟨Nat.le_refl _, fun _ _ => rfl⟩ (LiveBack.refl H)
          step.kinds (by omega)
          (CellsResultAt.retMap hnext fun _ r => cells_tail_ret_direct hsame
            (fun _ hs _ _ d hv hw => (cells_ret_fitRaw facts hs d hv hw).imp
              fun _ h => ⟨h.1, h.2.1⟩)
            hretLe hrep hwordRet hretU hretD r)
    · obtain ⟨-, block1, consumedFd1, callee1, targetEnv1, offset1, body1, -, -, erased1,
        entered1, traceE1, -, activation1⟩ := lib_entry_activation admission prog calleeLookup
          hlibF den balance hbrw huniq hdun before.owned.privClosed hprivArgs represented hword
          compatible hvalsOk hrepsOk' arity [] context (callerFrame :: callers)
      have hce : callee1 = callee := Option.some.inj (entered1.symm.trans entered)
      subst hce
      have trace := Star.libStopped prog.libStopped (traceT.trans traceE1)
      cases clock with
      | zero =>
        simp only [Sem.later_zero]
        exact CellsTimeoutOrHeap.star trace (fun h => by omega)
      | succ k =>
        simp only [Sem.later_succ]
        have hnext := smaller k (Nat.lt_succ_self _) [] body1 H addresses external
          (uniqs.getD f ([], false)).2 priv .leaf []
          ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD f .leaf)
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2
          ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD f .leaf)
          (ArrayUniq.funEntryUniq (calleeSource.params.map Prod.fst) (borrows.getD f [])
            (uniqs.getD f ([], false)).1)
          (calleeSource.params.map Prod.fst) _ .leaf _ _ _ [] [] calleeSource consumedFd1
          { fn := f, blk := 0, rest := block1.body,
            env := Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields }
          { fn := f, label := offset1, pos := 0, env := targetEnv1 }
          mem' context base bump' limit regionBytes slots' lists' (callerFrame :: callers)
          calleeLookup activation1 heapAfter
        rw [erased1] at hnext
        exact CellsResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
          Own.Plain.PrivPreserved.refl ⟨Nat.le_refl _, fun _ _ => rfl⟩ (LiveBack.refl H)
          step.kinds (by omega)
          (CellsResultAt.retMap hnext fun _ r => lib_tail_ret_wrapped prog.libStopped hpost
            (fun _ hs _ _ d hv hw => (cells_ret_fitRaw facts hs d hv hw).imp
              fun _ h => ⟨h.1, h.2.1⟩)
            (fun hs hf _ v d hv hw n hn => by
              obtain ⟨m, hm, -, hsmall⟩ := cells_ret_fitRaw facts hf d hv hw
              rw [hn] at hm
              simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hm
              subst hm
              exact hsmall (hbox.2.2 ((facts.retWidth source.fn nativeRange).trans hs)))
            hretLe hrep hwordRet hretU hretD r)
  · exact CellsResultAt.of_failsHeap (FailsHeap.libStopped prog.libStopped failure)

/-- **`.tcall f args`** inside a library function. -/
theorem lib_tail_result {clock : Nat} (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    (smaller : ∀ k, k < clock → LibPhysicalAtClock F P pairs slow lp' lp k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    (sourceJoins : List Fir.JEntry) (f : Fir.FunId) (args : List Fir.Arg) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.tcall f args) borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  have scope : (Own.Plain.signatures F).lookup f = some args.length ∧
      args.all (Own.Plain.argIn live) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true] using before.scope
  obtain ⟨calleeSource, -, calleeLookup, calleeArity⟩ := Own.Plain.signatures_lookup scope.1
  obtain ⟨hretU, Γ', taken, htb, closed⟩ := Own.Plain.checkCode_tcall before.typed
  obtain ⟨hretD, hdA⟩ := Own.Plain.checkCode_tcall_dun before.typed
  obtain ⟨fields, logical, owned₁, ownArgs, sourceArgs, den, inv₁, refs, hw₁, hbrw, huniq,
    havArgs⟩ := Own.Plain.takeOwnedUniqueArgs_tail_sem before.owned taken htb closed
  have hdunCall : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
      (Own.Plain.zipAnd (uniqs.getD f ([], false)).1
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).1) fields →
      Own.Plain.DunVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD f []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv
    obtain ⟨hvU, hvD⟩ := Own.Plain.selectUniqueVals_zipAnd _ _ _ fields v hv
    obtain ⟨a, ha, hev⟩ := Own.Plain.Ctx.dunArgs_vals hdA ownArgs v hvD
    exact (before.owned.argDun_val ha hev).of_uniqVal (huniq v hvU)
  obtain ⟨toks₁, tokens₁, roots₁⟩ := inv₁.roots
  have none := Own.Plain.closed_nil tokens₁ closed
  subst none
  have empty := Own.Plain.EnvRoots.nil_inv roots₁
  subst empty
  obtain ⟨skeys, hsk, hsr⟩ := before.owned.slotRoots
  have hsnil := (hsk.same hw₁.rset).closed_nil (Own.Plain.closed_rset closed)
  subst hsnil
  have hsv := Own.Plain.EnvRoots.nil_inv hsr
  subst hsv
  have hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l := by
    intro l hl v hv hEq
    subst hEq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    have hlen := Own.evalArgs_length ownedEnv ownArgs
    have hia : i < args.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨a, ha⟩ : ∃ a, args[i]? = some a := ⟨_, List.getElem?_eq_getElem hia⟩
    have hev := ownEvalArgs_get ownArgs ha hi
    cases a with
    | lit _ | erased => simp [Own.evalArg] at hev
    | var y => exact before.owned.privNoVar l hl y (havArgs y (List.mem_of_getElem? ha)) hev
  have refs' : Own.Plain.SameRefs roots (Own.Plain.selectOwnedVals (borrows.getD f []) fields) :=
    by simpa using refs
  have balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD f []) fields) :=
    refs'.balance (by simpa using before.owned.counts)
  have heap' : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields) context base bump limit regionBytes
      slots lists :=
    ⟨⟨by rw [← holdRoots_sameRefs refs']; simpa using heap.arr.ready, heap.arr.ordered,
      heap.arr.compatible, heap.arr.extent⟩, heap.packed⟩
  have arity := source_call_arity scope.1 calleeLookup sourceArgs
  have fieldsArity : fields.length = calleeSource.params.length :=
    (Own.evalArgs_length ownedEnv ownArgs).trans calleeArity.symm
  have hcert : (cellsL F P).cert = (cellsArrL F).cert := cellsL_cert F P
  have hbox : Fir.ShapeInfer.allBoxedTableOk (cellsL F P).cert
      (Fir.ShapeInfer.allBoxedTable (cellsL F P).cert) = true :=
    (congrArg (fun c : Fir.Shape.ShapeCert =>
      Fir.ShapeInfer.allBoxedTableOk c (Fir.ShapeInfer.allBoxedTable c) = true) hcert).mpr
      (arrLayoutOk_parts adm.arrLayoutOk).allBoxedOk
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk := cellsCodeOk_of_nonCase hco0 (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  cases hcodeOk with | tcall hargsOk hretLe =>
  rw [href.retEq] at hretLe
  have hflows := before.shape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Bool.and_eq_true] at hflows
  have hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).params logical :=
    cellsShape_args_valOk henvFs hargsOk sourceArgs
  have hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory))
      ((cellsL F P).cert.fn f).params fields :=
    cellsShape_args_valRepOk hbox before.shape href hargsOk hflows.1 ownArgs havArgs
  have hrep := retRep_of_flow hbox hretLe hflows.2
  have result : Fir.eval F clock sourceEnv sourceJoins (.tcall f args) =
      Sem.later clock fun k => Fir.eval F k
        (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) [] calleeSource.body := by
    rw [Fir.eval_tcall, sourceArgs]
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    rw [Fir.evalCall_of F clock calleeLookup logical]
    unfold Fir.callFun
    rw [ite_eq_left arity]
  refine cellsResultAt_of_eq (by simpa only [Own.Plain.eraseCode] using result) ?_
  by_cases self : f = source.fn
  · subst self
    have sameCallee : calleeSource = sourceFunction :=
      Option.some.inj (calleeLookup.symm.trans sourceLookup)
    subst sameCallee
    exact lib_self_tail smaller adm prog facts sourceLookup before ownArgs sourceArgs den
      balance hbrw huniq hdunCall hprivArgs hvalsOk hrepsOk fieldsArity heap' hretU hretD callers
  · exact lib_other_tail smaller adm prog facts sourceLookup before ownArgs sourceArgs den
      balance hbrw huniq hdunCall hprivArgs hvalsOk hrepsOk fieldsArity heap' self calleeLookup
      hretLe hrep hretU hretD callers

end LibTail

end IxCC.Cfg.Rc.Proof.Array.Cells
