import IxCC.Cfg.Rc.Proof.Deep.ArrBasicSteps

/-! # RHS Binding & Boxed-Array Primitive Physical Simulation Steps (`ArrRhsSteps.lean`)

Proves all non-call RHS binding steps for the boxed-array deep-uniqueness count-free static-free
route (`Native.lowerDeepArr` / `Public.lowerDeepArr`):
1. `deepArr_argument_result` (`.bind x (.arg arg) k`)
2. `deepArr_fieldless_result` (`.bind x (.ctor ctor args) k`, `ctor.arity = 0`)
3. `deepArr_scalar_prim_result` (`.bind x (.prim op args) k`, `op.isArr = false`)
4. `deepArr_allocation_result` (`.bind x (.ctor ctor args) k`, `0 < ctor.arity`)
5. `deepArr_projection_result` (`.bind x (.proj y key i) k`)
6. `deepArr_prim_result` (`.bind x (.prim (.arr op) args) k`, all 12 `.boxed` array ops including
   count-free `wrapSetUniq` when `op == .set && uniqSets.isUniqSet f x`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Deep

open IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.ArrayNative IxCC.Cfg.Rc.Proof.Array
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
open IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (DeepCtx JCtx checkDeepCode)

section Helpers

theorem arrTablesOf_boolsOk (P : Program) (pairs : List (Nat × Cfg.Fun)) :
    Rt.Proof.BoolsOk (arrTablesOf P pairs) :=
  Rt.Proof.tables_boolsOk (consumed P pairs)

private theorem takeConsumed_pbrw_arr : ∀ (us : List Own.Plain.ArgUse) {Γ Γ' : Own.Plain.Ctx}
    {as : List Fir.Arg}, Own.Plain.takeConsumed Γ us as = .ok Γ' → Γ'.pbrw = Γ.pbrw
  | [], _, _, _, h => by simp only [Own.Plain.takeConsumed, Except.ok.injEq] at h; rw [h]
  | _ :: _, _, _, [], h => by simp only [Own.Plain.takeConsumed, Except.ok.injEq] at h; rw [h]
  | .consume :: us, Γ, Γ', .var x :: as, h => by
    simp only [Own.Plain.takeConsumed] at h
    obtain ⟨Γ₁, ht, hr⟩ := Own.Plain.except_bind_ok h
    exact (takeConsumed_pbrw_arr us hr).trans (Own.Plain.Ctx.take_weaker ht).pbrw
  | .consume :: us, _, _, .lit _ :: _, h => takeConsumed_pbrw_arr us h
  | .consume :: us, _, _, .erased :: _, h => takeConsumed_pbrw_arr us h
  | .read :: us, _, _, _ :: _, h => takeConsumed_pbrw_arr us h
  | .imm :: us, _, _, _ :: _, h => takeConsumed_pbrw_arr us h

private theorem markImm_pbrw_arr : ∀ (us : List Own.Plain.ArgUse) (Γ : Own.Plain.Ctx) (as : List Fir.Arg),
    (Own.Plain.markImm Γ us as).pbrw = Γ.pbrw
  | [], _, _ => rfl
  | u :: _, _, [] => by cases u <;> rfl
  | .imm :: us, Γ, .var x :: as => (markImm_pbrw_arr us (Γ.setImmUniq x) as).trans rfl
  | .imm :: us, Γ, .lit _ :: as => markImm_pbrw_arr us Γ as
  | .imm :: us, Γ, .erased :: as => markImm_pbrw_arr us Γ as
  | .read :: us, Γ, _ :: as => markImm_pbrw_arr us Γ as
  | .consume :: us, Γ, _ :: as => markImm_pbrw_arr us Γ as

private theorem primStep_pbrw_sub_arr {Γ Γ' : Own.Plain.Ctx} {sig : Own.Plain.PrimSig}
    {x : Fir.Var} {args : List Fir.Arg}
    (h : Own.Plain.primStep Γ sig x args = .ok Γ') :
    ∀ z, Γ.pbrw.contains z = true → Γ'.pbrw.contains z = true := by
  unfold Own.Plain.primStep at h
  obtain ⟨_, _, h1⟩ := Own.Plain.except_bind_ok h
  obtain ⟨Γ₁, htc, h2⟩ := Own.Plain.except_bind_ok h1
  obtain ⟨_, _, h3⟩ := Own.Plain.except_bind_ok h2
  let Γ₃ : Own.Plain.Ctx :=
    if sig.release then (Own.Plain.markImm Γ₁ sig.args args).release
    else Own.Plain.markImm Γ₁ sig.args args
  have hp3 : Γ₃.pbrw = Γ.pbrw := by
    have hp2 : (Own.Plain.markImm Γ₁ sig.args args).pbrw = Γ.pbrw :=
      (markImm_pbrw_arr sig.args Γ₁ args).trans (takeConsumed_pbrw_arr sig.args htc)
    dsimp only [Γ₃]; cases sig.release <;> exact hp2
  cases hres : sig.result with
  | imm =>
    simp only [hres, pure, Except.pure, Except.ok.injEq] at h3
    rw [← h3]; intro z hz; change Γ₃.pbrw.contains z = true; rw [hp3]; exact hz
  | fresh u =>
    cases u <;> (
      simp only [hres, pure, Except.pure, Except.ok.injEq] at h3
      rw [← h3]; intro z hz; change Γ₃.pbrw.contains z = true; rw [hp3]; exact hz)
  | borrowed _ =>
    simp only [hres, pure, Except.pure, Except.ok.injEq] at h3
    rw [← h3]; intro z hz; change Γ₃.pbrw.contains z = true; rw [hp3]; exact hz

private theorem natArgs_maskEmptyArrVal : ∀ {vs : List Own.RVal} {ns : List Nat},
    Own.natArgs vs = some ns → Own.natArgs (vs.map maskEmptyArrVal) = some ns
  | [], _, h => h
  | v :: rest, ns, h => by
    cases v with
    | lit l =>
      cases l with
      | nat n =>
        simp only [Own.natArgs, List.map_cons, maskEmptyArrVal] at h ⊢
        cases hrest : Own.natArgs rest with
        | none => simp [hrest] at h
        | some ns' =>
          simp only [hrest, Option.map_some, Option.some.injEq] at h
          subst h
          rw [natArgs_maskEmptyArrVal hrest]; rfl
      | str _ => simp [Own.natArgs] at h
    | ctor0 _ | loc _ | erased => simp [Own.natArgs] at h

private theorem ctor0_not_arr_of_noArrCtor {P : Program}
    (noArr : (!P.base.ctors.any (·.key == .arr)) = true)
    {c : Fir.CtorInfo} (hof : Fir.CtorInfo.ofKey P.base.ctors c.key = some c) :
    c.key ≠ .arr := by
  intro hEq
  rw [hEq] at hof
  unfold Fir.CtorInfo.ofKey at hof
  cases hf : P.base.ctors.find? (·.key == .arr) with
  | none => simp [hf] at hof
  | some c' =>
    have hany : P.base.ctors.any (·.key == .arr) = true :=
      List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
        List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
    simp [hany] at noArr

private theorem arrArgsRel_of_forall2_boxed {addresses : AddressMap} {op : Src.ArrOp}
    {vs : List Own.RVal} {ws : List Lir.Word}
    (hlen : vs.length = (arrOpParamWidths .boxed op).length)
    (h : Sem.Forall2 (fun v w => valueWord addresses v = some w) vs ws) :
    ArrArgsRel addresses (arrOpParamWidths .boxed op) vs ws := by
  have hallNone : ∀ (pws : List (Option X86.Width)),
      (∀ ow ∈ pws, ow = none) →
      ∀ {vs : List Own.RVal} {ws : List Lir.Word},
        vs.length = pws.length →
        Sem.Forall2 (fun v w => valueWord addresses v = some w) vs ws →
        ArrArgsRel addresses pws vs ws := by
    intro pws hpws vs ws hl hrel
    induction hrel generalizing pws with
    | nil =>
      cases pws with
      | nil => exact .nil
      | cons _ _ => simp at hl
    | cons hv hrest ih =>
      cases pws with
      | nil => simp at hl
      | cons ow rest =>
        have hnone : ow = none := hpws ow List.mem_cons_self
        subst hnone
        exact .cons hv (ih rest (fun u hu => hpws u (List.mem_cons_of_mem _ hu)) (by simpa using hl))
  exact hallNone (arrOpParamWidths .boxed op) (by cases op <;> simp [arrOpParamWidths]) hlen h

private theorem evalArgs_mem_den {H : Own.Heap} {as : List Own.RVal} {bs : List Fir.Val}
    (h : Sem.Forall2 (Own.Proof.Den H) as bs) : ∀ u ∈ as, ∃ w, Own.Proof.Den H u w := by
  induction h with
  | nil => intro _ hu; cases hu
  | cons hd _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨_, hd⟩
    · exact ih u hu'

private theorem fusedDone_of_mapM_rest {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {fd : Cfg.Fun} {block : Cfg.Block} {source : Cfg.Frame} {tail rest : List Cfg.Instr}
    {env : Own.Env} {uniqSets : ArrayUniq.ProgramUniqSets}
    (hrem : tail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F)
      source.fn instr uniqSets false) = .ok rest)
    (hfd : Rt.Proof.FusedDone (arrTablesOf P pairs) fd block { source with rest := rest, env := env }) :
    Rt.Proof.FusedDone (arrTablesOf P pairs) fd block { source with rest := tail, env := env } := by
  intro init cond a b hf hrest
  have hnil : rest = [] := by
    change tail = [] at hrest; subst hrest
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrem; exact hrem.symm
  exact hfd init cond a b hf hnil

private theorem deepArr_reaches_trap_star {lp : Lir.Program} {s : Lir.State} {c : Nat}
    (h : Sem.Reaches (Lir.semStep lp) s c .trap) :
    ∃ c' s', Sem.Star (Lir.semStep lp) s c' s' ∧ Lir.step lp s' = .trap := by
  have aux : ∀ {s : Lir.State} {c : Nat} {r : Sem.Result (List Lir.Word × X86.Memory)},
      Sem.Reaches (Lir.semStep lp) s c r → r = .trap →
      ∃ c' s', Sem.Star (Lir.semStep lp) s c' s' ∧ Lir.step lp s' = .trap := by
    intro s c r hr heq
    induction hr with
    | final hterm =>
      subst heq
      cases hst : Lir.step lp _ with
      | trap => exact ⟨0, _, .refl _, hst⟩
      | next _ _ | done _ _ | fail _ | stuck => simp [Lir.semStep, hst, Lir.Step.toSem] at hterm; cases hterm
    | timeout => cases heq
    | free hstep _ ih =>
      obtain ⟨c', s', hstar, htrap⟩ := ih heq
      exact ⟨c', s', .free hstep hstar, htrap⟩
    | charge hstep _ ih =>
      obtain ⟨c', s', hstar, htrap⟩ := ih heq
      exact ⟨c' + 1, s', .charge hstep hstar, htrap⟩
  exact aux h rfl

end Helpers

section RhsSteps
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
  {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
  {sites : DropDeep.ProgramSites} {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}

/-! ## 1. Argument binding (`.bind x (.arg arg) k`) -/

theorem deepArr_argument_result
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    {x : Fir.Var} (arg : Fir.Arg) {k : Own.Plain.Code}
    (next : DeepArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs
      duns sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.arg arg) k)
      borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.arg arg) (Own.Plain.eraseCode k)))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_bind_arg]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.arg arg) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    have scope : x ∉ live ∧ Own.Plain.argIn live arg = true ∧
        Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
          (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
      simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true,
        and_assoc] using before.scope
    obtain ⟨fresh, _, bodyScope⟩ := scope
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkDeepCode_bindStep before.typed
    have hpbrwSub : ∀ z, Γ.ctx.pbrw.contains z = true → Γ'.ctx.pbrw.contains z = true := by
      have hctx := Own.Plain.DeepCtx.bindStepDeep_ctx before.owned.dunSubUniq hbind
      simp only [Own.Plain.bindStep, Own.Plain.bindCtx] at hctx
      cases arg with
      | lit _ | erased =>
        simp only [Except.ok.injEq] at hctx; rw [← hctx]; exact fun _ h => h
      | var y =>
        cases hi : Γ.ctx.isImm y with
        | true =>
          simp only [hi, ↓reduceIte, Except.ok.injEq] at hctx
          rw [← hctx]; cases Γ.ctx.isUniq y <;> exact fun _ h => h
        | false =>
          simp only [hi, Bool.false_eq_true, ↓reduceIte] at hctx
          cases hp : (Γ.ctx.tokens y == 0 && Γ.ctx.isPbrw y) with
          | true =>
            simp only [hp, ↓reduceIte, Except.ok.injEq] at hctx
            rw [← hctx]; intro z hz
            by_cases hzx : z = x
            · subst hzx
              simp [Own.Plain.Ctx.setPbrw, Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_self]
            · simp [Own.Plain.Ctx.setPbrw, Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzx]
              exact hz
          | false =>
            simp only [hp, Bool.false_eq_true, ↓reduceIte] at hctx
            obtain ⟨Γ₁, ht, hr⟩ := Own.Plain.except_bind_ok hctx
            simp only [pure, Except.pure, Except.ok.injEq] at hr
            rw [← hr]
            cases (Γ.ctx.isUniq y && (Γ.ctx.tokens y == 1)) <;>
              (intro z hz; change Γ₁.pbrw.contains z = true; rw [(Own.Plain.Ctx.take_weaker ht).pbrw]; exact hz)
    have pins := Own.Plain.checkBoolPins_sound (checkScopedProgramDeep_ownedParts admission.gate).2.1
    obtain ⟨value, H', owned', hev, state, hreach, hiso⟩ :=
      Own.Plain.deep_rhs_step pins before.owned fresh (fun _ _ h => by cases h) rfl
        (fun _ _ h => by cases h) hbind evaluation
    have hH' : H' = H ∧ Own.evalArg ownedEnv arg = some value := by
      rw [Own.Plain.evalRhs_of_not_prim _ _ _ (fun _ _ h => by cases h)] at hev
      simp only [Own.evalRhs] at hev
      cases ha' : Own.evalArg ownedEnv arg with
      | none => simp [ha'] at hev
      | some v0 =>
        simp only [ha', Sem.Result.ok.injEq, Prod.mk.injEq] at hev
        exact ⟨hev.2.symm, congrArg some hev.1⟩
    obtain ⟨hHEq, lexicalArg⟩ := hH'
    subst H'
    have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (roots ++ slotVals) :=
      balance_sameRefs state.flat.counts before.owned.flat.counts
    have fullArg : Own.evalArg source.env arg = some value := Cfg.Proof.evalArg_sub before.lexical.1 lexicalArg
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    obtain ⟨_, _, _, _, _, _, _, _, range, _⟩ := before.layout
    have supply := deepArr_checked_sup_of_lookup admission.gate admission.consuming range
      sourceLookup before.frame.lookup
    have real := deepArr_checked_bind_real admission.gate sourceLookup before.layout
    have hsrcLt : source.fn < P.base.size := arrConsumeAll_lookup_lt admission.consuming before.frame.lookup
    have hcons : ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F) source.fn
        (.bind x (.fir (.arg arg))) uniqSets false = .ok (.bind x (.fir (.arg arg))) :=
      arrConsume_arg P (layoutOf P) (Raw.trivialArrLayout F) source.fn x arg uniqSets false
    have frameMask := before.frame.toMasked admission.consuming
    obtain ⟨actual, rest, hcons', hrem, posMask⟩ := frameMask.cursor.next head
    simp only [Own.immRhs] at hcons'
    rw [hcons] at hcons'; cases hcons'
    have hvalBnd : Own.Plain.Bounded H.size value := by
      cases arg with
      | var y => exact before.frame.bounded y value fullArg
      | lit _ | erased => cases fullArg; trivial
    have effectMask : Own.evalRhs .rc (Rt.Proof.ownTables (arrTablesOf P pairs))
        (maskEmptyArrEnv source.env) H (.fir (.arg arg)) = .ok (maskEmptyArrVal value, H) := by
      simp [Own.evalRhs, evalArg_maskEmptyArrEnv, fullArg]
    have pow := arrMaskedStage_natPow P pairs (rawDeepArrSource config P pairs) main ll
    have gcd := arrMaskedStage_natGcd P pairs (rawDeepArrSource config P pairs) main ll
    have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
    rcases deepArr_scalar_cursor_step
        (source := { source with rest := .bind x (.fir (.arg arg)) :: rest })
        (arrTablesOf_boolsOk P pairs) pow gcd before.frame.lookup posMask
        frameMask.words frameMask.compatible frameMask.bounded supply rfl trivial real
        effectMask hvalBnd memory context callers with
      ⟨charge, after, running, traceMask, curAfterMask, words', ctors', bnd', fused⟩ | failed
    · have hcurAfter : DeepArrConsumedCursor F P pairs
          (arrMaskedStage P (rawDeepArrSource config P pairs) main ll)
          { source with rest := tail, env := source.env.insert x value } after uniqSets :=
        ⟨rest, hrem, curAfterMask⟩
      have hafn : after.fn = source.fn := hcurAfter.fn_eq
      have htop : TopUnmaskedArr (layoutOf P)
          { mem := memory, ctx := context, stack := after :: callers } := by
        show isMaskedArr (layoutOf P) after.fn = false
        rw [hafn]; exact isMaskedArr_of_lt_source (layoutOf P) hsrcLt
      have traceMask' : Sem.Star (Lir.semStep (arrMaskedStage P (rawDeepArrSource config P pairs) main ll))
          { mem := memory, ctx := context, stack := target :: callers } charge
          { mem := memory, ctx := context, stack := after :: callers } := by
        rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) running]
        exact traceMask
      have trace := (arrMasked_star_to_deepArr (sites := sites) traceMask' htop).2
      have frame' : DeepArrFrameState F P pairs
          (arrSourceStage P (rawDeepArrSource config P pairs) main ll) addresses H.size
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after uniqSets :=
        ⟨before.frame.lookup, hcurAfter.ofMasked hsrcLt, words', bnd', ctors'⟩
      have activation : DeepArrActivation F P pairs
          (arrSourceStage P (rawDeepArrSource config P pairs) main ll) H addresses external
          (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) uniqSets :=
        ⟨state, typed, continuation value, frame', bodyScope, running,
          fun block hblk => fusedDone_of_mapM_rest hrem (fused block hblk),
          before.sitesOk Γ' hbind, before.setUniqOk.2 Γ' hbind,
          (before.sitesStack.mono_pbrw hpbrwSub).bind x value logical fresh,
          fun h => (code_hasToList_bind (before.noToList h)).2, before.joinsNoToList⟩
      have heap' : DeepArrHeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨⟨by rw [holdRoots_sameRefs refsAll]; exact heap.arr.ready,
          heap.arr.ordered, heap.arr.compatible, heap.arr.extent⟩, heap.boxed⟩
      exact DeepArrResultAt.prefix trace hreach hiso (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns (live ++ [x])
          Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function { source with rest := tail, env := source.env.insert x value }
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · rw [← hinit] at failed
      exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failed)

/-! ## 2. Fieldless constructor binding (`.bind x (.ctor ctor args) k`, `ctor.arity = 0`) -/

theorem deepArr_fieldless_result
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    {x : Fir.Var} (ctor : Fir.CtorInfo) (args : List Fir.Arg) (zero : ctor.arity = 0)
    {k : Own.Plain.Code}
    (next : DeepArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs
      duns sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_bind_ctor]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.ctor ctor args) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.ctor ctor args) = true ∧
        Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
          (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
      simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
    obtain ⟨fresh, rhsScope, bodyScope⟩ := scope
    have arity : args.length = ctor.arity := by
      simp only [Own.Plain.rhsIn, Bool.and_eq_true, decide_eq_true_eq] at rhsScope
      exact rhsScope.1.1.1.1
    have empty : args = [] := List.length_eq_zero_iff.mp (arity.trans zero)
    subst args
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkDeepCode_bindStep before.typed
    have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
      have hctx := Own.Plain.DeepCtx.bindStepDeep_ctx before.owned.dunSubUniq hbind
      simp only [Own.Plain.bindStep, Own.Plain.bindCtx, zero, beq_self_eq_true, ↓reduceIte,
        Except.ok.injEq] at hctx
      rw [← hctx]; cases Own.Plain.ctor0Valid F.ctors ctor <;> rfl
    have pins := Own.Plain.checkBoolPins_sound (checkScopedProgramDeep_ownedParts admission.gate).2.1
    obtain ⟨value, H', owned', hev, state, hreach, hiso⟩ :=
      Own.Plain.deep_rhs_step pins before.owned fresh (fun _ _ h => by cases h) rfl
        (fun _ _ _ h => by cases h) hbind evaluation
    have fieldless : ctor.fieldless = true := by simp [Fir.CtorInfo.fieldless, zero]
    have hVH : value = .ctor0 ctor ∧ H' = H := by
      rw [Own.Plain.evalRhs_of_not_prim _ _ _ (fun _ _ h => by cases h)] at hev
      simp only [Own.evalRhs, Own.evalArgs, zero, fieldless, List.length_nil, ↓reduceIte,
        Sem.Result.ok.injEq, Prod.mk.injEq] at hev
      exact ⟨hev.1.symm, hev.2.symm⟩
    obtain ⟨rfl, hHEq⟩ := hVH
    subst H'
    have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (roots ++ slotVals) :=
      balance_sameRefs state.flat.counts before.owned.flat.counts
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    obtain ⟨_, _, _, _, _, _, _, _, range, _⟩ := before.layout
    have supply := deepArr_checked_sup_of_lookup admission.gate admission.consuming range
      sourceLookup before.frame.lookup
    have real := deepArr_checked_bind_real admission.gate sourceLookup before.layout
    have hsrcLt : source.fn < P.base.size := arrConsumeAll_lookup_lt admission.consuming before.frame.lookup
    have frameMask := before.frame.toMasked admission.consuming
    obtain ⟨actual, rest, hcons, hrem, posMask⟩ := frameMask.cursor.next head
    simp only [Own.immRhs] at hcons
    obtain ⟨_, hflen, _, _, hof, hneArr, htag, hnz, hns, hcase⟩ := arrConsume_alloc hcons
    rcases hcase with ⟨_, hactEq⟩ | ⟨hflF, _⟩
    · subst hactEq
      have hmaskVal : maskEmptyArrVal (.ctor0 ctor) = .ctor0 ctor :=
        maskEmptyArrVal_eq_of_imm_nonArr (fun c hc hEq => by cases hc; rw [hEq] at hneArr; exact hneArr rfl)
      have effectMask : Own.evalRhs .rc (Rt.Proof.ownTables (arrTablesOf P pairs))
          (maskEmptyArrEnv source.env) H (.alloc ctor [] .shared) =
          .ok (maskEmptyArrVal (.ctor0 ctor), H) := by
        rw [hmaskVal]; simp [Own.evalRhs, Own.evalArgs, zero, fieldless]
      have pow := arrMaskedStage_natPow P pairs (rawDeepArrSource config P pairs) main ll
      have gcd := arrMaskedStage_natGcd P pairs (rawDeepArrSource config P pairs) main ll
      have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
      rcases deepArr_scalar_cursor_step
          (source := { source with rest := .bind x (.alloc ctor [] .shared) :: rest })
          (arrTablesOf_boolsOk P pairs) pow gcd before.frame.lookup posMask
          frameMask.words frameMask.compatible frameMask.bounded supply rfl fieldless real
          effectMask trivial memory context callers with
        ⟨charge, after, running, traceMask, curAfterMask, words', ctors', bnd', fused⟩ | failed
      · have hcurAfter : DeepArrConsumedCursor F P pairs
            (arrMaskedStage P (rawDeepArrSource config P pairs) main ll)
            { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after uniqSets :=
          ⟨rest, hrem, curAfterMask⟩
        have hafn : after.fn = source.fn := hcurAfter.fn_eq
        have htop : TopUnmaskedArr (layoutOf P)
            { mem := memory, ctx := context, stack := after :: callers } := by
          show isMaskedArr (layoutOf P) after.fn = false
          rw [hafn]; exact isMaskedArr_of_lt_source (layoutOf P) hsrcLt
        have traceMask' : Sem.Star (Lir.semStep (arrMaskedStage P (rawDeepArrSource config P pairs) main ll))
            { mem := memory, ctx := context, stack := target :: callers } charge
            { mem := memory, ctx := context, stack := after :: callers } := by
          rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) running]
          exact traceMask
        have trace := (arrMasked_star_to_deepArr (sites := sites) traceMask' htop).2
        have frame' : DeepArrFrameState F P pairs
            (arrSourceStage P (rawDeepArrSource config P pairs) main ll) addresses H.size
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after uniqSets :=
          ⟨before.frame.lookup, hcurAfter.ofMasked hsrcLt, words', bnd', ctors'⟩
        have activation : DeepArrActivation F P pairs
            (arrSourceStage P (rawDeepArrSource config P pairs) main ll) H addresses external
            (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x (.ctor0 ctor)) owned'
            lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after
            borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
            (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) uniqSets :=
          ⟨state, typed, continuation (.ctor0 ctor), frame', bodyScope, running,
            fun block hblk => fusedDone_of_mapM_rest hrem (fused block hblk),
            before.sitesOk Γ' hbind, before.setUniqOk.2 Γ' hbind,
            hpbrwEq ▸ before.sitesStack.bind x (.ctor0 ctor) logical fresh,
            fun h => (code_hasToList_bind (before.noToList h)).2, before.joinsNoToList⟩
        have heap' : DeepArrHeapState P pairs H addresses memory external (owned' ++ slotVals)
            context base bump limit regionBytes slots lists :=
          ⟨⟨by rw [holdRoots_sameRefs refsAll]; exact heap.arr.ready,
            heap.arr.ordered, heap.arr.compatible, heap.arr.extent⟩, heap.boxed⟩
        exact DeepArrResultAt.prefix trace hreach hiso (HeapHistory.refl _ _) (by omega)
          (next H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns (live ++ [x])
            Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x (.ctor0 ctor)) owned' lex ownedJoins
            sourceFunction function
            { source with rest := tail, env := source.env.insert x (.ctor0 ctor) }
            after memory context base bump limit regionBytes slots lists callers sourceLookup
            activation heap')
      · rw [← hinit] at failed
        exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failed)
    · rw [fieldless] at hflF; cases hflF

/-! ## 3. Non-array scalar primitive binding (`.bind x (.prim op args) k`, `op.isArr = false`) -/

theorem deepArr_scalar_prim_result
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    {x : Fir.Var} (op : Lam.Prim) (notArr : op.isArr = false) (args : List Fir.Arg)
    {k : Own.Plain.Code}
    (next : DeepArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs
      duns sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.prim op args) k)
      borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.prim op args) (Own.Plain.eraseCode k)))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_bind_prim]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim op args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.prim op args) notArr with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    obtain ⟨fresh, _, bodyScope⟩ := scope
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkDeepCode_bindStep before.typed
    have hpbrwSub : ∀ z, Γ.ctx.pbrw.contains z = true → Γ'.ctx.pbrw.contains z = true := by
      have hctx := Own.Plain.DeepCtx.bindStepDeep_ctx before.owned.dunSubUniq hbind
      simp only [Own.Plain.bindStep] at hctx
      exact primStep_pbrw_sub_arr hctx
    have pins := Own.Plain.checkBoolPins_sound (checkScopedProgramDeep_ownedParts admission.gate).2.1
    obtain ⟨value, H', owned', hev, state, hreach, hiso⟩ :=
      Own.Plain.deep_rhs_step pins before.owned fresh (fun _ _ h => by cases h)
        (by simpa [Fir.Rhs.isArrPrim] using notArr) (fun _ _ h => by cases h) hbind evaluation
    have hH' : H' = H ∧ Own.evalRhs .rc ({ctors := F.ctors, known := F.known} : Own.Tables)
        ownedEnv H (.fir (.prim op args)) = .ok (value, H) := by
      have hprim : Own.Plain.evalRhs {ctors := F.ctors, known := F.known} ownedEnv H (.prim op args) =
          Own.evalRhs .rc ({ctors := F.ctors, known := F.known} : Own.Tables) ownedEnv H (.fir (.prim op args)) := by
        cases op with
        | arr _ => simp [Lam.Prim.isArr] at notArr
        | _ => rfl
      rw [hprim] at hev
      have heq : H' = H := by
        simp only [Own.evalRhs] at hev
        cases ha' : Own.evalArgs ownedEnv args with
        | none => simp [ha'] at hev
        | some vs =>
          simp only [ha'] at hev
          cases hr : Own.primResult ({ctors := F.ctors, known := F.known} : Own.Tables) op vs with
          | ok v0 =>
            simp only [hr, Sem.Result.map, Sem.Result.bind, Sem.Result.ok.injEq, Prod.mk.injEq] at hev
            exact hev.2.symm
          | trap | stuck | timeout | resource _ => simp [hr, Sem.Result.map, Sem.Result.bind] at hev
      subst heq; exact ⟨rfl, hev⟩
    obtain ⟨hHEq, lexicalEffect⟩ := hH'
    subst H'
    have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (roots ++ slotVals) :=
      balance_sameRefs state.flat.counts before.owned.flat.counts
    have fullEffect : Own.evalRhs .rc (Rt.Proof.ownTables (arrTablesOf P pairs)) source.env H
        (.fir (.prim op args)) = .ok (value, H) := by
      rw [arrTablesOf_ownTables, generate_tables (checkScopedProgramDeep_generate admission.gate)]
      exact Cfg.Proof.evalRhs_sub_ok before.lexical.1 lexicalEffect
    have hbools := arrTablesOf_boolsOk P pairs
    -- Prove `effectMask`, `hvalCtor`, and `hvalBnd` from `fullEffect`
    obtain ⟨vs, hvs, hpres⟩ : ∃ vs, Own.evalArgs source.env args = some vs ∧
        Own.primResult (Rt.Proof.ownTables (arrTablesOf P pairs)) op vs = .ok value := by
      simp only [Own.evalRhs] at fullEffect
      cases ha : Own.evalArgs source.env args with
      | none => simp [ha] at fullEffect
      | some vs =>
        simp only [ha] at fullEffect
        cases hr : Own.primResult (Rt.Proof.ownTables (arrTablesOf P pairs)) op vs with
        | ok v0 =>
          simp only [hr, Sem.Result.map, Sem.Result.bind, Sem.Result.ok.injEq, Prod.mk.injEq] at fullEffect
          exact ⟨vs, rfl, fullEffect.1 ▸ hr⟩
        | trap | stuck | timeout | resource _ => simp [hr, Sem.Result.map, Sem.Result.bind] at fullEffect
    have hprops : Own.primResult (Rt.Proof.ownTables (arrTablesOf P pairs)) op (vs.map maskEmptyArrVal) =
        .ok (maskEmptyArrVal value) ∧ Own.Plain.Bounded H.size value := by
      unfold Own.primResult at hpres ⊢
      cases hna : Own.natArgs vs with
      | none => simp [hna] at hpres
      | some ns =>
        rw [natArgs_maskEmptyArrVal hna]
        simp only [hna] at hpres
        cases hsem : op.sem ns with
        | none => simp [hsem] at hpres
        | some pv =>
          simp only [hsem] at hpres ⊢
          cases pv with
          | nat n =>
            simp only [Sem.Result.ok.injEq] at hpres; subst hpres
            exact ⟨rfl, trivial⟩
          | bool b =>
            cases hk : (if b then (Rt.Proof.ownTables (arrTablesOf P pairs)).known.boolTrue
                else (Rt.Proof.ownTables (arrTablesOf P pairs)).known.boolFalse) with
            | none => simp [hk] at hpres
            | some ck =>
              simp only [hk] at hpres ⊢
              unfold Own.ctor0Of at hpres ⊢
              cases hfk : Fir.CtorInfo.ofKey (Rt.Proof.ownTables (arrTablesOf P pairs)).ctors ck with
              | none => simp [hfk, Sem.Result.ofOption] at hpres
              | some ci =>
                simp only [hfk] at hpres ⊢
                cases hfl : ci.fieldless with
                | false => simp [hfl, Sem.Result.ofOption] at hpres
                | true =>
                  simp only [hfl, ↓reduceIte, Sem.Result.ofOption, Sem.Result.ok.injEq] at hpres
                  subst value
                  have hciKey : ci.key = ck := by
                    unfold Fir.CtorInfo.ofKey at hfk
                    cases hf : (Rt.Proof.ownTables (arrTablesOf P pairs)).ctors.find? (·.key == ck) with
                    | none => simp [hf] at hfk
                    | some c' =>
                      simp only [hf, Option.map_some, Option.some.injEq] at hfk
                      rw [← hfk]
                  have hfkP : Fir.CtorInfo.ofKey P.base.ctors ci.key = some ci := by
                    rw [hciKey]; simpa [Rt.Proof.ownTables, arrTablesOf_ctors] using hfk
                  have hneArr := ctor0_not_arr_of_noArrCtor admission.noArrCtor hfkP
                  have hmask : maskEmptyArrVal (.ctor0 ci) = .ctor0 ci :=
                    maskEmptyArrVal_eq_of_imm_nonArr (fun c hc hEq => by cases hc; rw [hEq] at hneArr; exact hneArr rfl)
                  rw [hmask]
                  exact ⟨rfl, trivial⟩
    obtain ⟨hpresMask, hvalBnd⟩ := hprops
    have effectMask : Own.evalRhs .rc (Rt.Proof.ownTables (arrTablesOf P pairs))
        (maskEmptyArrEnv source.env) H (.fir (.prim op args)) = .ok (maskEmptyArrVal value, H) := by
      simp [Own.evalRhs, evalArgs_maskEmptyArrEnv, hvs, hpresMask, Sem.Result.map]
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    obtain ⟨_, _, _, _, _, _, _, _, range, _⟩ := before.layout
    have supply := deepArr_checked_sup_of_lookup admission.gate admission.consuming range
      sourceLookup before.frame.lookup
    have real := deepArr_checked_bind_real admission.gate sourceLookup before.layout
    have hsrcLt : source.fn < P.base.size := arrConsumeAll_lookup_lt admission.consuming before.frame.lookup
    have hcons : ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F) source.fn
        (.bind x (.fir (.prim op args))) uniqSets false = .ok (.bind x (.fir (.prim op args))) :=
      arrConsume_prim_nonArr P (layoutOf P) (Raw.trivialArrLayout F) source.fn x
        (fun a h => by rw [h] at notArr; cases notArr) args uniqSets false
    have frameMask := before.frame.toMasked admission.consuming
    obtain ⟨actual, rest, hcons', hrem, posMask⟩ := frameMask.cursor.next head
    simp only [Own.immRhs] at hcons'
    rw [hcons] at hcons'; cases hcons'
    have pow := arrMaskedStage_natPow P pairs (rawDeepArrSource config P pairs) main ll
    have gcd := arrMaskedStage_natGcd P pairs (rawDeepArrSource config P pairs) main ll
    have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
    rcases deepArr_scalar_cursor_step
        (source := { source with rest := .bind x (.fir (.prim op args)) :: rest })
        hbools pow gcd before.frame.lookup posMask
        frameMask.words frameMask.compatible frameMask.bounded supply rfl trivial real
        effectMask hvalBnd memory context callers with
      ⟨charge, after, running, traceMask, curAfterMask, words', ctors', bnd', fused⟩ | failed
    · have hcurAfter : DeepArrConsumedCursor F P pairs
          (arrMaskedStage P (rawDeepArrSource config P pairs) main ll)
          { source with rest := tail, env := source.env.insert x value } after uniqSets :=
        ⟨rest, hrem, curAfterMask⟩
      have hafn : after.fn = source.fn := hcurAfter.fn_eq
      have htop : TopUnmaskedArr (layoutOf P)
          { mem := memory, ctx := context, stack := after :: callers } := by
        show isMaskedArr (layoutOf P) after.fn = false
        rw [hafn]; exact isMaskedArr_of_lt_source (layoutOf P) hsrcLt
      have traceMask' : Sem.Star (Lir.semStep (arrMaskedStage P (rawDeepArrSource config P pairs) main ll))
          { mem := memory, ctx := context, stack := target :: callers } charge
          { mem := memory, ctx := context, stack := after :: callers } := by
        rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) running]
        exact traceMask
      have trace := (arrMasked_star_to_deepArr (sites := sites) traceMask' htop).2
      have frame' : DeepArrFrameState F P pairs
          (arrSourceStage P (rawDeepArrSource config P pairs) main ll) addresses H.size
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after uniqSets :=
        ⟨before.frame.lookup, hcurAfter.ofMasked hsrcLt, words', bnd', ctors'⟩
      have activation : DeepArrActivation F P pairs
          (arrSourceStage P (rawDeepArrSource config P pairs) main ll) H addresses external
          (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) uniqSets :=
        ⟨state, typed, continuation value, frame', bodyScope, running,
          fun block hblk => fusedDone_of_mapM_rest hrem (fused block hblk),
          before.sitesOk Γ' hbind, before.setUniqOk.2 Γ' hbind,
          (before.sitesStack.mono_pbrw hpbrwSub).bind x value logical fresh,
          fun h => (code_hasToList_bind (before.noToList h)).2, before.joinsNoToList⟩
      have heap' : DeepArrHeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨⟨by rw [holdRoots_sameRefs refsAll]; exact heap.arr.ready,
          heap.arr.ordered, heap.arr.compatible, heap.arr.extent⟩, heap.boxed⟩
      exact DeepArrResultAt.prefix trace hreach hiso (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns (live ++ [x])
          Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function { source with rest := tail, env := source.env.insert x value }
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · rw [← hinit] at failed
      exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failed)

/-! ## 4. Allocating constructor binding (`.bind x (.ctor ctor args) k`, `0 < ctor.arity`) -/

theorem deepArr_allocation_result
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    {x : Fir.Var} {ctor : Fir.CtorInfo} {args : List Fir.Arg} (positive : 0 < ctor.arity)
    {k : Own.Plain.Code}
    (next : DeepArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs
      duns sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] at scopeFacts
  obtain ⟨freshBool, rhsScope, bodyScope⟩ := scopeFacts
  have fresh : x ∉ live := by simpa using freshBool
  have argsArity : args.length = ctor.arity := by
    simp only [Own.Plain.rhsIn, Bool.and_eq_true, decide_eq_true_eq] at rhsScope
    exact rhsScope.1.1.1.1
  obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkDeepCode_bindStep before.typed
  have hctx := Own.Plain.DeepCtx.bindStepDeep_ctx before.owned.dunSubUniq hbind
  have nonzero : (ctor.arity == 0) = false := by simp; omega
  simp only [Own.Plain.bindStep, Own.Plain.bindCtx, nonzero, Bool.false_eq_true, ↓reduceIte] at hctx
  obtain ⟨Γ₁, taken, hΓ'Eq⟩ := Own.Plain.except_bind_ok hctx
  have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
    simp only [pure, Except.pure, Except.ok.injEq] at hΓ'Eq
    rw [← hΓ'Eq]; simp only [Own.Plain.Ctx.pbrw_addUniqOwn, (Own.Plain.Ctx.takeArgs_weaker taken).pbrw]
  obtain ⟨fields, logical, owned₁, ownArgs, sourceArgs, den, inv₁, refs, _⟩ :=
    Own.Plain.takeArgs_sem before.owned.takeInv taken
  have arity : fields.length = ctor.arity := (Own.evalArgs_length ownedEnv ownArgs).trans argsArity
  have logicalArity : logical.length = ctor.arity := den.length.symm.trans arity
  have evaluation : Fir.evalRhs F sourceEnv (.ctor ctor args) = .ok (.ctor ctor logical) := by
    simp [Fir.evalRhs, sourceArgs, logicalArity]
  rw [Fir.eval_bind_ctor, evaluation, Sem.Result.bind_ok]
  have pins := Own.Plain.checkBoolPins_sound (checkScopedProgramDeep_ownedParts admission.gate).2.1
  obtain ⟨value, H', owned', hev, state, hreach, hiso⟩ :=
    Own.Plain.deep_rhs_step pins before.owned fresh (fun _ _ h => by cases h) rfl
      (fun _ _ _ h => by cases h) hbind evaluation
  have fieldlessFalse : ctor.fieldless = false := by simp [Fir.CtorInfo.fieldless]; omega
  let allocated := H.alloc .rc {ctor, fields}
  have hVH : value = allocated.1 ∧ H' = allocated.2 := by
    rw [Own.Plain.evalRhs_of_not_prim _ _ _ (fun _ _ h => by cases h)] at hev
    simp only [Own.evalRhs, ownArgs, arity, fieldlessFalse, Bool.false_eq_true, ↓reduceIte,
      Sem.Result.ok.injEq] at hev
    have hp := Prod.mk.inj hev
    exact ⟨hp.1.symm, hp.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hVH
  have refsAll : Own.Plain.SameRefs (roots ++ slotVals) (fields ++ (owned₁ ++ slotVals)) := by
    intro l; have h1 := refs l; simp only [refsIn_append] at h1 ⊢; omega
  have frameArgs : Own.evalArgs source.env args = some fields := Cfg.Proof.evalArgs_sub before.lexical.1 ownArgs
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  have real := deepArr_checked_bind_real admission.gate sourceLookup before.layout
  have hsrcLt : source.fn < P.base.size := arrConsumeAll_lookup_lt admission.consuming before.frame.lookup
  have frameMask := before.frame.toMasked admission.consuming
  obtain ⟨actual, rest, hcons, hrem, posMask⟩ := frameMask.cursor.next head
  simp only [Own.immRhs] at hcons
  obtain ⟨_, hflen, hallShared, _, hof, hneArr, htag, hnz, hns, hcase⟩ := arrConsume_alloc hcons
  rcases hcase with ⟨hflT, _⟩ | ⟨_, _, hsmall, idx, hci, hactEq⟩
  · rw [fieldlessFalse] at hflT; cases hflT
  · subst hactEq
    have hrow := ctorIndex_binding hof positive hci
    obtain ⟨row, hrowGet, hrowTag, hrowArity, _⟩ := hrow
    have hshared : ctor.fieldKinds = List.replicate ctor.arity .shared := by
      obtain ⟨_, _, _, _, hfk⟩ := table_row hof; exact hfk
    have nobj : ctor.nobj = ctor.arity := by
      have hlen : ctor.fieldKinds.length = ctor.arity := by rw [hshared]; simp
      exact hflen.symm.trans hlen
    have nscalar : ctor.nscalar = 0 := by
      have := nobj; simp only [Fir.CtorInfo.arity] at this; omega
    let lpM := arrMaskedStage P (rawDeepArrSource config P pairs) main ll
    rcases posMask.call rfl memory context callers with
      ⟨operands, nativeFn, block, lowered, fnLookup, blkLookup, position, stmt, contMask⟩ | failed
    · rw [operandsAt_arrTables] at lowered
      have hliveArgs : ∀ a ∈ args, Rt.Proof.LiveArg (Omit (arrTablesOf P pairs) source.fn function) a := by
        intro a ha y hy
        rintro (hf | hr)
        · exact deepArr_consumed_call_live before.frame.cursor head hcons before.frame.lookup a ha y hy hf
        · simp [arrTablesOf_rawVar] at hr
      obtain ⟨ws, hevalOps, hwsRel⟩ := evalOperands_fusedWords frameMask.words lowered hliveArgs frameArgs
      have hwrap := arrMaskedStage_allocWrapper P (rawDeepArrSource config P pairs) main ll hrowGet
      have hproc := arrMaskedStage_allocProc P (rawDeepArrSource config P pairs) main ll hrowGet
      rw [hrowArity] at hwrap
      rw [hrowArity, hrowTag] at hproc
      have hwsLen : ws.length = ctor.arity := hwsRel.length.symm.trans arity
      obtain ⟨wEnv, hbindEnv, hwEnvGet⟩ : ∃ wEnv,
          Lir.bindParams {} (List.range ctor.arity) ws = some wEnv ∧
          ∀ i (hi : i < ctor.arity), wEnv[i]? = some (ws[i]'(hwsLen.symm ▸ hi)) := by
        have haux : ∀ (n off : Nat) (env : Lir.Env) (vals : List Lir.Word) (hlen : vals.length = n),
            ∃ env', Lir.bindParams env ((List.range n).map (off + ·)) vals = some env' ∧
              (∀ k, k < off → env'[k]? = env[k]?) ∧
              (∀ i (hi : i < n), env'[off + i]? = some (vals[i]'(hlen.symm ▸ hi))) := by
          intro n
          induction n with
          | zero =>
            intro off env vals hlen
            cases vals with
            | nil => exact ⟨env, rfl, fun _ _ => rfl, fun i hi => by omega⟩
            | cons _ _ => simp at hlen
          | succ n ih =>
            intro off env vals hlen
            cases vals with
            | nil => simp at hlen
            | cons v vs' =>
              have hmap : (List.range (n + 1)).map (off + ·) = off :: (List.range n).map ((off + 1) + ·) := by
                rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
                congr 1; apply List.map_congr_left; intro k _; dsimp only [Function.comp_def]; omega
              rw [hmap]
              simp only [Lir.bindParams]
              obtain ⟨env', hbp, hkeep, hget⟩ := ih (off + 1) (env.insert off v) vs' (by simpa using hlen)
              refine ⟨env', hbp, fun k hk => ?_, fun i hi => ?_⟩
              · rw [hkeep k (by omega), Lir.env_insert_ne _ _ (by omega)]
              · cases i with
                | zero => rw [Nat.add_zero, hkeep off (by omega), Lir.env_insert_self]; rfl
                | succ i' =>
                  have := hget i' (by omega)
                  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
        obtain ⟨env', hbp, _, hget⟩ := haux ctor.arity 0 {} ws hwsLen
        have hrm : (List.range ctor.arity).map (0 + ·) = List.range ctor.arity := by
          simp
        rw [hrm] at hbp
        exact ⟨env', hbp, fun i hi => by simpa using hget i hi⟩
      let cont : Lir.Frame := { target with pos := target.pos + 1, dsts := [x] }
      let wrapFrame : Lir.Frame :=
        { fn := (layoutOf P).allocWrapper idx, label := 0, pos := 0, env := wEnv }
      have hstep1 := Lir.step_call (p := lpM) (mem := memory) (ctx := context) (rest := callers)
        (fr := target) (callee := wrapFrame) fnLookup blkLookup position stmt (vs := ws) hevalOps
        (by simp [Lir.enter, lpM, hwrap, Native.allocationWrapper, hbindEnv, wrapFrame])
      have hreadySplit : UnifiedAllocatorReady H addresses memory
          (fun k => holdRoots external (owned₁ ++ slotVals) k + refsIn k fields)
          context base bump limit slots lists := by
        have heq : (fun k => holdRoots external (owned₁ ++ slotVals) k + refsIn k fields) =
            holdRoots external (roots ++ slotVals) := by
          funext l; have hr := refsAll l; simp only [holdRoots, refsIn_append] at hr ⊢; omega
        rw [heq]; exact heap.arr.ready
      have hvalsWord : ∀ j v, fields[j]? = some v →
          valueWord addresses v = some (ws.getD j 0) := by
        intro j v hv
        obtain ⟨w, hgetW, hrepW⟩ := hwsRel.get hv
        rw [List.getD_eq_getElem?_getD, hgetW]; exact hrepW
      rcases arr_alloc_ctor_wrapper_step heap.arr.ordered hreadySplit positive hsmall htag hneArr
          arity nobj nscalar hshared hwrap hproc
          (words := fun i => ws.getD i 0)
          (fun i hi => by rw [hwEnvGet i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hwsLen.symm ▸ hi)]; rfl)
          hvalsWord cont callers rfl with
        ⟨addr, bump', mem', slots', lists', hready', hak, hwrapStar⟩ | hoom
      · have htraceMask : Sem.Star (Lir.semStep lpM)
            { mem := memory, ctx := context, stack := target :: callers } 2
            { mem := mem', ctx := context,
              stack := { target with pos := target.pos + 1, env := target.env.insert x addr, dsts := [] } :: callers } := by
          have hjoin := (Sem.Star.single (Lir.semStep_next.mpr hstep1)).trans hwrapStar
          simpa [cont, wrapFrame] using hjoin
        have htop : TopUnmaskedArr (layoutOf P)
            { mem := mem', ctx := context,
              stack := { target with pos := target.pos + 1, env := target.env.insert x addr, dsts := [] } :: callers } := by
          show isMaskedArr (layoutOf P) target.fn = false
          rw [before.frame.cursor.fn_eq]
          exact isMaskedArr_of_lt_source (layoutOf P) hsrcLt
        have trace := (arrMasked_star_to_deepArr (sites := sites) htraceMask htop).2
        have hbalAlloc : Balance allocated.2 external (allocated.1 :: (owned₁ ++ slotVals)) := by
          have hb0 : Balance H (holdRoots external (owned₁ ++ slotVals)) fields :=
            balance_hold.mp (refsAll.balance before.owned.flat.counts)
          have hb1 := Own.Rc.balance_alloc (b := { ctor, fields }) hb0
          exact balance_hold.mpr (by simpa using hb1)
        have refsAfter : Own.Plain.SameRefs (owned' ++ slotVals) (allocated.1 :: (owned₁ ++ slotVals)) :=
          balance_sameRefs state.flat.counts hbalAlloc
        have hreadyFinal : UnifiedAllocatorReady allocated.2 (placeAddr addresses H.size addr) mem'
            (holdRoots external (owned' ++ slotVals)) context base bump' limit slots' lists' := by
          have heq : (fun k => holdRoots external (owned₁ ++ slotVals) k + refsIn k [allocated.1]) =
              holdRoots external (owned' ++ slotVals) := by
            funext l; have hr := refsAfter l; simp only [holdRoots, refsIn] at hr ⊢; omega
          rw [← heq]; exact hready'
        have fieldBounds := before.frame.bounded.args args frameArgs
        have bodyOk : BodyOk H.size { ctor, fields } :=
          ⟨arity, positive, fun loc mem => fieldBounds (.loc loc) mem⟩
        have hliveFused : ∀ a ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused (arrTablesOf P pairs) function) a :=
          fun a ha => deepArr_consumed_call_live before.frame.cursor head hcons before.frame.lookup a ha
        have hbodyComp : ArrBodyCtorOk (arrTablesOf P pairs) { ctor, fields } :=
          ⟨.inl ⟨⟨by simpa [arrTablesOf_ctors] using hof,
            by simp [Rt.Lower.isNatKey, arrTablesOf_known, hnz, hns], htag⟩, fieldlessFalse⟩,
            before.frame.compatible.args hliveFused frameArgs⟩
        have hbox' : AllBoxedHeap allocated.2 (placeAddr addresses H.size addr) mem' :=
          heap.boxed.of_alloc_nonArr hneArr hak
        have heap' : DeepArrHeapState P pairs allocated.2 (placeAddr addresses H.size addr) mem'
            external (owned' ++ slotVals) context base bump' limit regionBytes slots' lists' :=
          ⟨⟨hreadyFinal, heapOk_alloc heap.arr.ordered bodyOk,
            heap.arr.compatible.alloc hbodyComp, heap.arr.extent⟩, hbox'⟩
        have hcurAfter : DeepArrConsumedCursor F P pairs lpM
            { source with rest := tail, env := source.env.insert x allocated.1 }
            { target with pos := target.pos + 1, env := target.env.insert x addr, dsts := [] } uniqSets :=
          ⟨rest, hrem, contMask.withEnvs (source.env.insert x allocated.1) (target.env.insert x addr) []⟩
        have hwordsFresh : FusedWords (placeAddr addresses H.size addr)
            (Omit (arrTablesOf P pairs) source.fn function)
            (funcFirst bodies source.fn sourceFunction) source.env target.env :=
          before.frame.words.placeFresh before.frame.bounded addr
        have hvwNew : valueWord (placeAddr addresses H.size addr) allocated.1 = some addr := by
          simp [allocated, Own.Heap.alloc, valueWord, placeAddr, Own.Heap.size]
        have hwords' := hwordsFresh.bind real hvwNew
        have hbnd' : Own.Plain.EnvBounded allocated.2.size (source.env.insert x allocated.1) := by
          have hsz : allocated.2.size = H.size + 1 := Own.Proof.alloc_size .rc H { ctor, fields }
          intro z v hz
          by_cases hzx : z = x
          · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz
            show H.size < allocated.2.size; omega
          · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz
            exact (before.frame.bounded z v hz).mono (by omega)
        have frame' : DeepArrFrameState F P pairs
            (arrSourceStage P (rawDeepArrSource config P pairs) main ll)
            (placeAddr addresses H.size addr) allocated.2.size
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x allocated.1 }
            { target with pos := target.pos + 1, env := target.env.insert x addr, dsts := [] } uniqSets :=
          ⟨before.frame.lookup, hcurAfter.ofMasked hsrcLt, hwords', hbnd',
            before.frame.compatible.bind x (show ArrValueCtorOk (arrTablesOf P pairs) allocated.1 by trivial)⟩
        have activation : DeepArrActivation F P pairs
            (arrSourceStage P (rawDeepArrSource config P pairs) main ll)
            allocated.2 (placeAddr addresses H.size addr) external (live ++ [x]) Γ' Δ
            (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x allocated.1) owned'
            lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x allocated.1 }
            { target with pos := target.pos + 1, env := target.env.insert x addr, dsts := [] }
            borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
            (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) uniqSets :=
          ⟨state, typed, continuation allocated.1, frame', bodyScope, rfl,
            deepArr_consumed_call_done before.frame.lookup before.frame.cursor head hcons
              (source.env.insert x allocated.1),
            before.sitesOk Γ' hbind, before.setUniqOk.2 Γ' hbind,
            hpbrwEq ▸ before.sitesStack.bind x allocated.1 (.ctor ctor logical) fresh,
            fun h => (code_hasToList_bind (before.noToList h)).2, before.joinsNoToList⟩
        have history : HeapHistory H.size addresses allocated.2.size (placeAddr addresses H.size addr) :=
          HeapHistory.allocate H { ctor, fields } addresses addr
        exact DeepArrResultAt.prefix trace hreach hiso history (by omega)
          (next allocated.2 (placeAddr addresses H.size addr) external retUniq retDun iso
            rslots slotVals jUniqs jDuns (live ++ [x]) Γ' Δ
            (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x allocated.1) owned'
            lex ownedJoins sourceFunction function
            { source with rest := tail, env := source.env.insert x allocated.1 }
            { target with pos := target.pos + 1, env := target.env.insert x addr, dsts := [] }
            mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
            activation heap')
      · have hreachMask : Sem.Reaches (Lir.semStep lpM)
            { mem := memory, ctx := context, stack := target :: callers } 2 (.resource .heap) :=
          .charge (Lir.semStep_next.mpr hstep1) hoom
        have hreachDeep := arrMasked_reaches_to_deepArr (sites := sites) hreachMask
          (by intro h; cases h) (by intro h; cases h)
        exact DeepArrResultAt.of_fails (reaches_resource_fails hreachDeep)
    · have same : Lir.atState memory context target.fn target.label target.pos target.env callers =
          ({ mem := memory, ctx := context, stack := target :: callers } : Lir.State) := by
        have hr := before.running; cases target; simp_all [Lir.atState]
      rw [same] at failed
      exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failed)

/-! ## 5. Projection binding (`.bind x (.proj y key i) k`) -/

theorem deepArr_projection_result
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    {x : Fir.Var} (y : Fir.Var) (key : Key.CtorKey) (i : Nat) {k : Own.Plain.Code}
    (next : DeepArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs
      duns sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.proj y key i) k)
      borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.proj y key i) (Own.Plain.eraseCode k)))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_bind_proj]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.proj y key i) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    have scope : x ∉ live ∧ y ∈ live ∧
        Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
          (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
      simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true,
        and_assoc] using before.scope
    obtain ⟨fresh, _, bodyScope⟩ := scope
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkDeepCode_bindStep before.typed
    have hpbrwSub : ∀ z, Γ.ctx.pbrw.contains z = true → Γ'.ctx.pbrw.contains z = true := by
      have hctx := Own.Plain.DeepCtx.bindStepDeep_ctx before.owned.dunSubUniq hbind
      simp only [Own.Plain.bindStep, Own.Plain.bindCtx] at hctx
      obtain ⟨_, _, h1⟩ := Own.Plain.except_bind_ok hctx
      simp only [pure, Except.pure, Except.ok.injEq] at h1
      rw [← h1]
      cases Γ.ctx.isImm y with
      | true => exact fun _ hz => hz
      | false =>
        cases Γ.ctx.isPbrw y with
        | true =>
          intro z hz
          by_cases hzx : z = x
          · subst hzx
            simp [Own.Plain.Ctx.setProj, Own.Plain.Ctx.setPbrw, Src.NatSet.insert, Src.NatMap.contains,
              Src.NatMap.get?_insert_self]
          · simp [Own.Plain.Ctx.setProj, Own.Plain.Ctx.setPbrw, Src.NatSet.insert, Src.NatMap.contains,
              Src.NatMap.get?_insert_ne _ _ hzx]
            exact hz
        | false => exact fun _ hz => hz
    have pins := Own.Plain.checkBoolPins_sound (checkScopedProgramDeep_ownedParts admission.gate).2.1
    obtain ⟨value, H', owned', hev, state, hreach, hiso⟩ :=
      Own.Plain.deep_rhs_step pins before.owned fresh (fun _ _ h => by cases h) rfl
        (fun _ _ h => by cases h) hbind evaluation
    have hH' : H' = H ∧ Own.evalRhs .rc ({ctors := F.ctors, known := F.known} : Own.Tables)
        ownedEnv H (.proj y key i) = .ok (value, H) := by
      rw [Own.Plain.evalRhs_of_not_prim _ _ _ (fun _ _ h => by cases h)] at hev
      have hproj : H' = H := by
        simp only [Own.evalRhs] at hev
        cases hvy : ownedEnv.get? y with
        | none => simp [hvy] at hev
        | some vy =>
          simp only [hvy, Sem.Result.ofOption] at hev
          cases hct : vy.asCtor F.known H with
          | none => simp [hct] at hev
          | some p =>
            obtain ⟨k', fs⟩ := p
            simp only [hct] at hev
            split at hev
            · cases hf : fs[i]? with
              | none => simp [hf, Sem.Result.map, Sem.Result.bind] at hev
              | some v0 =>
                simp only [hf, Sem.Result.map, Sem.Result.bind, Sem.Result.ok.injEq, Prod.mk.injEq] at hev
                exact hev.2.symm
            · cases hev
      subst hproj; exact ⟨rfl, hev⟩
    obtain ⟨hHEq, sourceEffect⟩ := hH'
    subst H'
    have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (roots ++ slotVals) :=
      balance_sameRefs state.flat.counts before.owned.flat.counts
    have fullEffect : Own.evalRhs .rc (Rt.Proof.ownTables (arrTablesOf P pairs)) source.env H
        (.proj y key i) = .ok (value, H) := by
      rw [arrTablesOf_ownTables, generate_tables (checkScopedProgramDeep_generate admission.gate)]
      exact Cfg.Proof.evalRhs_sub_ok before.lexical.1 sourceEffect
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    have real := deepArr_checked_bind_real admission.gate sourceLookup before.layout
    have hsrcLt : source.fn < P.base.size := arrConsumeAll_lookup_lt admission.consuming before.frame.lookup
    have hcons : ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F) source.fn
        (.bind x (.proj y key i)) uniqSets false = .ok (.bind x (.proj y key i)) :=
      arrConsume_proj P (layoutOf P) (Raw.trivialArrLayout F) source.fn x y i key uniqSets false
    have frameMask := before.frame.toMasked admission.consuming
    obtain ⟨actual, rest, hcons', hrem, posMask⟩ := frameMask.cursor.next head
    simp only [Own.immRhs] at hcons'
    rw [hcons] at hcons'; cases hcons'
    have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
    rcases deepArr_projection_cursor
        (source := { source with rest := .bind x (.proj y key i) :: rest })
        admission.noArrCtor admission.noArrNatSucc before.frame.lookup posMask
        heap.arr.ready heap.arr.compatible heap.arr.ordered frameMask.words frameMask.compatible
        frameMask.bounded rfl real fullEffect callers with
      ⟨after, running, traceMask, curAfterMask, words', ctors', bnd', fused⟩ | failed
    · have hcurAfter : DeepArrConsumedCursor F P pairs
          (arrMaskedStage P (rawDeepArrSource config P pairs) main ll)
          { source with rest := tail, env := source.env.insert x value } after uniqSets :=
        ⟨rest, hrem, curAfterMask⟩
      have hafn : after.fn = source.fn := hcurAfter.fn_eq
      have htop : TopUnmaskedArr (layoutOf P)
          { mem := memory, ctx := context, stack := after :: callers } := by
        show isMaskedArr (layoutOf P) after.fn = false
        rw [hafn]; exact isMaskedArr_of_lt_source (layoutOf P) hsrcLt
      have traceMask' : Sem.Star (Lir.semStep (arrMaskedStage P (rawDeepArrSource config P pairs) main ll))
          { mem := memory, ctx := context, stack := target :: callers } 0
          { mem := memory, ctx := context, stack := after :: callers } := by
        rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) running]
        exact traceMask
      have trace := (arrMasked_star_to_deepArr (sites := sites) traceMask' htop).2
      have frame' : DeepArrFrameState F P pairs
          (arrSourceStage P (rawDeepArrSource config P pairs) main ll) addresses H.size
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after uniqSets :=
        ⟨before.frame.lookup, hcurAfter.ofMasked hsrcLt, words', bnd', ctors'⟩
      have activation : DeepArrActivation F P pairs
          (arrSourceStage P (rawDeepArrSource config P pairs) main ll) H addresses external
          (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) uniqSets :=
        ⟨state, typed, continuation value, frame', bodyScope, running,
          fun block hblk => fusedDone_of_mapM_rest hrem (fused block hblk),
          before.sitesOk Γ' hbind, before.setUniqOk.2 Γ' hbind,
          (before.sitesStack.mono_pbrw hpbrwSub).bind x value logical fresh,
          fun h => (code_hasToList_bind (before.noToList h)).2, before.joinsNoToList⟩
      have heap' : DeepArrHeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨⟨by rw [holdRoots_sameRefs refsAll]; exact heap.arr.ready,
          heap.arr.ordered, heap.arr.compatible, heap.arr.extent⟩, heap.boxed⟩
      exact DeepArrResultAt.prefix trace hreach hiso (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns (live ++ [x])
          Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function { source with rest := tail, env := source.env.insert x value }
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · rw [← hinit] at failed
      exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failed)

/-! ## 6. Boxed array primitive binding (`.bind x (.prim (.arr op) args) k`, all 12 ops + `wrapSetUniq`) -/

theorem deepArr_prim_result
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    {x : Fir.Var} (op : Src.ArrOp) (args : List Fir.Arg) {k : Own.Plain.Code}
    (next : DeepArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs
      duns sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.prim (.arr op) args) k)
      borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.prim (.arr op) args) (Own.Plain.eraseCode k)))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_bind_prim]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim (.arr op) args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkDeepCode_bindStep before.typed
  have hprimD : DeepCtx.primStepDeep Γ (.arr op)
      (Own.Plain.primSig F.ctors (.arr op) args.length false) x args = .ok Γ' := hbind
  obtain ⟨hprimC, _, _, _, _, _, _⟩ := Own.Plain.DeepCtx.primStepDeep_ctx hprimD
  have hpbrwSub : ∀ z, Γ.ctx.pbrw.contains z = true → Γ'.ctx.pbrw.contains z = true :=
    primStep_pbrw_sub_arr hprimC
  obtain ⟨Γ₁, hneed, htake, _, _⟩ := Own.Plain.primStep_ok hprimC
  have havail := Own.Plain.Ctx.needArgs_avail hneed
  obtain ⟨vs, wsLog, hvs, hwsLog, hds⟩ := Own.Plain.needArgs_sem before.owned.flat.den havail
  obtain ⟨owned₁, _, hs₁, _⟩ := Own.Plain.takeConsumed_vals before.owned.takeInv hvs htake
  have htables := generate_tables (checkScopedProgramDeep_generate admission.gate)
  have hctorsEq : P.base.ctors = F.ctors := congrArg Own.Tables.ctors htables
  have hknownEq : P.base.known = F.known := congrArg Own.Tables.known htables
  let lc := Fir.listCtors F.ctors F.known
  have hlcEq : Fir.listCtors P.base.ctors P.base.known = lc := by rw [hctorsEq, hknownEq]
  have hlcMatch : ListCtorsMatch ll lc := by
    intro nilC consC hEq
    have hneNone : (Fir.listCtors P.base.ctors P.base.known).isNone = false := by
      rw [hlcEq, hEq]; rfl
    have hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := admission.listMatch
      simp only [hneNone, Bool.and_false, Bool.false_or] at hlm; exact hlm
    obtain ⟨n', c', hlc', hmat', _, _⟩ := listLayoutMatches_spec (pairs := pairs) admission.llOk hm
    rw [hlcEq, hEq] at hlc'; cases hlc'
    exact hmat' nilC consC rfl
  have hlcCtorOk : ∀ nilC consC, lc = some (nilC, consC) →
      (Rt.Proof.CtorOk (arrTablesOf P pairs) nilC ∧ nilC.fieldless = true) ∧
      (Rt.Proof.CtorOk (arrTablesOf P pairs) consC ∧ consC.fieldless = false) := by
    intro nilC consC hEq
    have hneNone : (Fir.listCtors P.base.ctors P.base.known).isNone = false := by
      rw [hlcEq, hEq]; rfl
    have hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := admission.listMatch
      simp only [hneNone, Bool.and_false, Bool.false_or] at hlm; exact hlm
    obtain ⟨n', c', hlc', _, hnilOk, hconsOk⟩ := listLayoutMatches_spec (pairs := pairs) admission.llOk hm
    rw [hlcEq, hEq] at hlc'; cases hlc'
    exact ⟨hnilOk, hconsOk⟩
  have hconsNoArr : ∀ nc, lc = some nc → nc.2.key ≠ .arr := by
    intro nc hnc
    obtain ⟨_, hconsOk, _⟩ := hlcCtorOk nc.1 nc.2 hnc
    have hof : Fir.CtorInfo.ofKey P.base.ctors nc.2.key = some nc.2 := by
      simpa [arrTablesOf_ctors] using hconsOk.table
    exact ctor0_not_arr_of_noArrCtor admission.noArrCtor hof
  have htoListPin : op = .toList → lc.isSome = true := by
    intro hopEq; subst hopEq
    have hhasTL : F.hasToList = true := by
      cases htl : F.hasToList with
      | true => rfl
      | false =>
        exact absurd rfl (rhs_isToListPrim_ne (code_hasToList_bind (before.noToList htl)).1)
    have hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := admission.listMatch
      simp only [hhasTL, Bool.not_true, Bool.false_and, Bool.false_or] at hlm
      exact hlm
    obtain ⟨nilC, consC, hlc', _, _, _⟩ := listLayoutMatches_spec (pairs := pairs) admission.llOk hm
    rw [hlcEq] at hlc'; simp [hlc']
  rcases Own.Plain.deep_arr_step before.owned fresh hprimD with hstuck | ⟨hfTrap, hoTrap⟩ |
      ⟨logical, value, H', owned', hfOk, hoOk, state, hreach, hiso⟩
  · rw [hstuck]; trivial
  · -- Trap branch
    rw [hfTrap]; simp only [Sem.Result.bind]
    have hownTrap : Own.Plain.evalArr H op vs lc = .trap := by
      rw [Own.Plain.evalRhs_arr, hvs] at hoTrap
      simpa [Sem.Result.ofOption, lc] using hoTrap
    have hneStuckOp : op.eval (Own.pmodel H lc) (vs.map .val) ≠ .stuck := by
      intro hst; unfold Own.Plain.evalArr at hownTrap; rw [hst] at hownTrap; cases hownTrap
    obtain ⟨tail, head, _⟩ := before.layout.bind_continuation
    have hsrcLt : source.fn < P.base.size := arrConsumeAll_lookup_lt admission.consuming before.frame.lookup
    have frameMask := before.frame.toMasked admission.consuming
    obtain ⟨actual, rest, hcons, _, posMask⟩ := frameMask.cursor.next head
    simp only [Own.immRhs] at hcons
    obtain ⟨callee, hcid, hsup, harity, hactEq⟩ := arrConsume_prim_arr hcons
    subst hactEq
    rw [trivialArrLayout_arrOpKind, trivialArrLayout_staticPush, Bool.and_false] at hcid
    rw [trivialArrLayout_arrOpKind] at hsup
    simp only [Bool.false_eq_true, ↓reduceIte] at hcid
    have frameArgs : Own.evalArgs source.env args = some vs := Cfg.Proof.evalArgs_sub before.lexical.1 hvs
    have hlenVs : vs.length = (arrOpParamWidths .boxed op).length := by
      have hlv := Own.evalArgs_length source.env frameArgs
      cases op <;> simp [arrOpParamWidths, Src.ArrOp.arity] at harity ⊢ <;> omega
    have hliveArgs : ∀ a ∈ args, Rt.Proof.LiveArg (Omit (arrTablesOf P pairs) source.fn function) a := by
      intro a ha y hy
      rintro (hf | hr)
      · exact deepArr_consumed_call_live before.frame.cursor head hcons before.frame.lookup a ha y hy hf
      · simp [arrTablesOf_rawVar] at hr
    have hliveFused : ∀ a ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused (arrTablesOf P pairs) function) a :=
      fun a ha => deepArr_consumed_call_live before.frame.cursor head hcons before.frame.lookup a ha
    let lpM := arrMaskedStage P (rawDeepArrSource config P pairs) main ll
    rcases posMask.call rfl memory context callers with
      ⟨operands, nativeFn, block, lowered, fnLookup, blkLookup, position, stmt, _⟩ | failed
    · rw [operandsAt_arrTables] at lowered
      obtain ⟨argWords, hevalOps, hwsRel⟩ := evalOperands_fusedWords frameMask.words lowered hliveArgs frameArgs
      have hrelArgs := arrArgsRel_of_forall2_boxed (op := op) hlenVs hwsRel
      have hwrapOk := arrMaskedStage_arrWrapperOk P (rawDeepArrSource config P pairs) main ll
      have hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0 := by
        intro v hv c hvc hck
        have hok := before.frame.compatible.args hliveFused frameArgs v hv
        rw [hvc] at hok
        rcases hok with ⟨hof, _⟩ | hEq
        · exact absurd hck (ctor0_not_arr_of_noArrCtor admission.noArrCtor (by simpa [arrTablesOf_ctors] using hof.table))
        · exact hEq
      have hconsBound : ∀ k', refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
          holdRoots external (roots ++ slotVals) k' := fun k' => by
        have := hs₁ k'
        rw [show (Own.Plain.primSig F.ctors (.arr op) args.length false).args = (Own.Plain.arrSig op).args from rfl] at this
        simp only [holdRoots, refsIn_append] at this ⊢; omega
      have hdup : ∀ v ∈ vs, CanDup H v := fun v hv =>
        let ⟨_, hd⟩ := evalArgs_mem_den hds v hv; canDup_of_den_unified heap.arr.ready hd
      have hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v :=
        arr_evalArgs_bounded before.frame.bounded frameArgs
      have hkIn := heap.boxed.to_arrInputsKindOk hneStuckOp
      have htrapOut : ∃ wObj entryEnv, lpM.funcs[callee]? = some wObj ∧
          Lir.bindParams {} wObj.params argWords = some entryEnv ∧
          ArrTrapOutcome lpM callee entryEnv memory context := by
        by_cases hu : op == .set && uniqSets.isUniqSet source.fn x
        · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid
          have hopS : op = .set := by simp only [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
          have hisU : uniqSets.isUniqSet source.fn x = true := by simp only [Bool.and_eq_true] at hu; exact hu.2
          subst hopS; subst hcid
          have hfnU := arrMaskedStage_wrapSetUniq P (rawDeepArrSource config P pairs) main ll .boxed
          have hgetT : (uniqSets.sets.getD source.fn .leaf).get? x = some true := by
            cases hg : (uniqSets.sets.getD source.fn .leaf).get? x with
            | none => simp [ArrayUniq.ProgramUniqSets.isUniqSet, ArrayUniq.ProgramUniqSets.getD, hg] at hisU
            | some b => cases b <;> simp [ArrayUniq.ProgramUniqSets.isUniqSet, ArrayUniq.ProgramUniqSets.getD, hg] at hisU ⊢
          obtain ⟨arr, restArgs, hargsEq, huArr⟩ := before.setUniqOk.1 args rfl hgetT
          have huniqA : ∀ a r l, vs = a :: r → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) := by
            intro a r l hvsEq haEq
            subst hargsEq
            cases ha0 : Own.evalArg ownedEnv (.var arr) with
            | none => simp [Own.evalArgs, ha0] at hvs
            | some v0 =>
              cases hvr : Own.evalArgs ownedEnv restArgs with
              | none => simp [Own.evalArgs, ha0, hvr] at hvs
              | some vsr =>
                simp only [Own.evalArgs, ha0, hvr, Option.some.injEq] at hvs
                rw [← hvs, List.cons.injEq] at hvsEq
                obtain ⟨rfl, rfl⟩ := hvsEq
                obtain ⟨_, v', hv', hvu⟩ := before.owned.flat.uniqOk arr huArr
                have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                subst this
                obtain ⟨b, hcb, _, _, _⟩ := hvu
                exact ⟨b, hcb⟩
          obtain ⟨wObj, hfn', _, htrapSpec⟩ :=
            arr_wrapSetUniq_spec hwrapOk hfnU heap.arr.ready heap.arr.ordered hc0 hconsBound hdup hbnd
              hrelArgs (by cases vs <;> exact hkIn) huniqA
          obtain ⟨entryEnv, hbp, hto⟩ := htrapSpec hownTrap
          exact ⟨wObj, entryEnv, hfn', hbp, hto⟩
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid
          obtain ⟨fn', wObj, hfnEq, hfn', _, htrapSpec⟩ :=
            arr_wrapper_spec hwrapOk admission.llOk hlcMatch hsup htoListPin heap.arr.ready
              heap.arr.ordered hc0 hconsBound hdup hbnd hrelArgs hkIn
          rw [hcid, Option.some.injEq] at hfnEq; subst fn'
          obtain ⟨entryEnv, hbp, hto⟩ := htrapSpec hownTrap
          exact ⟨wObj, entryEnv, hfn', hbp, hto⟩
      obtain ⟨wObj, entryEnv, hfn', hbp, hto⟩ := htrapOut
      let cont : Lir.Frame := { target with pos := target.pos + 1, dsts := [x] }
      have hstep1 := Lir.step_call (p := lpM) (mem := memory) (ctx := context) (rest := callers)
        (fr := target) (callee := { fn := callee, label := 0, pos := 0, env := entryEnv })
        fnLookup blkLookup position stmt hevalOps
        (by simp [Lir.enter, lpM, hfn', hbp])
      obtain ⟨cTrap, hreachTrap⟩ := hto (cont :: callers)
      have hreachMask : Sem.Reaches (Lir.semStep lpM)
          { mem := memory, ctx := context, stack := target :: callers } (0 + cTrap + 1) .trap :=
        .charge (Lir.semStep_next.mpr hstep1) (hreachTrap 0)
      have hreachDeep := arrMasked_reaches_to_deepArr (sites := sites) hreachMask
        (by intro h; cases h) (by intro h; cases h)
      obtain ⟨costT, finalT, hstarT, htrapStep⟩ := deepArr_reaches_trap_star hreachDeep
      exact .inl ⟨costT, finalT, hstarT, htrapStep⟩
    · have same : Lir.atState memory context target.fn target.label target.pos target.env callers =
          ({ mem := memory, ctx := context, stack := target :: callers } : Lir.State) := by
        have hr := before.running; cases target; simp_all [Lir.atState]
      rw [same] at failed
      exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failed)
  · -- Success branch
    rw [hfOk, Sem.Result.bind_ok]
    have hownOk : Own.Plain.evalArr H op vs lc = .ok (value, H') := by
      rw [Own.Plain.evalRhs_arr, hvs] at hoOk
      simpa [Sem.Result.ofOption, lc] using hoOk
    have hneStuckOp : op.eval (Own.pmodel H lc) (vs.map .val) ≠ .stuck := by
      intro hst; unfold Own.Plain.evalArr at hownOk; rw [hst] at hownOk; cases hownOk
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    have real := deepArr_checked_bind_real admission.gate sourceLookup before.layout
    have hsrcLt : source.fn < P.base.size := arrConsumeAll_lookup_lt admission.consuming before.frame.lookup
    have frameMask := before.frame.toMasked admission.consuming
    obtain ⟨actual, rest, hcons, hrem, posMask⟩ := frameMask.cursor.next head
    simp only [Own.immRhs] at hcons
    obtain ⟨callee, hcid, hsup, harity, hactEq⟩ := arrConsume_prim_arr hcons
    subst hactEq
    rw [trivialArrLayout_arrOpKind, trivialArrLayout_staticPush, Bool.and_false] at hcid
    rw [trivialArrLayout_arrOpKind] at hsup
    simp only [Bool.false_eq_true, ↓reduceIte] at hcid
    have frameArgs : Own.evalArgs source.env args = some vs := Cfg.Proof.evalArgs_sub before.lexical.1 hvs
    have hlenVs : vs.length = (arrOpParamWidths .boxed op).length := by
      have hlv := Own.evalArgs_length source.env frameArgs
      cases op <;> simp [arrOpParamWidths, Src.ArrOp.arity] at harity ⊢ <;> omega
    have hliveArgs : ∀ a ∈ args, Rt.Proof.LiveArg (Omit (arrTablesOf P pairs) source.fn function) a := by
      intro a ha y hy
      rintro (hf | hr)
      · exact deepArr_consumed_call_live before.frame.cursor head hcons before.frame.lookup a ha y hy hf
      · simp [arrTablesOf_rawVar] at hr
    have hliveFused : ∀ a ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused (arrTablesOf P pairs) function) a :=
      fun a ha => deepArr_consumed_call_live before.frame.cursor head hcons before.frame.lookup a ha
    let lpM := arrMaskedStage P (rawDeepArrSource config P pairs) main ll
    rcases posMask.call rfl memory context callers with
      ⟨operands, nativeFn, block, lowered, fnLookup, blkLookup, position, stmt, contMask⟩ | failed
    · rw [operandsAt_arrTables] at lowered
      obtain ⟨argWords, hevalOps, hwsRel⟩ := evalOperands_fusedWords frameMask.words lowered hliveArgs frameArgs
      have hrelArgs := arrArgsRel_of_forall2_boxed (op := op) hlenVs hwsRel
      have hwrapOk := arrMaskedStage_arrWrapperOk P (rawDeepArrSource config P pairs) main ll
      have hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0 := by
        intro v hv c hvc hck
        have hok := before.frame.compatible.args hliveFused frameArgs v hv
        rw [hvc] at hok
        rcases hok with ⟨hof, _⟩ | hEq
        · exact absurd hck (ctor0_not_arr_of_noArrCtor admission.noArrCtor (by simpa [arrTablesOf_ctors] using hof.table))
        · exact hEq
      have hconsBound : ∀ k', refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
          holdRoots external (roots ++ slotVals) k' := fun k' => by
        have := hs₁ k'
        rw [show (Own.Plain.primSig F.ctors (.arr op) args.length false).args = (Own.Plain.arrSig op).args from rfl] at this
        simp only [holdRoots, refsIn_append] at this ⊢; omega
      have hdup : ∀ v ∈ vs, CanDup H v := fun v hv =>
        let ⟨_, hd⟩ := evalArgs_mem_den hds v hv; canDup_of_den_unified heap.arr.ready hd
      have hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v :=
        arr_evalArgs_bounded before.frame.bounded frameArgs
      have hkIn := heap.boxed.to_arrInputsKindOk hneStuckOp
      have hcallOut : ∃ wObj entryEnv, lpM.funcs[callee]? = some wObj ∧
          Lir.bindParams {} wObj.params argWords = some entryEnv ∧
          ArrCallOutcomeK lpM callee entryEnv .boxed op H H' value addresses memory
            (arrNextExternal (holdRoots external (roots ++ slotVals)) op vs value)
            context base bump limit := by
        by_cases hu : op == .set && uniqSets.isUniqSet source.fn x
        · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid
          have hopS : op = .set := by simp only [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
          have hisU : uniqSets.isUniqSet source.fn x = true := by simp only [Bool.and_eq_true] at hu; exact hu.2
          subst hopS; subst hcid
          have hfnU := arrMaskedStage_wrapSetUniq P (rawDeepArrSource config P pairs) main ll .boxed
          have hgetT : (uniqSets.sets.getD source.fn .leaf).get? x = some true := by
            cases hg : (uniqSets.sets.getD source.fn .leaf).get? x with
            | none => simp [ArrayUniq.ProgramUniqSets.isUniqSet, ArrayUniq.ProgramUniqSets.getD, hg] at hisU
            | some b => cases b <;> simp [ArrayUniq.ProgramUniqSets.isUniqSet, ArrayUniq.ProgramUniqSets.getD, hg] at hisU ⊢
          obtain ⟨arr, restArgs, hargsEq, huArr⟩ := before.setUniqOk.1 args rfl hgetT
          have huniqA : ∀ a r l, vs = a :: r → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) := by
            intro a r l hvsEq haEq
            subst hargsEq
            cases ha0 : Own.evalArg ownedEnv (.var arr) with
            | none => simp [Own.evalArgs, ha0] at hvs
            | some v0 =>
              cases hvr : Own.evalArgs ownedEnv restArgs with
              | none => simp [Own.evalArgs, ha0, hvr] at hvs
              | some vsr =>
                simp only [Own.evalArgs, ha0, hvr, Option.some.injEq] at hvs
                rw [← hvs, List.cons.injEq] at hvsEq
                obtain ⟨rfl, rfl⟩ := hvsEq
                obtain ⟨_, v', hv', hvu⟩ := before.owned.flat.uniqOk arr huArr
                have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                subst this
                obtain ⟨b, hcb, _, _, _⟩ := hvu
                exact ⟨b, hcb⟩
          obtain ⟨wObj, hfn', hokSpec, _⟩ :=
            arr_wrapSetUniq_spec hwrapOk hfnU heap.arr.ready heap.arr.ordered hc0 hconsBound hdup hbnd
              hrelArgs (by cases vs <;> exact hkIn) huniqA
          obtain ⟨entryEnv, hbp, hout⟩ := hokSpec hownOk
          exact ⟨wObj, entryEnv, hfn', hbp, hout⟩
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid
          obtain ⟨fn', wObj, hfnEq, hfn', hokSpec, _⟩ :=
            arr_wrapper_spec hwrapOk admission.llOk hlcMatch hsup htoListPin heap.arr.ready
              heap.arr.ordered hc0 hconsBound hdup hbnd hrelArgs hkIn
          rw [hcid, Option.some.injEq] at hfnEq; subst fn'
          obtain ⟨entryEnv, hbp, hout⟩ := hokSpec hownOk
          exact ⟨wObj, entryEnv, hfn', hbp, hout⟩
      obtain ⟨wObj, entryEnv, hfn', hbp, hout⟩ := hcallOut
      let cont : Lir.Frame := { target with pos := target.pos + 1, dsts := [x] }
      have hstep1 := Lir.step_call (p := lpM) (mem := memory) (ctx := context) (rest := callers)
        (fr := target) (callee := { fn := callee, label := 0, pos := 0, env := entryEnv })
        fnLookup blkLookup position stmt hevalOps
        (by simp [Lir.enter, lpM, hfn', hbp])
      rcases hout with
        ⟨resW, mem', bump', addresses', slots', lists', charges, hret1, hready', hresRel,
          haddrKeep, hak, hresKind, _, _⟩ | ⟨resErr, hoom⟩
      · have hretStar := hret1 cont callers x rfl
        have htraceMask : Sem.Star (Lir.semStep lpM)
            { mem := memory, ctx := context, stack := target :: callers } (1 + charges)
            { mem := mem', ctx := context,
              stack := { target with pos := target.pos + 1, env := target.env.insert x resW, dsts := [] } :: callers } := by
          have hjoin := (Sem.Star.single (Lir.semStep_next.mpr hstep1)).trans hretStar
          simpa [cont] using hjoin
        have htop : TopUnmaskedArr (layoutOf P)
            { mem := mem', ctx := context,
              stack := { target with pos := target.pos + 1, env := target.env.insert x resW, dsts := [] } :: callers } := by
          show isMaskedArr (layoutOf P) target.fn = false
          rw [before.frame.cursor.fn_eq]
          exact isMaskedArr_of_lt_source (layoutOf P) hsrcLt
        have trace := (arrMasked_star_to_deepArr (sites := sites) htraceMask htop).2
        have hvwRes : valueWord addresses' value = some resW := by
          have hretW : arrOpRetWidth .boxed op = none := by cases op <;> rfl
          rw [hretW] at hresRel; exact hresRel
        have hszGrow : H.size ≤ H'.size := (LiveBack.of_evalArr hownOk).1
        have hreadyFinal : UnifiedAllocatorReady H' addresses' mem'
            (holdRoots external (owned' ++ slotVals)) context base bump' limit slots' lists' := by
          have hext : arrNextExternal (holdRoots external (roots ++ slotVals)) op vs value =
              holdRoots external (owned' ++ slotVals) := by
            have hbalBefore := before.owned.flat.counts
            have hbalAfter := state.flat.counts
            have hbalEv : Balance H' (arrNextExternal (holdRoots external (roots ++ slotVals)) op vs value) [] := by
              intro l
              have hb := hready'.idle.balance l
              simpa [unifiedCursorTokens, refsIn] using hb
            funext l
            have h1 := hbalAfter l
            have h2 := hbalEv l
            simp only [holdRoots, refsIn] at h1 h2 ⊢; omega
          rw [← hext]; exact hready'
        obtain ⟨hcompH', hcompVal⟩ := heap.arr.compatible.evalArr hlcCtorOk
          (before.frame.compatible.args hliveFused frameArgs) hownOk
        obtain ⟨hHok', _, hvalBnd⟩ :=
          Own.Plain.evalArr_shape (fun _ _ h => (Fir.listCtors_spec h).2.1) heap.arr.ordered hbnd hownOk
        have hbox' : AllBoxedHeap H' addresses' mem' :=
          heap.boxed.of_evalArr hsup hconsNoArr hownOk hak hresKind
        have heap' : DeepArrHeapState P pairs H' addresses' mem' external (owned' ++ slotVals)
            context base bump' limit regionBytes slots' lists' :=
          ⟨⟨hreadyFinal, hHok', hcompH', heap.arr.extent⟩, hbox'⟩
        have hcurAfter : DeepArrConsumedCursor F P pairs lpM
            { source with rest := tail, env := source.env.insert x value }
            { target with pos := target.pos + 1, env := target.env.insert x resW, dsts := [] } uniqSets :=
          ⟨rest, hrem, contMask.withEnvs (source.env.insert x value) (target.env.insert x resW) []⟩
        have hwordsKeep : FusedWords addresses' (Omit (arrTablesOf P pairs) source.fn function)
            (funcFirst bodies source.fn sourceFunction) source.env target.env :=
          ⟨before.frame.words.dom, fun {z u} hu hnd => by
            obtain ⟨w, hvw, hget⟩ := before.frame.words.word hu hnd
            refine ⟨w, ?_, hget⟩
            have hbu := before.frame.bounded z u hu
            cases u with
            | lit l => cases l <;> exact hvw
            | ctor0 _ | erased => exact hvw
            | loc l => simp only [valueWord] at hvw ⊢; rw [haddrKeep l hbu]; exact hvw⟩
        have hwords' := hwordsKeep.bind real hvwRes
        have hbnd' : Own.Plain.EnvBounded H'.size (source.env.insert x value) := by
          intro z v hz
          by_cases hzx : z = x
          · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact hvalBnd
          · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz
            exact (before.frame.bounded z v hz).mono hszGrow
        have frame' : DeepArrFrameState F P pairs
            (arrSourceStage P (rawDeepArrSource config P pairs) main ll) addresses' H'.size
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x value }
            { target with pos := target.pos + 1, env := target.env.insert x resW, dsts := [] } uniqSets :=
          ⟨before.frame.lookup, hcurAfter.ofMasked hsrcLt, hwords', hbnd',
            before.frame.compatible.bind x hcompVal⟩
        have activation : DeepArrActivation F P pairs
            (arrSourceStage P (rawDeepArrSource config P pairs) main ll) H' addresses' external
            (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
            lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x value }
            { target with pos := target.pos + 1, env := target.env.insert x resW, dsts := [] }
            borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
            (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) uniqSets :=
          ⟨state, typed, continuation value, frame', bodyScope, rfl,
            deepArr_consumed_call_done before.frame.lookup before.frame.cursor head hcons
              (source.env.insert x value),
            before.sitesOk Γ' hbind, before.setUniqOk.2 Γ' hbind,
            (before.sitesStack.mono_pbrw hpbrwSub).bind x value logical fresh,
            fun h => (code_hasToList_bind (before.noToList h)).2, before.joinsNoToList⟩
        have history : HeapHistory H.size addresses H'.size addresses' := ⟨hszGrow, haddrKeep⟩
        exact DeepArrResultAt.prefix trace hreach hiso history (by omega)
          (next H' addresses' external retUniq retDun iso rslots slotVals jUniqs jDuns (live ++ [x])
            Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
            sourceFunction function { source with rest := tail, env := source.env.insert x value }
            { target with pos := target.pos + 1, env := target.env.insert x resW, dsts := [] }
            mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
            activation heap')
      · obtain ⟨cOom, hreachOom⟩ := hoom (cont :: callers)
        have hreachMask : Sem.Reaches (Lir.semStep lpM)
            { mem := memory, ctx := context, stack := target :: callers } (0 + cOom + 1) (.resource resErr) :=
          .charge (Lir.semStep_next.mpr hstep1) (hreachOom 0)
        have hreachDeep := arrMasked_reaches_to_deepArr (sites := sites) hreachMask
          (by intro h; cases h) (by intro h; cases h)
        exact DeepArrResultAt.of_fails (reaches_resource_fails hreachDeep)
    · have same : Lir.atState memory context target.fn target.label target.pos target.env callers =
          ({ mem := memory, ctx := context, stack := target :: callers } : Lir.State) := by
        have hr := before.running; cases target; simp_all [Lir.atState]
      rw [same] at failed
      exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failed)

end RhsSteps

end IxCC.Cfg.Rc.Proof.Deep
