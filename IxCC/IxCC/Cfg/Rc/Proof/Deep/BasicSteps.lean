import IxCC.Cfg.Rc.Proof.Deep.Activation
import IxCC.Cfg.Rc.Proof.Owned.Actions
import IxCC.Cfg.Rc.Proof.Owned.AllocationStep
import IxCC.Cfg.Rc.Proof.Physical.AllocationResult
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarOutcomes
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ProjectionOutcomes
import IxCC.Own.Plain.Proof.Owned.DeepSteps
import IxCC.Own.Plain.Proof.Owned.DeepSteps3

/-! # Basic Physical Simulation Steps for Deep Uniqueness (O2 Live Wiring)

Proves `deep_physical_inc`, `deep_physical_dec`, `deep_argument_result`,
`deep_fieldless_result`, `deep_allocation_result`, `deep_projection_result`, and
`deep_primitive_result` by pairing the existing native LIR step lemmas (`copy_marker_step_of`,
`drop_marker_step`, `allocation_step_of`, `frame_step`, `projection_frame`) with
`deep_inc_step`, `deep_dec_step`, and `deep_rhs_step` (`nc = false`). -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec

open IxCC.Cfg.Rc.Native IxCC.Rt.Rc
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
open IxCC.Rt.Rc.Procs IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (DeepCtx JCtx checkDeepCode)

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
  {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}

/-- **`inc x n`** under `DeepOwnedState`. -/
theorem deep_physical_inc
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} {n : Nat} {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.act (.inc x n) k)
      borrows bodies uniqs duns := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hinc, typed⟩ := Own.Plain.checkDeepCode_inc before.typed
  obtain ⟨hctx, _, _⟩ := Own.Plain.DeepCtx.inc_ctx hinc
  obtain ⟨value, H_f, owned_f, rfl, ownLookup, permission, ownAction_f, flat_f, _, _, refs_f, _⟩ :=
    Own.Plain.inc_step_refs before.owned.flat hctx
  obtain ⟨H', owned', ownAction, state, hreach, hiso⟩ :=
    Own.Plain.deep_inc_step before.owned hinc
  have hHeq : H' = H_f := by
    have := ownAction.symm.trans ownAction_f; injection this
  subst H_f
  have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (value :: (roots ++ slotVals)) := by
    have hbal := balance_sameRefs state.flat.counts flat_f.counts
    intro l
    have h1 := hbal l
    have h2 := refs_f l
    simp only [refsIn_append, refsIn] at h1 h2 ⊢; omega
  have sub := before.lexical.1
  have frameLookup : source.env.get? x = some value := sub x value ownLookup
  have layout : At F P source ownedEnv ownedJoins (Own.Plain.actionPrefix [.inc x 1] k) rslots :=
    before.layout
  obtain ⟨first, tail, head, after, absent⟩ :=
    checked_prefix_cursor_deep admission.gate layout sourceLookup before.frame.words
  have head' : source.rest = marker P.base.size first (.inc x 1) :: tail := by
    simpa [encodePrefix] using head
  have tokens : Tokens H external (roots ++ slotVals) [] sourceEnv source.env [] :=
    ⟨(fun _ h => by cases h), rfl,
      (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mp
        (by simpa using before.owned.flat.counts),
      List.nodup_nil⟩
  have ready : Gen.AllocatorReady maxClass H addresses memory (holdRoots external ([] ++ (roots ++ slotVals)))
      context base bump limit slots lists := by simpa using heap.ready
  have noRaw := before.frame.cursor.noRaw head'
    (IxCC.Cfg.Rc.Proof.Physical.Bridge.consume_increment P (layoutOf P) first x) admission.rawOk
    (consumed_lookup_lt admission.consuming before.frame.lookup) (rawFnInstr_runtime (Nat.le_refl _))
  rcases copy_marker_step_of (Public.Spec.rawSource config P pairs) main admission.consuming
      before.frame.cursor head' before.frame.lookup tokens frameLookup permission ready
      (before.frame.fused noRaw) (absent first (Nat.le_refl _)) before.running callers with
      stepped | failed
  · obtain ⟨H₂, mem', action, _, ready', trace, cursor', words', _⟩ := stepped
    have same : Own.Plain.evalAction source.env H (.inc x 1) =
        Own.Plain.evalAction ownedEnv H (.inc x 1) :=
      evalAction_inc_congr (by rw [frameLookup, ownLookup])
    rw [same, ownAction] at action
    have eq : H' = H₂ := by injection action
    subst eq
    have single := evalActions_single ownAction
    have size : H'.size = H.size := actions_size single
    have heap' : HeapState P pairs H' addresses mem' external (owned' ++ slotVals)
        context base bump limit regionBytes slots lists :=
      ⟨by rw [holdRoots_sameRefs refsAll]; simpa using ready', actions_heapOk heap.ordered single,
        heap.compatible.evalActions single, heap.extent⟩
    have consuming : consume P (layoutOf P) (marker P.base.size first (.inc x 1)) =
        .ok (.bind first (.fir (.call P.base.size [.var x, .lit (.nat 1)]))) :=
      IxCC.Cfg.Rc.Proof.Physical.Bridge.consume_increment P (layoutOf P) first x
    have activation : DeepActivation F P pairs
        (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H' addresses external
        live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        {source with rest := tail}
        {target with pos := target.pos + 1, env := target.env.insert first 1, dsts := []}
        borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
        (!Own.Plain.mapHasEnsureUnique bodies) :=
      ⟨state, typed, after,
        FrameState.ofFused before.frame.lookup cursor' words' noRaw
          (by rw [size]; exact before.frame.bounded) before.frame.compatible,
        before.scope, rfl,
        consumed_call_done before.frame.lookup before.frame.cursor head' consuming source.env⟩
    have history : HeapHistory H.size addresses H'.size addresses := ⟨by omega, fun _ _ => rfl⟩
    exact DeepResultAt.prefix trace hreach hiso history (by omega)
      (next H' addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ' Δ
        sourceEnv ownedEnv owned' lex ownedJoins sourceFunction function
        {source with rest := tail}
        {target with pos := target.pos + 1, env := target.env.insert first 1, dsts := []} mem'
        context base bump limit regionBytes slots lists callers sourceLookup activation heap')
  · exact DeepResultAt.of_fails failed

/-- **`dec x`** under `DeepOwnedState`. -/
theorem deep_physical_dec
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.act (.dec x) k)
      borrows bodies uniqs duns := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdec, typed⟩ := Own.Plain.checkDeepCode_dec before.typed
  obtain ⟨hctx, _, _⟩ := Own.Plain.DeepCtx.dec_ctx hdec
  obtain ⟨value, H_f, owned_f, ownLookup, refs_f, ownAction_f, flat_f, _, _, _⟩ :=
    Own.Plain.dec_step_refs before.owned.flat hctx
  obtain ⟨H', owned', ownAction, state, hreach, hiso⟩ :=
    Own.Plain.deep_dec_step before.owned hdec
  have hHeq : H' = H_f := by
    have := ownAction.symm.trans ownAction_f; injection this
  subst H_f
  have hbal : Own.Plain.SameRefs (owned' ++ slotVals) (owned_f ++ slotVals) :=
    balance_sameRefs state.flat.counts flat_f.counts
  have refsAll : Own.Plain.SameRefs (roots ++ slotVals) (value :: (owned' ++ slotVals)) := by
    intro l
    have h1 := refs_f l
    have h2 := hbal l
    simp only [refsIn_append, refsIn] at h1 h2 ⊢; omega
  have sub := before.lexical.1
  have frameLookup : source.env.get? x = some value := sub x value ownLookup
  have layout : At F P source ownedEnv ownedJoins (Own.Plain.actionPrefix [.dec x] k) rslots :=
    before.layout
  obtain ⟨first, tail, head, after, absent⟩ :=
    checked_prefix_cursor_deep admission.gate layout sourceLookup before.frame.words
  have head' : source.rest = marker P.base.size first (.dec x) :: tail := by
    simpa [encodePrefix] using head
  have havail : Γ.ctx.avail x = true := by
    obtain ⟨Γ₁, ht, _⟩ := Own.Plain.Ctx.dec_ok hctx
    rcases Own.Plain.Ctx.take_ok ht with ⟨hi, _⟩ | ⟨_, m, hm, _⟩
    · simp [Own.Plain.Ctx.avail_eq, hi]
    · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens, Src.NatMap.getD, hm]
  obtain ⟨u, w, hu, hw, den⟩ := before.owned.flat.den x havail
  have : u = value := Option.some.inj (hu.symm.trans ownLookup)
  subst u
  have tokens : Tokens H external (owned' ++ slotVals) [x] sourceEnv source.env [value] :=
    ⟨fun y hy => by
        simp only [List.mem_singleton] at hy; subst hy
        exact ⟨value, w, frameLookup, hw, den⟩,
      by simp [Own.Plain.EnvRoots, Own.evalArgs, Own.evalArg, frameLookup],
      (Own.Rc.balance_hold (active := [value]) (held := owned' ++ slotVals)).mp
        (by simpa using refsAll.balance before.owned.flat.counts),
      by simp⟩
  have ready : Gen.AllocatorReady maxClass H addresses memory (holdRoots external ([value] ++ (owned' ++ slotVals)))
      context base bump limit slots lists := by
    rw [List.singleton_append, ← holdRoots_sameRefs refsAll]; exact heap.ready
  have noRaw := before.frame.cursor.noRaw head'
    (IxCC.Cfg.Rc.Proof.Physical.Bridge.consume_decrement P (layoutOf P) first x) admission.rawOk
    (consumed_lookup_lt admission.consuming before.frame.lookup)
    (rawFnInstr_runtime (Nat.le_add_right _ 1))
  rcases drop_marker_step (Public.Spec.rawSource config P pairs) main before.frame.cursor head'
      before.frame.lookup tokens ready (before.frame.fused noRaw)
      (absent first (Nat.le_refl _)) before.running callers with stepped | failed
  · obtain ⟨value', remaining, H₂, mem', slots', lists', charges, lookup', equal, action, _,
      ready', trace, cursor', words', _⟩ := stepped
    have same : Own.Plain.evalAction source.env H (.dec x) =
        Own.Plain.evalAction ownedEnv H (.dec x) :=
      evalAction_dec_congr (by rw [frameLookup, ownLookup])
    rw [same, ownAction] at action
    have eq : H' = H₂ := by injection action
    subst eq
    obtain ⟨rfl, rfl⟩ : value' = value ∧ remaining = [] := by
      simp only [List.cons.injEq] at equal
      exact ⟨equal.1.symm, equal.2.symm⟩
    have single := evalActions_single ownAction
    have size : H'.size = H.size := actions_size single
    have heap' : HeapState P pairs H' addresses mem' external (owned' ++ slotVals)
        context base bump limit regionBytes slots' lists' :=
      ⟨by simpa using ready', actions_heapOk heap.ordered single,
        heap.compatible.evalActions single, heap.extent⟩
    have consuming : consume P (layoutOf P) (marker P.base.size first (.dec x)) =
        .ok (.bind first (.fir (.call (P.base.size + 1) [.var x]))) :=
      IxCC.Cfg.Rc.Proof.Physical.Bridge.consume_decrement P (layoutOf P) first x
    have activation : DeepActivation F P pairs
        (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H' addresses external
        live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        {source with rest := tail}
        {target with pos := target.pos + 1, env := target.env.insert first 1, dsts := []}
        borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
        (!Own.Plain.mapHasEnsureUnique bodies) :=
      ⟨state, typed, after,
        FrameState.ofFused before.frame.lookup cursor' words' noRaw
          (by rw [size]; exact before.frame.bounded) before.frame.compatible,
        before.scope, rfl,
        consumed_call_done before.frame.lookup before.frame.cursor head' consuming source.env⟩
    have history : HeapHistory H.size addresses H'.size addresses := ⟨by omega, fun _ _ => rfl⟩
    exact DeepResultAt.prefix trace hreach hiso history (by omega)
      (next H' addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ' Δ
        sourceEnv ownedEnv owned' lex ownedJoins sourceFunction function
        {source with rest := tail}
        {target with pos := target.pos + 1, env := target.env.insert first 1, dsts := []} mem'
        context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
  · exact DeepResultAt.of_fails failed

/-- **`x := a`** under `DeepOwnedState`. -/
theorem deep_argument_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} (arg : Fir.Arg) {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.bind x (.arg arg) k)
      borrows bodies uniqs duns := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.arg arg) (Own.Plain.eraseCode k)))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_bind_arg]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.arg arg) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    have scope : x ∉ live ∧ Own.Plain.argIn live arg = true ∧
        Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
          (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
      have s := before.scope
      simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true,
        and_assoc] using s
    obtain ⟨fresh, _, bodyScope⟩ := scope
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkDeepCode_bindStep before.typed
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
    have sub := before.lexical.1
    have fullArg : Own.evalArg source.env arg = some value := Cfg.Proof.evalArg_sub sub lexicalArg
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    obtain ⟨supply, real⟩ := checked_binding_bounds_deep admission.gate admission.consuming
      sourceLookup before.frame.lookup before.layout trivial
    obtain ⟨pow, gcd⟩ := source_stage_scalar_runtime P pairs (Public.Spec.rawSource config P pairs) main
    have effect : Own.evalRhs .rc P.base.tables source.env H (.fir (.arg arg)) = .ok (value, H) := by
      simp [Own.evalRhs, fullArg]
    rcases (frame_step admission.consuming admission.rawOk pow gcd before.frame supply head trivial
        real effect before.running memory context callers).2 with scalar | failed
    · obtain ⟨_, after, running, trace, frame, fused⟩ := scalar
      have activation : DeepActivation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
          external (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          {source with rest := tail, env := source.env.insert x value} after
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) :=
        ⟨state, typed, continuation value, frame, bodyScope, running, fused⟩
      have heap' : HeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨by rw [holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
          heap.extent⟩
      exact DeepResultAt.prefix trace hreach hiso (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns (live ++ [x])
          Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function {source with rest := tail, env := source.env.insert x value}
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · exact DeepResultAt.of_fails failed

/-- **`x := C`** (fieldless constructor, `ctor.arity = 0`) under `DeepOwnedState`. -/
theorem deep_fieldless_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} (ctor : Fir.CtorInfo) (args : List Fir.Arg) (zero : ctor.arity = 0)
    {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs duns := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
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
    have pureRhs : PureRhs (Own.immRhs (.ctor ctor [])) := fieldless
    have effect : Own.evalRhs .rc P.base.tables source.env H (Own.immRhs (.ctor ctor [])) =
        .ok (.ctor0 ctor, H) := by
      simp [Own.immRhs, Own.evalRhs, Own.evalArgs, zero, fieldless]
    obtain ⟨supply, real⟩ := checked_binding_bounds_deep admission.gate admission.consuming
      sourceLookup before.frame.lookup before.layout pureRhs
    obtain ⟨pow, gcd⟩ := source_stage_scalar_runtime P pairs (Public.Spec.rawSource config P pairs) main
    rcases (frame_step admission.consuming admission.rawOk pow gcd before.frame supply head pureRhs
        real effect before.running memory context callers).2 with scalar | failed
    · obtain ⟨_, after, running, trace, frame, fused⟩ := scalar
      have activation : DeepActivation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
          external (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x (.ctor0 ctor))
          owned' lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          {source with rest := tail, env := source.env.insert x (.ctor0 ctor)} after
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) :=
        ⟨state, typed, continuation (.ctor0 ctor), frame, bodyScope, running, fused⟩
      have heap' : HeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨by rw [holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
          heap.extent⟩
      exact DeepResultAt.prefix trace hreach hiso (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns (live ++ [x])
          Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x (.ctor0 ctor)) owned' lex ownedJoins
          sourceFunction function
          {source with rest := tail, env := source.env.insert x (.ctor0 ctor)}
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · exact DeepResultAt.of_fails failed

/-- **`x := C args`** (allocating constructor, `ctor.arity > 0`) under `DeepOwnedState`. -/
theorem deep_allocation_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} {ctor : Fir.CtorInfo} {args : List Fir.Arg} (positive : 0 < ctor.arity)
    {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs duns := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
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
  obtain ⟨Γ₁, taken, _⟩ := Own.Plain.except_bind_ok hctx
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
    intro l
    have h1 := refs l
    simp only [refsIn_append] at h1 ⊢; omega
  have balance : Balance H (holdRoots external (owned₁ ++ slotVals)) fields :=
    balance_hold.mp (refsAll.balance before.owned.flat.counts)
  have ready : Gen.AllocatorReady maxClass H addresses memory
      (holdRoots external (fields ++ (owned₁ ++ slotVals)))
      context base bump limit slots lists := by
    rw [← holdRoots_sameRefs refsAll]; exact heap.ready
  have lexical := before.lexical.1
  have frameArgs : Own.evalArgs source.env args = some fields := Cfg.Proof.evalArgs_sub lexical ownArgs
  obtain ⟨tail, bindingHead, _⟩ := bind_layout before.layout .erased
  have head : source.rest = .bind x (.alloc ctor args .shared) :: tail := bindingHead
  have real := checked_binding_real_deep admission.gate before.layout sourceLookup
    (by simp [Own.immRhs, reserved]) (by simp [Own.immRhs, isReuseOp])
  have noRaw : ∀ y, (tablesOf P pairs).rawVar source.fn y = false := by
    obtain ⟨actual, _, consuming, _, _⟩ := before.frame.cursor.next head
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, index, _, shape⟩ := consume_allocation positive consuming
    rw [shape] at consuming
    exact before.frame.cursor.noRaw head consuming admission.rawOk
      (consumed_lookup_lt admission.consuming before.frame.lookup)
      (rawFnInstr_runtime (by show P.base.size ≤ P.base.size + 2 + index; omega))
  rcases allocation_step_of (Public.Spec.rawSource config P pairs) main admission.consuming
      before.frame.cursor {ctors := F.ctors, known := F.known} ctor args x head before.frame.lookup
      frameArgs den balance positive ready (before.frame.fused noRaw) real before.frame.bounded
      before.running callers with success | failure
  · obtain ⟨address, bump', memory', slots', lists', _, _, counts, _, restored, trace,
      cursor', words'⟩ := success
    obtain ⟨actualTail, actualHead, actualLayout⟩ := bind_layout before.layout allocated.1
    have tailEqual : actualTail = tail := (List.cons.inj (actualHead.symm.trans bindingHead)).2
    subst actualTail
    obtain ⟨actual, _, consuming, _, _⟩ := before.frame.cursor.next head
    have acceptedInstr : ∃ result, consume P (layoutOf P) (.bind x (.alloc ctor args .shared)) =
        .ok result := ⟨actual, consuming⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, index, _, shape⟩ := consume_allocation positive consuming
    rw [shape] at consuming
    have bounds := (frame_allocation_transport (H := H) (body := {ctor, fields}) rfl
      before.frame.words before.frame.bounded real address).2
    have frame : FrameState P pairs
        (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main)
        (placeFresh addresses H.size address) allocated.2.size
        (funcFirst bodies source.fn sourceFunction) function
        {source with rest := tail, env := source.env.insert x allocated.1}
        {target with pos := target.pos + 1, env := target.env.insert x address, dsts := []} :=
      FrameState.ofFused before.frame.lookup cursor' words' noRaw bounds
        (before.frame.compatible.bind x (show ValueCtorOk (tablesOf P pairs) allocated.1 by trivial))
    have fused := consumed_call_done before.frame.lookup before.frame.cursor head consuming
      (source.env.insert x allocated.1)
    have allocCount : Balance allocated.2 external (allocated.1 :: (owned₁ ++ slotVals)) := by
      simpa only [List.nil_append, List.cons_append] using balance_hold.mpr counts
    have refsAfter : Own.Plain.SameRefs (owned' ++ slotVals) (allocated.1 :: (owned₁ ++ slotVals)) :=
      balance_sameRefs state.flat.counts allocCount
    have liveArgs := consumed_call_live before.frame.cursor head consuming before.frame.lookup
    have fieldBounds := before.frame.bounded.args args frameArgs
    have bodyOk : BodyOk H.size {ctor, fields} := by
      refine ⟨arity, positive, ?_⟩
      intro location member
      exact fieldBounds (.loc location) member
    obtain ⟨_, acceptedInstruction⟩ := acceptedInstr
    have admitted := admitted_ctor_positive positive acceptedInstruction
    have bodyCompatible : BodyCtorOk (tablesOf P pairs) {ctor, fields} :=
      ⟨ctorOk_tablesOf pairs admitted.1, admitted.2, before.frame.compatible.args liveArgs frameArgs⟩
    have heap' : HeapState P pairs allocated.2 (placeFresh addresses H.size address) memory'
        external (owned' ++ slotVals) context base bump' limit regionBytes slots' lists' :=
      ⟨by rw [holdRoots_sameRefs refsAfter]; simpa only [List.nil_append, List.cons_append] using restored,
       heapOk_alloc heap.ordered bodyOk, heap.compatible.alloc bodyCompatible, heap.extent⟩
    have activation : DeepActivation F P pairs
        (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main)
        allocated.2 (placeFresh addresses H.size address) external (live ++ [x]) Γ' Δ
        (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x allocated.1) owned'
        lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
        {source with rest := tail, env := source.env.insert x allocated.1}
        {target with pos := target.pos + 1, env := target.env.insert x address, dsts := []}
        borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
        (!Own.Plain.mapHasEnsureUnique bodies) :=
      ⟨state, typed, actualLayout, frame, bodyScope, rfl, fused⟩
    have history : HeapHistory H.size addresses allocated.2.size (placeFresh addresses H.size address) :=
      HeapHistory.allocate H {ctor, fields} addresses address
    exact DeepResultAt.prefix trace hreach hiso history (by omega)
      (next allocated.2 (placeFresh addresses H.size address) external retUniq retDun iso
        rslots slotVals jUniqs jDuns (live ++ [x]) Γ' Δ
        (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x allocated.1) owned'
        lex ownedJoins sourceFunction function
        {source with rest := tail, env := source.env.insert x allocated.1}
        {target with pos := target.pos + 1, env := target.env.insert x address, dsts := []}
        memory' context base bump' limit regionBytes slots' lists' callers sourceLookup
        activation heap')
  · exact DeepResultAt.of_fails failure

/-- **`x := y.i`** (projection) under `DeepOwnedState`. -/
theorem deep_projection_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} (y : Fir.Var) (key : Key.CtorKey) (i : Nat) {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.bind x (.proj y key i) k)
      borrows bodies uniqs duns := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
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
      subst hproj
      exact ⟨rfl, hev⟩
    obtain ⟨hHEq, sourceEffect⟩ := hH'
    subst H'
    have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (roots ++ slotVals) :=
      balance_sameRefs state.flat.counts before.owned.flat.counts
    have sub := before.lexical.1
    have fullEffect : Own.evalRhs .rc P.base.tables source.env H (.proj y key i) = .ok (value, H) := by
      rw [generate_tables (checkScopedProgramDeep_generate admission.gate)]
      exact Cfg.Proof.evalRhs_sub_ok sub sourceEffect
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    have real := checked_binding_real_deep admission.gate before.layout sourceLookup (by rfl) (by rfl)
    rcases projection_frame admission.consuming admission.rawOk before.frame
        heap.ready.idle.live heap.compatible heap.ordered head real
        fullEffect before.running context callers with projected | failed
    · obtain ⟨after, running, trace, frame, fused⟩ := projected
      have activation : DeepActivation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
          external (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          {source with rest := tail, env := source.env.insert x value} after
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) :=
        ⟨state, typed, continuation value, frame, bodyScope, running, fused⟩
      have heap' : HeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨by rw [holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
          heap.extent⟩
      exact DeepResultAt.prefix trace hreach hiso (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns (live ++ [x])
          Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function {source with rest := tail, env := source.env.insert x value}
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · exact DeepResultAt.of_fails failed

/-- **`x := op args`** (non-array scalar primitive) under `DeepOwnedState`. -/
theorem deep_primitive_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} (op : Lam.Prim) (args : List Fir.Arg) {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.bind x (.prim op args) k)
      borrows bodies uniqs duns := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.prim op args) (Own.Plain.eraseCode k)))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_bind_prim]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim op args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  have notArr : op.isArr = false := by
    obtain ⟨_, _, hcons, _, _⟩ := before.frame.cursor.next head
    exact consume_prim_not_arr hcons
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.prim op args) notArr with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    obtain ⟨fresh, _, bodyScope⟩ := scope
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkDeepCode_bindStep before.typed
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
          | trap => simp [hr, Sem.Result.map, Sem.Result.bind] at hev
          | stuck => simp [hr, Sem.Result.map, Sem.Result.bind] at hev
          | timeout => simp [hr, Sem.Result.map, Sem.Result.bind] at hev
          | resource _ => simp [hr, Sem.Result.map, Sem.Result.bind] at hev
      subst heq
      exact ⟨rfl, hev⟩
    obtain ⟨hHEq, lexicalEffect⟩ := hH'
    subst H'
    have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (roots ++ slotVals) :=
      balance_sameRefs state.flat.counts before.owned.flat.counts
    have sub := before.lexical.1
    have fullEffect : Own.evalRhs .rc P.base.tables source.env H (.fir (.prim op args)) =
        .ok (value, H) := by
      rw [generate_tables (checkScopedProgramDeep_generate admission.gate)]
      exact Cfg.Proof.evalRhs_sub_ok sub lexicalEffect
    obtain ⟨supply, real⟩ := checked_binding_bounds_deep admission.gate admission.consuming
      sourceLookup before.frame.lookup before.layout trivial
    obtain ⟨pow, gcd⟩ := source_stage_scalar_runtime P pairs (Public.Spec.rawSource config P pairs) main
    rcases (frame_step admission.consuming admission.rawOk pow gcd before.frame supply head trivial
        real fullEffect before.running memory context callers).2 with scalar | failed
    · obtain ⟨_, after, running, trace, frame, fused⟩ := scalar
      have activation : DeepActivation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
          external (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          {source with rest := tail, env := source.env.insert x value} after
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) :=
        ⟨state, typed, continuation value, frame, bodyScope, running, fused⟩
      have heap' : HeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨by rw [holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
          heap.extent⟩
      exact DeepResultAt.prefix trace hreach hiso (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns (live ++ [x])
          Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function {source with rest := tail, env := source.env.insert x value}
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · exact DeepResultAt.of_fails failed

end
end IxCC.Cfg.Rc.Native.Spec
