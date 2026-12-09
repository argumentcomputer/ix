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
  {sites : DropDeep.ProgramSites}

private theorem rewriteStmt_inc_eq (l : Native.Layout) (fs : DropDeep.FunSites) (dst x : Lir.VReg) :
    StaticFree.rewriteStmt l fs (.call [dst] l.sourceCount [.v x, .imm 3]) =
      .call [dst] l.sourceCount [.v x, .imm 3] := by
  have hlt : ¬ (l.resetUWrapper 0 ≤ l.sourceCount ∧ l.sourceCount < l.resetUWrapper l.ctors.length) := by
    simp only [Native.Layout.resetUWrapper, Native.Layout.init, Native.Layout.incProc]; omega
  have hbf : (decide (l.resetUWrapper 0 ≤ l.sourceCount) &&
      decide (l.sourceCount < l.resetUWrapper l.ctors.length)) = false := by
    rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]
    exact .inl (by simp only [Native.Layout.resetUWrapper, Native.Layout.init, Native.Layout.incProc]; omega)
  simp [StaticFree.rewriteStmt, hbf]

private theorem rewriteStmt_alloc_eq (l : Native.Layout) (fs : DropDeep.FunSites)
    {dst idx : Nat} (hi : idx < l.ctors.length) {operands : List Lir.Arg} :
    StaticFree.rewriteStmt l fs (.call [dst] (l.allocWrapper idx) operands) =
      .call [dst] (l.allocWrapper idx) operands := by
  unfold StaticFree.rewriteStmt
  cases operands with
  | nil => rfl
  | cons a1 as1 =>
    cases a1 with
    | imm _ => rfl
    | v x =>
      cases as1 with
      | nil =>
        have hne : l.allocWrapper idx ≠ l.decWrapper := by
          simp only [Native.Layout.allocWrapper, Native.Layout.decWrapper]; omega
        simp [hne]
      | cons a2 as2 =>
        cases a2 with
        | v _ => rfl
        | imm m =>
          cases as2 with
          | cons _ _ => rfl
          | nil =>
            have hbf : (decide (l.resetUWrapper 0 ≤ l.allocWrapper idx) &&
                decide (l.allocWrapper idx < l.resetUWrapper l.ctors.length)) = false := by
              rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]
              exact .inl (by simp only [Native.Layout.resetUWrapper, Native.Layout.allocWrapper,
                Native.Layout.init, Native.Layout.incProc]; omega)
            simp [hbf]

private theorem takeConsumed_pbrw : ∀ (us : List Own.Plain.ArgUse) {Γ Γ' : Own.Plain.Ctx}
    {as : List Fir.Arg}, Own.Plain.takeConsumed Γ us as = .ok Γ' → Γ'.pbrw = Γ.pbrw
  | [], _, _, _, h => by simp only [Own.Plain.takeConsumed, Except.ok.injEq] at h; rw [h]
  | _ :: _, _, _, [], h => by simp only [Own.Plain.takeConsumed, Except.ok.injEq] at h; rw [h]
  | .consume :: us, Γ, Γ', .var x :: as, h => by
    simp only [Own.Plain.takeConsumed] at h
    obtain ⟨Γ₁, ht, hr⟩ := Own.Plain.except_bind_ok h
    exact (takeConsumed_pbrw us hr).trans (Own.Plain.Ctx.take_weaker ht).pbrw
  | .consume :: us, _, _, .lit _ :: _, h => takeConsumed_pbrw us h
  | .consume :: us, _, _, .erased :: _, h => takeConsumed_pbrw us h
  | .read :: us, _, _, _ :: _, h => takeConsumed_pbrw us h
  | .imm :: us, _, _, _ :: _, h => takeConsumed_pbrw us h

private theorem markImm_pbrw : ∀ (us : List Own.Plain.ArgUse) (Γ : Own.Plain.Ctx) (as : List Fir.Arg),
    (Own.Plain.markImm Γ us as).pbrw = Γ.pbrw
  | [], _, _ => rfl
  | u :: _, _, [] => by cases u <;> rfl
  | .imm :: us, Γ, .var x :: as => (markImm_pbrw us (Γ.setImmUniq x) as).trans rfl
  | .imm :: us, Γ, .lit _ :: as => markImm_pbrw us Γ as
  | .imm :: us, Γ, .erased :: as => markImm_pbrw us Γ as
  | .read :: us, Γ, _ :: as => markImm_pbrw us Γ as
  | .consume :: us, Γ, _ :: as => markImm_pbrw us Γ as

private theorem primStep_pbrw_sub {Γ Γ' : Own.Plain.Ctx} {sig : Own.Plain.PrimSig}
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
      (markImm_pbrw sig.args Γ₁ args).trans (takeConsumed_pbrw sig.args htc)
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

/-- **`inc x n`** under `DeepOwnedState`. -/
theorem deep_physical_inc
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} {n : Nat} {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.act (.inc x n) k)
      borrows bodies uniqs duns sites := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hinc, typed⟩ := Own.Plain.checkDeepCode_inc before.typed
  obtain ⟨hctx, _, _⟩ := Own.Plain.DeepCtx.inc_ctx hinc
  have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
    rcases (Own.Plain.Ctx.inc_ok hctx).2 with ⟨_, hEq⟩ | ⟨_, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;>
      rw [hEq] <;> rfl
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
  obtain ⟨fd, scope, params, acc, nextB, first, lo, lookup, range, layout, cursor,
    sub0, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  let tail := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors sourceFunction.vars)
  have head' : source.rest = marker P.base.size first (.inc x 1) :: tail := by
    simpa only [skeleton, Cfg.Proof.spine, markerRhs_eq, tail] using cursor
  obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
  have member : marker P.base.size first (.inc x 1) ∈
      acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.act (.inc x 1) k) F.ctors sourceFunction.vars) := by
    simp [skeleton, Cfg.Proof.spine, markerRhs_eq]
  have markerBound : funcFirst bodies source.fn sourceFunction ≤ first :=
    (checked_marker_bounds_deep admission.gate range sourceLookup lookup blockLookup
      member (reserved_marker P.base.size first (.inc x 1))
      (decode_marker P.base.size first (.inc x 1))).1
  have absent : source.env.get? first = none := before.frame.words.reserved_absent markerBound
  have after : AtSlot sourceFunction.vars F P {source with rest := tail} ownedEnv ownedJoins k rslots :=
    ⟨fd, scope, params, marker P.base.size first (.inc x 1) :: acc, nextB, first + 1, lo,
      lookup, range, impl_after_action layout, rfl, sub0, below, loSlot, slotSub,
      scopedNames, vb, rc, joins⟩
  have tokens : Tokens H external (roots ++ slotVals) [] sourceEnv source.env [] :=
    ⟨(fun _ h => by cases h), rfl,
      (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mp
        (by simpa using before.owned.flat.counts),
      List.nodup_nil⟩
  have ready : Gen.AllocatorReady maxClass H addresses memory (holdRoots external ([] ++ (roots ++ slotVals)))
      context base bump limit slots lists := by simpa using heap.ready
  have hsrcLt : source.fn < P.base.size := consumed_lookup_lt admission.consuming before.frame.lookup
  have consuming : consume P (layoutOf P) (marker P.base.size first (.inc x 1)) =
      .ok (.bind first (.fir (.call P.base.size [.var x, .lit (.nat 1)]))) :=
    IxCC.Cfg.Rc.Proof.Physical.Bridge.consume_increment P (layoutOf P) first x
  have noRaw := before.frame.cursor.noRaw head' consuming admission.rawOk hsrcLt
    (rawFnInstr_runtime (Nat.le_refl _))
  have liveOperand : ¬ Rt.Proof.Fused (tablesOf P pairs) function x :=
    consumed_call_live before.frame.cursor head' consuming before.frame.lookup (.var x) (by simp) x rfl
  rcases Public.Spec.deepStage_cursor_call (sites := sites) hsrcLt before.frame.cursor head'
      consuming memory context callers with success | failed
  · obtain ⟨operands, nativeFunction, block, lowered, fnLookup, blkLookup, position, stmtRaw, contS⟩ := success
    have operandsKnown : Rt.Lower.operands source.fn [.var x, .lit (.nat 1)] =
        .ok (some [.v x, .imm 3]) := rfl
    rw [operandsAt_runtime admission.consuming (Nat.le_refl _), operandsKnown] at lowered
    cases lowered
    have statement : block.body[target.pos]'position = .call [first] P.base.size [.v x, .imm 3] := by
      have hincEq : P.base.size = (layoutOf P).sourceCount := rfl
      rw [hincEq, rewriteStmt_inc_eq] at stmtRaw
      exact stmtRaw
    obtain ⟨wrapLookup, procLookup⟩ :=
      Public.Spec.deepStage_increment_runtime P sites (Public.Spec.rawSource config P pairs) main
    obtain ⟨H₂, action, _, _, outcome⟩ :=
      fused_increment_ready_instruction_fresh tokens frameLookup permission ready
        wrapLookup procLookup target callers fnLookup blkLookup position statement
        (before.frame.fused noRaw) liveOperand absent
    rcases outcome with ⟨mem', ready', trace, words'⟩ | failed
    · have same : Own.Plain.evalAction source.env H (.inc x 1) =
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
      have cursor' := contS.withEnvs source.env (target.env.insert first 1) []
      have activation : DeepActivation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H' addresses external
          live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function
          {source with rest := tail}
          {target with pos := target.pos + 1, env := target.env.insert first 1, dsts := []}
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) :=
        ⟨state, typed, after,
          FrameState.ofFused before.frame.lookup cursor' words' noRaw
            (by rw [size]; exact before.frame.bounded) before.frame.compatible,
          before.scope, rfl,
          consumed_call_done before.frame.lookup before.frame.cursor head' consuming source.env,
          before.sitesOk Γ' hinc, hpbrwEq ▸ before.sitesStack⟩
      have history : HeapHistory H.size addresses H'.size addresses := ⟨by omega, fun _ _ => rfl⟩
      exact DeepResultAt.prefix trace hreach hiso history (by omega)
        (next H' addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ' Δ
          sourceEnv ownedEnv owned' lex ownedJoins sourceFunction function
          {source with rest := tail}
          {target with pos := target.pos + 1, env := target.env.insert first 1, dsts := []} mem'
          context base bump limit regionBytes slots lists callers sourceLookup activation heap')
    · exact DeepResultAt.of_fails (reaches_resource_fails failed)
  · have same : Lir.atState memory context target.fn target.label target.pos target.env callers =
        ({mem := memory, ctx := context, stack := target :: callers} : Lir.State) := by
      have hr := before.running; cases target; simp_all [Lir.atState]
    rw [same] at failed
    exact DeepResultAt.of_fails failed

/-- **`dec x`** under `DeepOwnedState`:
* when `sites` marks `x` as `.freeDeep`, `DeepSitesOk` yields `Γ.isDun x = true`, `DeepUniqVal`
  yields `PureUniqueTokens`, and execution runs the count-free `freeDeepWrapper` → `Rt.Rc.Gen.freeDeep`;
* when `sites` leaves `x` as `.dynamic`, execution runs the standard `decrementWrapper` → `Rt.Rc.Gen.dec`. -/
theorem deep_physical_dec
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.act (.dec x) k)
      borrows bodies uniqs duns sites := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdec, typed⟩ := Own.Plain.checkDeepCode_dec before.typed
  obtain ⟨hctx, _, _⟩ := Own.Plain.DeepCtx.dec_ctx hdec
  have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
    obtain ⟨Γ₁, ht, hEq⟩ := Own.Plain.Ctx.dec_ok hctx
    rw [hEq]; exact (Own.Plain.Ctx.take_weaker ht).pbrw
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
  obtain ⟨fd, scope, params, acc, nextB, first, lo, lookup, range, layout, cursor,
    sub0, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  let tail := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors sourceFunction.vars)
  have head' : source.rest = marker P.base.size first (.dec x) :: tail := by
    simpa only [skeleton, Cfg.Proof.spine, markerRhs_eq, tail] using cursor
  obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
  have member : marker P.base.size first (.dec x) ∈
      acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.act (.dec x) k) F.ctors sourceFunction.vars) := by
    simp [skeleton, Cfg.Proof.spine, markerRhs_eq]
  have markerBound : funcFirst bodies source.fn sourceFunction ≤ first :=
    (checked_marker_bounds_deep admission.gate range sourceLookup lookup blockLookup
      member (reserved_marker P.base.size first (.dec x))
      (decode_marker P.base.size first (.dec x))).1
  have absent : source.env.get? first = none := before.frame.words.reserved_absent markerBound
  have after : AtSlot sourceFunction.vars F P {source with rest := tail} ownedEnv ownedJoins k rslots :=
    ⟨fd, scope, params, marker P.base.size first (.dec x) :: acc, nextB, first + 1, lo,
      lookup, range, impl_after_action layout, rfl, sub0, below, loSlot, slotSub,
      scopedNames, vb, rc, joins⟩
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
  have hsrcLt : source.fn < P.base.size := consumed_lookup_lt admission.consuming before.frame.lookup
  have consuming : consume P (layoutOf P) (marker P.base.size first (.dec x)) =
      .ok (.bind first (.fir (.call (P.base.size + 1) [.var x]))) :=
    IxCC.Cfg.Rc.Proof.Physical.Bridge.consume_decrement P (layoutOf P) first x
  have noRaw := before.frame.cursor.noRaw head' consuming admission.rawOk hsrcLt
    (rawFnInstr_runtime (Nat.le_add_right _ 1))
  have liveOperand : ¬ Rt.Proof.Fused (tablesOf P pairs) function x :=
    consumed_call_live before.frame.cursor head' consuming before.frame.lookup (.var x) (by simp) x rfl
  rcases Public.Spec.deepStage_cursor_call (sites := sites) hsrcLt before.frame.cursor head'
      consuming memory context callers with success | failed
  · obtain ⟨operands, nativeFunction, block, lowered, fnLookup, blkLookup, position, stmtRaw, contS⟩ := success
    have operandsKnown : Rt.Lower.operandsAt source.fn ((tablesOf P pairs).rawParams (P.base.size + 1) 0)
        [.var x] = .ok (some [.v x]) := rfl
    rw [operandsKnown] at lowered
    cases lowered
    have single := evalActions_single ownAction
    have size : H'.size = H.size := actions_size single
    have hfinish : ∀ mem' slots' lists' cost,
        Gen.AllocatorReady maxClass H' addresses mem' (holdRoots external (owned' ++ slotVals))
          context base bump limit slots' lists' →
        Sem.Star (Lir.semStep (Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main))
          {mem := memory, ctx := context, stack := target :: callers} cost
          {mem := mem', ctx := context,
            stack := {target with pos := target.pos + 1, env := target.env.insert first 1, dsts := []} :: callers} →
        FusedWords addresses (Rt.Proof.Fused (tablesOf P pairs) function)
          (funcFirst bodies source.fn sourceFunction) source.env (target.env.insert first 1) →
        DeepResultAt P pairs (Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main)
          H addresses external context base limit regionBytes clock
          {mem := memory, ctx := context, stack := target :: callers} callers
          (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode k))
          F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies) := by
      intro mem' slots' lists' cost ready' trace words'
      have heap' : HeapState P pairs H' addresses mem' external (owned' ++ slotVals)
          context base bump limit regionBytes slots' lists' :=
        ⟨ready', actions_heapOk heap.ordered single, heap.compatible.evalActions single, heap.extent⟩
      have cursor' := contS.withEnvs source.env (target.env.insert first 1) []
      have activation : DeepActivation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H' addresses external
          live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function
          {source with rest := tail}
          {target with pos := target.pos + 1, env := target.env.insert first 1, dsts := []}
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) :=
        ⟨state, typed, after,
          FrameState.ofFused before.frame.lookup cursor' words' noRaw
            (by rw [size]; exact before.frame.bounded) before.frame.compatible,
          before.scope, rfl,
          consumed_call_done before.frame.lookup before.frame.cursor head' consuming source.env,
          before.sitesOk.2.2 Γ' hdec, hpbrwEq ▸ before.sitesStack⟩
      have history : HeapHistory H.size addresses H'.size addresses := ⟨by omega, fun _ _ => rfl⟩
      exact DeepResultAt.prefix trace hreach hiso history (by omega)
        (next H' addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ' Δ
          sourceEnv ownedEnv owned' lex ownedJoins sourceFunction function
          {source with rest := tail}
          {target with pos := target.pos + 1, env := target.env.insert first 1, dsts := []} mem'
          context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
    cases hsite : (sites.getD source.fn {}).decs.get? x with
    | some kind =>
      cases kind with
      | freeDeep =>
        -- Count-free deep release via `freeDeepWrapper` → `Rt.Rc.Gen.freeDeep`!
        have hdunx : Γ.isDun x = true := before.sitesOk.1 hsite
        obtain ⟨vd, hvd, hdu⟩ := before.owned.dunOk x hdunx
        have : vd = value := Option.some.inj (hvd.symm.trans ownLookup); subst vd
        have hpure : Gen.PureUniqueTokens H [value] := deepUniqVal_pureUniqueTokens hdu
        have statement : block.body[target.pos]'position =
            .call [first] (layoutOf P).freeDeepWrapper [.v x] := by
          have hdecEq : P.base.size + 1 = (layoutOf P).decWrapper := rfl
          simpa [StaticFree.rewriteStmt, hdecEq, hsite] using stmtRaw
        obtain ⟨word, hvw, hreg⟩ := (before.frame.fused noRaw).word frameLookup liveOperand
        have hwrap := Public.Spec.deepStage_freeDeepWrapper P sites (Public.Spec.rawSource config P pairs) main
        have hproc := Public.Spec.deepStage_freeDeepProc P sites (Public.Spec.rawSource config P pairs) main
        let lp := Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main
        let cont : Lir.Frame := { target with pos := target.pos + 1, dsts := [first] }
        let wrapFrame : Lir.Frame := { fn := (layoutOf P).freeDeepWrapper, label := 0, pos := 0, env := Gen.decEnv word }
        let wrapAfter : Lir.Frame := { fn := (layoutOf P).freeDeepWrapper, label := 0, pos := 1, env := Gen.decEnv word, dsts := [] }
        have hstep1 := Lir.step_call (p := lp) (mem := memory) (ctx := context) (rest := callers)
          (fr := target) (callee := wrapFrame) fnLookup blkLookup position statement (vs := [word])
          (by simp [Lir.evalArgs, Lir.Arg.eval, hreg])
          (by simp [Lir.enter, lp, hwrap, Native.freeDeepWrapperFunc, Native.decrementWrapper, Lir.bindParams, wrapFrame, Gen.decEnv])
        have hwrapBlk0 : (Native.freeDeepWrapperFunc (layoutOf P).freeDeepProc).blocks[0]? =
            some { body := #[.call [] (layoutOf P).freeDeepProc [.v 0]], term := .ret [.imm 1] } := rfl
        have hstep2 := Lir.step_call (p := lp) (mem := memory) (ctx := context) (rest := cont :: callers)
          (fr := wrapFrame)
          (callee := { fn := (layoutOf P).freeDeepProc, label := 0, pos := 0, env := Gen.decEnv word })
          hwrap hwrapBlk0 (by simp [wrapFrame]) rfl (vs := [word])
          (by simp [Lir.evalArgs, Lir.Arg.eval, wrapFrame, Gen.decEnv])
          (by simp [Lir.enter, lp, hproc, Gen.freeDeep, Lir.bindParams, Gen.decEnv])
        have hreadySplit : Gen.AllocatorReady maxClass H addresses memory
            (fun loc => holdRoots external (owned' ++ slotVals) loc + refsIn loc [value])
            context base bump limit slots lists := by
          have heq : (fun loc => holdRoots external (owned' ++ slotVals) loc + refsIn loc [value]) =
              holdRoots external ([value] ++ (owned' ++ slotVals)) := by
            funext loc; simp only [holdRoots, List.singleton_append, refsIn]; omega
          rw [heq]; exact ready
        obtain ⟨H₂, mem', slots', lists', charges, hda, ready', hfdTrace⟩ :=
          freeDeep_caller_ready hreadySplit word hvw hpure lp (layoutOf P).freeDeepProc hproc
            wrapAfter (cont :: callers) rfl
        have hHeq2 : H' = H₂ := by
          simp only [Own.Plain.evalAction, ownLookup, hda, Sem.Result.ofOption, Sem.Result.ok.injEq] at ownAction
          exact ownAction.symm
        subst H₂
        have hretWrap := Lir.step_ret_caller (p := lp) (vals := [1]) (ρ := target.env.insert first 1)
          (mem := mem') (ctx := context) (fr := wrapAfter) (caller := cont) (rest' := callers)
          hwrap hwrapBlk0 (by simp [wrapAfter]) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval]) (by simp [cont, Lir.bindParams])
        have htrace : Sem.Star (Lir.semStep lp)
            { mem := memory, ctx := context, stack := target :: callers } (1 + (1 + charges))
            { mem := mem', ctx := context,
              stack := { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } :: callers } := by
          have hjoin := (Sem.Star.single (Lir.semStep_next.mpr hstep1)).trans
            ((Sem.Star.single (Lir.semStep_next.mpr hstep2)).trans
              (hfdTrace.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))))
          simpa [cont, wrapFrame, wrapAfter, Nat.add_assoc] using hjoin
        have words' : FusedWords addresses (Rt.Proof.Fused (tablesOf P pairs) function)
            (funcFirst bodies source.fn sourceFunction) source.env (target.env.insert first 1) :=
          (before.frame.fused noRaw).marker_fresh absent 1
        exact hfinish mem' slots' lists' (1 + (1 + charges)) ready' htrace words'
      | freeLeaf =>
        exact absurd hsite before.sitesOk.2.1
      | dynamic =>
        have statement : block.body[target.pos]'position = .call [first] (P.base.size + 1) [.v x] := by
          have hdecEq : P.base.size + 1 = (layoutOf P).decWrapper := rfl
          simpa [StaticFree.rewriteStmt, hdecEq, hsite] using stmtRaw
        obtain ⟨wrapLookup, procLookup⟩ :=
          Public.Spec.deepStage_decrement_runtime P sites (Public.Spec.rawSource config P pairs) main
        obtain ⟨value', remaining, H₂, mem', slots', lists', charges, _, hrootsEq, action, _, ready', trace, words', _⟩ :=
          fused_decrement_ready_instruction_fresh tokens ready wrapLookup procLookup
            target callers fnLookup blkLookup position statement (before.frame.fused noRaw)
            liveOperand absent
        cases hrootsEq
        have same : Own.Plain.evalAction source.env H (.dec x) =
            Own.Plain.evalAction ownedEnv H (.dec x) :=
          evalAction_dec_congr (by rw [frameLookup, ownLookup])
        rw [same, ownAction] at action
        have eq : H' = H₂ := by injection action
        subst eq
        exact hfinish mem' slots' lists' (2 + charges) (by simpa using ready') trace words'
    | none =>
      have statement : block.body[target.pos]'position = .call [first] (P.base.size + 1) [.v x] := by
        have hdecEq : P.base.size + 1 = (layoutOf P).decWrapper := rfl
        simpa [StaticFree.rewriteStmt, hdecEq, hsite] using stmtRaw
      obtain ⟨wrapLookup, procLookup⟩ :=
        Public.Spec.deepStage_decrement_runtime P sites (Public.Spec.rawSource config P pairs) main
      obtain ⟨value', remaining, H₂, mem', slots', lists', charges, _, hrootsEq, action, _, ready', trace, words', _⟩ :=
        fused_decrement_ready_instruction_fresh tokens ready wrapLookup procLookup
          target callers fnLookup blkLookup position statement (before.frame.fused noRaw)
          liveOperand absent
      cases hrootsEq
      have same : Own.Plain.evalAction source.env H (.dec x) =
          Own.Plain.evalAction ownedEnv H (.dec x) :=
        evalAction_dec_congr (by rw [frameLookup, ownLookup])
      rw [same, ownAction] at action
      have eq : H' = H₂ := by injection action
      subst eq
      exact hfinish mem' slots' lists' (2 + charges) (by simpa using ready') trace words'
  · have same : Lir.atState memory context target.fn target.label target.pos target.env callers =
        ({mem := memory, ctx := context, stack := target :: callers} : Lir.State) := by
      have hr := before.running; cases target; simp_all [Lir.atState]
    rw [same] at failed
    exact DeepResultAt.of_fails failed

/-- **`x := a`** under `DeepOwnedState`. -/
theorem deep_argument_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} (arg : Fir.Arg) {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.bind x (.arg arg) k)
      borrows bodies uniqs duns sites := by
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
          rw [← hctx]
          cases Γ.ctx.isUniq y <;> exact fun _ h => h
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
    have sub := before.lexical.1
    have fullArg : Own.evalArg source.env arg = some value := Cfg.Proof.evalArg_sub sub lexicalArg
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    obtain ⟨supply, real⟩ := checked_binding_bounds_deep admission.gate admission.consuming
      sourceLookup before.frame.lookup before.layout.toAt trivial
    have pow := Public.Spec.maskedStage_natPow P pairs (Public.Spec.rawSource config P pairs) main
    have gcd := Public.Spec.maskedStage_natGcd P pairs (Public.Spec.rawSource config P pairs) main
    have effect : Own.evalRhs .rc P.base.tables source.env H (.fir (.arg arg)) = .ok (value, H) := by
      simp [Own.evalRhs, fullArg]
    have frameMask := Public.Spec.frameState_toMasked admission.consuming before.frame
    rcases (frame_step admission.consuming admission.rawOk pow gcd frameMask supply head trivial
        real effect before.running memory context callers).2 with scalar | failed
    · obtain ⟨_, after, running, traceMask, frameAfterMask, fused⟩ := scalar
      have frame := Public.Spec.frameState_ofMasked admission.consuming frameAfterMask
      have hafn : after.fn = source.fn := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htfn, _, _⟩ := frame.cursor
        exact htfn
      have htop : Public.Spec.TopUnmasked (layoutOf P)
          { mem := memory, ctx := context, stack := after :: callers } := by
        show Public.Spec.isMasked (layoutOf P) after.fn = false
        rw [hafn]
        exact Public.Spec.isMasked_of_lt_source (layoutOf P)
          (consumed_lookup_lt admission.consuming before.frame.lookup)
      have trace := Public.Spec.masked_star_to_deep (sites := sites) traceMask htop
      have activation : DeepActivation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
          external (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          {source with rest := tail, env := source.env.insert x value} after
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) :=
        ⟨state, typed, continuation value, frame, bodyScope, running, fused,
          before.sitesOk Γ' hbind, (before.sitesStack.mono_pbrw hpbrwSub).bind x value logical fresh⟩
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
    · exact DeepResultAt.of_fails (Public.Spec.masked_fails_to_deep (sites := sites) failed)

/-- **`x := C`** (fieldless constructor, `ctor.arity = 0`) under `DeepOwnedState`. -/
theorem deep_fieldless_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} (ctor : Fir.CtorInfo) (args : List Fir.Arg) (zero : ctor.arity = 0)
    {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs duns sites := by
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
    have pureRhs : PureRhs (Own.immRhs (.ctor ctor [])) := fieldless
    have effect : Own.evalRhs .rc P.base.tables source.env H (Own.immRhs (.ctor ctor [])) =
        .ok (.ctor0 ctor, H) := by
      simp [Own.immRhs, Own.evalRhs, Own.evalArgs, zero, fieldless]
    obtain ⟨supply, real⟩ := checked_binding_bounds_deep admission.gate admission.consuming
      sourceLookup before.frame.lookup before.layout.toAt pureRhs
    have pow := Public.Spec.maskedStage_natPow P pairs (Public.Spec.rawSource config P pairs) main
    have gcd := Public.Spec.maskedStage_natGcd P pairs (Public.Spec.rawSource config P pairs) main
    have frameMask := Public.Spec.frameState_toMasked admission.consuming before.frame
    rcases (frame_step admission.consuming admission.rawOk pow gcd frameMask supply head pureRhs
        real effect before.running memory context callers).2 with scalar | failed
    · obtain ⟨_, after, running, traceMask, frameAfterMask, fused⟩ := scalar
      have frame := Public.Spec.frameState_ofMasked admission.consuming frameAfterMask
      have hafn : after.fn = source.fn := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htfn, _, _⟩ := frame.cursor
        exact htfn
      have htop : Public.Spec.TopUnmasked (layoutOf P)
          { mem := memory, ctx := context, stack := after :: callers } := by
        show Public.Spec.isMasked (layoutOf P) after.fn = false
        rw [hafn]
        exact Public.Spec.isMasked_of_lt_source (layoutOf P)
          (consumed_lookup_lt admission.consuming before.frame.lookup)
      have trace := Public.Spec.masked_star_to_deep (sites := sites) traceMask htop
      have activation : DeepActivation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
          external (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x (.ctor0 ctor))
          owned' lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          {source with rest := tail, env := source.env.insert x (.ctor0 ctor)} after
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) :=
        ⟨state, typed, continuation (.ctor0 ctor), frame, bodyScope, running, fused,
          before.sitesOk Γ' hbind, hpbrwEq ▸ before.sitesStack.bind x (.ctor0 ctor) logical fresh⟩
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
    · exact DeepResultAt.of_fails (Public.Spec.masked_fails_to_deep (sites := sites) failed)

/-- **`x := C args`** (allocating constructor, `ctor.arity > 0`) under `DeepOwnedState`. -/
theorem deep_allocation_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} {ctor : Fir.CtorInfo} {args : List Fir.Arg} (positive : 0 < ctor.arity)
    {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs duns sites := by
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
  obtain ⟨Γ₁, taken, hΓ'Eq⟩ := Own.Plain.except_bind_ok hctx
  have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
    simp only [pure, Except.pure, Except.ok.injEq] at hΓ'Eq
    rw [← hΓ'Eq]; simp only [Own.Plain.Ctx.pbrw_markDun, Own.Plain.Ctx.pbrw_addUniqOwn, (Own.Plain.Ctx.takeArgs_weaker taken).pbrw]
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
  obtain ⟨tail, bindingHead, actualLayoutFn⟩ := before.layout.bind_continuation
  have head : source.rest = .bind x (.alloc ctor args .shared) :: tail := bindingHead
  have real := checked_binding_real_deep admission.gate before.layout.toAt sourceLookup
    (by simp [Own.immRhs, reserved]) (by simp [Own.immRhs, isReuseOp])
  have hsrcLt : source.fn < P.base.size := consumed_lookup_lt admission.consuming before.frame.lookup
  obtain ⟨actual, rest, consuming, _, position⟩ := before.frame.cursor.next head
  obtain ⟨_, nscalar, _, _, _, table, tagBound, _, _, _, small, index, hci, shape⟩ :=
    consume_allocation positive consuming
  subst actual
  have hrow := ctorIndex_binding table positive hci
  obtain ⟨row, hrowGet, hrowTag, hrowArity, _⟩ := hrow
  have hidxLt : index < (layoutOf P).ctors.length := (List.getElem?_eq_some_iff.mp hrowGet).1
  obtain ⟨_, _, _, _, shared⟩ := table_row table
  have nobj : ctor.nobj = ctor.arity := by simp [Fir.CtorInfo.arity, nscalar]
  have noRaw : ∀ y, (tablesOf P pairs).rawVar source.fn y = false :=
    before.frame.cursor.noRaw head consuming admission.rawOk hsrcLt
      (rawFnInstr_runtime (by show P.base.size ≤ P.base.size + 2 + index; omega))
  obtain ⟨fd, cblock, _, _, _, _, _, _, cLookup, cBlkLookup,
    _, _, _, _, _, _, _, _, _, ⟨cpre, cbody⟩, cfn, _, _⟩ := position
  rw [before.frame.lookup] at cLookup
  cases cLookup
  have cmember : Cfg.Instr.bind x (.fir (.call ((layoutOf P).allocWrapper index) args)) ∈ cblock.body := by
    rw [← cbody]; simp
  rcases Public.Spec.deepStage_cursor_call (sites := sites) hsrcLt before.frame.cursor head
      consuming memory context callers with success | failure
  · obtain ⟨operands, nativeFunction, nativeBlock, lowered, nativeLookup, nativeBlockLookup,
      nativePosition, stmtRaw, contS⟩ := success
    have lowered' : Rt.Lower.operands target.fn args = .ok (some operands) := by
      rw [operandsAt_runtime admission.consuming (by show P.base.size ≤ P.base.size + 2 + index; omega)] at lowered
      simpa only [cfn] using lowered
    have statement : nativeBlock.body[target.pos]'nativePosition =
        .call [x] ((layoutOf P).allocWrapper index) operands := by
      simpa [rewriteStmt_alloc_eq (layoutOf P) _ hidxLt] using stmtRaw
    obtain ⟨wrapLookup, procLookup⟩ :=
      Public.Spec.deepStage_alloc_runtime P sites (Public.Spec.rawSource config P pairs) main hrowGet
    rw [hrowArity] at wrapLookup
    rw [hrowArity, hrowTag] at procLookup
    obtain ⟨_, _, counts, _, outcome⟩ :=
      fused_allocation_instruction_of {ctors := F.ctors, known := F.known} ctor args x
        frameArgs den balance arity positive (by omega) tagBound nobj nscalar shared ready
        wrapLookup procLookup target callers nativeLookup nativeBlockLookup nativePosition
        statement lowered' cBlkLookup cmember (before.frame.fused noRaw) real before.frame.bounded
    rcases outcome with ⟨address, bump', memory', slots', lists', restored, trace, words'⟩ | failed
    · have actualLayout := actualLayoutFn allocated.1
      have cursor' := contS.withEnvs (source.env.insert x allocated.1) (target.env.insert x address) []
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
      have admitted := admitted_ctor_positive positive consuming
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
          (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) :=
        ⟨state, typed, actualLayout, frame, bodyScope, rfl, fused,
          before.sitesOk Γ' hbind,
          hpbrwEq ▸ before.sitesStack.bind x allocated.1 (.ctor ctor logical) fresh⟩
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
    · exact DeepResultAt.of_fails (reaches_resource_fails failed)
  · have same : Lir.atState memory context target.fn target.label target.pos target.env callers =
        ({mem := memory, ctx := context, stack := target :: callers} : Lir.State) := by
      have hr := before.running; cases target; simp_all [Lir.atState]
    rw [same] at failure
    exact DeepResultAt.of_fails failure

/-- **`x := y.i`** (projection) under `DeepOwnedState`. -/
theorem deep_projection_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} (y : Fir.Var) (key : Key.CtorKey) (i : Nat) {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.bind x (.proj y key i) k)
      borrows bodies uniqs duns sites := by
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
    have real := checked_binding_real_deep admission.gate before.layout.toAt sourceLookup (by rfl) (by rfl)
    have frameMask := Public.Spec.frameState_toMasked admission.consuming before.frame
    rcases projection_frame admission.consuming admission.rawOk frameMask
        heap.ready.idle.live heap.compatible heap.ordered head real
        fullEffect before.running context callers with projected | failed
    · obtain ⟨after, running, traceMask, frameAfterMask, fused⟩ := projected
      have frame := Public.Spec.frameState_ofMasked admission.consuming frameAfterMask
      have hafn : after.fn = source.fn := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htfn, _, _⟩ := frame.cursor
        exact htfn
      have htop : Public.Spec.TopUnmasked (layoutOf P)
          { mem := memory, ctx := context, stack := after :: callers } := by
        show Public.Spec.isMasked (layoutOf P) after.fn = false
        rw [hafn]
        exact Public.Spec.isMasked_of_lt_source (layoutOf P)
          (consumed_lookup_lt admission.consuming before.frame.lookup)
      have trace := Public.Spec.masked_star_to_deep (sites := sites) traceMask htop
      have activation : DeepActivation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
          external (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          {source with rest := tail, env := source.env.insert x value} after
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) :=
        ⟨state, typed, continuation value, frame, bodyScope, running, fused,
          before.sitesOk Γ' hbind, (before.sitesStack.mono_pbrw hpbrwSub).bind x value logical fresh⟩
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
    · exact DeepResultAt.of_fails (Public.Spec.masked_fails_to_deep (sites := sites) failed)

/-- **`x := op args`** (non-array scalar primitive) under `DeepOwnedState`. -/
theorem deep_primitive_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} (op : Lam.Prim) (args : List Fir.Arg) {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.bind x (.prim op args) k)
      borrows bodies uniqs duns sites := by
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
    have hpbrwSub : ∀ z, Γ.ctx.pbrw.contains z = true → Γ'.ctx.pbrw.contains z = true := by
      have hctx := Own.Plain.DeepCtx.bindStepDeep_ctx before.owned.dunSubUniq hbind
      simp only [Own.Plain.bindStep] at hctx
      exact primStep_pbrw_sub hctx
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
      sourceLookup before.frame.lookup before.layout.toAt trivial
    have pow := Public.Spec.maskedStage_natPow P pairs (Public.Spec.rawSource config P pairs) main
    have gcd := Public.Spec.maskedStage_natGcd P pairs (Public.Spec.rawSource config P pairs) main
    have frameMask := Public.Spec.frameState_toMasked admission.consuming before.frame
    rcases (frame_step admission.consuming admission.rawOk pow gcd frameMask supply head trivial
        real fullEffect before.running memory context callers).2 with scalar | failed
    · obtain ⟨_, after, running, traceMask, frameAfterMask, fused⟩ := scalar
      have frame := Public.Spec.frameState_ofMasked admission.consuming frameAfterMask
      have hafn : after.fn = source.fn := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htfn, _, _⟩ := frame.cursor
        exact htfn
      have htop : Public.Spec.TopUnmasked (layoutOf P)
          { mem := memory, ctx := context, stack := after :: callers } := by
        show Public.Spec.isMasked (layoutOf P) after.fn = false
        rw [hafn]
        exact Public.Spec.isMasked_of_lt_source (layoutOf P)
          (consumed_lookup_lt admission.consuming before.frame.lookup)
      have trace := Public.Spec.masked_star_to_deep (sites := sites) traceMask htop
      have activation : DeepActivation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
          external (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          {source with rest := tail, env := source.env.insert x value} after
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) :=
        ⟨state, typed, continuation value, frame, bodyScope, running, fused,
          before.sitesOk Γ' hbind, (before.sitesStack.mono_pbrw hpbrwSub).bind x value logical fresh⟩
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
    · exact DeepResultAt.of_fails (Public.Spec.masked_fails_to_deep (sites := sites) failed)

end
end IxCC.Cfg.Rc.Native.Spec
