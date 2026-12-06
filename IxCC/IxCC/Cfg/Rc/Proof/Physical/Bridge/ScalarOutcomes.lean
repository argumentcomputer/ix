import IxCC.Cfg.Rc.Proof.Native.CodeRecursion
import IxCC.Cfg.Rc.Proof.Owned.Admission
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarConsumed
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarAdmission
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarRuntime
import IxCC.Cfg.Rc.Proof.CallStep
import IxCC.Cfg.Rc.Proof.Ordinary
import IxCC.Own.Plain.Proof.Owned.Rhs
import IxCC.Own.Plain.Proof.Owned.Inversion
import IxCC.Own.Plain.Proof.Scalars
import IxCC.Own.Plain.Proof.NonCall
import IxCC.Fir.Proof.Unfold
import IxCC.Cfg.Rc.Proof.Physical.Bridge.NoNatCell

/-! An argument binding and a primitive over the typing context. `x := a` moves `a`'s token to
`x` (or binds an immediate); `x := op args` binds an immediate, and the arguments the primitive's
signature marks become immediates (their tokens are vacuous, so the roots stay reference-count
equal). No heap change, no action prefix; the native step is `frame_step`. -/
set_option autoImplicit false
namespace IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Native.Spec IxCC.Rt.Rc.Procs IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Own.Plain (Ctx JCtx checkCode)

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs}

/-- **`x := a`.** -/
theorem argument_resultN {natCells : Bool}
    (admission : CodeAdmission F bodies P config pairs functions borrows uniqs natCells)
    {x : Fir.Var} (arg : Fir.Arg) {k : Own.Plain.Code}
    (next : PhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs natCells) :
    PhysicalCode F P config pairs main clock sourceJoins (.bind x (.arg arg) k)
      borrows bodies uniqs natCells := by
  intro H addresses external retUniq priv rslots slotVals jUniqs live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.arg arg) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv (!Own.Plain.mapHasEnsureUnique bodies)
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
    obtain ⟨Γ', hbind, typed⟩ := checkCode_bindN before.typed (by intro _ _ h; cases h)
    have sourceArg : arg.eval sourceEnv = some logical :=
      Own.Plain.Result.ofOption_ok (by simpa only [Fir.evalRhs] using evaluation)
    obtain ⟨value, owned', lexicalArg, state, refs⟩ :=
      Own.Plain.arg_step_refs before.owned fresh hbind sourceArg
    have sub := before.lexical.1
    have fullArg : Own.evalArg source.env arg = some value := Cfg.Proof.evalArg_sub sub lexicalArg
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    obtain ⟨supply, real⟩ := checked_binding_boundsN admission.gate admission.consuming
      sourceLookup before.frame.lookup before.layout trivial
    obtain ⟨pow, gcd⟩ := source_stage_scalar_runtime P pairs (Public.Spec.rawSource config P pairs) main
    have effect : Own.evalRhs .rc P.base.tables source.env H.toDefault (.fir (.arg arg)) =
        .ok (value, H.toDefault) := by
      simp [Own.evalRhs, fullArg]
    rcases (frame_step admission.consuming admission.rawOk pow gcd before.frame supply head trivial real effect before.running
        memory context callers).2 with scalar | failed
    · obtain ⟨charge, after, running, trace, frame, fused⟩ := scalar
      have activation : Activation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
          external (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          {source with rest := tail, env := source.env.insert x value} after
          borrows uniqs retUniq priv rslots slotVals jUniqs (!Own.Plain.mapHasEnsureUnique bodies) :=
        ⟨state, typed, continuation value, frame, bodyScope, running, fused⟩
      have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (roots ++ slotVals) :=
        Own.Plain.SameRefs.append refs (Own.Plain.SameRefs.refl slotVals)
      have heap' : HeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨by rw [holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
          heap.extent⟩
      exact ResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
        (Own.Plain.PrivPreserved.refl before.owned.privNoEdge)
        (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq priv rslots slotVals jUniqs (live ++ [x]) Γ' Δ
          (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function {source with rest := tail, env := source.env.insert x value}
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · exact ResultAt.of_fails failed

theorem argument_result (admission : CodeAdmission F bodies P config pairs functions borrows uniqs)
    {x : Fir.Var} (arg : Fir.Arg) {k : Own.Plain.Code}
    (next : PhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs) :
    PhysicalCode F P config pairs main clock sourceJoins (.bind x (.arg arg) k)
      borrows bodies uniqs :=
  argument_resultN admission arg next


/-- **`x := op args`**: the result is an immediate; the arguments the signature marks become
immediates (their tokens are vacuous). -/
theorem primitive_result (admission : CodeAdmission F bodies P config pairs functions borrows uniqs)
    {x : Fir.Var} (op : Lam.Prim) (args : List Fir.Arg) {k : Own.Plain.Code}
    (next : PhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs) :
    PhysicalCode F P config pairs main clock sourceJoins (.bind x (.prim op args) k)
      borrows bodies uniqs := by
  intro H addresses external retUniq priv rslots slotVals jUniqs live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.prim op args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_bind_prim]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim op args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  -- the array-free native lowering (`Native.consume`) admits no array primitive
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  have notArr : op.isArr = false := by
    obtain ⟨_, _, hcons, _, _⟩ := before.frame.cursor.next head
    exact consume_prim_not_arr hcons
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.prim op args) notArr with
    stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    obtain ⟨fresh, _, bodyScope⟩ := scope
    have pins := Own.Plain.checkBoolPins_sound
      (checkScopedProgram_ownedParts admission.scopedProgram).2.1
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bind before.typed notArr
    obtain ⟨u, hneed, hΓ⟩ := Own.Plain.except_bind_ok hbind
    have hΓ := Own.Plain.except_pure_ok hΓ
    subst hΓ
    have havail := Own.Plain.Ctx.needArgs_avail hneed
    obtain ⟨values, logicalArgs, arguments, sourceArgs, denArgs⟩ :=
      Own.Plain.needArgs_sem before.owned.den havail
    have primitive : Fir.primResult F op logicalArgs = .ok logical := by
      simpa only [Fir.evalRhs, sourceArgs] using evaluation
    obtain ⟨value, result, den, immediate⟩ :=
      Own.Plain.primResult_immUniq pins denArgs notArr primitive
    have argsImmediate := Own.Plain.primResult_args_immUniq denArgs notArr primitive
    obtain ⟨owned', pre', refs⟩ := before.owned.pre.immArgs (Own.Plain.primImmArgs op args.length)
      args (fun y hy => by
        refine ⟨havail y hy, ?_⟩
        obtain ⟨v, _, hv, _, _⟩ := before.owned.den y (havail y hy)
        exact ⟨v, hv, argsImmediate v (Own.Plain.evalArgs_mem arguments hy hv)⟩)
    have refsAll : Own.Plain.SameRefs (roots ++ slotVals) (owned' ++ slotVals) :=
      Own.Plain.SameRefs.append refs (Own.Plain.SameRefs.refl slotVals)
    have immediate' : Own.Plain.ImmUniq F.ctors value (!Own.Plain.mapHasEnsureUnique bodies) :=
      ⟨immediate.1, by cases value with | ctor0 _ => exact fun _ => immediate.2 rfl | _ => trivial⟩
    have state := pre'.bindImmUniq fresh den immediate' (refsAll.balance before.owned.counts)
    have lexicalEffect : Own.evalRhs .rc ({ctors := F.ctors, known := F.known} : Own.Tables)
        ownedEnv H (.fir (.prim op args)) = .ok (value, H) := by
      simp [Own.evalRhs, arguments, result, Sem.Result.map]
    have sub := before.lexical.1
    have fullEffect : Own.evalRhs .rc P.base.tables source.env H (.fir (.prim op args)) =
        .ok (value, H) := by
      rw [generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2]
      exact Cfg.Proof.evalRhs_sub_ok sub lexicalEffect
    obtain ⟨supply, real⟩ := checked_binding_bounds admission.scopedProgram admission.consuming
      sourceLookup before.frame.lookup before.layout trivial
    obtain ⟨pow, gcd⟩ := source_stage_scalar_runtime P pairs (Public.Spec.rawSource config P pairs) main
    rcases (frame_step admission.consuming admission.rawOk pow gcd before.frame supply head trivial real fullEffect before.running
        memory context callers).2 with scalar | failed
    · obtain ⟨charge, after, running, trace, frame, fused⟩ := scalar
      have activation : Activation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
          external (live ++ [x])
          ((Ctx.immArgs Γ (Own.Plain.primImmArgs op args.length) args).setImmUniq x) Δ
          (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function
          {source with rest := tail, env := source.env.insert x value}
          after borrows uniqs retUniq priv rslots slotVals jUniqs (!Own.Plain.mapHasEnsureUnique bodies) :=
        ⟨state, typed, continuation value, frame, bodyScope, running, fused⟩
      have heap' : HeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨by rw [← holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
          heap.extent⟩
      exact ResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
        (Own.Plain.PrivPreserved.refl before.owned.privNoEdge)
        (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq priv rslots slotVals jUniqs (live ++ [x])
          ((Ctx.immArgs Γ (Own.Plain.primImmArgs op args.length) args).setImmUniq x) Δ
          (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function {source with rest := tail, env := source.env.insert x value}
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · exact ResultAt.of_fails failed

end

end IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
