import IxCC.Cfg.Rc.Proof.Array.BasicHelpers

/-! # Certified RC Array Scalar Binding Steps (`IxCC.Cfg.Rc.Proof.Array.BasicScalar`) -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 3: Scalar Bindings (`arg`, fieldless `ctor`, non-array `prim`) via `CursorRaw` -/

section ScalarSteps
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

private theorem bindCtx_arg_avail {Γ Γ' : Ctx} {x : Fir.Var} {a : Fir.Arg}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    (hb : Own.Plain.bindCtx Γ x (.arg a) borrows uniqs ctors = .ok Γ') :
    (∀ y, a = .var y → Γ.avail y = true) ∧
    (∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true) := by
  cases a with
  | lit _ | erased =>
    simp only [Own.Plain.bindCtx, Except.ok.injEq] at hb; subst hb
    exact ⟨fun _ h => (by cases h), fun z hne hz => ctx_setImmUniq_avail_ne hne hz⟩
  | var y =>
    simp only [Own.Plain.bindCtx] at hb
    split at hb
    · rename_i himm
      simp only [Except.ok.injEq] at hb; subst hb
      refine ⟨fun _ h => (by cases h; simp [Own.Plain.Ctx.avail_eq, himm]), fun z hne hz => ?_⟩
      split at hz
      · exact ctx_setImmUniq_avail_ne hne hz
      · exact ctx_setImm_avail_ne hne hz
    · split at hb
      · rename_i hp
        simp only [Except.ok.injEq] at hb; subst hb
        simp only [Bool.and_eq_true] at hp
        exact ⟨fun _ h => (by cases h; simp [Own.Plain.Ctx.avail_eq, hp.2]),
          fun z hne hz => ctx_setPbrw_avail_ne hne hz⟩
      · obtain ⟨Γ₁, htake, hret⟩ := Own.Plain.except_bind_ok hb
        have hΓ' := Own.Plain.except_pure_ok hret; subst hΓ'
        have hyAvail : Γ.avail y = true := ctx_take_avail htake
        refine ⟨fun _ h => (by cases h; exact hyAvail), fun z hne hz => ?_⟩
        have hz1 : Γ₁.avail z = true := by
          split at hz
          · exact ctx_addUniqOwn_avail_ne hne hz
          · exact ctx_addOwn_avail_ne hne hz
        exact (Own.Plain.Ctx.take_weaker htake).avail hz1

private theorem immArgs_avail_sub {Γ : Ctx} :
    ∀ {imm : List Bool} {args : List Fir.Arg},
      (∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true) →
      ∀ z, (Ctx.immArgs Γ imm args).avail z = true → Γ.avail z = true
  | [], _, _, z, hz => hz
  | _ :: _, [], _, z, hz => by simpa [Own.Plain.Ctx.immArgs] using hz
  | b :: bs, a :: as, hav, z, hz => by
    cases b with
    | false =>
      exact immArgs_avail_sub (fun y hy => hav y (List.mem_cons_of_mem _ hy)) z hz
    | true =>
      cases a with
      | lit _ | erased =>
        exact immArgs_avail_sub (fun y hy => hav y (List.mem_cons_of_mem _ hy)) z hz
      | var y =>
        simp only [Own.Plain.Ctx.immArgs] at hz
        have hz1 : (Γ.setImmUniq y).avail z = true :=
          immArgs_avail_sub (fun u hu => by
            have hu0 := hav u (List.mem_cons_of_mem _ hu)
            by_cases huy : u = y
            · subst huy
              simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setImmUniq, Own.Plain.Ctx.setImm,
                Own.Plain.Ctx.isImm, Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert]
            · simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setImmUniq, Own.Plain.Ctx.setImm,
                Own.Plain.Ctx.isImm, Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
                Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.getD, Src.NatMap.get?_insert,
                Src.NatMap.get?_erase, huy, ↓reduceIte] at hu0 ⊢
              exact hu0) z hz
        by_cases hzy : z = y
        · subst hzy; exact hav z List.mem_cons_self
        · exact ctx_setImmUniq_avail_ne hzy hz1

/-- **`.bind x (.arg arg) k`** on the certified RC array route (via `CursorRaw.step_arg`). -/
theorem arr_argument_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (arg : Fir.Arg) {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.arg arg) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.arg arg) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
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
    obtain ⟨Γ', hbind, typed⟩ := arr_checkCode_bind before.typed
    obtain ⟨hargAvail, havailSub⟩ := bindCtx_arg_avail hbind
    have sourceArg : arg.eval sourceEnv = some logical :=
      Own.Plain.Result.ofOption_ok (by simpa only [Fir.evalRhs] using evaluation)
    obtain ⟨value, owned', lexicalArg, state, refs⟩ :=
      Own.Plain.arg_step_refs before.owned fresh hbind sourceArg
    have fullArg : Own.evalArg source.env arg = some value :=
      Cfg.Proof.evalArg_sub before.lexical.1 lexicalArg
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    obtain ⟨supply, real⟩ := arrChecked_binding_bounds admission.scopedProgram admission.consuming
      sourceLookup before.frame.lookup before.layout trivial
    -- Shape & representation soundness for `logical` and `value`
    have hparts := admission.arrLayoutParts
    obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
    have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
    cases hcodeOk with | bind hrhsOk hkOk =>
    have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc (fs.var x) logical :=
      Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk evaluation
    have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
        (((arrLayoutOf F).cert.fn source.fn).var x) logical :=
      Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le x) hvalOkFs
    have hdenRes : Own.Proof.Den H value logical := by
      cases arg with
      | var y =>
        obtain ⟨v', w', hv', hw', hd⟩ := before.owned.den y (hargAvail y rfl)
        have : v' = value := Option.some.inj (hv'.symm.trans lexicalArg)
        have : w' = logical := Option.some.inj (hw'.symm.trans sourceArg)
        subst_vars; exact hd
      | lit l =>
        simp only [Own.evalArg, Option.some.injEq] at lexicalArg; subst lexicalArg
        simp only [Fir.Arg.eval, Option.some.injEq] at sourceArg; subst sourceArg
        exact Own.Proof.den_lit H l
      | erased =>
        simp only [Own.evalArg, Option.some.injEq] at lexicalArg; subst lexicalArg
        simp only [Fir.Arg.eval, Option.some.injEq] at sourceArg; subst sourceArg
        exact Own.Proof.den_erased H
    have hfitRes := arrShape_wantFit_var hparts sourceLookup hdenRes hvalOk
    have hflows := before.shape.codeFlows
    simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
      Bool.and_eq_true] at hflows
    have hargLe : ShapeLeRep (Fir.Shape.argShape fs arg)
        (((arrLayoutOf F).cert.fn source.fn).var x) := by
      have rec_le : ∀ {r τ}, Fir.Shape.RhsOk F (arrLayoutOf F).cert fs
          r τ → r = .arg arg → ShapeLeRep (Fir.Shape.argShape fs arg) τ := by
        intro r τ hr hEq
        induction hr with
        | arg ha =>
          cases hEq
          exact ShapeLeRep.of_le (by cases ha with | var h => exact h | nat h => exact h | str => rfl | erased h => exact h)
        | weaken _ hle ih => exact ShapeLeRep.trans (ih hEq) (ShapeLeRep.of_le hle)
        | _ => cases hEq
      exact ShapeLeRep.trans (rec_le hrhsOk rfl) (ShapeLeRep.of_le (href.var_le x))
    have hargRep := arrShape_arg_valRepOk before.shape lexicalArg hargAvail
    have hresRep : RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
        (((arrLayoutOf F).cert.fn source.fn).var x) value :=
      href.flowOkRep_sound_rep hparts.allBoxedOk hargLe hflows.1 hargRep
    have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
        (.bind x (.fir (.arg arg))) (arrUniqSetsOf F bodies borrows uniqs) =
        .ok (.bind x (.fir (.arg arg))) :=
      arrConsume_arg P (layoutOf P) (arrLayoutOf F) source.fn x arg (arrUniqSetsOf F bodies borrows uniqs)
    obtain ⟨actual, rest, hcons', hrem, pos⟩ := before.frame.cursor.next head
    simp only [Own.immRhs] at hcons'
    rw [hcons] at hcons'; cases hcons'
    have heff : Own.evalRhs .rc (ownTables (arrRawTablesOf F P pairs).base) source.env H
        (.fir (.arg arg)) = .ok (value, H) := by
      simp [Own.evalRhs, fullArg]
    have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
    rcases CursorRaw.step_arg (source := { source with rest := .bind x (.fir (.arg arg)) :: rest })
        before.frame.lookup pos before.frame.words before.frame.raws supply rfl real
        heff hfitRes memory context callers with
      ⟨_, ⟨after, afterRun, trace, hcurAfter, hWafter, hRafter⟩ | failed⟩
    · have hvalBnd : Own.Plain.Bounded H.size value := by
        cases arg with
        | var y => exact before.frame.bounded y value fullArg
        | lit _ | erased => cases fullArg; trivial
      have hbound' : Own.Plain.EnvBounded H.size (source.env.insert x value) := by
        intro z v hz
        by_cases hzx : z = x
        · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact hvalBnd
        · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact before.frame.bounded z v hz
      have hvalCtor : ArrValueCtorOk (arrTablesOf P pairs) value := by
        cases arg with
        | var y =>
          have hlive : ¬ Rt.Proof.Fused (arrTablesOf P pairs) function y := by
            obtain ⟨fd', blk', _, _, _, _, _, _, hfd', hblk', _, _, _, _, _, _, _, _, _, ⟨pre, hbody⟩, _, _, _⟩ := pos
            rw [before.frame.lookup] at hfd'; cases hfd'
            exact Rt.Proof.instr_live hblk' hbody y (by simp [Cfg.Check.rhsVars, Cfg.Check.argVars])
          exact before.frame.compatible y value fullArg hlive
        | lit _ | erased => cases fullArg; trivial
      have frame : ArrFrameState F P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
          addresses H.size (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after
          (arrUniqSetsOf F bodies borrows uniqs) :=
        ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
          before.frame.compatible.bind x hvalCtor⟩
      have hshape' := arrShape_bind_update_sameHeap before.shape
        ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩ hvalOk hresRep havailSub
      have hfused := arrConsumed_nonCmp_done before.frame.lookup before.frame.cursor head hcons
        (fun _ _ h => by cases h) (source.env.insert x value)
      have huok' : ArrayUniq.UOk Γ'
          (ArrayUniq.stepUniqBind uniqVars x (.arg arg) uniqs F.ctors) :=
        before.uok.bindStep hbind (fun y hu hi => (before.owned.uniqOk y hu).1 hi)
      have activation : ArrActivation F P pairs
          (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses memory
          external (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after
          borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
          (ArrayUniq.stepUniqBind uniqVars x (.arg arg) uniqs F.ctors)
          (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
        ⟨state, typed, continuation value, frame, hshape', bodyScope, afterRun, hfused,
          fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList,
          huok', before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
          before.projNotIn.of_bindStep (r := .arg arg) (nc := false)
            (projOf_none_of_fresh before.owned fresh).1 hbind,
          before.slotsNonArr.of_rset_sub (fun s hs => by
            rw [rset_bindStep (r := .arg arg) (nc := false) hbind] at hs; exact hs)⟩
      have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (roots ++ slotVals) :=
        Own.Plain.SameRefs.append refs (Own.Plain.SameRefs.refl slotVals)
      have heap' : ArrHeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨by rw [holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
          heap.extent⟩
      exact ArrResultAt.prefix
        (by rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) afterRun]; exact trace)
        (Own.Plain.ReachablePreserved.refl H external)
        (Own.Plain.PrivPreserved.refl)
        (HeapHistory.refl _ _) (LiveBack.refl H) ⟨memory, rfl, ArrKindsPreserved.refl H addresses memory⟩
        (by omega)
        (next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
          (ArrayUniq.stepUniqBind uniqVars x (.arg arg) uniqs F.ctors) (live ++ [x]) Γ' Δ
          (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function { source with rest := tail, env := source.env.insert x value }
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · exact ArrResultAt.of_fails (by rw [hinit]; exact failed)

/-- **`.bind x (.ctor ctor args) k`** with `ctor.arity = 0` on the certified RC array route
(via `CursorRaw.step_alloc`). -/
theorem arr_fieldless_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (ctor : Fir.CtorInfo) (args : List Fir.Arg) (zero : ctor.arity = 0)
    {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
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
    have logicalEqual : Fir.Val.ctor ctor [] = logical := by
      simpa [Fir.evalRhs, Fir.evalArgs, zero] using evaluation
    subst logical
    obtain ⟨Γ', hbind, typed⟩ := arr_checkCode_bind before.typed
    have hΓ : (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) = Γ' := by
      simpa [Own.Plain.bindCtx, zero] using hbind
    subst hΓ
    have state : Own.Plain.OwnedState (Own.Plain.signatures F) H external (live ++ [x])
        (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x)
        (sourceEnv.insert x (.ctor ctor [])) (ownedEnv.insert x (.ctor0 ctor)) roots lex Δ
        sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals
        jUniqs (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns := by
      cases hcv : Own.Plain.ctor0Valid F.ctors ctor with
      | true =>
        simp only [↓reduceIte]
        exact before.owned.pre.bindImmUniq fresh (Own.Proof.den_ctor0 H ctor)
          ⟨(fun _ h => by cases h), fun _ => Own.Plain.ctor0Valid_ok hcv⟩ before.owned.counts
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact before.owned.pre.bindImm fresh (Own.Proof.den_ctor0 H ctor)
          (fun _ h => by cases h) before.owned.counts
    have fieldless : ctor.fieldless = true := by simp [Fir.CtorInfo.fieldless, zero]
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    have pureRhs : Scalar.PureRhs (Own.immRhs (.ctor ctor [])) := fieldless
    obtain ⟨supply, real⟩ := arrChecked_binding_bounds admission.scopedProgram admission.consuming
      sourceLookup before.frame.lookup before.layout pureRhs
    obtain ⟨actual, rest, hcons, hrem, pos⟩ := before.frame.cursor.next head
    obtain ⟨_, _, _, _, hof, hneArr, htag, hnz, hns, hcase⟩ := arrConsume_alloc hcons
    rcases hcase with ⟨_, hactEq⟩ | ⟨hflF, _⟩
    · subst hactEq
      have hparts := admission.arrLayoutParts
      obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
      have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
      cases hcodeOk with | bind hrhsOk hkOk =>
      have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (fs.var x) (.ctor ctor []) :=
        Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk evaluation
      have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (((arrLayoutOf F).cert.fn source.fn).var x) (.ctor ctor []) :=
        Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le x) hvalOkFs
      have hxTagged : (arrLayoutOf F).varWidth source.fn x = none := by
        cases hvw : (arrLayoutOf F).varWidth source.fn x with
        | none => rfl
        | some sw =>
          exfalso
          obtain ⟨_, hc, _⟩ := ValOk_of_den_natFit (Own.Proof.den_ctor0 H ctor) hvalOk
            (hparts.varsOk sourceLookup hvw).2
          cases hc
      have hresRep : RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
          (((arrLayoutOf F).cert.fn source.fn).var x) (.ctor0 ctor) :=
        valRepOk_of_nonArr_ctor0_valOk hneArr hvalOk
      have effect : Own.evalRhs .rc (ownTables (arrRawTablesOf F P pairs).base) source.env H
          (.alloc ctor [] .shared) = .ok (.ctor0 ctor, H) := by
        simp [Own.evalRhs, Own.evalArgs, zero, fieldless]
      have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
      rcases CursorRaw.step_alloc (source := { source with rest := .bind x (.alloc ctor [] .shared) :: rest })
          before.frame.lookup pos before.frame.words before.frame.raws supply rfl
          fieldless hxTagged real effect memory context callers with
        ⟨_, _, ⟨after, afterRun, trace, hcurAfter, hWafter, hRafter⟩ | failed⟩
      · have hnotNat : Rt.Lower.isNatKey (arrTablesOf P pairs) ctor.key = false := by
          simp [Rt.Lower.isNatKey, arrTablesOf_known, beq_false_of_ne hnz, beq_false_of_ne hns]
        have hvalCtor : ArrValueCtorOk (arrTablesOf P pairs) (.ctor0 ctor) :=
          .inl ⟨⟨hof, hnotNat, htag⟩, fieldless⟩
        have hbound' : Own.Plain.EnvBounded H.size (source.env.insert x (.ctor0 ctor)) := by
          intro z v hz
          by_cases hzx : z = x
          · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; trivial
          · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact before.frame.bounded z v hz
        have frame : ArrFrameState F P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
            addresses H.size (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after
            (arrUniqSetsOf F bodies borrows uniqs) :=
          ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
            before.frame.compatible.bind x hvalCtor⟩
        have havailSub : ∀ z, z ≠ x →
            (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x).avail z = true →
            Γ.avail z = true := fun z hne hz => by
          split at hz
          · exact ctx_setImmUniq_avail_ne hne hz
          · exact ctx_setImm_avail_ne hne hz
        have hshape' := arrShape_bind_update_sameHeap before.shape
          ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩ hvalOk hresRep havailSub
        have hfused := arrConsumed_nonCmp_done before.frame.lookup before.frame.cursor head hcons
          (fun _ _ h => by cases h) (source.env.insert x (.ctor0 ctor))
        have huok' : ArrayUniq.UOk
            (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x)
            (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor []) uniqs F.ctors) :=
          before.uok.bindStep (borrows := borrows) hbind (fun y hu hi => (before.owned.uniqOk y hu).1 hi)
        have activation : ArrActivation F P pairs
            (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses memory
            external (live ++ [x])
            (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) Δ
            (sourceEnv.insert x (.ctor ctor []))
            (ownedEnv.insert x (.ctor0 ctor)) roots lex sourceJoins ownedJoins k
            (funcFirst bodies source.fn sourceFunction)
            function { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after
            borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
            (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor []) uniqs F.ctors)
            (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
          ⟨state, typed, continuation (.ctor0 ctor), frame, hshape', bodyScope, afterRun, hfused,
            fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList,
            huok', before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
            before.projNotIn.of_bindStep (r := .ctor ctor []) (borrows := borrows) (uniqs := uniqs) (nc := false)
              (projOf_none_of_fresh before.owned fresh).1 hbind,
            before.slotsNonArr.of_rset_sub (fun s hs => by
              rw [rset_bindStep (r := .ctor ctor []) (borrows := borrows) (uniqs := uniqs) (nc := false) hbind] at hs; exact hs)⟩
        exact ArrResultAt.prefix
          (by rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) afterRun]; exact trace)
          (Own.Plain.ReachablePreserved.refl H external)
          (Own.Plain.PrivPreserved.refl)
          (HeapHistory.refl _ _) (LiveBack.refl H) ⟨memory, rfl, ArrKindsPreserved.refl H addresses memory⟩
          (by omega)
          (next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
            (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor []) uniqs F.ctors) (live ++ [x])
            (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) Δ
            (sourceEnv.insert x (.ctor ctor []))
            (ownedEnv.insert x (.ctor0 ctor)) roots lex ownedJoins sourceFunction function
            { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after memory context
            base bump limit regionBytes slots lists callers sourceLookup activation heap)
      · exact ArrResultAt.of_fails (by rw [hinit]; exact failed)
    · rw [fieldless] at hflF; cases hflF

private theorem coerceArgs_length_eq {f : Fir.FunId} {R : LowerRaw.RawTables} :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {st st' : St} {las : List Lir.Arg},
      (LowerRaw.coerceArgs f R ws as).run st = .ok (some las, st') → las.length = as.length
  | _, [], _, _, _, h => by
    simp only [LowerRaw.coerceArgs, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    rw [← h.1]; rfl
  | ws, a :: as, st, st', las, h => by
    simp only [LowerRaw.coerceArgs] at h
    obtain ⟨oa, st₁, _, h1⟩ := run_bind h
    cases oa with
    | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h1
    | some la =>
      obtain ⟨oas, st₂, h2, h3⟩ := run_bind h1
      cases oas with
      | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h3
      | some restLas =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at h3
        rw [← h3.1]; simp [coerceArgs_length_eq h2]

private theorem cursorRaw_cmp_bools_or_fails
    {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CursorRaw R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ Rt.Proof.supOf fd)
    {x : Nat} {op : Lam.Prim} {a b : Fir.Arg} {c : Lir.Cond} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.prim op [a, b])) :: tail)
    (hc : compareOf op = some c)
    (hnf : ¬ Fused R.base fd x)
    {p q : Nat}
    (hvs : Own.evalArgs source.env [a, b] = some [.lit (.nat p), .lit (.nat q)])
    (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    (∃ t e, R.base.bools = some (t, e)) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  cases hbl : R.base.bools with
  | some te => exact .inl ⟨te.1, te.2, rfl⟩
  | none =>
    right
    obtain ⟨fd', block, function, starts, off, chunk, state, final,
      lookup', blockLookup, targetLookup, layout, start, held, lowering, extension,
      labeled, opened, fresh, ⟨pre, body⟩, fn, label, pos⟩ := cursor
    rw [lookup] at lookup'; cases lookup'
    rw [head] at lowering body
    have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
    have hlive : ∀ arg ∈ [a, b], LiveArg (Fused R.base fd) arg :=
      fused_args_live (fun y hy =>
        fused_instruction_live blockLookup (x := x) (rhs := .fir (.prim op [a, b]))
          (by rw [← body]; simp) y (by simpa [Cfg.Check.rhsVars] using hy))
    have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
      intro hsome hempty
      subst hempty
      cases hf : fusable R.base (useCounts fd) block with
      | none => simp [hf] at hsome
      | some fdata =>
        obtain ⟨init, cond, a', b'⟩ := fdata
        obtain ⟨x', op', alts', d', hbodyF, htermF⟩ := fusable_some hf
        rw [← body] at hbodyF
        have hlast : (pre ++ [Cfg.Instr.bind x (.fir (.prim op [a, b]))]).getLast? =
            (init ++ [Cfg.Instr.bind x' (.fir (.prim op' [a', b']))]).getLast? := congrArg List.getLast? hbodyF
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.some.injEq, Cfg.Instr.bind.injEq] at hlast
        obtain ⟨rfl, _⟩ := hlast
        exact hnf ⟨source.blk, block, init, cond, a', b', alts', d', blockLookup, hf, htermF.2.1⟩
    obtain ⟨continues, next, lowered, ⟨rfl, _⟩ | ⟨rfl, rfl⟩⟩ := restRaw_cons lowering unfused
    · exfalso
      have hstep : LowerRaw.instrRaw source.fn R (.bind x (.fir (.prim op [a, b]))) =
          if LowerRaw.hasRawVar R source.fn [a, b] then
            LowerRaw.withCoercedArgs source.fn R [some .w64, some .w64] [a, b] fun
              | [la, lb] => do
                let some (t, e) := R.base.bools | throw (.noBool source.fn)
                assign x (.select c .w64 la lb (.imm t) (.imm e))
              | _ => pure ()
          else
            LowerRaw.withCoercedArgs source.fn R [none, none] [a, b] (primitive source.fn R.base x op) := by
        cases op <;> simp [compareOf] at hc
        all_goals subst hc; rfl
      rw [hstep] at lowered
      split at lowered
      · rcases withCoercedArgs_run lowered with ⟨las, st₁, hco, _, hk⟩ | ⟨_, _, hf, _⟩
        · have hlen := coerceArgs_length_eq hco
          rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
          simp [hbl, throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift,
            Except.map, Functor.map] at hk
        · cases hf
      · rcases withCoercedArgs_run lowered with ⟨las, st₁, hco, _, hk⟩ | ⟨_, _, hf, _⟩
        · have hlen := coerceArgs_length_eq hco
          rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
          cases op <;> simp [compareOf] at hc
          all_goals simp [primitive, hbl, throw, throwThe, MonadExceptOf.throw, StateT.run,
            StateT.lift, Except.map, Functor.map] at hk
        · cases hf
    · rw [fn, label, pos]
      by_cases hraw : LowerRaw.hasRawVar R source.fn [a, b] = true
      · have hstep : LowerRaw.instrRaw source.fn R (.bind x (.fir (.prim op [a, b]))) =
            LowerRaw.withCoercedArgs source.fn R [some .w64, some .w64] [a, b] fun
              | [la, lb] => do
                let some (t, e) := R.base.bools | throw (.noBool source.fn)
                assign x (.select c .w64 la lb (.imm t) (.imm e))
              | _ => pure () := by
          have hstep0 : LowerRaw.instrRaw source.fn R (.bind x (.fir (.prim op [a, b]))) =
              if LowerRaw.hasRawVar R source.fn [a, b] then
                LowerRaw.withCoercedArgs source.fn R [some .w64, some .w64] [a, b] fun
                  | [la, lb] => do
                    let some (t, e) := R.base.bools | throw (.noBool source.fn)
                    assign x (.select c .w64 la lb (.imm t) (.imm e))
                  | _ => pure ()
              else
                LowerRaw.withCoercedArgs source.fn R [none, none] [a, b] (primitive source.fn R.base x op) := by
            cases op <;> simp [compareOf] at hc
            all_goals subst hc; rfl
          rw [hstep0, hraw]; rfl
        rw [hstep] at lowered
        rcases withCoercedArgs_run lowered with ⟨_, _, _, hf, _⟩ | ⟨st₁, hco, _, rfl⟩
        · cases hf
        · exact coerceArgs_none_fails targetLookup held hco extension labeled opened hsup
            words raws hlive hvs ⟨⟨p, rfl⟩, ⟨q, rfl⟩, trivial⟩
      · have hnr : LowerRaw.hasRawVar R source.fn [a, b] = false := by
          cases h : LowerRaw.hasRawVar R source.fn [a, b] <;> simp_all
        have hstep : LowerRaw.instrRaw source.fn R (.bind x (.fir (.prim op [a, b]))) =
            LowerRaw.withCoercedArgs source.fn R [none, none] [a, b] (primitive source.fn R.base x op) := by
          cases op <;> simp [compareOf] at hc
          all_goals simp [LowerRaw.instrRaw, compareOf, hnr]
        rw [hstep] at lowered
        exact withCoercedArgs_fails targetLookup held lowered extension labeled opened hsup
          words raws hlive hvs (WantsFit.of_tagged fun w hw => by simp at hw; rcases hw with rfl | rfl <;> rfl)

/-- **`.bind x (.prim op args) k`** for any non-array primitive (`op.isArr = false`) on the
certified RC array route (via `CursorRaw.step_word_any` / `CursorRaw.step_prim_nonWord`). -/
theorem arr_scalar_prim_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (op : Lam.Prim) (notArr : op.isArr = false) (args : List Fir.Arg)
    {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.prim op args) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.prim op args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
  rw [Fir.eval_bind_prim]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim op args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.prim op args) notArr with
    stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    obtain ⟨fresh, _, bodyScope⟩ := scope
    have pins := Own.Plain.checkBoolPins_sound
      (checkScopedProgram_ownedParts admission.scopedProgram).2.1
    obtain ⟨Γ', hbind, typed⟩ := arr_checkCode_bind before.typed notArr
    have hbindS : Own.Plain.bindStep Γ x (.prim op args) borrows uniqs F.ctors = .ok Γ' :=
      (Own.Plain.bindStep_eq_bindCtx Γ x (.prim op args) borrows uniqs F.ctors notArr).trans hbind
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
      ⟨immediate.1, by cases value <;> first | trivial | exact fun _ => immediate.2 rfl⟩
    have state := pre'.bindImmUniq fresh den immediate' (refsAll.balance before.owned.counts)
    have lexicalEffect : Own.evalRhs .rc ({ ctors := F.ctors, known := F.known } : Own.Tables)
        ownedEnv H (.fir (.prim op args)) = .ok (value, H) := by
      simp [Own.evalRhs, arguments, result, Sem.Result.map]
    have htables := generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
    have fullEffect : Own.evalRhs .rc (ownTables (arrRawTablesOf F P pairs).base) source.env H
        (.fir (.prim op args)) = .ok (value, H) := by
      rw [arrRawTablesOf_base, arrTablesOf_ownTables, htables]
      exact Cfg.Proof.evalRhs_sub_ok before.lexical.1 lexicalEffect
    obtain ⟨supply, real⟩ := arrChecked_binding_bounds admission.scopedProgram admission.consuming
      sourceLookup before.frame.lookup before.layout trivial
    -- Shape & representation soundness for `logical` and `value`
    have hparts := admission.arrLayoutParts
    obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
    obtain ⟨hrhsOk, hkNext⟩ := hco0.step_prim evaluation
    have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc (fs.var x) logical :=
      Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk evaluation
    have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
        (((arrLayoutOf F).cert.fn source.fn).var x) logical :=
      Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le x) hvalOkFs
    have hfitRes := arrShape_wantFit_var hparts sourceLookup den hvalOk
    have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
        (.bind x (.fir (.prim op args))) (arrUniqSetsOf F bodies borrows uniqs) =
        .ok (.bind x (.fir (.prim op args))) :=
      arrConsume_prim_nonArr P (layoutOf P) (arrLayoutOf F) source.fn x
        (fun a h => by rw [h] at notArr; cases notArr) args (arrUniqSetsOf F bodies borrows uniqs)
    obtain ⟨actual, rest, hcons', hrem, pos⟩ := before.frame.cursor.next head
    simp only [Own.immRhs] at hcons'
    rw [hcons] at hcons'; cases hcons'
    have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
    have hvalCtorAndRep :
        ((¬ Rt.Proof.Fused (arrTablesOf P pairs) function x → ArrValueCtorOk (arrTablesOf P pairs) value) ∧
          Own.Plain.Bounded H.size value ∧
          RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
            (((arrLayoutOf F).cert.fn source.fn).var x) value) ∨
        Sem.Fails (Lir.semStep (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll))
          { mem := memory, ctx := context, stack := target :: callers } := by
      have hresP := result
      unfold Own.primResult at hresP
      cases hna : Own.natArgs values with
      | none => simp [hna] at hresP
      | some ns =>
        simp only [hna] at hresP
        cases hsem : op.sem ns with
        | none => simp [hsem] at hresP
        | some pv =>
          simp only [hsem] at hresP
          cases pv with
          | nat n =>
            simp only [Sem.Result.ok.injEq] at hresP; subst hresP
            have hlogEq : logical = .lit (.nat n) :=
              (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using den : Fir.Val.lit (.nat n) = logical).symm
            subst hlogEq
            exact .inl ⟨fun _ => trivial, trivial, valRepOk_of_lit_valOk hvalOk⟩
          | bool b =>
            cases hk : (if b then F.known.boolTrue else F.known.boolFalse) with
            | none => simp [hk] at hresP
            | some kkey =>
              simp only [hk] at hresP
              unfold Own.ctor0Of at hresP
              cases hof : Fir.CtorInfo.ofKey F.ctors kkey with
              | none => simp [hof, Sem.Result.ofOption] at hresP
              | some ci =>
                simp only [hof] at hresP
                split at hresP
                · rename_i hfl
                  simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at hresP; subst hresP
                  have hlogEq : logical = .ctor ci [] :=
                    (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using den : Fir.Val.ctor ci [] = logical).symm
                  subst hlogEq
                  have hctorsEq : P.base.ctors = F.ctors := congrArg Own.Tables.ctors htables
                  have hknownEq : P.base.known = F.known := congrArg Own.Tables.known htables
                  have hneArr : ci.key ≠ .arr := by
                    intro hkeyArr
                    unfold Fir.CtorInfo.ofKey at hof
                    cases hf : F.ctors.find? (·.key == kkey) with
                    | none => simp [hf] at hof
                    | some c' =>
                      simp only [hf, Option.map_some, Option.some.injEq] at hof
                      have hkEq : ci.key = kkey := by rw [← hof]
                      have hmem := List.mem_of_find?_eq_some hf
                      have hbeq := List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == kkey) hf
                      rw [← hkEq, hkeyArr] at hbeq
                      have hany : P.base.ctors.any (·.key == .arr) = true :=
                        List.any_eq_true.mpr ⟨c', hctorsEq ▸ hmem, hbeq⟩
                      have hna' := admission.noArrCtor; simp [hany] at hna'
                  -- Since `op.sem ns = some (.bool b)`, `op` is a comparison (`natBeq`/`natBle`/`natBlt`) on 2 args!
                  have hcmpOp : ∃ c a0 a1 p q, compareOf op = some c ∧ args = [a0, a1] ∧
                      Own.evalArgs source.env [a0, a1] = some [.lit (.nat p), .lit (.nat q)] := by
                    have hframeArgs : Own.evalArgs source.env args = some values :=
                      Cfg.Proof.evalArgs_sub before.lexical.1 arguments
                    cases hopC : op with
                    | word w wop =>
                      rw [hopC] at hsem
                      exact absurd hsem (Lam.wordSem_ne_bool w wop ns b)
                    | arr _ => rw [hopC] at notArr; cases notArr
                    | natBeq | natBle | natBlt =>
                      rw [hopC] at hsem
                      rcases ns with _ | ⟨p, _ | ⟨q, _ | ⟨_, _⟩⟩⟩ <;> simp [Lam.Prim.sem] at hsem
                      have hnaLen : ∀ {vs : List RVal} {ks : List Nat},
                          Own.natArgs vs = some ks → vs.length = ks.length := by
                        intro vs
                        induction vs with
                        | nil => intro ks h; simp [Own.natArgs] at h; subst h; rfl
                        | cons v vs' ih =>
                          intro ks h
                          cases v with
                          | lit l =>
                            cases l with
                            | nat m =>
                              simp only [Own.natArgs] at h
                              cases hrest : Own.natArgs vs' with
                              | none => simp [hrest] at h
                              | some ks' => simp only [hrest, Option.map_some, Option.some.injEq] at h; subst h; simp [ih hrest]
                            | str _ => simp [Own.natArgs] at h
                          | _ => simp [Own.natArgs] at h
                      have hlv := hnaLen hna
                      rcases values with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩
                      · simp at hlv
                      · simp at hlv
                      · cases v0 with
                        | lit l0 =>
                          cases l0 with
                          | nat n0 =>
                            cases v1 with
                            | lit l1 =>
                              cases l1 with
                              | nat n1 =>
                                simp only [Own.natArgs, Option.map_some, Option.some.injEq, List.cons.injEq,
                                  and_true] at hna
                                obtain ⟨rfl, rfl⟩ := hna
                                have hlenA := Own.evalArgs_length source.env hframeArgs
                                rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩
                                · simp at hlenA
                                · simp at hlenA
                                · exact ⟨_, a0, a1, n0, n1, rfl, rfl, hframeArgs⟩
                                · simp at hlenA
                              | str _ => simp [Own.natArgs] at hna
                            | _ => simp [Own.natArgs] at hna
                          | str _ => simp [Own.natArgs] at hna
                        | _ => simp [Own.natArgs] at hna
                      · simp at hlv
                    | natPred =>
                      rw [hopC] at hsem
                      rcases ns with _ | ⟨p, _ | ⟨_, _⟩⟩ <;> simp [Lam.Prim.sem, Src.PrimOp.eval2] at hsem
                    | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd
                    | natLand | natLor | natXor | natShl | natShr =>
                      rw [hopC] at hsem
                      rcases ns with _ | ⟨p, _ | ⟨q, _ | ⟨_, _⟩⟩⟩ <;>
                        simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
                  obtain ⟨c, a0, a1, p, q, hc, hargsEq, hvs2⟩ := hcmpOp
                  subst hargsEq
                  by_cases hnf : Rt.Proof.Fused (arrTablesOf P pairs) function x
                  · exact .inl ⟨fun h => absurd hnf h, trivial, valRepOk_of_nonArr_ctor0_valOk hneArr hvalOk⟩
                  · rcases cursorRaw_cmp_bools_or_fails (source := { source with rest := .bind x (.fir (.prim op [a0, a1])) :: rest })
                        before.frame.lookup pos before.frame.words before.frame.raws supply rfl hc hnf hvs2
                        memory context callers with ⟨t, e, hbools⟩ | hfail
                    · have hbools' : (Rt.Lower.tables (consumed P pairs)).bools = some (t, e) := hbools
                      have heffBool : (match (if b then (consumed P pairs).known.boolTrue else (consumed P pairs).known.boolFalse) with
                          | some c => Sem.Result.ofOption (Own.ctor0Of (ownTables (Rt.Lower.tables (consumed P pairs))) c)
                          | none => .stuck) = .ok (.ctor0 ci) := by
                        have hkCons : (consumed P pairs).known = F.known := hknownEq
                        have hctCons : (consumed P pairs).ctors = F.ctors := hctorsEq
                        rw [hkCons, hk]
                        simp [ownTables, Rt.Lower.tables, hctCons, Own.ctor0Of, hof, hfl, Sem.Result.ofOption]
                      have hcok0 : ValueCtorOk (Rt.Lower.tables (consumed P pairs)) (.ctor0 ci) :=
                        bool_ctor_compatible hbools' heffBool
                      have hcok : ValueCtorOk (arrTablesOf P pairs) (.ctor0 ci) :=
                        ⟨⟨by simpa [arrTablesOf_ctors, Rt.Lower.tables, consumed] using hcok0.1.table,
                          by simpa [Rt.Lower.isNatKey, arrTablesOf_known, Rt.Lower.tables, consumed] using hcok0.1.notNat,
                          hcok0.1.tag⟩, hcok0.2⟩
                      exact .inl ⟨fun _ => .inl hcok, trivial, valRepOk_of_nonArr_ctor0_valOk hneArr hvalOk⟩
                    · exact .inr (by rw [hinit]; exact hfail)
                · simp [Sem.Result.ofOption] at hresP
    rcases hvalCtorAndRep with ⟨hvalCtor, hvalBnd, hresRep⟩ | failed
    · have hstepRes :
          (∃ charge after, after.dsts = [] ∧
            Sem.Star (Lir.semStep (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll))
              { mem := memory, ctx := context, stack := target :: callers } charge
              { mem := memory, ctx := context, stack := after :: callers } ∧
            CursorRaw (arrRawTablesOf F P pairs) (consumed P pairs)
              (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
              { source with rest := rest, env := source.env.insert x value } after ∧
            FusedWords addresses
              (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
              (funcFirst bodies source.fn sourceFunction) (source.env.insert x value) after.env ∧
            RawWordsW ((arrLayoutOf F).varWidth source.fn) (source.env.insert x value) after.env ∧
            ∀ block, function.blocks[source.blk]? = some block →
              Rt.Proof.FusedDone (arrTablesOf P pairs) function block
                { source with rest := tail, env := source.env.insert x value }) ∨
          Sem.Fails (Lir.semStep (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll))
            { mem := memory, ctx := context, stack := target :: callers } := by
        by_cases hword : ∃ w wop, op = .word w wop
        · obtain ⟨w, wop, rfl⟩ := hword
          rcases CursorRaw.step_word_any (source := { source with rest := .bind x (.fir (.prim (.word w wop) args)) :: rest })
              before.frame.lookup pos before.frame.words before.frame.raws supply
              rfl real fullEffect hfitRes memory context callers with
            ⟨_, ⟨charge, after, afterRun, trace, hcurAfter, hWafter, hRafter⟩ | failed⟩
          · exact .inl ⟨charge, after, afterRun,
              by rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) afterRun]; exact trace,
              hcurAfter, hWafter, hRafter,
              arrConsumed_nonCmp_done before.frame.lookup before.frame.cursor head (by simpa [Own.immRhs] using hcons)
                (fun op' _ h => by cases h; rfl) (source.env.insert x value)⟩
          · exact .inr (by rw [hinit]; exact failed)
        · have hlen := arr_source_stage_len P (arrPtrEqSource config F P borrows pairs)
          have hpow : (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll).funcs[(arrTablesOf P pairs).natPow]? =
              some Rt.Procs.natPow := arrRaw_natPow hlen main ll
          have hgcd : (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll).funcs[(arrTablesOf P pairs).natGcd]? =
              some Rt.Procs.natGcd := arrRaw_natGcd hlen main ll
          have hcmpTagged : ∀ c, compareOf op = some c → (arrLayoutOf F).varWidth source.fn x = none := by
            intro c hc
            have hbool : Fir.Shape.isBoolPrim op = true := by
              cases op <;> simp [compareOf, Fir.Shape.isBoolPrim] at hc ⊢
            cases hvw : (arrLayoutOf F).varWidth source.fn x with
            | none => rfl
            | some sw =>
              exfalso
              obtain ⟨n, hvalNat, _⟩ := ValOk_of_den_natFit den hvalOk (hparts.varsOk sourceLookup hvw).2
              have hresP := result
              unfold Own.primResult at hresP
              cases hna : Own.natArgs values with
              | none => simp [hna] at hresP
              | some ns =>
                simp only [hna] at hresP
                cases hsem : op.sem ns with
                | none => simp [hsem] at hresP
                | some r =>
                  obtain ⟨b, rfl⟩ := Fir.Proof.Shape.boolPrim_sem_bool hbool hsem
                  simp only [hsem] at hresP
                  cases hk : (if b then F.known.boolTrue else F.known.boolFalse) with
                  | none => simp [hk] at hresP
                  | some kk =>
                    simp only [hk] at hresP
                    unfold Own.ctor0Of at hresP
                    cases hof : Fir.CtorInfo.ofKey F.ctors kk with
                    | none => simp [hof, Sem.Result.ofOption] at hresP
                    | some ci =>
                      simp only [hof] at hresP
                      split at hresP
                      · simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at hresP
                        rw [hvalNat] at hresP; cases hresP
                      · simp [Sem.Result.ofOption] at hresP
          have hnotW : ∀ w o, op ≠ .word w o := fun w o h => hword ⟨w, o, h⟩
          have hnotA : ∀ o, op ≠ .arr o := fun o h => by rw [h] at notArr; cases notArr
          rcases CursorRaw.step_prim_nonWord (source := { source with rest := .bind x (.fir (.prim op args)) :: rest })
              (arrTablesOf_boolsOk P pairs) hpow hgcd before.frame.lookup pos
              before.frame.words before.frame.raws supply rfl hnotW hnotA hcmpTagged real fullEffect
              hfitRes (fun hc sw n hvw hv => by
                obtain ⟨n', hn', hlt⟩ := ValOk_of_den_natLt den hvalOk
                  (ArrLayout.checkedVar_false (L := arrLayoutOf F) hc hvw)
                rw [hv] at hn'; cases hn'; exact hlt) memory context callers with
            ⟨_, ⟨charge, after, afterRun, trace, hcurAfter, hWafter, hRafter, hdone⟩ | failed⟩
          · refine .inl ⟨charge, after, afterRun,
              by rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) afterRun]; exact trace,
              hcurAfter, hWafter, hRafter, fun block hblk init cond a b hf hempty => ?_⟩
            have ht : tail = [] := hempty
            rw [ht] at hrem
            have hr : rest = [] := by
              simpa only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] using hrem.symm
            exact hdone block hblk init cond a b hf hr
          · exact .inr (by rw [hinit]; exact failed)
      rcases hstepRes with ⟨charge, after, afterRun, trace, hcurAfter, hWafter, hRafter, hfused⟩ | failed
      · have hbound' : Own.Plain.EnvBounded H.size (source.env.insert x value) := by
          intro z v hz
          by_cases hzx : z = x
          · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact hvalBnd
          · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact before.frame.bounded z v hz
        have hcompat' : ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) function)
            (source.env.insert x value) := by
          intro z v hz hnf
          by_cases hzx : z = x
          · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact hvalCtor hnf
          · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact before.frame.compatible z v hz hnf
        have frame : ArrFrameState F P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
            addresses H.size (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x value } after
            (arrUniqSetsOf F bodies borrows uniqs) :=
          ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound', hcompat'⟩
        have havailSub : ∀ z, z ≠ x →
            ((Ctx.immArgs Γ (Own.Plain.primImmArgs op args.length) args).setImmUniq x).avail z = true →
            Γ.avail z = true := fun z hne hz =>
          immArgs_avail_sub havail z (ctx_setImmUniq_avail_ne hne hz)
        have hshape' := arrShape_bind_update_sameHeap before.shape
          ⟨fs, href, hkNext, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩ hvalOk hresRep havailSub
        have huok' : ArrayUniq.UOk
            ((Ctx.immArgs Γ (Own.Plain.primImmArgs op args.length) args).setImmUniq x)
            (ArrayUniq.stepUniqBind uniqVars x (.prim op args) uniqs F.ctors) :=
          before.uok.bindStep hbindS (fun y hu hi => (before.owned.uniqOk y hu).1 hi)
        have activation : ArrActivation F P pairs
            (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses memory
            external (live ++ [x])
            ((Ctx.immArgs Γ (Own.Plain.primImmArgs op args.length) args).setImmUniq x) Δ
            (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex sourceJoins ownedJoins k
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x value } after
            borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
            (ArrayUniq.stepUniqBind uniqVars x (.prim op args) uniqs F.ctors)
            (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
          ⟨state, typed, continuation value, frame, hshape', bodyScope, afterRun, hfused,
            fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList,
            huok', before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
            before.projNotIn.of_bindStep (projOf_none_of_fresh before.owned fresh).1
              hbindS,
            before.slotsNonArr.of_rset_sub (fun s hs => by rw [rset_bindStep hbindS] at hs; exact hs)⟩
        have heap' : ArrHeapState P pairs H addresses memory external (owned' ++ slotVals)
            context base bump limit regionBytes slots lists :=
          ⟨by rw [← holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
            heap.extent⟩
        exact ArrResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
          (Own.Plain.PrivPreserved.refl)
          (HeapHistory.refl _ _) (LiveBack.refl H) ⟨memory, rfl, ArrKindsPreserved.refl H addresses memory⟩
          (by omega)
          (next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
            (ArrayUniq.stepUniqBind uniqVars x (.prim op args) uniqs F.ctors) (live ++ [x])
            ((Ctx.immArgs Γ (Own.Plain.primImmArgs op args.length) args).setImmUniq x) Δ
            (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
            sourceFunction function { source with rest := tail, env := source.env.insert x value }
            after memory context base bump limit regionBytes slots lists callers sourceLookup
            activation heap')
      · exact ArrResultAt.of_fails failed
    · exact ArrResultAt.of_fails failed

end ScalarSteps


end IxCC.Cfg.Rc.Proof.Array
