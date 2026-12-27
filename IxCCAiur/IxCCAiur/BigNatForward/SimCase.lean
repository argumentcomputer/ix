import IxCCAiur.BigNatForward.SimScope

/-! # `BigNatForward` Forward Simulation Shard: `SimCase` -/

set_option autoImplicit false
set_option linter.unusedTactic false

namespace IxCC.AiurBackend.BigNatForward

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId Var JoinId Arg Rhs Code Alt CtorInfo Env
  evalArgs lookupJ projVal boolVal evalRhs evalCall bindAll primResult natArgs)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes ValOk ValsOk EnvOk ArgOk ArgsOk ParamsOk
  PrimOk RhsOk CodeOk AltsOk OptOk Checked)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit natDigits moduleName qualified objName bytesName objQName bytesQName
   objTy bytesTy funName entryName jpFunName localName entryParamName ctorNameOf
   allDistinct objCtorNames mk natE erasedE bytesE strE pN pC callE vE litE letE seqE
   matchE addE subE assertion trapE wordE qualifyName qualifyTy qualifyExpr qualifyPat
   qualifyExprF qualifyPatF isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   AllLocalLt qualifyName_obj ctorEntry?_sound ctorEntry?_complete ctorNameOf_inj_of_nodup
   localName_inj entryParamName_inj qualifyName_funName qualifyName_jpFunName qualifyName_entryName
   qualifyName_u64_from_field qualifyName_u64_to_field qualifyName_u64_and qualifyName_u64_or
   qualifyName_u64_xor)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.World
open IxCC.AiurBackend.Backward
  (BytesRep VR VRs EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN EvalCapArgs
   firstPerKey_nil_find?)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
  (TCx Demand TState TLowerM TVarMap OffMap LoadedMap LoweredProgram
   dataToObjFnName objToDataFnName demandedHelpers u32OfFieldFn u64LitExpr
   lookupLoaded)
open IxCC.AiurBackend.TypedWorld
  (U32LibraryContracts isU32Word checkU8ByteTable u8ToFieldExpr u8FromFieldsExpr)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldBound64 isU32Val)
open IxCC.AiurBackend.TypedBackward
  (TVR TVRDataFields TVRs TVRDataNode TVRScrut TEnvRel NzRel LoadedRel
   DemandLe isNatCoreRep datasNatCoreReps
   typedLowerProgram_inv dummyEnc CoerceTargetOk coerceE_spec
   qualifyName_enumName qualifyName_dataName isCleanNoU32)
open IxCC.AiurBackend.InlineFuseProof
  (isEnumFreeCoreTy wellFormed_of_enumFreeCoreTy WorldProvidesFnTyped)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (u32CoreTy checkFnTyped worldProvidesFnTyped_of_checkFnTyped)
open IxCC.AiurBackend.TypedForward
  (WorldProvidesFnWellFormed u64CoreTy repCoreTy tyToCore tyToCore_aiurTyOf
   BytesRep_type_eq BytesRep.wellFormed EnumsMatchLowered
   HintTypesOk ByteCheckFwd u64WordOfNat isU64Val_u64WordOfNat
   mkF_add mkF_sub mkF_mul mkF_let_bind mkF_let_wild mkF_match_lit_hit mkF_match_lit_miss mkF_call
   evalFnN_check_u8_mk evalFnN_check_u16_mk evalFnN_check_u24_mk evalFnN_check_u56_mk
   evalFnN_sub_borrow_56_mk evalFnN_sub_borrow_u8_mk evalFnN_sub_borrow_u16_mk evalFnN_sub_borrow_u32_mk
   evalFnN_split_32_24_mk evalFnN_mul_56_mk
   evalFnN_divmod_56_mk evalFnN_divmod_u8_mk evalFnN_divmod_256_56_mk evalFnN_divmod_small_56_mk
   evalFnN_pow_56_loop_mk evalFnN_pow_56_mk evalFnN_gcd_56_mk evalFnN_shl_56_mk evalFnN_shr_56_mk
   U8U64FwdContracts TypedForwardWorld ValWithinLimit valDepth valDepth_lt_ctor
   evalExprN_to_rewriteExpr_clean map_qualifyExprF_fwd map_qualifyArmsF_fwd
   eval_constCmpExpr_fwd OffsFwdRel NamesBelow mem_of_lookup_eq_some_fwd
   valsOk_length_eq ctorNameOf_inj_of_keys find?_zip_localName_range
   VR_valWithinLimit VRs_valWithinLimit TVR_valWithinLimit)
open IxCC.AiurBackend.KernelPrimSpec
  (limbListEnum limbsVal CanonLimbs LRep RepLimbs RepLimbsC repLimbs_mono repLimbsC_mono
   lrep_mono repU64_iff_isU64Val u64Mk u64Mk_toNat u64_toNat_lt_base isU64Val_to_repU64)
open IxCC.AiurBackend.BigNatLower
  (limbsTy BigRep BigNatPlan FastRepEnv buildFastRepEnv BigCx BState BLowerM BVarMap BJEntry
   objEnumDeclWithBigNat klimbsSingleToObjFn klimbsToObjFn u64ToObjFn
   objToKlimbsFn objToFieldFn objToU32Fn objToU64Fn
   objNatBeqFn objNatBleFn objNatBltFn objLowU8Fn
   bigDataToObjFieldExpr bigObjToDataFieldExpr bigDataToObjFn bigObjToDataFn
   bigDemandedDataCoerceFns coerceBigE tArgBigRaw tArgBigE tPrimBigE
   preloadBigProj? tRhsBigE tCaseBigE tCodeBigE tAltsBigE tOptBigE
   tFunBigE tEntryBigE tEntryBigLimbE bigDataDecls
   lowerProgramWithBigNat lowerProgramWithBigNatPlanLimbEntry
   natToLimbs limbsToKlimbsExpr natToKlimbsExpr
   varBigRep retBigRep isSafeCoerceBig overflowFree noNarrowingCoerceBig forwardLowerable)
open IxCC.AiurBackend.BigNatWholeProof
  (ctorNameOf_ne_BN bigDataFieldRep bigDataFieldNeedsPtr paramBigReps bigFast
   BVR BVRs BTVR BTVRDataFields BTVRs
   BFlagsLe BStateLe BCodeStateLe objUnboxHelpersOf BigProgramState bigLowerProgram_inv
   isBigCoreRep bigAllowedPrim bigAllowedRhs codeBigOk altsBigOk optBigOk bigCoreProgram
   bigCoreProgram_checked bigCoreProgram_paramsNodup bigCoreProgram_natPinsDistinct
   bigCoreProgram_not_usesW32
   fastRepEnvOk fastPtrMatch
   fastRepEnvOk_dataCtorsNodup fastRepEnvOk_validData fastRepEnvOk_datasArr_some
   fastRepEnvOk_datasArr_some_inv fastRepEnvOk_dataField fastRepEnvOk_enumCtor
   fastRepEnvOk_datasNatCoreReps fastPtrMatch_isPtrData fastPtrMatch_dataField
   bBindVmPub bvmToTvmPub dataCtorIdxPub dataCtorIdxPub_sound
   isBigArgPub isObjArgPub isW64ArgPub isW64ArgPub_false_of_core
   BEnvRel BLoadedRel BCoerceTargetOk noObjBNVal noObjBNVals noObjBNHeap
   coerceBigE_spec tArgBigRaw_spec tArgBigE_spec tRhsBigE_spec tCodeBigE_spec tFunBigE_spec
   tEntryBigE_spec)


open Internal

section
variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
private theorem firstPerKey_acc_nodup_big :
    ∀ (acc xs : List (CtorKey × Lower.Expr)),
      (acc.map Prod.fst).Nodup →
      ((Lower.firstPerKey acc xs).map Prod.fst).Nodup
  | acc, [], hnd => by
    simp only [Lower.firstPerKey, List.map_reverse]
    exact List.nodup_reverse.mpr hnd
  | acc, (k, e) :: rest, hnd => by
    unfold Lower.firstPerKey
    by_cases hany : acc.any (·.1 == k) = true
    · simp only [hany, ↓reduceIte]
      exact firstPerKey_acc_nodup_big acc rest hnd
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      apply firstPerKey_acc_nodup_big
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hany ?_, hnd⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      exact List.any_eq_true.mpr ⟨p, hp, beq_self_eq_true _⟩


omit [Field F] [DecidableEq F] in
private theorem firstPerKey_nil_nodup_big (xs : List (CtorKey × Lower.Expr)) :
    ((Lower.firstPerKey [] xs).map Prod.fst).Nodup :=
  firstPerKey_acc_nodup_big [] xs List.nodup_nil


omit [Field F] [DecidableEq F] in
private theorem ctorNameOf_idx_inj_big {i1 i2 : Nat} {k1 k2 : CtorKey}
    (h : ctorNameOf i1 k1 = ctorNameOf i2 k2) : i1 = i2 := by
  have hL : (ctorNameOf i1 k1).toList = (ctorNameOf i2 k2).toList := congrArg String.toList h
  cases k1 <;> cases k2 <;> simp [ctorNameOf] at hL
  all_goals exact localName_inj (by unfold localName; rw [hL])


omit [Field F] [DecidableEq F] in
private theorem bFilterMapM_loop_pure_ok {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (acc : List β) (st : BState),
      List.filterMapM.loop (m := BLowerM) (fun x => pure (f x)) xs acc st =
        .ok (acc.reverse ++ xs.filterMap f, st)
  | [], acc, st => by simp [List.filterMapM.loop, pure, StateT.pure, Except.pure]
  | x :: xt, acc, st => by
    simp only [List.filterMapM.loop, List.filterMap_cons, bind, StateT.bind, Except.bind]
    cases f x with
    | none =>
      simp only [pure, StateT.pure, Except.pure]
      exact bFilterMapM_loop_pure_ok f xt acc st
    | some b =>
      simp only [pure, StateT.pure, Except.pure]
      simpa [pure, StateT.pure, List.reverse_cons, List.append_assoc] using
        bFilterMapM_loop_pure_ok f xt (b :: acc) st


omit [Field F] [DecidableEq F] in
private theorem bFilterMapM_pure_ok {α β : Type} (f : α → Option β) (xs : List α) (st : BState) :
    (xs.filterMapM (m := BLowerM) (fun x => pure (f x))) st = .ok (xs.filterMap f, st) := by
  simpa [List.filterMapM] using bFilterMapM_loop_pure_ok f xs [] st


private theorem selectArm_ctorFilterMap_big_fwd {P : Program} {world : World F} {h : Heap F}
    {typeName : String} {cKey : CtorKey} {idx : Nat} {entry : Lam.CtorInfo}
    {ws : List (SourceValue F)} {pFilter : CtorKey → Bool} {mkPats : Nat → List Lower.Pat}
    (hkeys : (P.ctors.map (·.key)).Nodup)
    (atIdx : P.ctors[idx]? = some entry)
    (keyEq : entry.key = cKey)
    (hwsLen : ws.length = entry.arity)
    (hmkPats : mkPats entry.arity = List.replicate entry.arity .wildcard)
    (hkeep : pFilter cKey = true) :
    ∀ (firsts : List (CtorKey × Lower.Expr)) (dflt : List (Lower.Pat × Lower.Expr)),
      (firsts.map Prod.fst).Nodup →
      let arms : List (Lower.Pat × Lower.Expr) := firsts.filterMap fun (k, body) =>
        if pFilter k then
          match Lower.ctorEntry? P k with
          | some (i, e) => some (.construct (.named typeName []) (ctorNameOf i e.key) (mkPats e.arity), body)
          | none => none
        else none
      match firsts.find? (·.1 == cKey) with
      | some (_, body) =>
        SourceSemantics.selectArm world [] h
          (.construct (qualifyName typeName) (ctorNameOf idx cKey) ws)
          ((arms ++ dflt).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some ([], qualifyExprF F body))
      | none =>
        SourceSemantics.selectArm world [] h
          (.construct (qualifyName typeName) (ctorNameOf idx cKey) ws)
          ((arms ++ dflt).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
        SourceSemantics.selectArm world [] h
          (.construct (qualifyName typeName) (ctorNameOf idx cKey) ws)
          (dflt.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
  intro firsts
  induction firsts with
  | nil => intro dflt _; rfl
  | cons hd tl ih =>
    intro dflt hnd
    rcases hd with ⟨k, body⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hk : k = cKey
    · subst hk
      have hce : Lower.ctorEntry? P k = some (idx, entry) :=
        keyEq ▸ ctorEntry?_complete hkeys atIdx
      simp only [List.find?_cons, beq_self_eq_true, List.filterMap_cons, hkeep, ↓reduceIte,
        hce, List.cons_append, List.map_cons, SourceSemantics.selectArm, bind, Except.bind]
      have hmp : world.matchPattern [] h
          (qualifyPatF F (.construct (.named typeName []) (ctorNameOf idx entry.key) (mkPats entry.arity)))
          (.construct (qualifyName typeName) (ctorNameOf idx k) ws) = .ok (some []) := by
        rw [hmkPats, keyEq]
        simp only [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, List.map_replicate,
          List.map_nil, World.matchPattern, matchPatternWith, constructorName,
          Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore, Instance.symbol,
          List.isEmpty_nil, List.length_replicate, hwsLen, bne_self_eq_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        rw [matchListWith_attach_eq_big]
        exact matchListWith_replicate_wild_big hwsLen
      rw [hmp]; rfl
    · have hkf : (k == cKey) = false := beq_false_of_ne hk
      simp only [List.find?_cons, hkf, List.filterMap_cons]
      have hih := ih dflt hnd.2
      by_cases hpk : pFilter k = true
      · simp only [hpk, ↓reduceIte]
        cases hce : Lower.ctorEntry? P k with
        | none => exact hih
        | some p =>
          rcases p with ⟨i', e'⟩
          obtain ⟨atIdx', keyEq'⟩ := ctorEntry?_sound hce
          have hneCtor : ctorNameOf i' e'.key ≠ ctorNameOf idx cKey := by
            intro heq
            have hiEq : i' = idx := ctorNameOf_idx_inj_big heq
            subst hiEq
            rw [atIdx, Option.some.injEq] at atIdx'
            subst atIdx'
            exact hk (keyEq'.symm.trans keyEq)
          have hmiss : world.matchPattern [] h
              (qualifyPatF F (.construct (.named typeName []) (ctorNameOf i' e'.key) (mkPats e'.arity)))
              (.construct (qualifyName typeName) (ctorNameOf idx cKey) ws) = .ok none := by
            simp [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
              bne_iff_ne.mpr hneCtor.symm, pure, Except.pure]
          simp only [List.cons_append, List.map_cons, SourceSemantics.selectArm, bind, Except.bind, hmiss]
          exact hih
      · simp only [hpk, Bool.false_eq_true, ↓reduceIte]
        exact hih


private theorem selectArm_objCtorArms_ctor_big_fwd {P : Program} {world : World F} {h : Heap F}
    {cKey : CtorKey} {idx : Nat} {entry : Lam.CtorInfo} {ps : List (SourceValue F)}
    (hkeys : (P.ctors.map (·.key)).Nodup)
    (atIdx : P.ctors[idx]? = some entry)
    (keyEq : entry.key = cKey)
    (hpsLen : ps.length = entry.arity) :
    ∀ (firsts : List (CtorKey × Lower.Expr)) (tail : List (Lower.Pat × Lower.Expr)),
      (firsts.map Prod.fst).Nodup →
      match firsts.find? (·.1 == cKey) with
      | some (_, body) =>
        SourceSemantics.selectArm world [] h
          (.construct objQName (ctorNameOf idx cKey) ps)
          ((Lower.ctorArms ⟨P⟩ firsts ++ tail).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some ([], qualifyExprF F body))
      | none =>
        SourceSemantics.selectArm world [] h
          (.construct objQName (ctorNameOf idx cKey) ps)
          ((Lower.ctorArms ⟨P⟩ firsts ++ tail).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
        SourceSemantics.selectArm world [] h
          (.construct objQName (ctorNameOf idx cKey) ps)
          (tail.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
  intro firsts
  induction firsts with
  | nil => intro tail _; rfl
  | cons hd tl ih =>
    intro tail hnd
    rcases hd with ⟨k, body⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hk : k = cKey
    · subst hk
      have hce : (Lower.Cx.mk P).ctorEntry? k = some (idx, entry) :=
        keyEq ▸ ctorEntry?_complete hkeys atIdx
      simp only [List.find?_cons, beq_self_eq_true, Lower.ctorArms, hce, List.cons_append,
        List.map_cons, SourceSemantics.selectArm, bind, Except.bind]
      have hmp : world.matchPattern [] h
          (qualifyPatF F (pC (ctorNameOf idx entry.key) (List.replicate entry.arity .wildcard)))
          (.construct objQName (ctorNameOf idx k) ps) = .ok (some []) := by
        rw [keyEq]
        simp only [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
          List.map_replicate, List.map_nil, World.matchPattern, matchPatternWith, constructorName,
          Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore, Instance.symbol,
          List.isEmpty_nil, List.length_replicate, hpsLen, bne_self_eq_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        rw [matchListWith_attach_eq_big]
        exact matchListWith_replicate_wild_big hpsLen
      rw [hmp]; rfl
    · have hkf : (k == cKey) = false := beq_false_of_ne hk
      simp only [List.find?_cons, hkf, Lower.ctorArms]
      have hih := ih tail hnd.2
      cases hce : (Lower.Cx.mk P).ctorEntry? k with
      | none => exact hih
      | some p =>
        rcases p with ⟨i', e'⟩
        obtain ⟨atIdx', keyEq'⟩ := ctorEntry?_sound hce
        have hneCtor : ctorNameOf i' e'.key ≠ ctorNameOf idx cKey := by
          intro heq
          have hiEq : i' = idx := ctorNameOf_idx_inj_big heq
          subst hiEq
          rw [atIdx, Option.some.injEq] at atIdx'
          subst atIdx'
          exact hk (keyEq'.symm.trans keyEq)
        have hmiss : world.matchPattern [] h
            (qualifyPatF F (pC (ctorNameOf i' e'.key) (List.replicate e'.arity .wildcard)))
            (.construct objQName (ctorNameOf idx cKey) ps) = .ok none := by
          simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
            bne_iff_ne.mpr hneCtor.symm, pure, Except.pure]
        simp only [List.cons_append, List.map_cons, SourceSemantics.selectArm, bind, Except.bind, hmiss]
        exact hih


private theorem selectArm_objCtorArms_nat_big_fwd {P : Program} {world : World F} {h : Heap F}
    {n : Nat} :
    ∀ (firsts : List (CtorKey × Lower.Expr)) (tail : List (Lower.Pat × Lower.Expr)),
      SourceSemantics.selectArm world [] h
        (.construct objQName "N" [.field (n : F)])
        ((Lower.ctorArms ⟨P⟩ firsts ++ tail).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
      SourceSemantics.selectArm world [] h
        (.construct objQName "N" [.field (n : F)])
        (tail.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
  intro firsts
  induction firsts with
  | nil => intro tail; rfl
  | cons hd tl ih =>
    intro tail
    rcases hd with ⟨k, body⟩
    simp only [Lower.ctorArms]
    cases hce : (Lower.Cx.mk P).ctorEntry? k with
    | none => exact ih tail
    | some p =>
      rcases p with ⟨i', e'⟩
      have hne := Lower.ctorNameOf_ne_N i' e'.key
      have hmiss : world.matchPattern [] h
          (qualifyPatF F (pC (ctorNameOf i' e'.key) (List.replicate e'.arity .wildcard)))
          (.construct objQName "N" [.field (n : F)]) = .ok none := by
        simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
          World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
          bne_iff_ne.mpr hne.symm, pure, Except.pure]
      simp only [List.cons_append, List.map_cons, SourceSemantics.selectArm, bind, Except.bind, hmiss]
      exact ih tail


private theorem selectArm_objCtorArms_bigNat_fwd {P : Program} {world : World F} {h : Heap F}
    {p : SourceValue F} :
    ∀ (firsts : List (CtorKey × Lower.Expr)) (tail : List (Lower.Pat × Lower.Expr)),
      SourceSemantics.selectArm world [] h
        (.construct objQName "BN" [p])
        ((Lower.ctorArms ⟨P⟩ firsts ++ tail).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
      SourceSemantics.selectArm world [] h
        (.construct objQName "BN" [p])
        (tail.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
  intro firsts
  induction firsts with
  | nil => intro tail; rfl
  | cons hd tl ih =>
    intro tail
    rcases hd with ⟨k, body⟩
    simp only [Lower.ctorArms]
    cases hce : (Lower.Cx.mk P).ctorEntry? k with
    | none => exact ih tail
    | some q =>
      rcases q with ⟨i', e'⟩
      have hne := ctorNameOf_ne_BN i' e'.key
      have hmiss : world.matchPattern [] h
          (qualifyPatF F (pC (ctorNameOf i' e'.key) (List.replicate e'.arity .wildcard)))
          (.construct objQName "BN" [p]) = .ok none := by
        simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
          World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
          bne_iff_ne.mpr hne.symm, pure, Except.pure]
      simp only [List.cons_append, List.map_cons, SourceSemantics.selectArm, bind, Except.bind, hmiss]
      exact ih tail


/-- **Constructive Forward Simulation of `BigNatLower.tCaseBigE`** across all `BigNat` and
core scrutinee representations (`.bigNat`, `.base (.nat _ | .w8 | .w16 | .enum _ | .data _ | .obj)`),
including `Obj::BN` dynamic dispatch and `KernelPrim::klimbs_is_zero` branching. -/
theorem eval_tCaseBigE_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fc : FieldCompatible64 F)
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {locals : Environment F Nat} {h : Heap F}
    {nx : String} {rx retR : BigRep}
    {altExprs : List (CtorKey × Lower.Expr)} {dExpr : Option Lower.Expr}
    {e selectedE : Lower.Expr} {st st' : BState}
    {vScrut vOut : Fir.Val} {wScrut : SourceValue F} {scrutKey : CtorKey} {scrutFs : List Fir.Val}
    (hrxCore : isBigCoreRep rx = true)
    (hloc : locals.find? (·.1 == nx) = some (nx, wScrut))
    (hscrut : BigNatWholeProof.BTVRScrut P cert plan (bigFast P cert) h rx vScrut wScrut)
    (hasCtor : vScrut.asCtor P.known = some (scrutKey, scrutFs))
    (hcase : tCaseBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      nx rx retR altExprs dExpr st = .ok (e, st'))
    (hBLe : BStateLe st' bps.stFinal)
    (hSel : (altExprs.find? (·.1 == scrutKey) = some (scrutKey, selectedE)) ∨
            (altExprs.find? (·.1 == scrutKey) = none ∧ dExpr = some selectedE))
    (hBranch : ∀ (extra : Environment F Nat) (h1 : Heap F),
      Heap.Extends h h1 →
      (bps.stFinal.needBigNat = false → h1 = h) →
      (∀ p ∈ extra, ∃ k, st.base.nextLocal ≤ k ∧ p.1 = localName k) →
      ∃ dBody wOut h', Heap.Extends h1 h' ∧
        EvalExprN world dBody [] (extra ++ locals) (qualifyExprF F selectedE) h1 wOut h' ∧
        BTVR P cert plan (bigFast P cert) h' retR vOut wOut ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal wOut = true)) :
    ∃ d wOut h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h wOut h' ∧
      BTVR P cert plan (bigFast P cert) h' retR vOut wOut ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal wOut = true) := by
  let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  let firsts : List (CtorKey × Lower.Expr) := Lower.firstPerKey [] altExprs
  have hfirstFind : firsts.find? (·.1 == scrutKey) = altExprs.find? (·.1 == scrutKey) :=
    firstPerKey_nil_find? altExprs scrutKey
  have hfirstNd : (firsts.map Prod.fst).Nodup := firstPerKey_nil_nodup_big altExprs
  have hPickEq : ∀ (fb : Lower.Expr),
      (dExpr = some selectedE → fb = selectedE) →
      ((firsts.find? (·.1 == scrutKey)).map (·.2)).getD fb = selectedE := by
    intro fb hfb
    rw [hfirstFind]
    rcases hSel with hfound | ⟨hnone, hdSome⟩
    · rw [hfound]; rfl
    · rw [hnone, hfb hdSome]; rfl
  have hPickLe : ∀ {fTrap : BigCx → BigRep → String → BLowerM Lower.Expr}
      (hfTrap : ∀ c0 r0 m0 s0 res s1, fTrap c0 r0 m0 s0 = .ok (res, s1) → BStateLe s0 s1)
      (fb : Lower.Expr) (ok : Option CtorKey) (s0 : BState) (res : Lower.Expr) (s1 : BState),
      (match ok with
       | some k => (pure (((firsts.find? (fun (p : CtorKey × Lower.Expr) => p.1 == k)).map (fun (p : CtorKey × Lower.Expr) => p.2)).getD fb) : BLowerM Lower.Expr)
       | none => fTrap cx retR "unpinned Nat literal under case") s0 = .ok (res, s1) →
      BStateLe s0 s1 := by
    intro fTrap hfTrap fb ok s0 res s1 h0
    cases ok with
    | some k =>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
      rw [h0.2]; exact BStateLe.refl _
    | none => exact hfTrap _ _ _ _ _ _ h0
  unfold tCaseBigE at hcase
  let mkCaseBody
      (fL : ∀ {α : Type}, Except String α → BLowerM α)
      (fF : BLowerM String)
      (fMBig : BLowerM Unit)
      (fM : (Demand → Demand) → BLowerM Unit)
      (fTrap : BigCx → BigRep → String → BLowerM Lower.Expr)
      (fb : Lower.Expr) : BLowerM Lower.Expr := do
    let pick (ok : Option CtorKey) : BLowerM Lower.Expr := do
      match ok with
      | some k => return ((firsts.find? (fun (p : CtorKey × Lower.Expr) => p.1 == k)).map (fun (p : CtorKey × Lower.Expr) => p.2)).getD fb
      | none => fTrap cx retR "unpinned Nat literal under case"
    match rx with
    | .bigNat =>
      fMBig
      let zBody ← pick cx.base.P.known.natZero
      let sBody ← pick cx.base.P.known.natSucc
      return matchE (callE "KernelPrim::klimbs_is_zero" [vE nx])
        [(.literal 0, sBody), (.wildcard, zBody)]
    | .base (.nat _) | .base .w8 | .base .w16 =>
      let zBody ← pick cx.base.P.known.natZero
      let sBody ← pick cx.base.P.known.natSucc
      return matchE (vE nx) [(.literal 0, zBody), (.wildcard, sBody)]
    | .base (.enum ind) =>
      let some ks := cx.base.cert.enum? ind | fL (throw s!"case: unknown enum {ind}")
      let arms ← firsts.filterMapM (m := BLowerM) fun ((k, body) : CtorKey × Lower.Expr) => do
        if ks.contains k then
          match cx.fast.ctorEntry? cx.base.P k with
          | some (idx, entry) =>
            return some (.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body)
          | none => return none
        else return none
      let dfltArm : List (Lower.Pat × Lower.Expr) := match dExpr with | some e => [(.wildcard, e)] | none => []
      let allArms := arms ++ dfltArm
      if allArms.isEmpty then fTrap cx retR "empty enum case"
      else return matchE (vE nx) allArms
    | .base (.data did) =>
      let some D := cx.fast.datasArr[did]? | fL (throw s!"case: unknown data {did}")
      let arms ← firsts.filterMapM (m := BLowerM) fun ((k, body) : CtorKey × Lower.Expr) => do
        if D.ctors.any (·.1 == k) then
          match cx.fast.ctorEntry? cx.base.P k with
          | some (idx, entry) =>
            return some (.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
              (List.replicate entry.arity .wildcard), body)
          | none => return none
        else return none
      let dfltArm : List (Lower.Pat × Lower.Expr) := match dExpr with | some e => [(.wildcard, e)] | none => []
      let allArms := arms ++ dfltArm
      if allArms.isEmpty then fTrap cx retR "empty data case"
      else return matchE (vE nx) allArms
    | .base .obj =>
      fM fun dm => { dm with needObj := true }
      let arms := Lower.ctorArms ⟨cx.base.P⟩ firsts
      let erasedArm : Lower.Pat × Lower.Expr := (pC "E" [], ← fTrap cx retR "case on an erased value")
      let strArm : Lower.Pat × Lower.Expr := (pC "S" [.wildcard], ← fTrap cx retR "case on a string literal")
      let dfltArm : List (Lower.Pat × Lower.Expr) := match dExpr with | some e => [(.wildcard, e)] | none => []
      if TypedLower.skipObjNatArm cx.base.P firsts then
        return matchE (vE nx) (arms ++ [erasedArm, strArm] ++ dfltArm)
      else do
        fMBig
        let q ← fF
        let qbn ← fF
        let zBody ← pick cx.base.P.known.natZero
        let sBody ← pick cx.base.P.known.natSucc
        let natArm : Lower.Pat × Lower.Expr :=
          (pN (.bind q), matchE (vE q) [(.literal 0, zBody), (.wildcard, sBody)])
        let bigNatArm : Lower.Pat × Lower.Expr :=
          (pC "BN" [.bind qbn],
            matchE (callE "KernelPrim::klimbs_is_zero" [vE qbn])
              [(.literal 0, sBody), (.wildcard, zBody)])
        return matchE (vE nx) (arms ++ [natArm, bigNatArm, erasedArm, strArm] ++ dfltArm)
    | .base .irr => fTrap cx retR "case on erased value"
    | .base .w32 =>
      let zBody ← pick cx.base.P.known.natZero
      let sBody ← pick cx.base.P.known.natSucc
      return matchE (callE "UInt32::compact_field" [callE "UInt32::compact" [vE nx]])
        [(.literal 0, zBody), (.wildcard, sBody)]
    | .base .w64 =>
      fM fun d => { d with needU64Bitwise := true }
      let zBody ← pick cx.base.P.known.natZero
      let sBody ← pick cx.base.P.known.natSucc
      return matchE (callE "UInt64::is_zero" [vE nx]) [(.literal 1, zBody), (.wildcard, sBody)]
  have hgo : ∀ (fL : ∀ {α : Type}, Except String α → BLowerM α) (fF : BLowerM String)
      (fMBig : BLowerM Unit) (fM : (Demand → Demand) → BLowerM Unit)
      (fTrap : BigCx → BigRep → String → BLowerM Lower.Expr),
      (do
        let fb ← match dExpr with | some e => pure e | none => fTrap cx retR "no alternative"
        mkCaseBody fL fF fMBig fM fTrap fb) st = .ok (e, st') →
      (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ s, fF s = .ok (localName s.base.nextLocal, { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })) →
      (∀ s, fMBig s = .ok ((), { s with needBigNat := true, base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
      (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
      (∀ c0 r0 m0 s0 res s1, fTrap c0 r0 m0 s0 = .ok (res, s1) → BStateLe s0 s1) →
      ∃ d wOut h', Heap.Extends h h' ∧
        EvalExprN world d [] locals (qualifyExprF F e) h wOut h' ∧
        BTVR P cert plan (bigFast P cert) h' retR vOut wOut ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal wOut = true) := by
    intro fL fF fMBig fM fTrap h0 hfL hfF hfMBig hfM hfTrap
    have hFbStep : ∃ fb sFb,
        (match dExpr with | some e => (pure e : BLowerM Lower.Expr) | none => fTrap cx retR "no alternative") st = .ok (fb, sFb) ∧
        mkCaseBody fL fF fMBig fM fTrap fb sFb = .ok (e, st') := by
      cases dExpr with
      | some eD =>
        simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind] at h0
        exact ⟨eD, st, rfl, h0⟩
      | none =>
        change (fTrap cx retR "no alternative" >>= mkCaseBody fL fF fMBig fM fTrap) st = .ok (e, st') at h0
        exact bBind_ok_inv h0
    obtain ⟨fb, sFb, hFb, hBody0⟩ := hFbStep
    clear h0
    dsimp only [mkCaseBody] at hBody0
    have hfbEq : dExpr = some selectedE → fb = selectedE := by
      intro hdSome; rw [hdSome] at hFb
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hFb
      exact hFb.1.symm
    have hsFbLe : BStateLe st sFb := by
      cases dExpr with
      | some _ =>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hFb
        rw [hFb.2]; exact BStateLe.refl _
      | none => exact hfTrap _ _ _ _ _ _ hFb
    have hFieldNatCase : ∀ (n : Nat) (hnLim : n < natLimit) (hvEq : vScrut = .lit (.nat n)) (hwEq : wScrut = .field (n : F))
        (hBody : ((match cx.base.P.known.natZero with
            | some k => (pure (((firsts.find? (fun (p : CtorKey × Lower.Expr) => p.1 == k)).map (fun (p : CtorKey × Lower.Expr) => p.2)).getD fb) : BLowerM Lower.Expr)
            | none => fTrap cx retR "unpinned Nat literal under case") >>= fun zBody =>
          (match cx.base.P.known.natSucc with
            | some k => (pure (((firsts.find? (fun (p : CtorKey × Lower.Expr) => p.1 == k)).map (fun (p : CtorKey × Lower.Expr) => p.2)).getD fb) : BLowerM Lower.Expr)
            | none => fTrap cx retR "unpinned Nat literal under case") >>= fun sBody =>
          (pure (matchE (vE nx) [(.literal 0, zBody), (.wildcard, sBody)]) : BLowerM Lower.Expr)) sFb = .ok (e, st')),
        ∃ d wOut h', Heap.Extends h h' ∧
          EvalExprN world d [] locals (qualifyExprF F e) h wOut h' ∧
          BTVR P cert plan (bigFast P cert) h' retR vOut wOut ∧
          (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal wOut = true) := by
      intro n hnLim hvEq hwEq hBody
      subst hvEq; subst hwEq
      obtain ⟨zBody, s1, hz, hBody1⟩ := bBind_ok_inv hBody
      obtain ⟨sBody, s2, hs, hret⟩ := bBind_ok_inv hBody1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
      obtain ⟨rfl, rfl⟩ := hret
      have hqual : qualifyExprF F (matchE (vE nx) [(.literal 0, zBody), (.wildcard, sBody)]) =
          .matchValue (.var nx) [(.literal (0 : F), qualifyExprF F zBody), (.wildcard, qualifyExprF F sBody)] := by
        simp [matchE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Nat.cast_zero]
      obtain ⟨dBody, wOut, h', ext', evB, hbtvrOut, hnbOut⟩ :=
        hBranch [] h (Heap.Extends.refl h) (fun _ => rfl) (fun _ hp => by cases hp)
      rw [hqual]
      cases n with
      | zero =>
        simp only [Fir.Val.asCtor] at hasCtor
        cases hkz : P.known.natZero with
        | none => simp [hkz] at hasCtor
        | some kz =>
          simp only [hkz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
          obtain ⟨rfl, rfl⟩ := hasCtor
          simp only [cx, hkz, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hz
          obtain ⟨rfl, _⟩ := hz
          rw [hPickEq fb hfbEq]
          exact ⟨dBody, wOut, h', ext',
            mkF_match_lit_hit (by simpa using EvalExprN.var (world := world) (d := dBody) (types := []) hloc) evB,
            hbtvrOut, hnbOut⟩
      | succ m =>
        have hneF : ((m + 1 : Nat) : F) ≠ (0 : F) := fc.ne_zero_of_pos56 (Nat.succ_pos m) hnLim
        simp only [Fir.Val.asCtor] at hasCtor
        cases hks : P.known.natSucc with
        | none => simp [hks] at hasCtor
        | some ks =>
          simp only [hks, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
          obtain ⟨rfl, rfl⟩ := hasCtor
          simp only [cx, hks, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, _⟩ := hs
          rw [hPickEq fb hfbEq]
          exact ⟨dBody, wOut, h', ext', mkF_match_lit_miss hneF (.var hloc) evB, hbtvrOut, hnbOut⟩
    cases rx with
    | bigNat =>
      dsimp only at hBody0
      cases hscrut with
      | @bigNat n _ hlimX =>
        obtain ⟨_, s1, hm1, hBody1⟩ := bBind_ok_inv hBody0
        rw [hfMBig] at hm1; cases hm1
        obtain ⟨zBody, s2, hz, hBody2⟩ := bBind_ok_inv hBody1
        obtain ⟨sBody, s3, hs, hret⟩ := bBind_ok_inv hBody2
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
        obtain ⟨rfl, rfl⟩ := hret
        have hle12 : BStateLe _ s2 := hPickLe hfTrap fb _ _ _ _ hz
        have hle23 : BStateLe s2 s3 := hPickLe hfTrap fb _ _ _ _ hs
        have hbnF : bps.stFinal.needBigNat = true := ((hle12.trans hle23).trans hBLe).flags.needBigNat rfl
        have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbnF
        obtain ⟨dIz, h1, ext1, evIz⟩ := (fw.kprim (Or.inr (Or.inr ht64))).klimbs_is_zero_mk n wScrut h hlimX
        have hqIz : qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" := rfl
        have evScrut : EvalExprN world (dIz + 1) [] locals
            (qualifyExprF F (callE "KernelPrim::klimbs_is_zero" [vE nx])) h
            (.field (if n = 0 then (1 : F) else (0 : F))) h1 := by
          simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hqIz,
            Option.map_some, List.map_cons, List.map_nil]
          exact mkF_call' evIz (.cons (.var hloc) .nil) (Nat.lt_succ_self _)
        obtain ⟨dBody, wOut, h', ext2, evB, hbtvrOut, hnbOut⟩ :=
          hBranch [] h1 ext1 (fun hF => absurd hbnF (by rw [hF]; decide)) (fun _ hp => by cases hp)
        have hqual : qualifyExprF F (matchE (callE "KernelPrim::klimbs_is_zero" [vE nx]) [(.literal 0, sBody), (.wildcard, zBody)]) =
            .matchValue (qualifyExprF F (callE "KernelPrim::klimbs_is_zero" [vE nx]))
              [(.literal (0 : F), qualifyExprF F sBody), (.wildcard, qualifyExprF F zBody)] := by
          simp [matchE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Nat.cast_zero]
        rw [hqual]
        cases n with
        | zero =>
          simp only [Fir.Val.asCtor] at hasCtor
          cases hkz : P.known.natZero with
          | none => simp [hkz] at hasCtor
          | some kz =>
            simp only [hkz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
            obtain ⟨rfl, rfl⟩ := hasCtor
            simp only [cx, hkz, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hz
            obtain ⟨rfl, _⟩ := hz
            rw [hPickEq fb hfbEq]
            have evScrut1 : EvalExprN world (dIz + 1) [] locals
                (qualifyExprF F (callE "KernelPrim::klimbs_is_zero" [vE nx])) h (.field (1 : F)) h1 := by
              simpa using evScrut
            exact ⟨max (dIz + 1) dBody, wOut, h', ext1.trans ext2,
              mkF_match_lit_miss one_ne_zero (evScrut1.mono (Nat.le_max_left _ _)) (evB.mono (Nat.le_max_right _ _)),
              hbtvrOut, hnbOut⟩
        | succ m =>
          simp only [Fir.Val.asCtor] at hasCtor
          cases hks : P.known.natSucc with
          | none => simp [hks] at hasCtor
          | some ks =>
            simp only [hks, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
            obtain ⟨rfl, rfl⟩ := hasCtor
            simp only [cx, hks, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, _⟩ := hs
            rw [hPickEq fb hfbEq]
            have evScrut0 : EvalExprN world (dIz + 1) [] locals
                (qualifyExprF F (callE "KernelPrim::klimbs_is_zero" [vE nx])) h (.field (0 : F)) h1 := by
              simpa using evScrut
            exact ⟨max (dIz + 1) dBody, wOut, h', ext1.trans ext2,
              mkF_match_lit_hit (evScrut0.mono (Nat.le_max_left _ _)) (evB.mono (Nat.le_max_right _ _)),
              hbtvrOut, hnbOut⟩
    | base rb =>
      cases rb with
      | nat b =>
        dsimp only at hBody0
        cases hscrut with
        | nat hmin => exact hFieldNatCase _ (Nat.lt_min.mp hmin).2 rfl rfl hBody0
      | w8 =>
        dsimp only at hBody0
        cases hscrut with
        | w8 h256 => exact hFieldNatCase _ (lt_trans h256 (by unfold natLimit; omega)) rfl rfl hBody0
      | w16 =>
        dsimp only at hBody0
        cases hscrut with
        | w16 h65 => exact hFieldNatCase _ (lt_trans h65 (by unfold natLimit; omega)) rfl rfl hBody0
      | w32 | w64 => simp [isBigCoreRep, isNatCoreRep] at hrxCore
      | irr => cases hscrut; simp [Fir.Val.asCtor] at hasCtor
      | «enum» ind =>
        dsimp only at hBody0
        cases hscrut with
        | enumVal henum hmem atIdx keyEq harity =>
          rename_i ks cInfo idx entry
          simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasCtor
          obtain ⟨rfl, rfl⟩ := hasCtor
          simp only [cx, henum] at hBody0
          let fArm : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
            if ks.contains k then
              match Lower.ctorEntry? P k with
              | some (i, en) => some (Aiur.Generic.Pattern.construct (Aiur.Generic.Ty.named (enumName ind) []) (ctorNameOf i en.key) [], body)
              | none => none
            else none
          have hfm := bFilterMapM_pure_ok fArm firsts sFb
          obtain ⟨arms, s1, harms, hBody1⟩ := bBind_ok_inv hBody0
          have harmsEq : arms = firsts.filterMap fArm ∧ s1 = sFb := by
            have hstepEq : (fun (p : CtorKey × Lower.Expr) =>
                if ks.contains p.1 then
                  match (bigFast P cert).ctorEntry? P p.1 with
                  | some (i, en) => (pure (some (Aiur.Generic.Pattern.construct (Aiur.Generic.Ty.named (enumName ind) []) (ctorNameOf i en.key) [], p.2)) : BLowerM _)
                  | none => pure none
                else pure none) = (fun p => (pure (fArm p) : BLowerM _)) := by
              funext ⟨k, body⟩
              dsimp only [fArm]
              by_cases hk : ks.contains k = true
              · simp only [hk, ↓reduceIte, fastRepEnvOk_enumCtor dom.fastOk henum (List.contains_iff_mem.mp hk)]
                cases Lower.ctorEntry? P k <;> rfl
              · have hnm : k ∉ ks := fun hm => hk (List.contains_iff_mem.mpr hm)
                simp [hnm]
            rw [hstepEq, hfm, Except.ok.injEq, Prod.mk.injEq] at harms
            exact ⟨harms.1.symm, harms.2.symm⟩
          obtain ⟨rfl, rfl⟩ := harmsEq
          let dfltArm : List (Lower.Pat × Lower.Expr) := match dExpr with | some e => [(.wildcard, e)] | none => []
          have hNonEmpty : (firsts.filterMap fArm ++ dfltArm).isEmpty = false := by
            rcases hSel with hfound | ⟨_, hdSome⟩
            · rw [← hfirstFind] at hfound
              have hmemF : (cInfo.key, selectedE) ∈ firsts := List.mem_of_find?_eq_some hfound
              have hce : Lower.ctorEntry? P cInfo.key = some (idx, entry) := keyEq ▸ ctorEntry?_complete bps.keysNd atIdx
              have hmemArm : (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], selectedE) ∈
                  firsts.filterMap fArm :=
                List.mem_filterMap.mpr ⟨(cInfo.key, selectedE), hmemF, by simp [fArm, hmem, hce]⟩
              cases hlist : firsts.filterMap fArm ++ dfltArm with
              | nil =>
                have : _ ∈ ([] : List _) := hlist ▸ List.mem_append_left _ hmemArm
                cases this
              | cons _ _ => rfl
            · simp [dfltArm, hdSome]
          simp only [dfltArm] at hNonEmpty
          simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at hBody1
          obtain ⟨rfl, rfl⟩ := hBody1
          have hsel := selectArm_ctorFilterMap_big_fwd (world := world) (h := h) (typeName := enumName ind)
            (ws := []) (pFilter := fun k => ks.contains k) (mkPats := fun _ => [])
            bps.keysNd atIdx keyEq harity.symm (by simp [harity]) (List.contains_iff_mem.mpr hmem) firsts dfltArm hfirstNd
          have hsel' : SourceSemantics.selectArm world [] h
              (.construct (enumQName ind) (ctorNameOf idx cInfo.key) [])
              ((firsts.filterMap fArm ++ dfltArm).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
              .ok (some ([], qualifyExprF F selectedE)) := by
            rw [qualifyName_enumName] at hsel
            rw [hfirstFind] at hsel
            rcases hSel with hfound | ⟨hnone, hdSome⟩
            · rw [hfound] at hsel; exact hsel
            · rw [hnone] at hsel; rw [hsel]
              simp [dfltArm, hdSome, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, bind, Except.bind, pure, Except.pure]
          obtain ⟨dBody, wOut, h', ext', evB, hbtvrOut, hnbOut⟩ :=
            hBranch [] h (Heap.Extends.refl h) (fun _ => rfl) (fun _ hp => by cases hp)
          refine ⟨dBody, wOut, h', ext', ?_, hbtvrOut, hnbOut⟩
          simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          refine .matchValue (.var hloc) ?_ evB
          rw [TypedForward.map_qualifyArmsF_fwd]; exact hsel'
      | data did =>
        dsimp only at hBody0
        obtain ⟨ci, D, cInfo, fl, idx, entry, fs, ws, hD, hci, atIdx, keyEq, harFs, hflLen, hfields, rfl, rfl⟩ := hscrut
        simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasCtor
        obtain ⟨rfl, rfl⟩ := hasCtor
        have hwsLen : ws.length = entry.arity := by have := BigNatWholeProof.BTVRDataFields.length_eq hfields; omega
        have hkeep : D.ctors.any (·.1 == cInfo.key) = true :=
          List.any_eq_true.mpr ⟨(cInfo.key, fl), List.mem_of_getElem? hci, beq_self_eq_true _⟩
        cases hDarr : (bigFast P cert).datasArr[did]? with
        | none =>
          simp only [cx, hDarr] at hBody0
          exact False.elim (bLift_err_elim hBody0 hfL)
        | some D' =>
          obtain ⟨D0, hD0, hDctors⟩ := fastRepEnvOk_datasArr_some_inv dom.fastOk hDarr
          rw [hD, Option.some.injEq] at hD0; subst hD0
          simp only [cx, hDarr] at hBody0
          let fArm : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
            if D.ctors.any (·.1 == k) then
              match Lower.ctorEntry? P k with
              | some (i, en) => some (.construct (.named (dataName did) []) (ctorNameOf i en.key)
                  (List.replicate en.arity .wildcard), body)
              | none => none
            else none
          have hfm := bFilterMapM_pure_ok fArm firsts sFb
          obtain ⟨arms, s1, harms, hBody1⟩ := bBind_ok_inv hBody0
          have harmsEq : arms = firsts.filterMap fArm ∧ s1 = sFb := by
            have hstepEq : (fun (p : CtorKey × Lower.Expr) =>
                if D'.ctors.any (·.1 == p.1) then
                  match (bigFast P cert).ctorEntry? P p.1 with
                  | some (i, en) => (pure (some (.construct (.named (dataName did) []) (ctorNameOf i en.key)
                      (List.replicate en.arity .wildcard), p.2)) : BLowerM _)
                  | none => pure none
                else pure none) = (fun p => (pure (fArm p) : BLowerM _)) := by
              funext ⟨k, body⟩
              dsimp only [fArm]
              rw [hDctors]
              by_cases hk : D.ctors.any (·.1 == k) = true
              · obtain ⟨⟨k0, fl0⟩, hmem0, heq0⟩ := List.any_eq_true.mp hk
                simp only [beq_iff_eq] at heq0; subst heq0
                simp only [hk, ↓reduceIte, (fastRepEnvOk_dataField dom.fastOk hD hmem0).1]
                cases Lower.ctorEntry? P k0 <;> rfl
              · simp [hk]
            rw [hstepEq, hfm, Except.ok.injEq, Prod.mk.injEq] at harms
            exact ⟨harms.1.symm, harms.2.symm⟩
          obtain ⟨rfl, rfl⟩ := harmsEq
          let dfltArm : List (Lower.Pat × Lower.Expr) := match dExpr with | some e => [(.wildcard, e)] | none => []
          have hNonEmpty : (firsts.filterMap fArm ++ dfltArm).isEmpty = false := by
            rcases hSel with hfound | ⟨_, hdSome⟩
            · rw [← hfirstFind] at hfound
              have hmemF : (cInfo.key, selectedE) ∈ firsts := List.mem_of_find?_eq_some hfound
              have hce : Lower.ctorEntry? P cInfo.key = some (idx, entry) := keyEq ▸ ctorEntry?_complete bps.keysNd atIdx
              have hmemArm : (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
                  (List.replicate entry.arity .wildcard), selectedE) ∈ firsts.filterMap fArm :=
                List.mem_filterMap.mpr ⟨(cInfo.key, selectedE), hmemF, by simp [fArm, hkeep, hce]⟩
              cases hlist : firsts.filterMap fArm ++ dfltArm with
              | nil =>
                have : _ ∈ ([] : List _) := hlist ▸ List.mem_append_left _ hmemArm
                cases this
              | cons _ _ => rfl
            · simp [dfltArm, hdSome]
          simp only [dfltArm] at hNonEmpty
          simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at hBody1
          obtain ⟨rfl, rfl⟩ := hBody1
          have hsel := selectArm_ctorFilterMap_big_fwd (world := world) (h := h) (typeName := dataName did)
            (ws := ws) (pFilter := fun k => D.ctors.any (·.1 == k))
            (mkPats := fun a => List.replicate a .wildcard)
            bps.keysNd atIdx keyEq hwsLen rfl hkeep firsts dfltArm hfirstNd
          have hsel' : SourceSemantics.selectArm world [] h
              (.construct (dataQName did) (ctorNameOf idx cInfo.key) ws)
              ((firsts.filterMap fArm ++ dfltArm).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
              .ok (some ([], qualifyExprF F selectedE)) := by
            rw [qualifyName_dataName] at hsel
            rw [hfirstFind] at hsel
            rcases hSel with hfound | ⟨hnone, hdSome⟩
            · rw [hfound] at hsel; exact hsel
            · rw [hnone] at hsel; rw [hsel]
              simp [dfltArm, hdSome, SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, bind, Except.bind, pure, Except.pure]
          obtain ⟨dBody, wOut, h', ext', evB, hbtvrOut, hnbOut⟩ :=
            hBranch [] h (Heap.Extends.refl h) (fun _ => rfl) (fun _ hp => by cases hp)
          refine ⟨dBody, wOut, h', ext', ?_, hbtvrOut, hnbOut⟩
          simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          refine .matchValue (.var hloc) ?_ evB
          rw [TypedForward.map_qualifyArmsF_fwd]; exact hsel'
      | obj =>
        dsimp only at hBody0
        cases hscrut with
        | obj hvr =>
          obtain ⟨_, s1, hm1, hBody1⟩ := bBind_ok_inv hBody0
          rw [hfM] at hm1; cases hm1
          obtain ⟨eErased, s2, hEr, hBody2⟩ := bBind_ok_inv hBody1
          obtain ⟨eStr, s3, hSt, h0⟩ := bBind_ok_inv hBody2
          have hs2Le : BStateLe sFb s2 := by
            have hle' := hfTrap _ _ _ _ _ _ hEr
            have hdem : DemandLe sFb.base.demand { sFb.base.demand with needObj := true } :=
              { DemandLe.refl sFb.base.demand with needObj := fun _ => rfl }
            exact ⟨⟨hle'.base.nextLocal, hle'.base.nextJp, hle'.base.lifted,
              hdem.trans hle'.base.demand⟩,
              (BFlagsLe.withBase sFb _).trans hle'.flags⟩
          have hs3Le : BStateLe st s3 := hsFbLe.trans (hs2Le.trans (hfTrap _ _ _ _ _ _ hSt))
          let erasedArm : Lower.Pat × Lower.Expr := (pC "E" [], eErased)
          let strArm : Lower.Pat × Lower.Expr := (pC "S" [.wildcard], eStr)
          let dfltArm : List (Lower.Pat × Lower.Expr) := match dExpr with | some e => [(.wildcard, e)] | none => []
          cases hvr with
          | erased => simp [Fir.Val.asCtor] at hasCtor
          | str _ => simp [Fir.Val.asCtor] at hasCtor
          | @ctor cInfo idx entry fs0 ps atIdx keyEq arityEq hvs =>
            simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasCtor
            obtain ⟨rfl, rfl⟩ := hasCtor
            have hpsLen : ps.length = entry.arity := by
              have hlenEq : ∀ (vs0 : List Fir.Val) (ps0 : List (SourceValue F)),
                  BVRs P objQName bytesQName h vs0 ps0 → ps0.length = vs0.length := by
                intro vs0; induction vs0 with
                | nil => intro ps0 h0; cases h0; rfl
                | cons _ _ ih => intro ps0 h0; cases h0 with | cons _ _ tl => exact congrArg Nat.succ (ih _ tl)
              exact (hlenEq fs0 ps hvs).trans arityEq
            have hmissN : ∀ p, world.matchPattern [] h (qualifyPatF F (pN p))
                (.construct objQName (ctorNameOf idx cInfo.key) ps) = .ok none := by
              intro p; have hne := Lower.ctorNameOf_ne_N idx cInfo.key
              simp [pN, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
                World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
                bne_iff_ne.mpr hne, pure, Except.pure]
            have hmissBN : ∀ p, world.matchPattern [] h (qualifyPatF F (pC "BN" [p]))
                (.construct objQName (ctorNameOf idx cInfo.key) ps) = .ok none := by
              intro p; have hne := ctorNameOf_ne_BN idx cInfo.key
              simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
                World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
                bne_iff_ne.mpr hne, pure, Except.pure]
            have hmissE : world.matchPattern [] h (qualifyPatF F (pC "E" []))
                (.construct objQName (ctorNameOf idx cInfo.key) ps) = .ok none := by
              have hne := Lower.ctorNameOf_ne_E idx cInfo.key
              simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
                World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
                bne_iff_ne.mpr hne, pure, Except.pure]
            have hmissS : world.matchPattern [] h (qualifyPatF F (pC "S" [.wildcard]))
                (.construct objQName (ctorNameOf idx cInfo.key) ps) = .ok none := by
              have hne := Lower.ctorNameOf_ne_S idx cInfo.key
              simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
                World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
                bne_iff_ne.mpr hne, pure, Except.pure]
            obtain ⟨dBody, wOut, h', ext', evB, hbtvrOut, hnbOut⟩ :=
              hBranch [] h (Heap.Extends.refl h) (fun _ => rfl) (fun _ hp => by cases hp)
            by_cases hskip : TypedLower.skipObjNatArm P firsts = true
            · simp only [cx, hskip, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
              obtain ⟨rfl, rfl⟩ := h0
              have hsel := selectArm_objCtorArms_ctor_big_fwd (world := world) (h := h) bps.keysNd atIdx keyEq hpsLen
                firsts ([erasedArm, strArm] ++ dfltArm) hfirstNd
              rw [hfirstFind] at hsel
              have hsel' : SourceSemantics.selectArm world [] h
                  (.construct objQName (ctorNameOf idx cInfo.key) ps)
                  ((Lower.ctorArms ⟨P⟩ firsts ++ [erasedArm, strArm] ++ dfltArm).map
                    fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
                  .ok (some ([], qualifyExprF F selectedE)) := by
                rw [List.append_assoc]
                rcases hSel with hfound | ⟨hnone, hdSome⟩
                · rw [hfound] at hsel; exact hsel
                · rw [hnone] at hsel; rw [hsel]
                  simp only [erasedArm, strArm, dfltArm, hdSome, List.cons_append, List.nil_append,
                    List.map_cons, List.map_nil, SourceSemantics.selectArm, bind, Except.bind, hmissE, hmissS]
                  simp [World.matchPattern, matchPatternWith, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, pure, Except.pure]
              refine ⟨dBody, wOut, h', ext', ?_, hbtvrOut, hnbOut⟩
              simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              refine .matchValue (.var hloc) ?_ evB
              rw [TypedForward.map_qualifyArmsF_fwd]; exact hsel'
            · simp only [cx, hskip, Bool.false_eq_true, ↓reduceIte] at h0
              obtain ⟨_, s3b, hmB, h0⟩ := bBind_ok_inv h0
              rw [hfMBig] at hmB; cases hmB
              obtain ⟨q, s4, hq, h0⟩ := bBind_ok_inv h0
              rw [hfF] at hq; cases hq
              obtain ⟨qbn, s5, hqbn, h0⟩ := bBind_ok_inv h0
              rw [hfF] at hqbn; cases hqbn
              obtain ⟨zBody, s6, _, h0⟩ := bBind_ok_inv h0
              obtain ⟨sBody, s7, _, hret⟩ := bBind_ok_inv h0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
              obtain ⟨rfl, rfl⟩ := hret
              let natArm : Lower.Pat × Lower.Expr := (pN (.bind (localName s3.base.nextLocal)),
                matchE (vE (localName s3.base.nextLocal)) [(.literal 0, zBody), (.wildcard, sBody)])
              let bigNatArm : Lower.Pat × Lower.Expr := (pC "BN" [.bind (localName (s3.base.nextLocal + 1))],
                matchE (callE "KernelPrim::klimbs_is_zero" [vE (localName (s3.base.nextLocal + 1))])
                  [(.literal 0, sBody), (.wildcard, zBody)])
              have hsel := selectArm_objCtorArms_ctor_big_fwd (world := world) (h := h) bps.keysNd atIdx keyEq hpsLen
                firsts ([natArm, bigNatArm, erasedArm, strArm] ++ dfltArm) hfirstNd
              rw [hfirstFind] at hsel
              have hsel' : SourceSemantics.selectArm world [] h
                  (.construct objQName (ctorNameOf idx cInfo.key) ps)
                  ((Lower.ctorArms ⟨P⟩ firsts ++ [natArm, bigNatArm, erasedArm, strArm] ++ dfltArm).map
                    fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
                  .ok (some ([], qualifyExprF F selectedE)) := by
                rw [List.append_assoc]
                rcases hSel with hfound | ⟨hnone, hdSome⟩
                · rw [hfound] at hsel; exact hsel
                · rw [hnone] at hsel; rw [hsel]
                  simp only [natArm, bigNatArm, erasedArm, strArm, dfltArm, hdSome, List.cons_append, List.nil_append,
                    List.map_cons, List.map_nil, SourceSemantics.selectArm, bind, Except.bind, hmissN, hmissBN, hmissE, hmissS]
                  simp [World.matchPattern, matchPatternWith, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, pure, Except.pure]
              refine ⟨dBody, wOut, h', ext', ?_, hbtvrOut, hnbOut⟩
              simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              refine .matchValue (.var hloc) ?_ evB
              rw [TypedForward.map_qualifyArmsF_fwd]; exact hsel'
          | @nat n hnLim =>
            have hmissE : world.matchPattern [] h (qualifyPatF F (pC "E" []))
                (.construct objQName "N" [.field (n : F)]) = .ok none := by
              simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
                World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore, pure, Except.pure]
            have hmissS : world.matchPattern [] h (qualifyPatF F (pC "S" [.wildcard]))
                (.construct objQName "N" [.field (n : F)]) = .ok none := by
              simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
                World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore, pure, Except.pure]
            by_cases hskip : TypedLower.skipObjNatArm P firsts = true
            · simp only [cx, hskip, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
              obtain ⟨rfl, rfl⟩ := h0
              unfold TypedLower.skipObjNatArm at hskip
              cases hkz : P.known.natZero with
              | none => simp [hkz] at hskip
              | some kz =>
                cases hks : P.known.natSucc with
                | none => simp [hkz, hks] at hskip
                | some ks =>
                  simp only [hkz, hks, Bool.and_eq_true, Option.isNone_iff_eq_none] at hskip
                  have hscNone : firsts.find? (·.1 == scrutKey) = none := by
                    cases n with
                    | zero =>
                      simp only [Fir.Val.asCtor, hkz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                      obtain ⟨rfl, _⟩ := hasCtor; exact hskip.1
                    | succ m =>
                      simp only [Fir.Val.asCtor, hks, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                      obtain ⟨rfl, _⟩ := hasCtor; exact hskip.2
                  have hdSome : dExpr = some selectedE := by
                    rw [hfirstFind] at hscNone
                    rcases hSel with hfound | ⟨_, hdSome⟩
                    · rw [hscNone] at hfound; cases hfound
                    · exact hdSome
                  have hsel := selectArm_objCtorArms_nat_big_fwd (P := P) (world := world) (h := h) (n := n)
                    firsts ([erasedArm, strArm] ++ dfltArm)
                  obtain ⟨dBody, wOut, h', ext', evB, hbtvrOut, hnbOut⟩ :=
                    hBranch [] h (Heap.Extends.refl h) (fun _ => rfl) (fun _ hp => by cases hp)
                  refine ⟨dBody, wOut, h', ext', ?_, hbtvrOut, hnbOut⟩
                  simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                  refine .matchValue (.var hloc) ?_ evB
                  rw [TypedForward.map_qualifyArmsF_fwd, List.append_assoc, hsel]
                  simp only [erasedArm, strArm, dfltArm, hdSome, List.cons_append, List.nil_append,
                    List.map_cons, List.map_nil, SourceSemantics.selectArm, bind, Except.bind, hmissE, hmissS]
                  simp [World.matchPattern, matchPatternWith, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, pure, Except.pure]
            · simp only [cx, hskip, Bool.false_eq_true, ↓reduceIte] at h0
              obtain ⟨_, s3b, hmB, h0⟩ := bBind_ok_inv h0
              rw [hfMBig] at hmB; cases hmB
              obtain ⟨q, s4, hq, h0⟩ := bBind_ok_inv h0
              rw [hfF] at hq; cases hq
              obtain ⟨qbn, s5, hqbn, h0⟩ := bBind_ok_inv h0
              rw [hfF] at hqbn; cases hqbn
              obtain ⟨zBody, s6, hz, h0⟩ := bBind_ok_inv h0
              obtain ⟨sBody, s7, hs, hret⟩ := bBind_ok_inv h0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
              obtain ⟨rfl, rfl⟩ := hret
              let qNm := localName s3.base.nextLocal
              let qbnNm := localName (s3.base.nextLocal + 1)
              let natArm : Lower.Pat × Lower.Expr := (pN (.bind qNm),
                matchE (vE qNm) [(.literal 0, zBody), (.wildcard, sBody)])
              let bigNatArm : Lower.Pat × Lower.Expr := (pC "BN" [.bind qbnNm],
                matchE (callE "KernelPrim::klimbs_is_zero" [vE qbnNm]) [(.literal 0, sBody), (.wildcard, zBody)])
              have hsel := selectArm_objCtorArms_nat_big_fwd (P := P) (world := world) (h := h) (n := n)
                firsts ([natArm, bigNatArm, erasedArm, strArm] ++ dfltArm)
              have hhitN : world.matchPattern [] h (qualifyPatF F (pN (.bind qNm)))
                  (.construct objQName "N" [.field (n : F)]) = .ok (some [(qNm, .field (n : F))]) := by
                simp [pN, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
                  World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
                  Instance.symbol, List.isEmpty_nil, matchListWith, bind, Except.bind, pure, Except.pure]
              have hExtra : ∀ p ∈ ([(qNm, .field (n : F))] : Environment F Nat),
                  ∃ k, st.base.nextLocal ≤ k ∧ p.1 = localName k := by
                intro p hp; simp only [List.mem_singleton] at hp; subst hp
                exact ⟨s3.base.nextLocal, hs3Le.base.nextLocal, rfl⟩
              obtain ⟨dBody, wOut, h', ext', evB, hbtvrOut, hnbOut⟩ :=
                hBranch [(qNm, .field (n : F))] h (Heap.Extends.refl h) (fun _ => rfl) hExtra
              have evInner : EvalExprN world dBody [] ([(qNm, .field (n : F))] ++ locals)
                  (qualifyExprF F (matchE (vE qNm) [(.literal 0, zBody), (.wildcard, sBody)])) h wOut h' := by
                have hqual : qualifyExprF F (matchE (vE qNm) [(.literal 0, zBody), (.wildcard, sBody)]) =
                    .matchValue (.var qNm) [(.literal (0 : F), qualifyExprF F zBody), (.wildcard, qualifyExprF F sBody)] := by
                  simp [matchE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Nat.cast_zero]
                rw [hqual]
                cases n with
                | zero =>
                  simp only [Fir.Val.asCtor] at hasCtor
                  cases hkz : P.known.natZero with
                  | none => simp [hkz] at hasCtor
                  | some kz =>
                    simp only [hkz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                    obtain ⟨rfl, rfl⟩ := hasCtor
                    simp only [hkz, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hz
                    obtain ⟨rfl, _⟩ := hz
                    rw [hPickEq fb hfbEq]
                    have evQ : EvalExprN world dBody [] ([(qNm, .field ((0 : Nat) : F))] ++ locals)
                        (.var qNm) h (.field (0 : F)) h := by
                      rw [Nat.cast_zero]; exact .var (by simp)
                    exact mkF_match_lit_hit evQ evB
                | succ m =>
                  have hneF : ((m + 1 : Nat) : F) ≠ (0 : F) := fc.ne_zero_of_pos56 (Nat.succ_pos m) hnLim
                  simp only [Fir.Val.asCtor] at hasCtor
                  cases hks : P.known.natSucc with
                  | none => simp [hks] at hasCtor
                  | some ks =>
                    simp only [hks, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                    obtain ⟨rfl, rfl⟩ := hasCtor
                    simp only [hks, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
                    obtain ⟨rfl, _⟩ := hs
                    rw [hPickEq fb hfbEq]
                    exact mkF_match_lit_miss hneF (.var (by simp)) evB
              refine ⟨dBody, wOut, h', ext', ?_, hbtvrOut, hnbOut⟩
              simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              refine .matchValue (.var hloc) ?_ evInner
              rw [TypedForward.map_qualifyArmsF_fwd, List.append_assoc]
              dsimp only [natArm, bigNatArm, erasedArm, strArm, dfltArm, qNm, qbnNm, matchE, vE] at hsel
              rw [hsel]
              simp only [List.cons_append, List.map_cons, SourceSemantics.selectArm, bind, Except.bind]
              dsimp only [qNm] at hhitN; rw [hhitN]; rfl
          | @natBig n p hlimX =>
            have hmissE : world.matchPattern [] h (qualifyPatF F (pC "E" []))
                (.construct objQName "BN" [p]) = .ok none := by
              simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
                World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore, pure, Except.pure]
            have hmissS : world.matchPattern [] h (qualifyPatF F (pC "S" [.wildcard]))
                (.construct objQName "BN" [p]) = .ok none := by
              simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
                World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore, pure, Except.pure]
            by_cases hskip : TypedLower.skipObjNatArm P firsts = true
            · simp only [cx, hskip, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
              obtain ⟨rfl, rfl⟩ := h0
              unfold TypedLower.skipObjNatArm at hskip
              cases hkz : P.known.natZero with
              | none => simp [hkz] at hskip
              | some kz =>
                cases hks : P.known.natSucc with
                | none => simp [hkz, hks] at hskip
                | some ks =>
                  simp only [hkz, hks, Bool.and_eq_true, Option.isNone_iff_eq_none] at hskip
                  have hscNone : firsts.find? (·.1 == scrutKey) = none := by
                    cases n with
                    | zero =>
                      simp only [Fir.Val.asCtor, hkz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                      obtain ⟨rfl, _⟩ := hasCtor; exact hskip.1
                    | succ m =>
                      simp only [Fir.Val.asCtor, hks, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                      obtain ⟨rfl, _⟩ := hasCtor; exact hskip.2
                  have hdSome : dExpr = some selectedE := by
                    rw [hfirstFind] at hscNone
                    rcases hSel with hfound | ⟨_, hdSome⟩
                    · rw [hscNone] at hfound; cases hfound
                    · exact hdSome
                  have hsel := selectArm_objCtorArms_bigNat_fwd (P := P) (world := world) (h := h) (p := p)
                    firsts ([erasedArm, strArm] ++ dfltArm)
                  obtain ⟨dBody, wOut, h', ext', evB, hbtvrOut, hnbOut⟩ :=
                    hBranch [] h (Heap.Extends.refl h) (fun _ => rfl) (fun _ hp => by cases hp)
                  refine ⟨dBody, wOut, h', ext', ?_, hbtvrOut, hnbOut⟩
                  simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                  refine .matchValue (.var hloc) ?_ evB
                  rw [TypedForward.map_qualifyArmsF_fwd, List.append_assoc, hsel]
                  simp only [erasedArm, strArm, dfltArm, hdSome, List.cons_append, List.nil_append,
                    List.map_cons, List.map_nil, SourceSemantics.selectArm, bind, Except.bind, hmissE, hmissS]
                  simp [World.matchPattern, matchPatternWith, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, pure, Except.pure]
            · simp only [cx, hskip, Bool.false_eq_true, ↓reduceIte] at h0
              obtain ⟨_, s3b, hmB, h0⟩ := bBind_ok_inv h0
              rw [hfMBig] at hmB; cases hmB
              obtain ⟨q, s4, hq, h0⟩ := bBind_ok_inv h0
              rw [hfF] at hq; cases hq
              obtain ⟨qbn, s5, hqbn, h0⟩ := bBind_ok_inv h0
              rw [hfF] at hqbn; cases hqbn
              obtain ⟨zBody, s6, hz, h0⟩ := bBind_ok_inv h0
              obtain ⟨sBody, s7, hs, hret⟩ := bBind_ok_inv h0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
              obtain ⟨rfl, rfl⟩ := hret
              have hle34 : BStateLe { s3 with needBigNat := true, base := { s3.base with demand := { s3.base.demand with needU64Bitwise := true } } }
                  { s3 with needBigNat := true, base := { s3.base with nextLocal := s3.base.nextLocal + 1, demand := { s3.base.demand with needU64Bitwise := true } } } :=
                ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
              have hle45 : BStateLe { s3 with needBigNat := true, base := { s3.base with nextLocal := s3.base.nextLocal + 1, demand := { s3.base.demand with needU64Bitwise := true } } }
                  { s3 with needBigNat := true, base := { s3.base with nextLocal := s3.base.nextLocal + 1 + 1, demand := { s3.base.demand with needU64Bitwise := true } } } :=
                ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
              have hle56 : BStateLe _ s6 := hPickLe hfTrap fb _ _ _ _ hz
              have hle67 : BStateLe s6 s7 := hPickLe hfTrap fb _ _ _ _ hs
              have hbnF : bps.stFinal.needBigNat = true :=
                (((hle34.trans hle45).trans (hle56.trans hle67)).trans hBLe).flags.needBigNat rfl
              have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbnF
              let qNm := localName s3.base.nextLocal
              let qbnNm := localName (s3.base.nextLocal + 1)
              let natArm : Lower.Pat × Lower.Expr := (pN (.bind qNm),
                matchE (vE qNm) [(.literal 0, zBody), (.wildcard, sBody)])
              let bigNatArm : Lower.Pat × Lower.Expr := (pC "BN" [.bind qbnNm],
                matchE (callE "KernelPrim::klimbs_is_zero" [vE qbnNm]) [(.literal 0, sBody), (.wildcard, zBody)])
              have hsel := selectArm_objCtorArms_bigNat_fwd (P := P) (world := world) (h := h) (p := p)
                firsts ([natArm, bigNatArm, erasedArm, strArm] ++ dfltArm)
              have hmissN : world.matchPattern [] h (qualifyPatF F (pN (.bind qNm)))
                  (.construct objQName "BN" [p]) = .ok none := by
                simp [pN, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
                  World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore, pure, Except.pure]
              have hhitBN : world.matchPattern [] h (qualifyPatF F (pC "BN" [.bind qbnNm]))
                  (.construct objQName "BN" [p]) = .ok (some [(qbnNm, p)]) := by
                simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map,
                  World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.toCore,
                  Instance.symbol, List.isEmpty_nil, matchListWith, bind, Except.bind, pure, Except.pure]
              obtain ⟨dIz, h1, ext1, evIz⟩ := (fw.kprim (Or.inr (Or.inr ht64))).klimbs_is_zero_mk n p h hlimX
              have hExtra : ∀ pr ∈ ([(qbnNm, p)] : Environment F Nat),
                  ∃ k, st.base.nextLocal ≤ k ∧ pr.1 = localName k := by
                intro pr hpr; simp only [List.mem_singleton] at hpr; subst hpr
                exact ⟨s3.base.nextLocal + 1, le_trans hs3Le.base.nextLocal (Nat.le_succ _), rfl⟩
              obtain ⟨dBody, wOut, h', ext2, evB, hbtvrOut, hnbOut⟩ :=
                hBranch [(qbnNm, p)] h1 ext1 (fun hF => absurd hbnF (by rw [hF]; decide)) hExtra
              have hqIz : qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" := rfl
              have evScrut : EvalExprN world (dIz + 1) [] ([(qbnNm, p)] ++ locals)
                  (qualifyExprF F (callE "KernelPrim::klimbs_is_zero" [vE qbnNm])) h
                  (.field (if n = 0 then (1 : F) else (0 : F))) h1 := by
                simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hqIz,
                  Option.map_some, List.map_cons, List.map_nil]
                exact mkF_call' evIz (.cons (.var (by simp)) .nil) (Nat.lt_succ_self _)
              have evInner : EvalExprN world (max (dIz + 1) dBody) [] ([(qbnNm, p)] ++ locals)
                  (qualifyExprF F (matchE (callE "KernelPrim::klimbs_is_zero" [vE qbnNm]) [(.literal 0, sBody), (.wildcard, zBody)]))
                  h wOut h' := by
                have hqual : qualifyExprF F (matchE (callE "KernelPrim::klimbs_is_zero" [vE qbnNm]) [(.literal 0, sBody), (.wildcard, zBody)]) =
                    .matchValue (qualifyExprF F (callE "KernelPrim::klimbs_is_zero" [vE qbnNm]))
                      [(.literal (0 : F), qualifyExprF F sBody), (.wildcard, qualifyExprF F zBody)] := by
                  simp [matchE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Nat.cast_zero]
                rw [hqual]
                cases n with
                | zero =>
                  simp only [Fir.Val.asCtor] at hasCtor
                  cases hkz : P.known.natZero with
                  | none => simp [hkz] at hasCtor
                  | some kz =>
                    simp only [hkz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                    obtain ⟨rfl, rfl⟩ := hasCtor
                    simp only [hkz, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hz
                    obtain ⟨rfl, _⟩ := hz
                    rw [hPickEq fb hfbEq]
                    have evScrut1 : EvalExprN world (dIz + 1) [] ([(qbnNm, p)] ++ locals)
                        (qualifyExprF F (callE "KernelPrim::klimbs_is_zero" [vE qbnNm])) h (.field (1 : F)) h1 := by
                      simpa using evScrut
                    exact mkF_match_lit_miss one_ne_zero (evScrut1.mono (Nat.le_max_left _ _))
                      (evB.mono (Nat.le_max_right _ _))
                | succ m =>
                  simp only [Fir.Val.asCtor] at hasCtor
                  cases hks : P.known.natSucc with
                  | none => simp [hks] at hasCtor
                  | some ks =>
                    simp only [hks, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                    obtain ⟨rfl, rfl⟩ := hasCtor
                    simp only [hks, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
                    obtain ⟨rfl, _⟩ := hs
                    rw [hPickEq fb hfbEq]
                    have evScrut0 : EvalExprN world (dIz + 1) [] ([(qbnNm, p)] ++ locals)
                        (qualifyExprF F (callE "KernelPrim::klimbs_is_zero" [vE qbnNm])) h (.field (0 : F)) h1 := by
                      simpa using evScrut
                    exact mkF_match_lit_hit (evScrut0.mono (Nat.le_max_left _ _))
                      (evB.mono (Nat.le_max_right _ _))
              refine ⟨max (dIz + 1) dBody, wOut, h', ext1.trans ext2, ?_, hbtvrOut, hnbOut⟩
              simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              refine .matchValue (.var hloc) ?_ evInner
              rw [TypedForward.map_qualifyArmsF_fwd, List.append_assoc]
              dsimp only [natArm, bigNatArm, erasedArm, strArm, dfltArm, qNm, qbnNm, matchE, vE] at hsel
              rw [hsel]
              simp only [List.cons_append, List.map_cons, SourceSemantics.selectArm, bind, Except.bind]
              dsimp only [qNm, qbnNm] at hmissN hhitBN
              rw [hmissN, hhitBN]; rfl
  refine hgo _ _ _ _ _ hcase (fun r _ => by cases r <;> rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ?_
  intro c0 r0 m0 s0 res s1 htr
  exact bTrapE_bStateLe_direct htr (fun _ _ _ => rfl)
    (fun fuel _ r' => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
    (fun x _ => by cases x <;> rfl) (fun _ => rfl) (fun _ _ => rfl)


end


end IxCC.AiurBackend.BigNatForward
