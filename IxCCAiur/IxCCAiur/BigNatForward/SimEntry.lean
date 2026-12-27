import IxCCAiur.BigNatForward.SimState
import IxCCAiur.BigNatForward.SimCoerce
import IxCCAiur.BigNatForward.SimScope

/-! # `BigNatForward` Forward Simulation Shard: `SimEntry` -/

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

namespace Internal

theorem mem_mapM_stateT_B_fwd {α β : Type} {f : α → BLowerM β} :
    ∀ {xs : List α} {ys : List β} {st0 st1 : BState},
      (∀ x ∈ xs, ∀ s0 y s1, f x s0 = .ok (y, s1) → BStateLe s0 s1) →
      xs.mapM (m := BLowerM) f st0 = .ok (ys, st1) →
      BStateLe st0 st1 ∧
      (∀ y ∈ ys, ∃ x ∈ xs, ∃ sA sB, f x sA = .ok (y, sB) ∧ BStateLe st0 sA ∧ BStateLe sB st1) ∧
      (∀ x ∈ xs, ∃ y ∈ ys, ∃ sA sB, f x sA = .ok (y, sB) ∧ BStateLe st0 sA ∧ BStateLe sB st1)
  | [], _, st0, st1, _, hmap => by
    simp only [List.mapM, List.mapM.loop, List.reverse_nil, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    exact ⟨BStateLe.refl _, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | a :: xs, ys, st0, st1, hstep, hmap => by
    rw [List.mapM_cons] at hmap
    obtain ⟨b, sMid, hfa, hmap⟩ := bBind_ok_inv hmap
    obtain ⟨yt, st2, htl, hmap⟩ := bBind_ok_inv hmap
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    have hleA := hstep a List.mem_cons_self st0 b sMid hfa
    obtain ⟨hleTl, hyTl, hxTl⟩ :=
      mem_mapM_stateT_B_fwd (fun x' hx' => hstep x' (List.mem_cons_of_mem _ hx')) htl
    refine ⟨hleA.trans hleTl, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact ⟨a, List.mem_cons_self, st0, sMid, hfa, BStateLe.refl _, hleTl⟩
      · obtain ⟨x, hx, sA, sB, hfx, hle1, hle2⟩ := hyTl y hyt
        exact ⟨x, List.mem_cons_of_mem _ hx, sA, sB, hfx, hleA.trans hle1, hle2⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact ⟨b, List.mem_cons_self, st0, sMid, hfa, BStateLe.refl _, hleTl⟩
      · obtain ⟨y, hy, sA, sB, hfx, hle1, hle2⟩ := hxTl x hxt
        exact ⟨y, List.mem_cons_of_mem _ hy, sA, sB, hfx, hleA.trans hle1, hle2⟩


end Internal

namespace Internal

theorem getElem?_mapM_stateT_B_fwd {α β : Type} {f : α → BLowerM β} :
    ∀ {xs : List α} {ys : List β} {st0 st1 : BState},
      (∀ x ∈ xs, ∀ s0 y s1, f x s0 = .ok (y, s1) → BStateLe s0 s1) →
      xs.mapM (m := BLowerM) f st0 = .ok (ys, st1) →
      ∀ (i : Nat) (x : α), xs[i]? = some x →
        ∃ y sA sB, ys[i]? = some y ∧ f x sA = .ok (y, sB) ∧ BStateLe st0 sA ∧ BStateLe sB st1
  | [], _, _, _, _, _, _, _, hget => by simp at hget
  | a :: xs, ys, st0, st1, hstep, hmap, i, x, hget => by
    rw [List.mapM_cons] at hmap
    obtain ⟨b, sMid, hfa, hmap⟩ := bBind_ok_inv hmap
    obtain ⟨yt, st2, htl, hmap⟩ := bBind_ok_inv hmap
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    have hleA := hstep a List.mem_cons_self st0 b sMid hfa
    have hstepTl : ∀ x' ∈ xs, ∀ s0 y s1, f x' s0 = .ok (y, s1) → BStateLe s0 s1 :=
      fun x' hx' => hstep x' (List.mem_cons_of_mem _ hx')
    obtain ⟨hleTl, _, _⟩ := mem_mapM_stateT_B_fwd hstepTl htl
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact ⟨b, st0, sMid, rfl, hfa, BStateLe.refl _, hleTl⟩
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨y, sA, sB, hy, hfx, hle1, hle2⟩ := getElem?_mapM_stateT_B_fwd hstepTl htl i' x hget
      exact ⟨y, sA, sB, hy, hfx, hleA.trans hle1, hle2⟩


end Internal

private def tFunBigBuildFnsPub (cx : BigCx) (fid : FunId) (fd : Fun)
    (ptrEqWrap? : Option PtrEqWrapSpec) (pns : List String) (paramReps : List BigRep)
    (retR : BigRep) (body : Lower.Expr) (liftedHere : List Lower.Fn) : List Lower.Fn :=
  let params := (pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r)
  let mainFn : Lower.Fn := {
    name := funName fid
    params
    result := cx.aiurTy retR
    body
    isInline := shouldInlineFun cx.base.P cx.base.sched fid fd
  }
  match ptrEqWrap? with
  | some w =>
    if pns.length == w.prefixLen + 2 then
      match pns.drop w.prefixLen with
      | [p0, p1] =>
        let wrapperFn : Lower.Fn := {
          name := funName fid
          params
          result := cx.aiurTy retR
          body := TypedLower.ptrEqWrapperBody w pns p0 p1
          isInline := false
        }
        let slowFn : Lower.Fn := {
          name := slowFunName fid
          params
          result := cx.aiurTy retR
          body
          isInline := false
        }
        wrapperFn :: slowFn :: liftedHere
      | _ => mainFn :: liftedHere
    else mainFn :: liftedHere
  | none => mainFn :: liftedHere


private theorem tFunBigBuildFns_mem_lifted_fwd (cx : BigCx) (fid : FunId) (fd : Fun)
    (ptrEqWrap? : Option PtrEqWrapSpec) (pns : List String) (paramReps : List BigRep)
    (retR : BigRep) (body : Lower.Expr) (liftedHere : List Lower.Fn)
    {g : Lower.Fn} (hg : g ∈ liftedHere) :
    g ∈ tFunBigBuildFnsPub cx fid fd ptrEqWrap? pns paramReps retR body liftedHere := by
  unfold tFunBigBuildFnsPub
  cases ptrEqWrap? with
  | none => exact List.mem_cons_of_mem _ hg
  | some w =>
    by_cases hlen : (pns.length == w.prefixLen + 2) = true
    · simp only [hlen, ↓reduceIte]
      cases pns.drop w.prefixLen with
      | nil => exact List.mem_cons_of_mem _ hg
      | cons p0 rest =>
        cases rest with
        | nil => exact List.mem_cons_of_mem _ hg
        | cons p1 tail =>
          cases tail with
          | nil => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)
          | cons _ _ => exact List.mem_cons_of_mem _ hg
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_of_mem _ hg


private theorem tFunBigBuildFns_mem_main_or_wrap_fwd (cx : BigCx) (fid : FunId) (fd : Fun)
    (ptrEqWrap? : Option PtrEqWrapSpec) (pns : List String) (paramReps : List BigRep)
    (retR : BigRep) (body : Lower.Expr) (liftedHere : List Lower.Fn) :
    let params := (pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r)
    ({ name := funName fid, params, result := cx.aiurTy retR, body,
       isInline := shouldInlineFun cx.base.P cx.base.sched fid fd } : Lower.Fn) ∈
        tFunBigBuildFnsPub cx fid fd ptrEqWrap? pns paramReps retR body liftedHere ∨
      ∃ w p0 p1,
        ptrEqWrap? = some w ∧
        pns.length = w.prefixLen + 2 ∧
        pns.drop w.prefixLen = [p0, p1] ∧
        ({ name := funName fid, params, result := cx.aiurTy retR,
           body := TypedLower.ptrEqWrapperBody w pns p0 p1, isInline := false } : Lower.Fn) ∈
          tFunBigBuildFnsPub cx fid fd ptrEqWrap? pns paramReps retR body liftedHere ∧
        ({ name := slowFunName fid, params, result := cx.aiurTy retR,
           body, isInline := false } : Lower.Fn) ∈
          tFunBigBuildFnsPub cx fid fd ptrEqWrap? pns paramReps retR body liftedHere := by
  unfold tFunBigBuildFnsPub
  cases ptrEqWrap? with
  | none => left; exact List.mem_cons_self
  | some w =>
    by_cases hlen : (pns.length == w.prefixLen + 2) = true
    · simp only [hlen, ↓reduceIte]
      cases hdrop : pns.drop w.prefixLen with
      | nil => left; exact List.mem_cons_self
      | cons p0 rest =>
        cases rest with
        | nil => left; exact List.mem_cons_self
        | cons p1 tail =>
          cases tail with
          | nil =>
            right
            exact ⟨w, p0, p1, rfl, beq_iff_eq.mp hlen, hdrop,
              List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
          | cons _ _ => left; exact List.mem_cons_self
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; left; exact List.mem_cons_self


private theorem tFunBigE_spec_pub {cx : BigCx} {fid : FunId} {fd : Fun}
    {ptrEqWrap? : Option PtrEqWrapSpec} {st st' : BState} {fns : List Lower.Fn}
    (hok : codeBigOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.funShapes fid) fd.body = true)
    (hfun : tFunBigE cx fid fd ptrEqWrap? st = .ok (fns, st')) :
    let paramReps := (fd.params.map (·.1)).map fun p => cx.varRep fid p
    let retR := cx.retRep fid
    let pns := (List.range fd.params.length).map (fun k => localName (st.base.nextLocal + k))
    let initOffs : OffMap :=
      ((fd.params.map Prod.fst).zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
        match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
    BStateLe st st' ∧
    ∃ stIn stOut body,
      stIn.base.nextLocal = st.base.nextLocal + fd.params.length ∧
      stIn.base.lifted = [] ∧
      tCodeBigE cx fid retR (bBindVmPub [] (fd.params.map Prod.fst) (pns.zip paramReps))
        [] [] initOffs [] fd.body stIn = .ok (body, stOut) ∧
      DemandLe stOut.base.demand st'.base.demand ∧
      BFlagsLe stOut st' ∧
      fns = tFunBigBuildFnsPub cx fid fd ptrEqWrap? pns paramReps retR body stOut.base.lifted ∧
      (bigCoreProgram cx.base.P cx.base.cert cx.bigPlan = true →
       cx.base.feat = scanFeatures cx.base.P →
       cx.fast = bigFast cx.base.P cx.base.cert →
       cx.base.P.fun? fid = some fd → fid < cx.base.P.size →
       isCleanNoU32 body = true ∧ ∀ g ∈ stOut.base.lifted, isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j') := by
  unfold tFunBigE at hfun
  obtain ⟨_, s1, hmP, hfun⟩ := bBind_ok_inv hfun
  obtain ⟨_, s2, hmR, hfun⟩ := bBind_ok_inv hfun
  obtain ⟨pns, s3, hpns, hfun⟩ := bBind_ok_inv hfun
  obtain ⟨hnl1, _, hlf1, hle1, _, _⟩ := forIn_markBigRep_id_step_inv_fwd hmP
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun r' _ h1 h2 h3 => by cases r' with
      | bigNat => exact False.elim (h1 rfl)
      | base rb => cases rb with
        | obj => exact False.elim (h2 rfl)
        | w64 => exact False.elim (h3 rfl)
        | _ => rfl)
  obtain ⟨hnl2, _, hlf2, hle2, _, _⟩ := markBigRep_step_inv_fwd hmR
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun r' _ h1 h2 h3 => by cases r' with
      | bigNat => exact False.elim (h1 rfl)
      | base rb => cases rb with
        | obj => exact False.elim (h2 rfl)
        | w64 => exact False.elim (h3 rfl)
        | _ => rfl)
  obtain ⟨rfl, rfl⟩ := bFreshLocals_ok_inv_fwd hpns (fun _ => rfl) (fun _ _ => rfl)
  rw [hnl2, hnl1] at hfun
  obtain ⟨prevLifted, s4, hget, hfun⟩ := bBind_ok_inv hfun
  obtain ⟨_, s5, hmod1, hfun⟩ := bBind_ok_inv hfun
  obtain ⟨body, s6, hcode, hfun⟩ := bBind_ok_inv hfun
  obtain ⟨liftedHere, s7, hget2, hfun⟩ := bBind_ok_inv hfun
  obtain ⟨_, s8, hmod2, hfun⟩ := bBind_ok_inv hfun
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at hget hget2
  obtain ⟨rfl, rfl⟩ := hget
  obtain ⟨rfl, rfl⟩ := hget2
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmod1 hmod2
  obtain ⟨_, rfl⟩ := hmod1
  obtain ⟨_, rfl⟩ := hmod2
  have hcode' : tCodeBigE cx fid (cx.retRep fid)
      (bBindVmPub [] (fd.params.map Prod.fst)
        (((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k)).zip
          ((fd.params.map (·.1)).map fun p => cx.varRep fid p)))
      [] []
      (((fd.params.map Prod.fst).zip
        (((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k)).zip
          ((fd.params.map (·.1)).map fun p => cx.varRep fid p))).filterMap fun (p, nm, r) =>
        match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none)
      [] fd.body
      { s2 with base := { s2.base with nextLocal := st.base.nextLocal + fd.params.length, lifted := [] } } =
      .ok (body, s6) := by
    have hBVSpec : ∀ (fBV : BVarMap → List Var → List (String × BigRep) → BVarMap),
        (∀ vm ps nrs, fBV vm ps nrs = bBindVmPub vm ps nrs) →
        tCodeBigE cx fid (cx.retRep fid)
          (fBV [] (fd.params.map Prod.fst)
            (((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k)).zip
              ((fd.params.map (·.1)).map fun p => cx.varRep fid p)))
          [] []
          (((fd.params.map Prod.fst).zip
            (((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k)).zip
              ((fd.params.map (·.1)).map fun p => cx.varRep fid p))).filterMap fun (p, nm, r) =>
            match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none)
          [] fd.body
          { s2 with base := { s2.base with nextLocal := st.base.nextLocal + fd.params.length, lifted := [] } } =
          .ok (body, s6) →
        tCodeBigE cx fid (cx.retRep fid)
          (bBindVmPub [] (fd.params.map Prod.fst)
            (((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k)).zip
              ((fd.params.map (·.1)).map fun p => cx.varRep fid p)))
          [] []
          (((fd.params.map Prod.fst).zip
            (((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k)).zip
              ((fd.params.map (·.1)).map fun p => cx.varRep fid p))).filterMap fun (p, nm, r) =>
            match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none)
          [] fd.body
          { s2 with base := { s2.base with nextLocal := st.base.nextLocal + fd.params.length, lifted := [] } } =
          .ok (body, s6) := by
      intro fBV hEq h; rw [hEq] at h; exact h
    exact hBVSpec _ (bBindVm_eq_pub_poly _ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)) hcode
  obtain ⟨hcodeLe, hcodeCl⟩ := BigNatWholeProof.tCodeBigE_spec hok hcode'
  have hretFns : fns = tFunBigBuildFnsPub cx fid fd ptrEqWrap?
      ((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k))
      ((fd.params.map (·.1)).map fun p => cx.varRep fid p) (cx.retRep fid) body s6.base.lifted ∧
      st' = { s6 with base := { s6.base with lifted := s2.base.lifted } } := by
    unfold tFunBigBuildFnsPub
    cases hpw : ptrEqWrap? with
    | none =>
      simp only [hpw, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfun
      exact ⟨hfun.1.symm, hfun.2.symm⟩
    | some w =>
      simp only [hpw] at hfun ⊢
      cases hlen : ((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k)).length == w.prefixLen + 2 with
      | true =>
        rw [hlen] at hfun
        simp only [↓reduceIte] at hfun ⊢
        cases hdrop : ((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k)).drop w.prefixLen with
        | nil =>
          rw [hdrop] at hfun
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfun
          exact ⟨hfun.1.symm, hfun.2.symm⟩
        | cons p0 rest =>
          cases rest with
          | nil =>
            rw [hdrop] at hfun
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfun
            exact ⟨hfun.1.symm, hfun.2.symm⟩
          | cons p1 tail =>
            cases tail with
            | nil =>
              rw [hdrop] at hfun
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfun
              exact ⟨hfun.1.symm, hfun.2.symm⟩
            | cons _ _ =>
              rw [hdrop] at hfun
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfun
              exact ⟨hfun.1.symm, hfun.2.symm⟩
      | false =>
        rw [hlen] at hfun
        simp only [Bool.false_eq_true, ↓reduceIte] at hfun ⊢
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfun
        exact ⟨hfun.1.symm, hfun.2.symm⟩
  obtain ⟨hfnsEq, hst'Eq⟩ := hretFns
  have hleTotal : BStateLe st st' := by
    rw [hst'Eq]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact Nat.le_trans (Nat.le_add_right _ _) hcodeLe.base.nextLocal
    · exact Nat.le_trans (hle1.trans hle2).base.nextJp hcodeLe.base.nextJp
    · exact hlf2.trans hlf1
    · exact ((hle1.trans hle2).base.demand).trans hcodeLe.base.demand
    · exact (((hle1.trans hle2).flags.trans (BFlagsLe.withBase _ _)).trans hcodeLe.flags).trans (BFlagsLe.withBase _ _)
  refine ⟨hleTotal, { s2 with base := { s2.base with nextLocal := st.base.nextLocal + fd.params.length, lifted := [] } },
    s6, body, rfl, rfl, hcode', ?_, ?_, hfnsEq, ?_⟩
  · rw [hst'Eq]; exact DemandLe.refl _
  · rw [hst'Eq]; exact BFlagsLe.withBase _ _
  · intro hbc hfeat hfast hPfun hsz
    have hfc : BigNatWholeProof.BigFunCoreRepsOk cx := by
      cases cx with
      | mk base bp fst =>
        cases base with
        | mk P0 cert0 feat0 sched0 =>
          dsimp only at hfeat hfast hbc
          subst hfeat; subst hfast
          exact BigNatWholeProof.bigFunCoreRepsOk_of_bigCoreProgram hbc
    obtain ⟨hparamCore, hretCore⟩ := hfc fid fd hPfun hsz
    have hvmCore : ∀ p ∈ bBindVmPub [] (fd.params.map Prod.fst)
        (((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k)).zip
          ((fd.params.map (·.1)).map fun p => cx.varRep fid p)),
        isBigCoreRep p.2.2 = true := by
      intro p hp
      rcases bBindVmPub_mem_big hp with h1 | ⟨_, nr, hnr, rfl⟩
      · cases h1
      · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip (List.of_mem_zip hnr).2).2
        rw [← hqEq]; exact hparamCore q hq
    have hfok : fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true := by
      rw [hfeat, hfast]; exact BigNatWholeProof.bigCoreProgram_fastOk hbc
    exact hcodeCl hvmCore (fun _ hm => by cases hm) hretCore hfc
      (BigNatWholeProof.fastRepEnvOk_datasNatCoreReps hfok) hfok (fun _ hm => by cases hm)


/-- Extract lowered function body (direct or `ptrEq`-wrapped), lifted join points,
`isCleanNoU32`, `DemandLe`/`BFlagsLe`, and `WorldProvidesFnWellFormed` from `BigFwdProgramState`. -/
theorem BigFwdProgramState.hasFun_fwd {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hFunsLe : BStateLe bps.stFuns bps.stFinal)
    (hbc : bigCoreProgram P cert plan = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    let feat := scanFeatures P
    let fast := bigFast P cert
    let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    let ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
    let repDataId : Shape → Option Nat := fun s => match fast.repOf s with | .data d => some d | _ => none
    let repEnumId : Shape → Option IxCC.Src.CId := fun s => match fast.repOf s with | .enum ind => some ind | _ => none
    let ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands
    let paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
    let retR := cx.retRep f
    ∃ baseIdx stIn stOut body,
      let pns := (List.range fd.params.length).map (fun k => localName (baseIdx + k))
      let initOffs : OffMap :=
        ((fd.params.map Prod.fst).zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
          match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
      let paramsCore := (pns.zip paramReps).map fun (nm, r) => (nm, bigRepCoreTy fast r)
      stIn.base.nextLocal = baseIdx + fd.params.length ∧
      stIn.base.lifted = [] ∧
      tCodeBigE cx f retR (bBindVmPub [] (fd.params.map Prod.fst) (pns.zip paramReps))
        [] [] initOffs [] fd.body stIn = .ok (body, stOut) ∧
      DemandLe stOut.base.demand bps.stFinal.base.demand ∧
      BFlagsLe stOut bps.stFinal ∧
      isCleanNoU32 body = true ∧
      (WorldProvidesFnWellFormed enums world (qualified (funName f)) paramsCore
          (qualifyExprF F (Peephole.rewriteExpr body)) ∨
        ∃ w p0 p1,
          pns.length = w.prefixLen + 2 ∧
          pns.drop w.prefixLen = [p0, p1] ∧
          w ∈ ptrEqWraps ∧
          w.fid = f ∧
          WorldProvidesFnWellFormed enums world (qualified (funName f)) paramsCore
            (qualifyExprF F (Peephole.rewriteExpr (TypedLower.ptrEqWrapperBody w pns p0 p1))) ∧
          WorldProvidesFnWellFormed enums world (qualified (slowFunName f)) paramsCore
            (qualifyExprF F (Peephole.rewriteExpr body))) ∧
      (∀ g ∈ stOut.base.lifted,
        isCleanNoU32 g.body = true ∧
        WorldProvidesFnWellFormed enums world (qualified g.name)
          (g.params.map fun (nm, ty) => (nm, bigTyToCore ty))
          (qualifyExprF F (Peephole.rewriteExpr g.body))) := by
  have hmemFL := TypedBackward.funList_mem_of_fun? hfun hsz
  have hallCodeOk : ∀ p ∈ P.funList,
      codeBigOk P cert (scanFeatures P) (bigFast P cert) (cert.fn p.1) p.2.body = true := by
    intro p hp
    simp only [bigCoreProgram, Bool.and_eq_true] at hbc
    have h1 := List.all_eq_true.mp hbc.1.2 p hp
    simp only [Bool.and_eq_true] at h1
    exact h1.2
  obtain ⟨_, _, hallFuns⟩ := mem_mapM_stateT_B_fwd
    (fun (p : FunId × Fun) hp _ _ _ hf => (tFunBigE_spec_pub (hallCodeOk p hp) hf).1) bps.hFuns
  obtain ⟨fns, hfnsMem, st1, st2, hfunE, _, hle2Funs⟩ := hallFuns (f, fd) hmemFL
  obtain ⟨_, stIn, stOut, body, hnl, hlf, hcode, hdOut2, hflOut2, hfnsEqPub, hclean⟩ :=
    tFunBigE_spec_pub (hallCodeOk (f, fd) hmemFL) hfunE
  obtain ⟨hbodyClean, hliftClean⟩ := hclean hbc rfl rfl hfun hsz
  have hdemFinal : DemandLe stOut.base.demand bps.stFinal.base.demand :=
    (hdOut2.trans hle2Funs.base.demand).trans hFunsLe.base.demand
  have hflFinal : BFlagsLe stOut bps.stFinal :=
    (hflOut2.trans hle2Funs.flags).trans hFunsLe.flags
  set feat := scanFeatures P
  set fast := bigFast P cert
  set cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  set ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
  set repDataId : Shape → Option Nat := fun s => match fast.repOf s with | .data d => some d | _ => none
  set repEnumId : Shape → Option IxCC.Src.CId := fun s => match fast.repOf s with | .enum ind => some ind | _ => none
  set ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands
  set paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
  set retR := cx.retRep f
  set pns := (List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))
  have hparamsCoreEq :
      (((pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r)).map fun (nm, ty) => (nm, bigTyToCore ty)) =
      (pns.zip paramReps).map fun (nm, r) => (nm, bigRepCoreTy fast r) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_def, bigTyToCore_cxAiurTy]; rfl
  have hInProg : ∀ g : Lower.Fn, g ∈ fns → Peephole.rewriteFn g ∈ lp.program.functions := by
    intro g hg
    rw [bps.hFuncs]
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map_of_mem
    rw [List.mem_flatten]
    exact ⟨fns, hfnsMem, hg⟩
  refine ⟨st1.base.nextLocal, stIn, stOut, body, hnl, hlf, hcode, hdemFinal, hflFinal, hbodyClean, ?_, ?_⟩
  · rcases tFunBigBuildFns_mem_main_or_wrap_fwd cx f fd (ptrEqWraps.find? (·.fid == f))
        pns paramReps retR body stOut.base.lifted with hMain | ⟨w, p0, p1, hfind, hpnsLen, hpnsDrop, hWrap, hSlow⟩
    · left
      have hIn := hInProg _ (by rw [hfnsEqPub]; exact hMain)
      simpa only [Peephole.rewriteFn, hparamsCoreEq] using fw.providesFn _ hIn
    · right
      have hwMem : w ∈ ptrEqWraps := List.mem_of_find?_eq_some hfind
      have hwFid : w.fid = f := by simpa using List.find?_some hfind
      have hInW := hInProg _ (by rw [hfnsEqPub]; exact hWrap)
      have hInS := hInProg _ (by rw [hfnsEqPub]; exact hSlow)
      exact ⟨w, p0, p1, hpnsLen, hpnsDrop, hwMem, hwFid,
        by simpa only [Peephole.rewriteFn, hparamsCoreEq] using fw.providesFn _ hInW,
        by simpa only [Peephole.rewriteFn, hparamsCoreEq] using fw.providesFn _ hInS⟩
  · intro g hg
    have hgMem : g ∈ fns := by
      rw [hfnsEqPub]
      exact tFunBigBuildFns_mem_lifted_fwd cx f fd (ptrEqWraps.find? (·.fid == f))
        pns paramReps retR body stOut.base.lifted hg
    exact ⟨(hliftClean g hg).1, fw.providesFn (Peephole.rewriteFn g) (hInProg g hgMem)⟩


omit [Field F] [DecidableEq F] in
private theorem buildPtrEqWraps_mem_inv_fwd {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {fast : FastRepEnv} {cands : List PtrEqCand} {w : PtrEqWrapSpec}
    (hmem : w ∈ PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData
      (fun s => match fast.repOf s with | .data d => some d | _ => none)
      (fun s => match fast.repOf s with | .enum ind => some ind | _ => none) cands) :
    ∃ cand fd pa pb ks idx entry,
      cand ∈ cands ∧
      P.fun? cand.fid = some fd ∧
      fd.params.length = cand.prefixLen + 2 ∧
      (fd.params.map Prod.fst).drop cand.prefixLen = [pa, pb] ∧
      fast.repOf ((cert.fn cand.fid).var pa) = .data w.dataId ∧
      fast.repOf ((cert.fn cand.fid).var pb) = .data w.dataId ∧
      fast.repOf (cert.fn cand.fid).ret = .enum w.retEnumId ∧
      fast.isPtrData w.dataId = true ∧
      cert.enum? w.retEnumId = some ks ∧
      cand.trueCtor ∈ ks ∧
      Lower.ctorEntry? P cand.trueCtor = some (idx, entry) ∧
      entry.arity = 0 ∧
      w.fid = cand.fid ∧
      w.trueCtor = cand.trueCtor ∧
      w.trueIdx = idx ∧
      w.trueNm = ctorNameOf idx cand.trueCtor ∧
      w.prefixLen = cand.prefixLen := by
  unfold PtrEqReflect.buildPtrEqWraps at hmem
  obtain ⟨cand, hcandMem, hsome⟩ := List.mem_filterMap.mp hmem
  cases hfun : P.fun? cand.fid with
  | none => simp [hfun] at hsome
  | some fd =>
    simp only [hfun] at hsome
    split at hsome
    · cases hsome
    · split at hsome
      · cases hsome
      · rename_i hNotSkip hNotNeLen
        have hlen : fd.params.length = cand.prefixLen + 2 := by simpa using hNotNeLen
        cases hdrop : (fd.params.map Prod.fst).drop cand.prefixLen with
        | nil => simp [hdrop] at hsome
        | cons pa r0 =>
          cases r0 with
          | nil => simp [hdrop] at hsome
          | cons pb r1 =>
            cases r1 with
            | cons _ _ => simp [hdrop] at hsome
            | nil =>
              simp only [hdrop] at hsome
              cases hra : fast.repOf ((cert.fn cand.fid).var pa) with
              | data da =>
                cases hrb : fast.repOf ((cert.fn cand.fid).var pb) with
                | data db =>
                  cases hrr : fast.repOf (cert.fn cand.fid).ret with
                  | «enum» ind =>
                    simp only [hra, hrb, hrr] at hsome
                    split at hsome
                    · rename_i hdaPtr
                      simp only [Bool.and_eq_true, beq_iff_eq] at hdaPtr
                      obtain ⟨rfl, hptr⟩ := hdaPtr
                      cases henum : cert.enum? ind with
                      | none => simp [henum] at hsome
                      | some ks =>
                        cases hce : Lower.ctorEntry? P cand.trueCtor with
                        | none => simp [henum, hce] at hsome
                        | some ie =>
                          rcases ie with ⟨idx, entry⟩
                          simp only [henum, hce] at hsome
                          split at hsome
                          · rename_i hctAr
                            simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hctAr
                            simp only [Option.some.injEq] at hsome
                            subst hsome
                            exact ⟨cand, fd, pa, pb, ks, idx, entry, hcandMem, hfun, hlen, hdrop,
                              hra, hrb, hrr, hptr, henum, hctAr.1, hce, hctAr.2, rfl, rfl, rfl, rfl, rfl⟩
                          · cases hsome
                    · cases hsome
                  | _ => simp [hra, hrb, hrr] at hsome
                | _ => simp [hra, hrb] at hsome
              | _ => simp [hra] at hsome


private theorem evalArgsN_map_var_big {world : World F} {locals : Environment F Nat} {h : Heap F} :
    ∀ {ks : List String} {ws : List (SourceValue F)},
      ks.length = ws.length →
      (∀ p ∈ ks.zip ws, locals.find? (·.1 == p.1) = some p) →
      EvalArgsN world 0 [] locals (ks.map .var) h ws h
  | [], [], _, _ => .nil
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen
  | k :: ks, w :: ws, hlen, hloc =>
    .cons (.var (hloc (k, w) (by simp)))
      (evalArgsN_map_var_big (Nat.succ.inj hlen) (fun p hp => hloc p (by simp [hp])))


/-- Depth-bounded (`EvalFnN`) forward simulation of a `BigNatLower` `ptrEq`-wrapped function
`Prog::f<fid>`, preserving `noObjBNHeap`/`noObjBNVal` when `needBigNat = false`. -/
theorem evalFnN_bigPtrEqWrapper_fwd
    (fc : FieldCompatible F) {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F}
    {cands : List PtrEqCand} {w : PtrEqWrapSpec} {pfxNames : List String} {p0 p1 : String}
    {pfxVs : List Fir.Val} {v1 v2 v : Fir.Val} {k : Nat}
    {pfxWs : List (SourceValue F)} {w1 w2 : SourceValue F} {h : Heap F} {needBN : Bool}
    (hchk : Checked P cert) (hdn : BigNatWholeProof.dataCtorsNodup cert = true) (hnd : (objCtorNames P).Nodup)
    (hrefl : PtrEqReflect.checkReflEqProgram P cert cands = true)
    (hwMem : w ∈ PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData
      (fun s => match fast.repOf s with | .data d => some d | _ => none)
      (fun s => match fast.repOf s with | .enum ind => some ind | _ => none)
      cands)
    (hpnsNd : (pfxNames ++ [p0, p1]).Nodup)
    (hpfxVLen : pfxVs.length = w.prefixLen)
    (hpfxWLen : pfxNames.length = pfxWs.length)
    (hbtvr1 : BTVR P cert plan fast h (.base (.data w.dataId)) v1 w1)
    (hbtvr2 : BTVR P cert plan fast h (.base (.data w.dataId)) v2 w2)
    (hvsOk : ValsOk cert dummyEnc (cert.fn w.fid).params (pfxVs ++ [v1, v2]))
    (hcall : Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok v)
    (hnbIn : needBN = false → noObjBNHeap h = true)
    (hprep : world.prepare (qualified (funName w.fid)) (pfxWs ++ [w1, w2]) =
      .ok ([], (pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2]),
        qualifyExprF F (Peephole.rewriteExpr (TypedLower.ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1))))
    (hSlow : w1 ≠ w2 → ∃ dS r h', Heap.Extends h h' ∧
      EvalFnN world dS (qualified (PtrEqReflect.slowFunName w.fid)) (pfxWs ++ [w1, w2]) h r h' ∧
      BTVR P cert plan fast h' (.base (.enum w.retEnumId)) v r ∧
      (needBN = false → noObjBNHeap h' = true ∧ noObjBNVal r = true)) :
    ∃ d r h', Heap.Extends h h' ∧
      EvalFnN world d (qualified (funName w.fid)) (pfxWs ++ [w1, w2]) h r h' ∧
      BTVR P cert plan fast h' (.base (.enum w.retEnumId)) v r ∧
      (needBN = false → noObjBNHeap h' = true ∧ noObjBNVal r = true) := by
  rw [TypedBackward.rewriteExpr_ptrEqWrapperBody] at hprep
  obtain ⟨cand, _, _, _, ks, idx, entry, hcandMem, _, _, _, _, _, _, hptr, henum, htcMem, hce,
    har0, hwFid, _, _, hwNm, hwPfx⟩ := buildPtrEqWraps_mem_inv_fwd hwMem
  obtain ⟨hatIdx, hentryKey⟩ := ctorEntry?_sound hce
  obtain ⟨a1, ha1Lt, rfl⟩ : ∃ a1, a1 < h.length ∧ w1 = Value.ptr (.enum (dataQName w.dataId)) a1 := by
    cases hbtvr1 with
    | dataVal hnp => rw [hptr] at hnp; cases hnp
    | dataPtrVal _ hat => exact ⟨_, (List.getElem?_eq_some_iff.mp hat).1, rfl⟩
  obtain ⟨a2, ha2Lt, rfl⟩ : ∃ a2, a2 < h.length ∧ w2 = Value.ptr (.enum (dataQName w.dataId)) a2 := by
    cases hbtvr2 with
    | dataVal hnp => rw [hptr] at hnp; cases hnp
    | dataPtrVal _ hat => exact ⟨_, (List.getElem?_eq_some_iff.mp hat).1, rfl⟩
  have hzipEq : (pfxNames ++ [p0, p1]).zip
      (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]) =
      pfxNames.zip pfxWs ++
        [(p0, Value.ptr (.enum (dataQName w.dataId)) a1), (p1, Value.ptr (.enum (dataQName w.dataId)) a2)] := by
    rw [List.zip_append hpfxWLen]; rfl
  have hfind0 : ((pfxNames ++ [p0, p1]).zip
      (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2])).find?
      (·.1 == p0) = some (p0, Value.ptr (.enum (dataQName w.dataId)) a1) :=
    TypedBackward.find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  have hfind1 : ((pfxNames ++ [p0, p1]).zip
      (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2])).find?
      (·.1 == p1) = some (p1, Value.ptr (.enum (dataQName w.dataId)) a2) :=
    TypedBackward.find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  have hbodyEq : qualifyExprF F (TypedLower.ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1) =
      .matchValue (.builtin .ptrEq [.var p0, .var p1])
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (PtrEqReflect.slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) ] := by
    simp only [TypedLower.ptrEqWrapperBody, matchE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
      TypedBackward.qualifyName_enumName, TypedBackward.qualifyName_slowFunName,
      Option.map_some, List.map_cons, List.map_nil,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, TypedBackward.map_qualifyExprF_vE]
  rw [hbodyEq] at hprep
  by_cases ha : a1 = a2
  · subst ha
    have evPtr : EvalExprN world 0 [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a1]))
        (.builtin .ptrEq [.var p0, .var p1]) h (.field (1 : F)) h :=
      .builtin (.cons (.var hfind0) (.cons (.var hfind1) .nil))
        ⟨rfl, ha1Lt, ha1Lt, true, rfl, fun _ => .refl _⟩
    have hsel : SourceSemantics.selectArm world [] h (.field (1 : F))
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (PtrEqReflect.slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) ] =
        .ok (some ([], .construct (enumQName w.retEnumId) (some []) w.trueNm [])) := by
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
    have evArm1 : EvalExprN world 0 [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a1]))
        (.construct (enumQName w.retEnumId) (some []) w.trueNm []) h
        (.construct (enumQName w.retEnumId) w.trueNm []) h := by
      simpa [instanceName, Instance.symbol] using
        (EvalExprN.construct (world := world) (d := 0) (types := [])
          (locals := (pfxNames ++ [p0, p1]).zip
            (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a1]))
          (name := enumQName w.retEnumId) (typeArgs := some []) (ctor := w.trueNm) (before := h) .nil)
    have hkeq : PtrEqReflect.FirValKeyEq v1 v2 :=
      BigNatWholeProof.BTVR_heapValueEq_inj fc hdn hnd hbtvr1 hbtvr2 (.refl _)
    have hvsOk' : ValsOk cert Fir.Shape.arrEnc (cert.fn cand.fid).params (pfxVs ++ [v1, v2]) :=
      hwFid ▸ hvsOk
    obtain ⟨k', ci, hcallRefl, hkci⟩ :=
      PtrEqReflect.evalCall_refl_of_checkReflEq hchk hrefl hcandMem (hpfxVLen.trans hwPfx) hvsOk' hkeq
    have hcallRefl' : Fir.evalCall P k' w.fid (pfxVs ++ [v1, v2]) = .ok (.ctor ci []) :=
      hwFid.symm ▸ hcallRefl
    have hvEq : v = .ctor ci [] := by
      have heq := (IxCC.Fir.evalCall_mono P w.fid (pfxVs ++ [v1, v2])).eq_of_ne_timeout
        (k := k) (k' := k')
        (by rw [hcall]; intro hto; cases hto)
        (by rw [hcallRefl']; intro hto; cases hto)
      rw [hcall, hcallRefl', Sem.Result.ok.injEq] at heq
      exact heq
    refine ⟨0, .construct (enumQName w.retEnumId) w.trueNm [], h, Heap.Extends.refl h,
      .intro hprep (.matchValue evPtr hsel evArm1), ?_, fun hbnF => ⟨hnbIn hbnF, ?_⟩⟩
    · rw [hvEq, hwNm, ← hkci]
      exact .enumVal henum (hkci.symm ▸ htcMem) hatIdx (hentryKey.trans hkci.symm) har0
    · rw [hwNm]
      simp only [noObjBNVal, noObjBNVals, Bool.and_true]
      have hne : ctorNameOf idx cand.trueCtor ≠ "BN" := ctorNameOf_ne_BN idx cand.trueCtor
      simp [hne]
  · have hneW : (Value.ptr (.enum (dataQName w.dataId)) a1 : SourceValue F) ≠
        Value.ptr (.enum (dataQName w.dataId)) a2 := fun h => ha (Value.ptr.inj h).2
    obtain ⟨dS, r, h', hext, evSlow, hbtvrR, hnbR⟩ := hSlow hneW
    have evPtr : EvalExprN world 0 [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]))
        (.builtin .ptrEq [.var p0, .var p1]) h (.field (0 : F)) h :=
      .builtin (.cons (.var hfind0) (.cons (.var hfind1) .nil))
        ⟨rfl, ha1Lt, ha2Lt, false, rfl, fun h => by cases h⟩
    have hsel : SourceSemantics.selectArm world [] h (.field (0 : F))
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (PtrEqReflect.slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) ] =
        .ok (some ([], .call (qualified (PtrEqReflect.slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var))) := by
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
    have hallLen : (pfxNames ++ [p0, p1]).length =
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]).length := by
      simp [hpfxWLen]
    have evArgs : EvalArgsN world 0 [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]))
        ((pfxNames ++ [p0, p1]).map .var) h
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]) h :=
      evalArgsN_map_var_big hallLen (fun p hp => TypedBackward.find?_zip_of_nodup hpnsNd hp)
    have evArm2 : EvalExprN world (dS + 1) [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]))
        (.call (qualified (PtrEqReflect.slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) h r h' :=
      .call (Nat.lt_succ_self dS) (evArgs.mono (Nat.zero_le _)) (by simpa [instanceName, Instance.symbol] using evSlow)
    exact ⟨dS + 1, r, h', hext, .intro hprep (.matchValue (evPtr.mono (Nat.zero_le _)) hsel evArm2), hbtvrR, hnbR⟩


set_option maxHeartbeats 600000 in
/-- Derive `BFunFwdAt ... k` from `∀ k' < k, BCodeFwdAt ... k'`. -/
theorem tFunFwd_of_tCodeFwd_big (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    (hdataObj : BigDataObjOk P cert plan bps.stFinal.base.demand)
    (hFunsLe : BStateLe bps.stFuns bps.stFinal)
    {k : Nat}
    (ihCode : ∀ k' < k, BCodeFwdAt P cert sched lp plan enums world bps k') :
    BFunFwdAt P cert sched lp plan world bps k := by
  intro k' hk' f fd hfun hsz vs ws h v hbtvrs hvsOk hvsSucc hnb hcall
  have hchk := dom.checked
  have hfok := dom.fastOk
  have hdn := fastRepEnvOk_dataCtorsNodup hfok
  cases k' with
  | zero =>
    rw [Fir.evalCall_of P 0 hfun] at hcall
    unfold Fir.callFun at hcall
    split at hcall <;> simp [Sem.later] at hcall
  | succ kPrev =>
    have hcall0 := hcall
    rw [Fir.evalCall_of P (kPrev + 1) hfun] at hcall
    unfold Fir.callFun at hcall
    have hvslen : vs.length = fd.params.length := by
      by_cases hl : vs.length = fd.params.length
      · exact hl
      · simp [hl] at hcall
    simp only [hvslen, ↓reduceIte, Sem.later] at hcall
    obtain ⟨hpsOk, hbodyOk⟩ := hchk.funs f fd hfun
    obtain ⟨hpsNodup, hcodeNd, hparamInfo, hrepRet, hretCoreBase, hcodeBigOk⟩ :=
      BigNatWholeProof.bigCoreProgram_funInfo dom.core hfun hsz
    obtain ⟨baseIdx, stIn, stOut, body, hnl, _, hcode, hdemFinal, hflFinal, hbodyClean, hwfMain, hwfLifted⟩ :=
      bps.hasFun_fwd fw hFunsLe dom.core hfun hsz
    obtain ⟨hMarksNB, hParObj, _⟩ := fun_reps_marked_of_bps bps hFunsLe dom.core hfun hsz
    have hmemFL := TypedBackward.funList_mem_of_fun? hfun hsz
    set feat := scanFeatures P
    set fast := bigFast P cert
    set cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    set psNames := fd.params.map Prod.fst
    set paramReps := psNames.map (varBigRep P cert plan f)
    set retR := retBigRep P cert plan f
    set pns := (List.range fd.params.length).map fun idx => localName (baseIdx + idx)
    set initOffs : OffMap :=
      (psNames.zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
        match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
    have hretCore : isBigCoreRep retR = true := by
      unfold retR retBigRep
      change isBigCoreRep (match fast.repOf (cert.fn f).ret with | .nat _ => _ | _ => _) = true
      rw [hrepRet]
      cases hrr : repOf P cert feat (cert.fn f).ret with
      | nat _ => by_cases hb : plan.isBigRet f = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => rw [hrr] at hretCoreBase; exact hretCoreBase
    have hretNB : bps.stFinal.needBigNat = false → retR ≠ .bigNat := fun hF => (hMarksNB hF).2
    have hnoSuccC : codeNoRawNatSucc P fd.body = true := by
      have h1 := dom.noRawNatSucc; unfold noRawNatSuccCtor at h1
      simp only [Bool.and_eq_true, List.all_eq_true] at h1
      exact h1.2 (f, fd) hmemFL
    have hnoShC : codeNoShadowJp [] fd.body = true := by
      have h1 := dom.noShadowJp; unfold noShadowJpProgram at h1
      exact List.all_eq_true.mp h1 (f, fd) hmemFL
    have hofC : bigOverflowFreeCode cx f retR [] fd.body = true :=
      overflowFree_implies_bigOverflowFreeCode (sched := sched) dom.overflowFree hmemFL
    have hnnC : bigNoNarrowCode cx f retR [] fd.body = true :=
      noNarrowingCoerceBig_implies_bigNoNarrowCode (sched := sched) dom.noNarrowing hmemFL
    have husesC : ∀ d, codeUsesObjToData cx f retR [] d fd.body = true → usesObjToData P cert plan d = true := by
      intro d hd
      unfold usesObjToData; dsimp only
      rw [List.any_eq_true]
      refine ⟨(f, fd), hmemFL, ?_⟩
      have hsi := codeUsesObjToData_sched_indep_aux P cert feat plan fast {} sched f retR d fd.body []
      exact hsi.trans hd
    have hpnsLen : psNames.length = pns.length := by simp [psNames, pns]
    have hpnsNodup : pns.Nodup :=
      List.Nodup.map (fun _ _ heq => by have := localName_inj heq; omega) List.nodup_range
    have hpnsLt : AllLocalLt stIn.base.nextLocal pns := by
      intro s hs; simp only [pns, List.mem_map, List.mem_range] at hs
      obtain ⟨idx, hidx, rfl⟩ := hs; exact ⟨baseIdx + idx, by omega, rfl⟩
    have hwsLen : ws.length = pns.length := by
      have := hbtvrs.length_eq; simp only [pns, List.length_map, List.length_range] at *; omega
    have hparamCore : ∀ r ∈ paramReps, isBigCoreRep r = true := by
      intro r hr; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hfp, hcr⟩ := hparamInfo p hp
      unfold varBigRep; change isBigCoreRep (match fast.repOf ((cert.fn f).var p) with | .nat _ => _ | _ => _) = true; rw [hfp]
      cases hrr : repOf P cert feat ((cert.fn f).var p) with
      | nat _ => by_cases hb : plan.isBigVar f p = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => rw [hrr] at hcr; exact hcr
    have hparamVD : ∀ r ∈ paramReps, ∀ did, r = .base (.data did) → fast.validDataArr.getD did false = true := by
      intro r hr did hEq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have hfp := (hparamInfo p hp).1
      unfold varBigRep at hEq
      change (match fast.repOf ((cert.fn f).var p) with | .nat _ => _ | _ => _) = (.base (.data did) : BigRep) at hEq
      rw [hfp] at hEq
      have hrD : repOf P cert feat ((cert.fn f).var p) = .data did := by
        cases hr0 : repOf P cert feat ((cert.fn f).var p) with
        | nat _ => rw [hr0] at hEq; by_cases hb : plan.isBigVar f p = true <;> simp [hb] at hEq
        | data d0 => rw [hr0] at hEq; cases hEq; rfl
        | irr | w8 | w16 | w32 | w64 | «enum» _ | obj => rw [hr0] at hEq; cases hEq
      rw [fastRepEnvOk_validData hfok]; exact (validData_of_repOf_eq_data hrD).1
    have hparamObjR : ∀ r ∈ paramReps, r = .base .obj → lp.demand.needObj = true := by
      intro r hr hobj
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      exact bps.hDemand.symm ▸ hParObj p hp hobj
    set initVm := bBindVmPub [] psNames (pns.zip paramReps)
    have hvmCore : BVarMapBigCore initVm := by
      intro y ny ry hl
      rcases bBindVmPub_mem_big (mem_of_lookup_eq_some_fwd hl) with h1 | ⟨_, nr, hnr, hEq⟩
      · cases h1
      · have hrEq : ry = nr.2 := congrArg (fun q => q.2.2) hEq
        rw [hrEq]; exact hparamCore nr.2 (List.of_mem_zip (List.of_mem_zip hnr).2).2
    have hvmMatch : BVarMapMatches cx f initVm := by
      intro y ny ry hl
      rcases bBindVmPub_mem_big (mem_of_lookup_eq_some_fwd hl) with h1 | ⟨z, nr, hnr, hEq⟩
      · cases h1
      · obtain ⟨rfl, hnrEq⟩ := Prod.mk.inj hEq
        obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hnr
        have hiPs : i < psNames.length := by simp at hi; exact hi.1
        have hzEq : psNames[i] = y := by simpa [List.getElem_zip] using congrArg Prod.fst hiEq
        have hnr2Eq : paramReps[i]'(by simp [paramReps, hiPs]) = nr.2 := by
          simpa [List.getElem_zip] using congrArg (fun q => q.2.2) hiEq
        have hry : ry = nr.2 := congrArg Prod.snd hnrEq
        rw [hry, ← hnr2Eq, ← hzEq]; simp [paramReps]; rfl
    have hvmDom : BVarMapDom initVm (Fir.bindAll .leaf psNames vs) := by
      intro y vy hget
      have hyp : y ∈ psNames := by
        have hnotMem : ∀ (ρ0 : Env) (ps0 : List Var) (vs0 : List Fir.Val),
            y ∉ ps0 → ρ0.get? y = none → (Fir.bindAll ρ0 ps0 vs0).get? y = none := by
          intro ρ0 ps0; induction ps0 generalizing ρ0 with
          | nil => intro _ _ h0; exact h0
          | cons q qt ih =>
            intro vs0 hni h0; cases vs0 with
            | nil => exact h0
            | cons u ut =>
              simp only [Fir.bindAll]
              refine ih (ρ0.insert q u) ut (fun hm => hni (List.mem_cons_of_mem _ hm)) ?_
              have hne : q ≠ y := fun heq => hni (heq ▸ List.mem_cons_self)
              rw [FirFacts.get?_insert_ne ρ0 u hne]
              exact h0
        by_contra hni
        rw [hnotMem .leaf psNames vs hni rfl] at hget; cases hget
      have hmemB : ∀ {vm0 : BVarMap} {ps0 : List Var} {nrs0 : List (String × BigRep)},
          ps0.length = nrs0.length → y ∈ ps0 → ((bBindVmPub vm0 ps0 nrs0).lookup y).isSome = true := by
        intro vm0 ps0; induction ps0 generalizing vm0 with
        | nil => intro _ _ hm; cases hm
        | cons q qt ihp =>
          intro nrs0 hlen hm; cases nrs0 with
          | nil => simp at hlen
          | cons nr nrt =>
            simp only [bBindVmPub]
            rcases List.mem_cons.mp hm with rfl | htl
            · by_cases hqt : y ∈ qt
              · exact ihp (Nat.succ.inj hlen) hqt
              · have hpres : ∀ (vm1 : BVarMap) (qs : List Var) (ns : List (String × BigRep)),
                    y ∉ qs → vm1.lookup y = some nr → (bBindVmPub vm1 qs ns).lookup y = some nr := by
                  intro vm1 qs; induction qs generalizing vm1 with
                  | nil => intro _ _ h0; exact h0
                  | cons q3 qt3 ih3 =>
                    intro ns hni3 hl3; cases ns with
                    | nil => exact hl3
                    | cons nr3 nrt3 =>
                      simp only [bBindVmPub]
                      have hne3 : y ≠ q3 := fun heq => hni3 (heq ▸ List.mem_cons_self)
                      exact ih3 ((q3, nr3) :: vm1) nrt3 (fun h3 => hni3 (List.mem_cons_of_mem _ h3))
                        (by simp only [List.lookup_cons, beq_false_of_ne hne3]; exact hl3)
                have hlu := hpres ((y, nr) :: vm0) qt nrt hqt (by simp [List.lookup])
                simp [hlu]
            · exact ihp (Nat.succ.inj hlen) htl
      exact hmemB (by simp [psNames, pns, paramReps]) hyp
    have hvmNB : bps.stFinal.needBigNat = false → ∀ p ∈ initVm, p.2.2 ≠ .bigNat := by
      intro hbnF p hp
      rcases bBindVmPub_mem_big hp with h1 | ⟨_, nr, hnr, rfl⟩
      · cases h1
      · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip (List.of_mem_zip hnr).2).2
        rw [← hqEq]; exact (hMarksNB hbnF).1 q hq
    have hvmVD : ∀ p ∈ initVm, ∀ d, p.2.2 = .base (.data d) → fast.validDataArr.getD d false = true := by
      intro p hp d hd
      rcases bBindVmPub_mem_big hp with h1 | ⟨_, nr, hnr, rfl⟩
      · cases h1
      · exact hparamVD nr.2 (List.of_mem_zip (List.of_mem_zip hnr).2).2 d hd
    have hlocVm : AllLocalLt stIn.base.nextLocal (initVm.map fun p => p.2.1) :=
      allLocalLt_bBindVmPub_big (n := 0) (fun _ h0 => by cases h0)
        (fun s hs => by obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp hs; exact hpnsLt _ (List.of_mem_zip hnr).1)
        (Nat.zero_le _)
    have hlocOffs : AllLocalLt stIn.base.nextLocal (initOffs.map fun p => p.2.1) :=
      allLocalLt_initBigOffs_big hpnsLt
    have hlocLocals : AllLocalLt stIn.base.nextLocal ((pns.zip ws).map Prod.fst) := by
      rw [List.map_fst_zip (by omega)]; exact hpnsLt
    have henv0 : BEnvRel P cert plan fast h [] .leaf [] :=
      { rel := fun _ _ _ _ h0 _ => by cases h0 }
    have hbtvrsP : BTVRs P cert plan fast h (psNames.map (varBigRep P cert plan f)) vs ws := hbtvrs
    have henv : BEnvRel P cert plan fast h initVm (Fir.bindAll .leaf psNames vs) (pns.zip ws) := by
      have h0 := BEnvRel.bBindVmPub_append hpnsLen hpnsNodup (by simp) (by simp) henv0 hbtvrsP
      rw [List.nil_append] at h0
      exact h0
    have hEnvOk : EnvOk cert dummyEnc (cert.fn f) (Fir.bindAll .leaf psNames vs) :=
      Fir.Proof.Shape.envOk_bindAll psNames (cert.fn f).params vs .leaf
        (Fir.Proof.Shape.envOk_leaf cert dummyEnc (cert.fn f)) hpsOk hvsOk
    have hnoSuccEnv : NoRawNatSuccEnv P (Fir.bindAll .leaf psNames vs) :=
      noRawNatSuccEnv_bindAll (fun _ _ h0 => by cases h0) hvsSucc
    have hSVals : BScopeValsOk P cert enums initVm [] (pns.zip ws) := by
      refine ⟨fun p hp => ?_, fun _ h0 => by cases h0⟩
      rcases bBindVmPub_mem_big hp with h1 | ⟨_, nr, hnr, rfl⟩
      · cases h1
      · exact bLocalValOk_zip_pns fw bps hfok (bps.hDemand.symm ▸ hdataObj) (by simp [pns, paramReps, psNames]) hpnsNodup
          hparamObjR hparamVD hnb hbtvrsP nr (List.of_mem_zip hnr).2
    have hSCov : BScopeCovered sched.filterJpCaptures initVm [] (pns.zip ws) fd.body := by
      apply bScopeCovered_of_allVm
      intro nm hnm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hnm
      rcases bBindVmPub_mem_big hp with h1 | ⟨_, nr, hnr, rfl⟩
      · cases h1
      · have hpn : nr.1 ∈ pns := (List.of_mem_zip (List.of_mem_zip hnr).2).1
        obtain ⟨idx, hidx, hgetP⟩ := List.mem_iff_getElem.mp hpn
        have hidxW : idx < ws.length := by omega
        have hmemZ : (pns[idx], ws[idx]) ∈ pns.zip ws := mem_zip_of_getElem_big pns ws idx hidx hidxW
        rw [hgetP] at hmemZ
        exact ⟨ws[idx], TypedBackward.find?_zip_of_nodup hpnsNodup hmemZ⟩
    have hoffs : OffsFwdRel (Fir.bindAll .leaf psNames vs) (pns.zip ws) initOffs := by
      have h0 := offsFwdRel_of_initBigOffs (ρ := .leaf) (base := ([] : Environment F Nat))
        hpsNodup hpnsLen hpnsNodup (by simp) hbtvrsP
      rw [List.nil_append] at h0
      convert h0 using 1
      dsimp only [initOffs, paramReps]
      apply congrArg (fun g => List.filterMap g _)
      funext ⟨_, _, r⟩; cases r with | base r0 => cases r0 <;> rfl | bigNat => rfl
    have hnoBNEnv : bps.stFinal.needBigNat = false → NoObjBNEnv h (pns.zip ws) := fun hbnF => by
      have h0 := noObjBNEnv_of_capZip_append_big (capNames := []) (capWs := []) (pns := pns) (ws := ws)
        (hnb hbnF).1 rfl (hnb hbnF).2
      simpa using h0
    obtain ⟨dBody, wBody, h', ext', evBody, hbtvrOut, hnbOut, hvSuccOut⟩ :=
      ihCode kPrev (by omega) f retR initVm [] [] [] initOffs [] fd.body stIn stOut body
        (Fir.bindAll .leaf psNames vs) [] (pns.zip ws) h v
        rfl hrepRet hretCore hretNB hbodyOk
        (BigNatWholeProof.bigCoreProgram_codeNarrowFree dom.core hfun hsz) hcodeNd hcodeBigOk hnoSuccC hnoShC
        hofC hnnC husesC hvmCore hvmDom hvmMatch hvmNB hvmVD (fun _ _ h0 => by cases h0)
        hcode hdemFinal hflFinal hlocVm (fun _ h0 => by simp at h0) hlocOffs (fun _ h0 => by simp at h0)
        hlocLocals hwfLifted hEnvOk hnoSuccEnv henv hSVals hSCov .nil (fun _ h0 => by cases h0)
        hoffs .nil hnoBNEnv hcall
    have evBodyR := evalExprN_to_rewriteExpr_clean hbodyClean evBody
    have hwsTys : ws.map Value.type = ((pns.zip paramReps).map fun (nm, r) => (nm, bigRepCoreTy fast r)).map Prod.snd := by
      have hlenZ : pns.length = paramReps.length := by simp [pns, paramReps, psNames]
      have hsnd : (pns.zip paramReps).map Prod.snd = paramReps := List.map_snd_zip (Nat.le_of_eq hlenZ.symm)
      have hbtvrsPR : BTVRs P cert plan fast h paramReps vs ws := hbtvrsP
      conv_lhs => rw [BTVRs.types_eq hbtvrsPR, ← hsnd, List.map_map]
      rw [List.map_map]; rfl
    have hbnDisj : lpHasObjBN lp = true ∨ lp.demand.needObj = false ∨ noObjBNVals ws = true := by
      by_cases hbnT : bps.stFinal.needBigNat = true
      · by_cases hoT : lp.demand.needObj = true
        · exact Or.inl (bps.hHasObjBN (bps.hDemand ▸ hoT) hbnT)
        · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr hoT))
      · exact Or.inr (Or.inr (hnb (Bool.eq_false_iff.mpr hbnT)).2)
    have hwsWf : (ws.map (Generic.wellFormed enums)).all id = true :=
      BTVRs.wellFormed_safe_valid fw.enumsOk hfok (bps.hDemand.symm ▸ hdataObj) hbtvrsP hparamObjR hparamVD hbnDisj
    have hparamsFst : (((pns.zip paramReps).map fun (nm, r) => (nm, bigRepCoreTy fast r)).map Prod.fst) = pns := by
      rw [List.map_map]
      exact List.map_fst_zip (by simp [pns, paramReps, psNames])
    have hparamRepsCx : (psNames.map fun p => cx.varRep f p) = paramReps := rfl
    rw [hparamRepsCx] at hwfMain
    rcases hwfMain with hprovMain | ⟨w, p0, p1, hpnsLenW, hpnsDrop, hwMem, hwFid, hprovWrap, hprovSlow⟩
    · have hprep := hprovMain ws hwsTys hwsWf
      rw [hparamsFst] at hprep
      exact ⟨dBody, wBody, h', ext', .intro hprep evBodyR, hbtvrOut, hnbOut, hretNB, hvSuccOut⟩
    · obtain ⟨cand, fd', pa, pb, _, _, _, _, hfun', hlen', hdrop', hra, hrb, hrr, _, _, _, _, _,
        hwFid', _, _, _, hwPfx⟩ := buildPtrEqWraps_mem_inv_fwd hwMem
      have hfdEq : fd' = fd := by rw [← hwFid', hwFid, hfun] at hfun'; exact Option.some.inj hfun'.symm
      subst hfdEq
      have hpsDrop : psNames.drop w.prefixLen = [pa, pb] := by rw [hwPfx]; exact hdrop'
      have hvarA : varBigRep P cert plan f pa = .base (.data w.dataId) := by
        change (match fast.repOf ((cert.fn f).var pa) with | .nat _ => if plan.isBigVar f pa then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _
        rw [← hwFid, hwFid', hra]
      have hvarB : varBigRep P cert plan f pb = .base (.data w.dataId) := by
        change (match fast.repOf ((cert.fn f).var pb) with | .nat _ => if plan.isBigVar f pb then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _
        rw [← hwFid, hwFid', hrb]
      have hretW : retR = .base (.enum w.retEnumId) := by
        change (match fast.repOf (cert.fn f).ret with | .nat _ => if plan.isBigRet f then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _
        rw [← hwFid, hwFid', hrr]
      have hparamRepsDrop : (psNames.map (varBigRep P cert plan f)).drop w.prefixLen =
          [.base (.data w.dataId), .base (.data w.dataId)] := by
        rw [← List.map_drop, hpsDrop, List.map_cons, List.map_cons, List.map_nil, hvarA, hvarB]
      have hbtvrsDrop := hbtvrsP.drop w.prefixLen
      rw [hparamRepsDrop] at hbtvrsDrop
      generalize hvsDrop : vs.drop w.prefixLen = vsD at hbtvrsDrop
      generalize hwsDrop : ws.drop w.prefixLen = wsD at hbtvrsDrop
      cases hbtvrsDrop with
      | cons hbtvr1 rest1 =>
        cases rest1 with
        | cons hbtvr2 rest2 =>
          cases rest2
          rename_i v1 w1 v2 w2
          have hpnsSplit : pns.take w.prefixLen ++ [p0, p1] = pns := by
            rw [← hpnsDrop, List.take_append_drop]
          have hvsSplit : vs.take w.prefixLen ++ [v1, v2] = vs := by
            rw [← hvsDrop, List.take_append_drop]
          have hwsSplit : ws.take w.prefixLen ++ [w1, w2] = ws := by
            rw [← hwsDrop, List.take_append_drop]
          have hpfxVLen : (vs.take w.prefixLen).length = w.prefixLen := by
            rw [List.length_take]; simp only [pns, List.length_map, List.length_range] at hpnsLenW; omega
          have hpfxWLen : (pns.take w.prefixLen).length = (ws.take w.prefixLen).length := by
            simp [List.length_take, hwsLen]
          have hpnsNd' : (pns.take w.prefixLen ++ [p0, p1]).Nodup := hpnsSplit.symm ▸ hpnsNodup
          have hvsOk' : ValsOk cert dummyEnc (cert.fn w.fid).params (vs.take w.prefixLen ++ [v1, v2]) := by
            rw [hwFid, hvsSplit]; exact hvsOk
          have hcallW : Fir.evalCall P (kPrev + 1) w.fid (vs.take w.prefixLen ++ [v1, v2]) = .ok v := by
            rw [hwFid, hvsSplit]; exact hcall0
          have hprepW : world.prepare (qualified (funName w.fid)) (ws.take w.prefixLen ++ [w1, w2]) =
              .ok ([], (pns.take w.prefixLen ++ [p0, p1]).zip (ws.take w.prefixLen ++ [w1, w2]),
                qualifyExprF F (Peephole.rewriteExpr (TypedLower.ptrEqWrapperBody w (pns.take w.prefixLen ++ [p0, p1]) p0 p1))) := by
            have h0 := hprovWrap ws hwsTys hwsWf
            rw [hparamsFst] at h0
            rwa [hwFid, hpnsSplit, hwsSplit]
          have hprepS : world.prepare (qualified (PtrEqReflect.slowFunName w.fid)) (ws.take w.prefixLen ++ [w1, w2]) =
              .ok ([], pns.zip ws, qualifyExprF F (Peephole.rewriteExpr body)) := by
            have h0 := hprovSlow ws hwsTys hwsWf
            rw [hparamsFst] at h0
            rwa [hwFid, hwsSplit]
          obtain ⟨dW, wW, hW, extW, evW, hbtvrW, hnbW⟩ :=
            evalFnN_bigPtrEqWrapper_fwd fc.toFieldCompatible hchk hdn bps.namesNd
              (PtrEqReflect.discoverPtrEqCands_sound P cert) hwMem hpnsNd' hpfxVLen hpfxWLen
              hbtvr1 hbtvr2 hvsOk' hcallW (fun hbnF => (hnb hbnF).1) hprepW
              (fun _ => ⟨dBody, wBody, h', ext', .intro hprepS evBodyR, hretW ▸ hbtvrOut, hnbOut⟩)
          refine ⟨dW, wW, hW, extW, ?_, hretW.symm ▸ hbtvrW, hnbW, hretNB, hvSuccOut⟩
          rwa [hwFid, hwsSplit] at evW


omit [Field F] [DecidableEq F] in
private theorem bigRep_of_natLt_le_core {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {f : FunId} {p : Var}
    (hle : (Shape.natLt natLimit).le ((cert.fn f).var p) = true)
    (hrep : (bigFast P cert).repOf ((cert.fn f).var p) = repOf P cert (scanFeatures P) ((cert.fn f).var p))
    (hcore : isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn f).var p)) = true) :
    (varBigRep P cert plan f p = .base (.nat natLimit) ∨
     varBigRep P cert plan f p = .bigNat ∨
     varBigRep P cert plan f p = .base .obj) ∧
    isBigCoreRep (varBigRep P cert plan f p) = true ∧
    isSafeCoerceBig (.base (.nat natLimit)) (varBigRep P cert plan f p) = true := by
  have hrepForm : repOf P cert (scanFeatures P) ((cert.fn f).var p) = .nat natLimit ∨
      repOf P cert (scanFeatures P) ((cert.fn f).var p) = .obj := by
    cases hσ : (cert.fn f).var p with
    | nat => left; simp [repOf]
    | natLt b =>
      simp only [hσ, Shape.le, decide_eq_true_eq] at hle
      simp only [hσ, repOf] at hcore ⊢
      split at hcore
      · simp [isNatCoreRep] at hcore
      · split at hcore
        · simp [isNatCoreRep] at hcore
        · rename_i h1 h2
          simp only [h1, h2]
          by_cases hbn : b ≤ natLimit
          · left; simp [show b = natLimit by omega]
          · left; simp [hbn]
    | any => right; simp [repOf]
    | «fn» _ _ => right; simp [repOf]
    | inter _ _ => right; simp [repOf]
    | arr _ _ => right; simp [repOf]
    | word w =>
      cases w <;> simp [hσ, Shape.le, repOf, isNatCoreRep, natLimit, IxCC.Src.Width.size, IxCC.Src.Width.bits] at hle hcore
    | irr => simp [hσ, Shape.le] at hle
    | «enum» _ => simp [hσ, Shape.le] at hle
    | data _ => simp [hσ, Shape.le] at hle
  have hvEq : varBigRep P cert plan f p = .base (.nat natLimit) ∨
      varBigRep P cert plan f p = .bigNat ∨
      varBigRep P cert plan f p = .base .obj := by
    have hrep' : (buildFastRepEnv P cert (scanFeatures P)).repOf ((cert.fn f).var p) =
        repOf P cert (scanFeatures P) ((cert.fn f).var p) := hrep
    unfold varBigRep
    dsimp only
    rw [hrep']
    rcases hrepForm with hN | hO
    · rw [hN]
      by_cases hb : plan.isBigVar f p = true
      · exact Or.inr (Or.inl (by simp [hb]))
      · exact Or.inl (by simp [hb])
    · rw [hO]; exact Or.inr (Or.inr rfl)
  refine ⟨hvEq, ?_, ?_⟩
  · rcases hvEq with h1 | h2 | h3
    · simp [h1, isBigCoreRep, isNatCoreRep]
    · simp [h2, isBigCoreRep]
    · simp [h3, isBigCoreRep, isNatCoreRep]
  · rcases hvEq with h1 | h2 | h3
    · simp [h1, isSafeCoerceBig]
    · simp [h2, isSafeCoerceBig]
    · simp [h3, isSafeCoerceBig]


namespace Internal

theorem eval_tEntryBig_args_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {f : FunId} {locals : Environment F Nat} :
    ∀ {items : List (Nat × Var)} {ns : List Nat} {argEs : List Lower.Expr}
      {st st' : BState} {h : Heap F},
      items.length = ns.length →
      (items ≠ [] → bps.stFinal.base.demand.needCheckU56 = true) →
      (∀ p ∈ items, (Shape.natLt natLimit).le ((cert.fn f).var p.2) = true ∧
        (bigFast P cert).repOf ((cert.fn f).var p.2) = repOf P cert (scanFeatures P) ((cert.fn f).var p.2) ∧
        isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn f).var p.2)) = true) →
      (∀ n ∈ ns, n < natLimit) →
      List.Forall₂ (fun (p : Nat × Var) (n : Nat) =>
        locals.find? (·.1 == entryParamName p.1) = some (entryParamName p.1, .field (n : F)))
        items ns →
      ((items.map fun (j, v) => (j, varBigRep P cert plan f v)).mapM (m := BLowerM)
        fun (j, pr) =>
          coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
            (.base (.nat natLimit)) pr
            (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) st =
        .ok (argEs, st') →
      DemandLe st'.base.demand bps.stFinal.base.demand →
      BFlagsLe st' bps.stFinal →
      (bps.stFinal.needBigNat = false → noObjBNHeap h = true) →
      ∃ d ws h', Heap.Extends h h' ∧
        EvalArgsN world d [] locals (argEs.map (qualifyExprF F)) h ws h' ∧
        BTVRs P cert plan (bigFast P cert) h' (items.map fun p => varBigRep P cert plan f p.2)
          (ns.map fun n => .lit (.nat n)) ws ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVals ws = true)
  | [], [], _, _, _, h, _, _, _, _, _, hmap, _, _, hnb => by
    simp only [List.map_nil, List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    exact ⟨0, [], h, Heap.Extends.refl h, .nil, .nil, fun hF => ⟨hnb hF, rfl⟩⟩
  | [], _ :: _, _, _, _, _, hlen, _, _, _, _, _, _, _, _ => by cases hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _, _, _, _, _, _ => by cases hlen
  | (j, pVar) :: rest, n :: ntl, argEs, st, st', h, hlen, hchk56, hall, hns, hlocs, hmap, hdem, hfl, hnb => by
    simp only [List.map_cons, List.mapM_cons] at hmap
    obtain ⟨e0, st1, hco0, hmap⟩ := bBind_ok_inv hmap
    obtain ⟨etl, st2, htl, hmap⟩ := bBind_ok_inv hmap
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    obtain ⟨hleTl, _, _⟩ := mem_mapM_stateT_B_fwd (fun _ _ _ _ _ hco => (coerceBigE_spec hco).1) htl
    have hdem1 : DemandLe st1.base.demand bps.stFinal.base.demand := hleTl.base.demand.trans hdem
    have hfl1 : BFlagsLe st1 bps.stFinal := hleTl.flags.trans hfl
    have hneed56 : bps.stFinal.base.demand.needCheckU56 = true := hchk56 (by simp)
    have htierNe : lp.tier ≠ .none :=
      bps.tier_ne_none_of_usesRangeCheck (by simp [hneed56])
    have hprov56 := bps.providesCheckU56 fw (Or.inl hneed56)
    have hbc := fw.byteCheck htierNe
    obtain ⟨hleVar, hrepVar, hcoreVar⟩ := hall (j, pVar) List.mem_cons_self
    obtain ⟨hvForm, hvCore, hvSafe⟩ := bigRep_of_natLt_le_core (plan := plan) hleVar hrepVar hcoreVar
    have hnLt : n < natLimit := hns n List.mem_cons_self
    cases hlocs with
    | cons hloc0 hlocsTl =>
      have evCheck : EvalFnN world 2 (qualified "check_u56") [.field (n : F)] h (.tuple []) h :=
        evalFnN_check_u56_mk fw.hints hbc hprov56 hnLt h
      have evSeq : EvalExprN world 3 [] locals
          (qualifyExprF F (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j))))
          h (.field (n : F)) h := by
        simp only [seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map, Option.map_some, List.map_cons, List.map_nil]
        have hq56 : qualifyName "check_u56" = qualified "check_u56" := by
          simp [qualifyName, Lower.hasDoubleColon, qualified, moduleName]
        rw [hq56]
        exact mkF_let_wild (.call (by decide : 2 < 3) (.cons (.var hloc0) .nil)
          (by simpa [instanceName, Instance.symbol] using evCheck)) (.var hloc0)
      have htok0 : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat
          (varBigRep P cert plan f pVar) (.lit (.nat n)) := by
        rcases hvForm with h1 | h2 | h3
        · rw [h1]; exact .nat
        · rw [h2]; exact .bigNat
        · rw [h3]; exact .obj
      let bps1 := bps.withFinalMeta st1.base.nextLocal st1.base.nextJp st1.base.lifted
      obtain ⟨d1, w0, h1, _, ext1, ev0, hbtvr0, hnb0⟩ :=
        eval_coerceBigE_fwd fc fw bps1 dom.fastOk hco0 rfl hvCore hvSafe
          (bStateLe_withFinalMeta bps hdem1 hfl1)
          (fun hF => ⟨hnb hF, rfl⟩) (fun _ => .nat hnLt) htok0 evSeq (.nat (by simp [hnLt]))
      obtain ⟨d2, wtl, h2, ext2, evTl, hbtvrsTl, hnbTl⟩ :=
        eval_tEntryBig_args_fwd fc fw bps dom (Nat.succ.inj hlen) (fun _ => hneed56)
          (fun p hp => hall p (List.mem_cons_of_mem _ hp))
          (fun m hm => hns m (List.mem_cons_of_mem _ hm)) hlocsTl htl hdem hfl
          (fun hF => (hnb0 hF).1)
      refine ⟨max d1 d2, w0 :: wtl, h2, ext1.trans ext2, ?_, .cons (hbtvr0.extend ext2) hbtvrsTl,
        fun hF => ⟨(hnbTl hF).1, by simp [noObjBNVals, (hnb0 hF).2, (hnbTl hF).2]⟩⟩
      simp only [List.map_cons]
      exact .cons (ev0.mono (Nat.le_max_left _ _)) (evTl.mono (Nat.le_max_right _ _))


end Internal

/-- Parameter input relation for structured limb entrypoints (`tEntryBigLimbE`):
* `.bigNat` params accept ANY limb list `RepLimbs h n w` representing **arbitrary-precision
  `n : Nat` (including `n ≥ 2^56`, ZERO 56-bit trap!)**,
* `.base .w64` params accept any 64-bit `UInt64::U64` word (`isU64Val n w`),
* `.base .w32` params accept any 32-bit `UInt32::U32` word (`isU32Val n w`),
* all other params accept `< 2^56` raw field casts `.field (n : F)` (`n < natLimit`). -/
inductive BigLimbEntryArg (h : Heap F) : BigRep → Nat → SourceValue F → Prop where
  | bigNat {n : Nat} {w : SourceValue F} (hp : RepLimbs h n w) :
      BigLimbEntryArg h .bigNat n w
  | w64 {n : Nat} {w : SourceValue F} (hw : isU64Val n w) :
      BigLimbEntryArg h (.base .w64) n w
  | w32 {n : Nat} {w : SourceValue F} (hw : isU32Val n w) :
      BigLimbEntryArg h (.base .w32) n w
  | field {r : BigRep} {n : Nat}
      (hnb : r ≠ .bigNat) (hn64 : r ≠ .base .w64) (hn32 : r ≠ .base .w32)
      (hsmall : n < natLimit) :
      BigLimbEntryArg h r n (.field (n : F))


/-- Pointwise lifting of `BigLimbEntryArg` over a function's parameter list. -/
inductive BigLimbEntryArgs (h : Heap F) : List BigRep → List Nat → List (SourceValue F) → Prop where
  | nil : BigLimbEntryArgs h [] [] []
  | cons {r : BigRep} {n : Nat} {w : SourceValue F}
      {rs : List BigRep} {ns : List Nat} {ws : List (SourceValue F)}
      (hd : BigLimbEntryArg h r n w) (tl : BigLimbEntryArgs h rs ns ws) :
      BigLimbEntryArgs h (r :: rs) (n :: ns) (w :: ws)


omit [DecidableEq F] in
theorem BigLimbEntryArgs.length_eq {h : Heap F} {rs : List BigRep} {ns : List Nat}
    {ws : List (SourceValue F)} (ha : BigLimbEntryArgs h rs ns ws) :
    rs.length = ns.length ∧ ns.length = ws.length := by
  induction ha with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩


/-- Expected Aiur parameter type emitted by `tEntryBigLimbE` for a parameter of rep `pr`. -/
def limbEntryParamTy : BigRep → Lower.Ty
  | .bigNat => limbsTy
  | .base .w64 => u64Ty
  | .base .w32 => u32Ty
  | _ => .field


/-- Public mirror of a single parameter step inside `tEntryBigLimbE`. -/
def tEntryBigLimbStepPub (cx : BigCx) (jp : Nat × BigRep) :
    BLowerM ((String × Lower.Ty) × Lower.Expr) :=
  let pName := entryParamName jp.1
  match jp.2 with
  | .bigNat => fun s => .ok (((pName, limbsTy), vE pName),
      { s with needBigNat := true, base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })
  | .base .w64 => fun s => .ok (((pName, u64Ty), vE pName),
      { s with base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })
  | .base .w32 => fun s => .ok (((pName, u32Ty), vE pName), s)
  | _ => fun s =>
      let s1 := { s with base := { s.base with demand := { s.base.demand with needCheckU56 := true } } }
      match coerceBigE cx (.base (.nat natLimit)) jp.2 (seqE (callE "check_u56" [vE pName]) (vE pName)) s1 with
      | .ok (ae, s2) => .ok (((pName, (.field : Lower.Ty)), ae), s2)
      | .error e => .error e


private theorem bStateLe_tEntryBigLimbStepPub {cx : BigCx} {jp : Nat × BigRep}
    {s0 s1 : BState} {res : (String × Lower.Ty) × Lower.Expr}
    (h : tEntryBigLimbStepPub cx jp s0 = .ok (res, s1)) : BStateLe s0 s1 := by
  have hDemU64 : ∀ (d : Demand), DemandLe d { d with needU64Bitwise := true } := fun d =>
    { DemandLe.refl d with needU64Bitwise := fun _ => rfl }
  have hDemU56 : ∀ (d : Demand), DemandLe d { d with needCheckU56 := true } := fun d =>
    { DemandLe.refl d with needCheckU56 := fun _ => rfl }
  rcases jp with ⟨j, pr⟩
  let sU56 : BState := { s0 with base := { s0.base with demand := { s0.base.demand with needCheckU56 := true } } }
  have hOther : ∀ (r : BigRep),
      (match coerceBigE cx (.base (.nat natLimit)) r
          (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j))) sU56 with
       | .ok (ae, s2) => Except.ok (((entryParamName j, (.field : Lower.Ty)), ae), s2)
       | .error e => .error e) = .ok (res, s1) → BStateLe s0 s1 := by
    intro r hr
    cases hco : coerceBigE cx (.base (.nat natLimit)) r
        (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j))) sU56 with
    | error e => rw [hco] at hr; cases hr
    | ok res0 =>
      rcases res0 with ⟨ae, s2⟩
      rw [hco] at hr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨_, rfl⟩ := hr
      have h0Mid : BStateLe s0 sU56 :=
        ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hDemU56 _⟩, BFlagsLe.withBase s0 _⟩
      exact h0Mid.trans (coerceBigE_spec hco).1
  cases pr with
  | bigNat =>
    simp only [tEntryBigLimbStepPub] at h
    cases h
    exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hDemU64 _⟩,
      { BFlagsLe.withBase s0 { s0.base with demand := { s0.base.demand with needU64Bitwise := true } } with
          needBigNat := fun _ => rfl }⟩
  | base rb =>
    by_cases hw64 : rb = .w64
    · subst hw64; simp only [tEntryBigLimbStepPub] at h; cases h
      exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hDemU64 _⟩, BFlagsLe.withBase s0 _⟩
    · by_cases hw32 : rb = .w32
      · subst hw32; simp only [tEntryBigLimbStepPub] at h; cases h; exact BStateLe.refl _
      · have hEq : tEntryBigLimbStepPub cx (j, .base rb) s0 =
            match coerceBigE cx (.base (.nat natLimit)) (.base rb)
                (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j))) sU56 with
            | .ok (ae, s2) => Except.ok (((entryParamName j, (.field : Lower.Ty)), ae), s2)
            | .error e => .error e := by
          cases rb <;> first | exact absurd rfl hw64 | exact absurd rfl hw32 | rfl
        rw [hEq] at h
        exact hOther (.base rb) h


namespace Internal

theorem tEntryBigLimbE_spec {cx : BigCx} {i : Nat} {f : FunId} {st st' : BState}
    {ef : Lower.Fn} {retR : BigRep}
    (hent : tEntryBigLimbE cx i f st = .ok ((ef, retR), st')) :
    ∃ fd st1 paramPairs,
      cx.base.P.fun? f = some fd ∧
      f < cx.base.P.size ∧
      retR = cx.retRep f ∧
      ((List.range fd.params.length).zip ((fd.params.map (·.1)).map fun p => cx.varRep f p)).mapM
        (m := BLowerM) (tEntryBigLimbStepPub cx) st1 = .ok (paramPairs, st') ∧
      ef = {
        name := entryName i
        params := paramPairs.map Prod.fst
        result := cx.aiurTy (cx.retRep f)
        body := callE (funName f) (paramPairs.map Prod.snd)
        isInline := false
      } := by
  unfold tEntryBigLimbE at hent
  have hStep :
      ∀ (fL : ∀ {α : Type}, Except String α → BLowerM α)
        (fMB : BLowerM Unit) (fM : (Demand → Demand) → BLowerM Unit) (fMR : BigRep → BLowerM Unit),
        (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
        (∀ s, fMB s = .ok ((), { s with needBigNat := true, base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
        (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
        (∀ r s, ∃ s', fMR r s = .ok ((), s')) →
        (do
          let some fd := cx.base.P.fun? f | fL (throw s!"export {i}: function {f} is missing")
          unless f < cx.base.P.size do fL (throw s!"export {i}: function {f} outside program size")
          let paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
          let retR0 := cx.retRep f
          fMR retR0
          let n := fd.params.length
          let paramPairs ← ((List.range n).zip paramReps).mapM fun (j, pr) => do
            let pName := entryParamName j
            match pr with
            | .bigNat => fMB; return ((pName, limbsTy), vE pName)
            | .base .w64 => fM (fun (d : Demand) => { d with needU64Bitwise := true }); return ((pName, u64Ty), vE pName)
            | .base .w32 => return ((pName, u32Ty), vE pName)
            | _ =>
              fM fun (d : Demand) => { d with needCheckU56 := true }
              let checked := seqE (callE "check_u56" [vE pName]) (vE pName)
              let ae ← coerceBigE cx (.base (.nat natLimit)) pr checked
              return ((pName, (.field : Lower.Ty)), ae)
          return ({
            name := entryName i
            params := paramPairs.map Prod.fst
            result := cx.aiurTy retR0
            body := callE (funName f) (paramPairs.map Prod.snd)
            isInline := false
          }, retR0) : BLowerM _) st = .ok ((ef, retR), st') →
        ∃ fd st1 paramPairs,
          cx.base.P.fun? f = some fd ∧
          f < cx.base.P.size ∧
          retR = cx.retRep f ∧
          ((List.range fd.params.length).zip ((fd.params.map (·.1)).map fun p => cx.varRep f p)).mapM
            (m := BLowerM) (tEntryBigLimbStepPub cx) st1 = .ok (paramPairs, st') ∧
          ef = {
            name := entryName i
            params := paramPairs.map Prod.fst
            result := cx.aiurTy (cx.retRep f)
            body := callE (funName f) (paramPairs.map Prod.snd)
            isInline := false
          } := by
    intro fL fMB fM fMR hfL hfMB hfM hfMR h0
    cases hfd : cx.base.P.fun? f with
    | none => simp [hfd, hfL, throw, throwThe, MonadExceptOf.throw] at h0
    | some fd =>
      simp only [hfd] at h0
      by_cases hlt : f < cx.base.P.size
      · simp only [hlt, ↓reduceIte, bind, StateT.bind, Except.bind] at h0
        obtain ⟨s1, hs1⟩ := hfMR (cx.retRep f) st
        rw [hs1] at h0; dsimp only at h0
        have hEqStep : (fun (x : Nat × BigRep) =>
            match x.2 with
            | .bigNat => StateT.bind fMB fun _ => pure ((entryParamName x.1, limbsTy), vE (entryParamName x.1))
            | .base .w64 =>
              StateT.bind (fM fun (d : Demand) => { d with needU64Bitwise := true }) fun _ =>
                pure ((entryParamName x.1, u64Ty), vE (entryParamName x.1))
            | .base .w32 => pure ((entryParamName x.1, u32Ty), vE (entryParamName x.1))
            | _ =>
              StateT.bind (fM fun (d : Demand) => { d with needCheckU56 := true }) fun _ =>
                StateT.bind (coerceBigE cx (.base (.nat natLimit)) x.2
                    (seqE (callE "check_u56" [vE (entryParamName x.1)]) (vE (entryParamName x.1))))
                  fun ae => pure ((entryParamName x.1, (.field : Lower.Ty)), ae)) =
            tEntryBigLimbStepPub cx := by
          funext ⟨j, pr⟩ s
          cases pr with
          | bigNat =>
            simp [tEntryBigLimbStepPub, StateT.bind, bind, Except.bind, hfMB, pure, StateT.pure, Except.pure]
          | base rb =>
            cases rb with
            | w64 =>
              simp [tEntryBigLimbStepPub, StateT.bind, bind, Except.bind, hfM, pure, StateT.pure, Except.pure]
            | w32 => rfl
            | irr | nat _ | w8 | w16 | «enum» _ | data _ | obj =>
              simp only [tEntryBigLimbStepPub, StateT.bind, bind, Except.bind, hfM, pure, StateT.pure, Except.pure]
              cases coerceBigE cx (.base (.nat natLimit)) _ _ _ with
              | error e => rfl
              | ok res => rcases res with ⟨ae, s2⟩; rfl
        have hmap0 := congrArg
          (fun stepFn => ((List.range fd.params.length).zip
            ((fd.params.map (·.1)).map fun p => cx.varRep f p)).mapM (m := BLowerM) stepFn s1)
          hEqStep
        cases hmp : ((List.range fd.params.length).zip
            ((fd.params.map (·.1)).map fun p => cx.varRep f p)).mapM (m := BLowerM) (tEntryBigLimbStepPub cx) s1 with
        | error e =>
          have hmp' := hmap0.trans hmp
          rw [hmp'] at h0; cases h0
        | ok p =>
          rcases p with ⟨paramPairs, s2⟩
          have hmp' := hmap0.trans hmp
          rw [hmp'] at h0
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
          exact ⟨fd, s1, paramPairs, rfl, hlt, rfl, hmp, rfl⟩
      · simp only [hlt, ↓reduceIte, bind, StateT.bind, Except.bind, hfL,
          throw, throwThe, MonadExceptOf.throw] at h0
        cases h0
  exact hStep _ _ _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun r s => by
      cases r with
      | bigNat => exact ⟨_, rfl⟩
      | base rb => cases rb <;> exact ⟨_, rfl⟩) hent


end Internal

namespace Internal

theorem eval_tEntryBigLimb_args_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    (hdataObj : BigDataObjOk P cert plan bps.stFinal.base.demand)
    {f : FunId} {locals : Environment F Nat} :
    ∀ {items : List (Nat × Var)} {ns : List Nat} {entryWs : List (SourceValue F)}
      {paramPairs : List ((String × Lower.Ty) × Lower.Expr)}
      {st st' : BState} {h : Heap F},
      BigLimbEntryArgs h (items.map fun p => varBigRep P cert plan f p.2) ns entryWs →
      (∀ p ∈ items,
        (bigFast P cert).repOf ((cert.fn f).var p.2) = repOf P cert (scanFeatures P) ((cert.fn f).var p.2) ∧
        isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn f).var p.2)) = true ∧
        (varBigRep P cert plan f p.2 ≠ .bigNat →
         varBigRep P cert plan f p.2 ≠ .base .w64 →
         varBigRep P cert plan f p.2 ≠ .base .w32 →
         (Shape.natLt natLimit).le ((cert.fn f).var p.2) = true)) →
      List.Forall₂ (fun (p : Nat × Var) (w : SourceValue F) =>
        locals.find? (·.1 == entryParamName p.1) = some (entryParamName p.1, w))
        items entryWs →
      ((items.map fun (j, v) => (j, varBigRep P cert plan f v)).mapM (m := BLowerM)
        (tEntryBigLimbStepPub { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert })) st =
        .ok (paramPairs, st') →
      DemandLe st'.base.demand bps.stFinal.base.demand →
      BFlagsLe st' bps.stFinal →
      (bps.stFinal.needBigNat = false → noObjBNHeap h = true) →
      paramPairs.map Prod.fst = items.map (fun p => (entryParamName p.1, limbEntryParamTy (varBigRep P cert plan f p.2))) ∧
      entryWs.map Value.type = (paramPairs.map fun q => bigTyToCore q.1.2) ∧
      (entryWs.map (Generic.wellFormed enums)).all id = true ∧
      ∃ d ws h', Heap.Extends h h' ∧
        EvalArgsN world d [] locals ((paramPairs.map Prod.snd).map (qualifyExprF F)) h ws h' ∧
        BTVRs P cert plan (bigFast P cert) h' (items.map fun p => varBigRep P cert plan f p.2)
          (ns.map fun n => .lit (.nat n)) ws ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVals ws = true) := by
  intro items
  induction items with
  | nil =>
    intro ns entryWs paramPairs st st' h hargs _ _ hmap _ _ hnb
    cases hargs
    simp only [List.map_nil, List.mapM, List.mapM.loop, List.reverse_nil, pure, StateT.pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    exact ⟨rfl, rfl, rfl, 0, [], h, Heap.Extends.refl h, .nil, .nil, fun hF => ⟨hnb hF, rfl⟩⟩
  | cons hd rest ih =>
    rcases hd with ⟨j, pVar⟩
    intro ns entryWs paramPairs st st' h hargs hall hlocs hmap hdem hfl hnb
    cases hargs with
    | cons hdArg tlArgs =>
      rename_i n ew ntl ewTl
      simp only [List.map_cons, List.mapM_cons] at hmap
      obtain ⟨pp0, st1, hstep0, hmap⟩ := bBind_ok_inv hmap
      obtain ⟨ppTl, st2, htl, hmap⟩ := bBind_ok_inv hmap
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      obtain ⟨hleTl, _, _⟩ := mem_mapM_stateT_B_fwd (fun _ _ _ _ _ hs => bStateLe_tEntryBigLimbStepPub hs) htl
      have hdem1 : DemandLe st1.base.demand bps.stFinal.base.demand := hleTl.base.demand.trans hdem
      have hfl1 : BFlagsLe st1 bps.stFinal := hleTl.flags.trans hfl
      obtain ⟨hrepVar, hcoreVar, hleVar⟩ := hall (j, pVar) List.mem_cons_self
      cases hlocs with
      | cons hloc0 hlocsTl =>
        have hFieldCore : ∀ (pr : BigRep),
            pr = varBigRep P cert plan f pVar →
            pr ≠ .bigNat → pr ≠ .base .w64 → pr ≠ .base .w32 →
            limbEntryParamTy pr = .field →
            (match coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
                (.base (.nat natLimit)) pr
                (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))
                { st with base := { st.base with demand := { st.base.demand with needCheckU56 := true } } } with
             | .ok (ae, s2) => Except.ok (((entryParamName j, (.field : Lower.Ty)), ae), s2)
             | .error e => .error e) = .ok (pp0, st1) →
            BigLimbEntryArg h pr n ew →
            pp0.1 = (entryParamName j, limbEntryParamTy pr) ∧
            ew.type = bigTyToCore pp0.1.2 ∧
            Generic.wellFormed enums ew = true ∧
            ∃ d1 w0 h1, Heap.Extends h h1 ∧
              EvalExprN world d1 [] locals (qualifyExprF F pp0.2) h w0 h1 ∧
              BTVR P cert plan (bigFast P cert) h1 pr (.lit (.nat n)) w0 ∧
              (bps.stFinal.needBigNat = false → noObjBNHeap h1 = true ∧ noObjBNVal w0 = true) := by
          intro pr hprEq hneB hne64 hne32 htyF hstF hargF
          cases hargF with
          | bigNat _ => exact absurd rfl hneB
          | w64 _ => exact absurd rfl hne64
          | w32 _ => exact absurd rfl hne32
          | field _ _ _ hnLt =>
            cases hco0 : coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
                (.base (.nat natLimit)) pr
                (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))
                { st with base := { st.base with demand := { st.base.demand with needCheckU56 := true } } } with
            | error e => simp [hco0] at hstF
            | ok res0 =>
              rcases res0 with ⟨ae, sCo⟩
              simp only [hco0, Except.ok.injEq, Prod.mk.injEq] at hstF
              obtain ⟨rfl, rfl⟩ := hstF
              have hle56 := hleVar (hprEq ▸ hneB) (hprEq ▸ hne64) (hprEq ▸ hne32)
              obtain ⟨hvForm, hvCore, hvSafe⟩ := bigRep_of_natLt_le_core (plan := plan) hle56 hrepVar hcoreVar
              rw [← hprEq] at hvForm hvCore hvSafe
              have hneed56 : bps.stFinal.base.demand.needCheckU56 = true :=
                hdem1.needCheckU56 ((coerceBigE_spec hco0).1.base.demand.needCheckU56 rfl)
              have htierNe : lp.tier ≠ .none := bps.tier_ne_none_of_usesRangeCheck (by simp [hneed56])
              have evCheck : EvalFnN world 2 (qualified "check_u56") [.field (n : F)] h (.tuple []) h :=
                evalFnN_check_u56_mk fw.hints (fw.byteCheck htierNe) (bps.providesCheckU56 fw (Or.inl hneed56)) hnLt h
              have evSeq : EvalExprN world 3 [] locals
                  (qualifyExprF F (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j))))
                  h (.field (n : F)) h := by
                simp only [seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                  Aiur.Generic.Pattern.map, Option.map_some, List.map_cons, List.map_nil]
                have hq56 : qualifyName "check_u56" = qualified "check_u56" := by
                  simp [qualifyName, Lower.hasDoubleColon, qualified, moduleName]
                rw [hq56]
                exact mkF_let_wild (.call (by decide : 2 < 3) (.cons (.var hloc0) .nil)
                  (by simpa [instanceName, Instance.symbol] using evCheck)) (.var hloc0)
              have htok0 : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat
                  pr (.lit (.nat n)) := by
                rcases hvForm with h1 | h2 | h3
                · rw [h1]; exact .nat
                · exact absurd h2 hneB
                · rw [h3]; exact .obj
              let bps1 := bps.withFinalMeta sCo.base.nextLocal sCo.base.nextJp sCo.base.lifted
              obtain ⟨d1, w0, h1, _, ext1, ev0, hbtvr0, hnb0⟩ :=
                eval_coerceBigE_fwd fc fw bps1 dom.fastOk hco0 rfl hvCore hvSafe
                  (bStateLe_withFinalMeta bps hdem1 hfl1)
                  (fun hF => ⟨hnb hF, rfl⟩) (fun _ => .nat hnLt) htok0 evSeq (.nat (by simp [hnLt]))
              exact ⟨by simp [htyF], by simp [bigTyToCore, Value.type], by simp [Generic.wellFormed], d1, w0, h1, ext1, ev0, hbtvr0, hnb0⟩
        have hHead :
            pp0.1 = (entryParamName j, limbEntryParamTy (varBigRep P cert plan f pVar)) ∧
            ew.type = bigTyToCore pp0.1.2 ∧
            Generic.wellFormed enums ew = true ∧
            ∃ d1 w0 h1, Heap.Extends h h1 ∧
              EvalExprN world d1 [] locals (qualifyExprF F pp0.2) h w0 h1 ∧
              BTVR P cert plan (bigFast P cert) h1 (varBigRep P cert plan f pVar) (.lit (.nat n)) w0 ∧
              (bps.stFinal.needBigNat = false → noObjBNHeap h1 = true ∧ noObjBNVal w0 = true) := by
          dsimp only at hdArg hstep0
          cases hpr : varBigRep P cert plan f pVar with
          | bigNat =>
            rw [hpr] at hstep0 hdArg
            simp only [tEntryBigLimbStepPub, Except.ok.injEq, Prod.mk.injEq] at hstep0
            obtain ⟨rfl, rfl⟩ := hstep0
            have hbnT : bps.stFinal.needBigNat = true := hfl1.needBigNat rfl
            cases hdArg with
            | bigNat hp =>
              have hbtvr0 : BTVR P cert plan (bigFast P cert) h .bigNat (.lit (.nat n)) ew := .bigNat hp
              have hty0 : ew.type = bigTyToCore limbsTy := by
                rw [BigNatForward.BTVR.type_eq hbtvr0, bigTyToCore_limbsTy]; rfl
              have hwf0 : Generic.wellFormed enums ew = true :=
                BTVR.wellFormed_safe_valid fw.enumsOk dom.fastOk
                  (bps.hDemand.symm ▸ hdataObj) hbtvr0
                  (fun h => by cases h) (fun _ h => by cases h)
                  (by cases hobj : lp.demand.needObj with
                      | false => exact Or.inr (Or.inl rfl)
                      | true => exact Or.inl (bps.hHasObjBN (bps.hDemand ▸ hobj) hbnT))
              exact ⟨rfl, hty0, hwf0, 0, ew, h, Heap.Extends.refl h,
                by simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using EvalExprN.var hloc0,
                hbtvr0, fun hF => absurd hbnT (by rw [hF]; decide)⟩
            | field hnb0 _ _ _ => exact absurd rfl hnb0
          | base rb =>
            cases rb with
            | w64 =>
              rw [hpr] at hstep0 hdArg
              simp only [tEntryBigLimbStepPub, Except.ok.injEq, Prod.mk.injEq] at hstep0
              obtain ⟨rfl, rfl⟩ := hstep0
              cases hdArg with
              | w64 hw =>
                have hbtvr0 : BTVR P cert plan (bigFast P cert) h (.base .w64) (.lit (.nat n)) ew := .w64 hw
                have hty0 : ew.type = bigTyToCore u64Ty := by
                  rw [BigNatForward.BTVR.type_eq hbtvr0, bigTyToCore_u64Ty]; rfl
                have hwf0 : Generic.wellFormed enums ew = true := by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hw
                  simp [Generic.wellFormed]
                have hnbW0 : noObjBNVal ew = true := by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hw; rfl
                exact ⟨rfl, hty0, hwf0, 0, ew, h, Heap.Extends.refl h,
                  by simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using EvalExprN.var hloc0,
                  hbtvr0, fun hF => ⟨hnb hF, hnbW0⟩⟩
              | field _ hn64 _ _ => exact absurd rfl hn64
            | w32 =>
              rw [hpr] at hstep0 hdArg
              simp only [tEntryBigLimbStepPub, Except.ok.injEq, Prod.mk.injEq] at hstep0
              obtain ⟨rfl, rfl⟩ := hstep0
              cases hdArg with
              | w32 hw =>
                have hbtvr0 : BTVR P cert plan (bigFast P cert) h (.base .w32) (.lit (.nat n)) ew := .w32 hw
                have hty0 : ew.type = bigTyToCore u32Ty := by
                  rw [BigNatForward.BTVR.type_eq hbtvr0, bigTyToCore_u32Ty]; rfl
                have hwf0 : Generic.wellFormed enums ew = true := by
                  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hw; simp [Generic.wellFormed]
                have hnbW0 : noObjBNVal ew = true := by
                  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hw; rfl
                exact ⟨rfl, hty0, hwf0, 0, ew, h, Heap.Extends.refl h,
                  by simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using EvalExprN.var hloc0,
                  hbtvr0, fun hF => ⟨hnb hF, hnbW0⟩⟩
              | field _ _ hn32 _ => exact absurd rfl hn32
            | irr | nat _ | w8 | w16 | «enum» _ | data _ | obj =>
              rw [hpr] at hstep0 hdArg
              exact hFieldCore _ hpr.symm (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
                rfl (by simpa [tEntryBigLimbStepPub] using hstep0) hdArg
        obtain ⟨hpp0, hty0, hwf0, d1, w0, h1, ext1, ev0, hbtvr0, hnb0⟩ := hHead
        have tlArgs1 : BigLimbEntryArgs h1 (rest.map fun p => varBigRep P cert plan f p.2) ntl ewTl := by
          have hExt : ∀ {rs ms ws0}, BigLimbEntryArgs h rs ms ws0 → BigLimbEntryArgs h1 rs ms ws0 := by
            intro rs ms ws0 hA; induction hA with
            | nil => exact .nil
            | cons hd _ ih =>
              refine .cons ?_ ih
              cases hd with
              | bigNat hp => exact .bigNat (repLimbs_mono ext1 hp)
              | w64 hw => exact .w64 hw
              | w32 hw => exact .w32 hw
              | field h1 h2 h3 h4 => exact .field h1 h2 h3 h4
          exact hExt tlArgs
        obtain ⟨hppTl, htyTl, hwfTl, d2, wtl, h2, ext2, evTl, hbtvrsTl, hnbTl⟩ :=
          ih tlArgs1 (fun p hp => hall p (List.mem_cons_of_mem _ hp)) hlocsTl htl hdem hfl (fun hF => (hnb0 hF).1)
        refine ⟨by simp [hpp0, hppTl], by simp [hty0, htyTl], by simp [hwf0, hwfTl],
          max d1 d2, w0 :: wtl, h2, ext1.trans ext2, ?_, .cons (hbtvr0.extend ext2) hbtvrsTl,
          fun hF => ⟨(hnbTl hF).1, by simp [noObjBNVals, (hnb0 hF).2, (hnbTl hF).2]⟩⟩
        simp only [List.map_cons]
        exact .cons (ev0.mono (Nat.le_max_left _ _)) (evTl.mono (Nat.le_max_right _ _))


end Internal

end


end IxCC.AiurBackend.BigNatForward
