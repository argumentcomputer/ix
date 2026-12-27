import IxCCAiur.BigNatForward.SimDomain

/-! # `BigNatForward` Forward Simulation Shard: `SimState` -/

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

namespace Internal

theorem dataCtorIdx_eq_pub
    (fDCI : DataDecl CtorKey → CtorKey → Option (Nat × List Shape))
    (hDef : ∀ D k, ∃ fGo : Nat → List (CtorKey × List Shape) → Option (Nat × List Shape),
      fDCI D k = fGo 0 D.ctors ∧
      (∀ i, fGo i [] = none) ∧
      (∀ i k' fl rest, fGo i ((k', fl) :: rest) =
        if k' == k then some (i, fl) else fGo (i + 1) rest)) :
    ∀ D k, fDCI D k = dataCtorIdxPub D k := by
  intro D k
  obtain ⟨fGo, hEq, hN, hC⟩ := hDef D k
  rw [hEq]
  have hgo : ∀ cs i, fGo i cs = dataCtorIdxPub.go k i cs := by
    intro cs
    induction cs with
    | nil => intro i; exact hN i
    | cons hd tl ih =>
      intro i; rcases hd with ⟨k', fl⟩
      rw [hC]; unfold dataCtorIdxPub.go; split <;> [rfl; exact ih (i + 1)]
  exact hgo D.ctors 0


end Internal

private theorem bigOverflowFreeCode_sched_indep (cx1 cx2 : BigCx)
    (hP : cx1.base.P = cx2.base.P) (hC : cx1.base.cert = cx2.base.cert)
    (hPl : cx1.bigPlan = cx2.bigPlan)
    (hFa : cx1.fast = cx2.fast) (f : FunId) (retR : BigRep) :
    ∀ c jps, bigOverflowFreeCode cx1 f retR jps c = bigOverflowFreeCode cx2 f retR jps c := by
  have hvar : ∀ g x, cx1.varRep g x = cx2.varRep g x := fun g x => by
    simp [BigCx.varRep, TCx.funShapes, hC, hPl, hFa]
  have hret : ∀ g, cx1.retRep g = cx2.retRep g := fun g => by
    simp [BigCx.retRep, TCx.funShapes, hC, hPl, hFa]
  have hdf : ∀ d ci fi sh, cx1.dataFieldRep d ci fi sh = cx2.dataFieldRep d ci fi sh := fun d ci fi sh => by
    simp [BigCx.dataFieldRep, hPl, hFa]
  have harg : ∀ a, bigArgRepOfPub cx1 f a = bigArgRepOfPub cx2 f a := fun a => by
    cases a with | var x => exact hvar f x | lit l => cases l <;> rfl | erased => rfl
  have hprim : ∀ op as tgt, bigOverflowFreePrim cx1 f op as tgt = bigOverflowFreePrim cx2 f op as tgt := by
    intro op as tgt
    cases op <;> simp only [bigOverflowFreePrim, bigOverflowFreePrimOf, harg]
  have hInd : ∀ (n : Nat) (c : Code), c.size ≤ n → ∀ jps,
      bigOverflowFreeCode cx1 f retR jps c = bigOverflowFreeCode cx2 f retR jps c := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro c hsz jps
      cases c with
      | bind y r k =>
        have hk : k.size < n := by simp [Code.size] at hsz; omega
        simp only [bigOverflowFreeCode, hvar, hret, hdf, harg, hprim, hP, hFa, ih k.size hk k (Nat.le_refl _) jps]
      | jp j ps isRec b k =>
        have hb : b.size < n := by simp [Code.size] at hsz; omega
        have hk : k.size < n := by simp [Code.size] at hsz; omega
        simp only [bigOverflowFreeCode, ih b.size hb b (Nat.le_refl _), ih k.size hk k (Nat.le_refl _)]
      | jmp j as => simp only [bigOverflowFreeCode, hvar, harg]
      | case x alts d =>
        have halts : ∀ (as : List Alt), Code.altsSize as < n →
            bigOverflowFreeAlts cx1 f retR jps as = bigOverflowFreeAlts cx2 f retR jps as := by
          intro as
          induction as with
          | nil => intro _; rfl
          | cons a tl ihA =>
            intro ha; cases a with
            | mk _ b =>
              simp only [Code.altsSize] at ha
              simp only [bigOverflowFreeAlts, ih b.size (by omega) b (Nat.le_refl _) jps, ihA (by omega)]
        have hd : bigOverflowFreeOpt cx1 f retR jps d = bigOverflowFreeOpt cx2 f retR jps d := by
          cases d with
          | none => rfl
          | some c0 =>
            simp only [Code.size, Code.optSize] at hsz
            exact ih c0.size (by omega) c0 (Nat.le_refl _) jps
        simp only [Code.size] at hsz
        simp only [bigOverflowFreeCode, halts alts (by omega), hd]
      | ret a => simp only [bigOverflowFreeCode, harg]
      | tcall g as => simp only [bigOverflowFreeCode, hP, hvar, hret, harg]
      | trap => rfl
  exact fun c jps => hInd c.size c (Nat.le_refl _) jps


private theorem bigNoNarrowCode_sched_indep (cx1 cx2 : BigCx)
    (hP : cx1.base.P = cx2.base.P) (hC : cx1.base.cert = cx2.base.cert)
    (hPl : cx1.bigPlan = cx2.bigPlan) (hFa : cx1.fast = cx2.fast) (f : FunId) (retR : BigRep) :
    ∀ c jps, bigNoNarrowCode cx1 f retR jps c = bigNoNarrowCode cx2 f retR jps c := by
  have hvar : ∀ g x, cx1.varRep g x = cx2.varRep g x := fun g x => by
    simp [BigCx.varRep, TCx.funShapes, hC, hPl, hFa]
  have hret : ∀ g, cx1.retRep g = cx2.retRep g := fun g => by
    simp [BigCx.retRep, TCx.funShapes, hC, hPl, hFa]
  have hdf : ∀ d ci fi sh, cx1.dataFieldRep d ci fi sh = cx2.dataFieldRep d ci fi sh := fun d ci fi sh => by
    simp [BigCx.dataFieldRep, hPl, hFa]
  have harg : ∀ a, bigArgRepOfPub cx1 f a = bigArgRepOfPub cx2 f a := fun a => by
    cases a with | var x => exact hvar f x | lit l => cases l <;> rfl | erased => rfl
  have hsafeA : ∀ a t, isSafeArgCoerceBigPub cx1 f a t = isSafeArgCoerceBigPub cx2 f a t := fun a t => by
    unfold isSafeArgCoerceBigPub; cases a <;> cases t <;> simp [harg]
  have hprim : ∀ op as tgt, bigNoNarrowPrim cx1 f op as tgt = bigNoNarrowPrim cx2 f op as tgt := by
    intro op as tgt
    unfold bigNoNarrowPrim bigNoNarrowPrimOf
    simp only [harg, hsafeA]
  have hInd : ∀ (n : Nat) (c : Code), c.size ≤ n → ∀ jps,
      bigNoNarrowCode cx1 f retR jps c = bigNoNarrowCode cx2 f retR jps c := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro c hsz jps
      cases c with
      | bind y r k =>
        have hk : k.size < n := by simp [Code.size] at hsz; omega
        simp only [bigNoNarrowCode, hvar, hret, hdf, hsafeA, hprim, hP, hFa, ih k.size hk k (Nat.le_refl _) jps]
      | jp j ps isRec b k =>
        have hb : b.size < n := by simp [Code.size] at hsz; omega
        have hk : k.size < n := by simp [Code.size] at hsz; omega
        simp only [bigNoNarrowCode, ih b.size hb b (Nat.le_refl _), ih k.size hk k (Nat.le_refl _)]
      | jmp j as => simp only [bigNoNarrowCode, hvar, hsafeA]
      | case x alts d =>
        have halts : ∀ (as : List Alt), Code.altsSize as < n →
            bigNoNarrowAlts cx1 f retR jps as = bigNoNarrowAlts cx2 f retR jps as := by
          intro as
          induction as with
          | nil => intro _; rfl
          | cons a tl ihA =>
            intro ha; cases a with
            | mk _ b =>
              simp only [Code.altsSize] at ha
              simp only [bigNoNarrowAlts, ih b.size (by omega) b (Nat.le_refl _) jps, ihA (by omega)]
        have hd : bigNoNarrowOpt cx1 f retR jps d = bigNoNarrowOpt cx2 f retR jps d := by
          cases d with
          | none => rfl
          | some c0 =>
            simp only [Code.size, Code.optSize] at hsz
            exact ih c0.size (by omega) c0 (Nat.le_refl _) jps
        simp only [Code.size] at hsz
        simp only [bigNoNarrowCode, halts alts (by omega), hd]
      | ret a => simp only [bigNoNarrowCode, hsafeA]
      | tcall g as => simp only [bigNoNarrowCode, hP, hvar, hret, hsafeA]
      | trap => rfl
  exact fun c jps => hInd c.size c (Nat.le_refl _) jps


/-- Extract `bigOverflowFreeCode` for every function in `P` from `BigNatLower.overflowFree`. -/
theorem overflowFree_implies_bigOverflowFreeCode {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {sched : CircuitSchedule}
    (hof : overflowFree P cert plan = true) {f : FunId} {fd : Fun} (hf : (f, fd) ∈ P.funList) :
    let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
    bigOverflowFreeCode cx f (cx.retRep f) [] fd.body = true := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx0 : BigCx := { base := { P, cert, feat, sched := {} }, bigPlan := plan, fast }
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  have hStep :
      ∀ (fCode : BigCx → FunId → BigRep → List (JoinId × List Var) → Code → Bool)
        (fAlts : BigCx → FunId → BigRep → List (JoinId × List Var) → List Alt → Bool)
        (fOpt : BigCx → FunId → BigRep → List (JoinId × List Var) → Option Code → Bool)
        (fPrim : BigCx → FunId → Prim → List Arg → BigRep → Bool)
        (fArgRep : BigCx → FunId → Arg → BigRep)
        (fLitFits : Arg → BigRep → Bool)
        (fDCI : DataDecl CtorKey → CtorKey → Option (Nat × List Shape)),
        fCode cx0 f (cx0.retRep f) [] fd.body = true →
        (∀ a, fArgRep cx0 f a = bigArgRepOfPub cx0 f a) →
        (∀ a t, fLitFits a t = litFitsBigTargetPub a t) →
        (∀ op as t, fPrim cx0 f op as t = bigOverflowFreePrim cx0 f op as t) →
        (∀ D k, ∃ fGo : Nat → List (CtorKey × List Shape) → Option (Nat × List Shape),
          fDCI D k = fGo 0 D.ctors ∧
          (∀ i, fGo i [] = none) ∧
          (∀ i k' fl rest, fGo i ((k', fl) :: rest) =
            if k' == k then some (i, fl) else fGo (i + 1) rest)) →
        (∀ c jps, fCode cx0 f (cx0.retRep f) jps c =
          match c with
          | .bind y r k =>
            let target := cx0.varRep f y
            let rhsOk : Bool := match r with
              | .arg a =>
                fLitFits a target &&
                (match fArgRep cx0 f a, target with
                 | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
                 | _, _ => true)
              | .prim op as => fPrim cx0 f op as target
              | .ctor c as =>
                match target with
                | .base (.data d) =>
                  match cx0.fast.datasArr[d]? with
                  | some D =>
                    match fDCI D c.key with
                    | some (ci, fl) =>
                      as.length == fl.length &&
                      ((as.zip fl).zipIdx).all fun ((a, sh), fi) =>
                        let fr := cx0.dataFieldRep d ci fi sh
                        fLitFits a fr &&
                        (match fArgRep cx0 f a, fr with
                         | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
                         | _, _ => true)
                    | none => false
                  | none => false
                | .base (.nat _) =>
                  if cx0.base.P.known.natSucc == some c.key then
                    match as with
                    | [a] =>
                      let ra := fArgRep cx0 f a
                      ra.isFieldNat && ra.fieldBound < natLimit
                    | _ => false
                  else true
                | .base (.enum _) => as.isEmpty
                | _ => as.all (fLitFits · (.base .obj))
              | .proj z c i =>
                match cx0.varRep f z with
                | .bigNat => target == .bigNat || target == .base .obj
                | .base (.data d) =>
                  match cx0.fast.datasArr[d]? with
                  | some D =>
                    match fDCI D c with
                    | some (ci, fl) =>
                      match fl[i]? with
                      | some sh =>
                        match cx0.dataFieldRep d ci i sh, target with
                        | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
                        | _, _ => true
                      | none => false
                    | none => false
                  | none => false
                | _ => true
              | .call g as =>
                match cx0.base.P.fun? g with
                | some gfd =>
                  as.length == gfd.params.length &&
                  ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
                    let pr := cx0.varRep g gp
                    fLitFits a pr &&
                    (match fArgRep cx0 f a, pr with
                     | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
                     | _, _ => true)) &&
                  (match cx0.retRep g, target with
                   | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
                   | _, _ => true)
                | none => false
            rhsOk && fCode cx0 f (cx0.retRep f) jps k
          | .jp j ps _ b k =>
            let jps' := (j, ps) :: jps
            fCode cx0 f (cx0.retRep f) jps' b && fCode cx0 f (cx0.retRep f) jps' k
          | .jmp j as =>
            match jps.lookup j with
            | some ps =>
              as.length == ps.length &&
              (ps.zip as).all fun (p, a) =>
                let pr := cx0.varRep f p
                fLitFits a pr &&
                (match fArgRep cx0 f a, pr with
                 | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
                 | _, _ => true)
            | none => false
          | .case _ alts d =>
            fAlts cx0 f (cx0.retRep f) jps alts && fOpt cx0 f (cx0.retRep f) jps d
          | .ret a =>
            fLitFits a (cx0.retRep f) &&
            (match fArgRep cx0 f a, cx0.retRep f with
             | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
             | _, _ => true)
          | .tcall g as =>
            match cx0.base.P.fun? g with
            | some gfd =>
              as.length == gfd.params.length &&
              ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
                let pr := cx0.varRep g gp
                fLitFits a pr &&
                (match fArgRep cx0 f a, pr with
                 | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
                 | _, _ => true)) &&
              (match cx0.retRep g, cx0.retRep f with
               | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
               | _, _ => true)
            | none => false
          | .trap => true) →
        (∀ alts jps, fAlts cx0 f (cx0.retRep f) jps alts =
          match alts with
          | [] => true
          | .mk _ b :: rest => fCode cx0 f (cx0.retRep f) jps b && fAlts cx0 f (cx0.retRep f) jps rest) →
        (∀ o jps, fOpt cx0 f (cx0.retRep f) jps o =
          match o with | none => true | some c => fCode cx0 f (cx0.retRep f) jps c) →
        bigOverflowFreeCode cx0 f (cx0.retRep f) [] fd.body = true := by
    intro fCode fAlts fOpt fPrim fArgRep fLitFits fDCI hmem hAR hLF hPr hDCI hC hA hO
    have hdci : ∀ D k, fDCI D k = dataCtorIdxPub D k := dataCtorIdx_eq_pub fDCI hDCI
    have hInd : ∀ (n : Nat) (c : Code), c.size ≤ n → ∀ jps,
        fCode cx0 f (cx0.retRep f) jps c = bigOverflowFreeCode cx0 f (cx0.retRep f) jps c := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro c hsz jps
        rw [hC c jps]
        cases c with
        | bind y r k =>
          have hk : k.size < n := by simp [Code.size] at hsz; omega
          simp only [bigOverflowFreeCode, hAR, hLF, hPr, hdci, ih k.size hk k (Nat.le_refl _) jps]; rfl
        | jp j ps isRec b k =>
          have hb : b.size < n := by simp [Code.size] at hsz; omega
          have hk : k.size < n := by simp [Code.size] at hsz; omega
          simp only [bigOverflowFreeCode, ih b.size hb b (Nat.le_refl _), ih k.size hk k (Nat.le_refl _)]
        | jmp _ _ => simp only [bigOverflowFreeCode, hAR, hLF]; rfl
        | case _ alts d =>
          have halts : ∀ as : List Alt, Code.altsSize as < n →
              fAlts cx0 f (cx0.retRep f) jps as = bigOverflowFreeAlts cx0 f (cx0.retRep f) jps as := by
            intro as; induction as with
            | nil => intro _; exact hA [] jps
            | cons a tl ihA =>
              intro ha; cases a with | mk _ b =>
                rw [hA]
                simp only [Code.altsSize] at ha
                simp only [bigOverflowFreeAlts, ih b.size (by omega) b (Nat.le_refl _) jps, ihA (by omega)]
          have hd : fOpt cx0 f (cx0.retRep f) jps d = bigOverflowFreeOpt cx0 f (cx0.retRep f) jps d := by
            rw [hO]
            cases d with
            | none => rfl
            | some c0 => simp only [Code.size, Code.optSize] at hsz; exact ih c0.size (by omega) c0 (Nat.le_refl _) jps
          simp only [Code.size] at hsz
          simp only [bigOverflowFreeCode, halts alts (by omega), hd]
        | ret _ => simp only [bigOverflowFreeCode, hAR, hLF]; rfl
        | tcall _ _ => simp only [bigOverflowFreeCode, hAR, hLF]; rfl
        | trap => rfl
    rw [← hInd fd.body.size fd.body (Nat.le_refl _) []]
    exact hmem
  have h1 : bigOverflowFreeCode cx0 f (cx0.retRep f) [] fd.body = true := by
    unfold overflowFree at hof
    have hmem := List.all_eq_true.mp hof (f, fd) hf
    exact hStep _ _ _ _ _ _ _ hmem
      (fun a => by cases a with | var _ => rfl | lit l => cases l <;> rfl | erased => rfl)
      (fun a t => by cases a with | var _ | erased => rfl | lit l => cases l with | str _ => rfl | nat _ => cases t with | bigNat => rfl | base r => cases r <;> rfl)
      (fun op as t => by
        have hEqWrap :
            ∀ (fP : BigCx → FunId → Prim → List Arg → BigRep → Bool)
              (fAR : BigCx → FunId → Arg → BigRep) (fLF : Arg → BigRep → Bool)
              (fBT : BigRep → Bool) (fWR : IxCC.Src.Width → Rep),
              fP cx0 f op as t = bigOverflowFreePrimOf fAR fLF fBT fWR cx0 f op as t →
              (∀ c g a, fAR c g a = bigArgRepOfPub c g a) →
              (∀ a r, fLF a r = litFitsBigTargetPub a r) →
              (∀ r, fBT r = isBoolTargetBigPub r) →
              (∀ w, fWR w = bigWordRepOf w) →
              fP cx0 f op as t = bigOverflowFreePrim cx0 f op as t := by
          intro fP fAR fLF fBT fWR hdef h1 h2 h3 h4
          have h1' : fAR = bigArgRepOfPub := funext fun c => funext fun g => funext (h1 c g)
          have h2' : fLF = litFitsBigTargetPub := funext fun a => funext (h2 a)
          have h3' : fBT = isBoolTargetBigPub := funext h3
          have h4' : fWR = bigWordRepOf := funext h4
          rw [hdef, h1', h2', h3', h4']
        exact hEqWrap _ _ _ _ _ rfl
          (fun _ _ a => by cases a with | var _ => rfl | lit l => cases l <;> rfl | erased => rfl)
          (fun a r => by cases a with | var _ | erased => rfl | lit l => cases l with | str _ => rfl | nat _ => cases r with | bigNat => rfl | base r' => cases r' <;> rfl)
          (fun r => by cases r with | bigNat => rfl | base r' => cases r' <;> rfl)
          (fun w => by cases w <;> rfl))
      (fun D k => ⟨_, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩)
      (fun c jps => by cases c <;> rfl)
      (fun alts jps => by cases alts with | nil => rfl | cons a _ => cases a; rfl)
      (fun o jps => by cases o <;> rfl)
  exact (bigOverflowFreeCode_sched_indep cx0 cx rfl rfl rfl rfl f (cx0.retRep f) fd.body []).symm.trans h1


/-- Extract `bigNoNarrowCode` for every function in `P` from `BigNatLower.noNarrowingCoerceBig`. -/
theorem noNarrowingCoerceBig_implies_bigNoNarrowCode {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {sched : CircuitSchedule}
    (hnn : noNarrowingCoerceBig P cert plan = true) {f : FunId} {fd : Fun} (hf : (f, fd) ∈ P.funList) :
    let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
    bigNoNarrowCode cx f (cx.retRep f) [] fd.body = true := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx0 : BigCx := { base := { P, cert, feat, sched := {} }, bigPlan := plan, fast }
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  have hStep :
      ∀ (fCode : BigCx → FunId → BigRep → List (JoinId × List Var) → Code → Bool)
        (fAlts : BigCx → FunId → BigRep → List (JoinId × List Var) → List Alt → Bool)
        (fOpt : BigCx → FunId → BigRep → List (JoinId × List Var) → Option Code → Bool)
        (fPrim : BigCx → FunId → Prim → List Arg → BigRep → Bool)
        (fSafeA : BigCx → FunId → Arg → BigRep → Bool)
        (fDCI : DataDecl CtorKey → CtorKey → Option (Nat × List Shape)),
        fCode cx0 f (cx0.retRep f) [] fd.body = true →
        (∀ a t, fSafeA cx0 f a t = isSafeArgCoerceBigPub cx0 f a t) →
        (∀ op as t, fPrim cx0 f op as t = bigNoNarrowPrim cx0 f op as t) →
        (∀ D k, ∃ fGo : Nat → List (CtorKey × List Shape) → Option (Nat × List Shape),
          fDCI D k = fGo 0 D.ctors ∧
          (∀ i, fGo i [] = none) ∧
          (∀ i k' fl rest, fGo i ((k', fl) :: rest) =
            if k' == k then some (i, fl) else fGo (i + 1) rest)) →
        (∀ c jps, fCode cx0 f (cx0.retRep f) jps c =
          match c with
          | .bind y r k =>
            let target := cx0.varRep f y
            let rhsOk : Bool := match r with
              | .arg a => fSafeA cx0 f a target
              | .prim op as => fPrim cx0 f op as target
              | .ctor c as =>
                match target with
                | .base (.enum _) => as.isEmpty
                | .base (.data d) =>
                  match cx0.fast.datasArr[d]? with
                  | some D =>
                    match fDCI D c.key with
                    | some (ci, fl) =>
                      as.length == fl.length &&
                      ((as.zip fl).zipIdx).all fun ((a, sh), fi) =>
                        fSafeA cx0 f a (cx0.dataFieldRep d ci fi sh)
                    | none => false
                  | none => false
                | _ =>
                  as.all (fSafeA cx0 f · (.base .obj)) &&
                  isSafeCoerceBig (.base .obj) target
              | .proj z c i =>
                match cx0.varRep f z with
                | .bigNat => isSafeCoerceBig .bigNat target
                | .base (.nat b) => isSafeCoerceBig (.base (.nat (min b natLimit))) target
                | .base .w8 => isSafeCoerceBig (.base (.nat 256)) target
                | .base .w16 => isSafeCoerceBig (.base (.nat 65536)) target
                | .base (.data d) =>
                  match cx0.fast.datasArr[d]? with
                  | some D =>
                    match fDCI D c with
                    | some (ci, fl) =>
                      match fl[i]? with
                      | some sh => isSafeCoerceBig (cx0.dataFieldRep d ci i sh) target
                      | none => false
                    | none => false
                  | none => false
                | .base .obj => isSafeCoerceBig (.base .obj) target
                | _ => false
              | .call g as =>
                match cx0.base.P.fun? g with
                | some gfd =>
                  as.length == gfd.params.length &&
                  ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
                    fSafeA cx0 f a (cx0.varRep g gp)) &&
                  isSafeCoerceBig (cx0.retRep g) target
                | none => false
            rhsOk && fCode cx0 f (cx0.retRep f) jps k
          | .jp j ps _ b k =>
            let jps' := (j, ps) :: jps
            fCode cx0 f (cx0.retRep f) jps' b && fCode cx0 f (cx0.retRep f) jps' k
          | .jmp j as =>
            match jps.lookup j with
            | some ps =>
              as.length == ps.length &&
              (ps.zip as).all fun (p, a) => fSafeA cx0 f a (cx0.varRep f p)
            | none => false
          | .case _ alts d =>
            fAlts cx0 f (cx0.retRep f) jps alts && fOpt cx0 f (cx0.retRep f) jps d
          | .ret a => fSafeA cx0 f a (cx0.retRep f)
          | .tcall g as =>
            match cx0.base.P.fun? g with
            | some gfd =>
              as.length == gfd.params.length &&
              ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
                fSafeA cx0 f a (cx0.varRep g gp)) &&
              isSafeCoerceBig (cx0.retRep g) (cx0.retRep f)
            | none => false
          | .trap => true) →
        (∀ alts jps, fAlts cx0 f (cx0.retRep f) jps alts =
          match alts with
          | [] => true
          | .mk _ b :: rest => fCode cx0 f (cx0.retRep f) jps b && fAlts cx0 f (cx0.retRep f) jps rest) →
        (∀ o jps, fOpt cx0 f (cx0.retRep f) jps o =
          match o with | none => true | some c => fCode cx0 f (cx0.retRep f) jps c) →
        bigNoNarrowCode cx0 f (cx0.retRep f) [] fd.body = true := by
    intro fCode fAlts fOpt fPrim fSafeA fDCI hmem hSA hPr hDCI hC hA hO
    have hdci : ∀ D k, fDCI D k = dataCtorIdxPub D k := dataCtorIdx_eq_pub fDCI hDCI
    have hInd : ∀ (n : Nat) (c : Code), c.size ≤ n → ∀ jps,
        fCode cx0 f (cx0.retRep f) jps c = bigNoNarrowCode cx0 f (cx0.retRep f) jps c := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro c hsz jps
        rw [hC c jps]
        cases c with
        | bind y r k =>
          have hk : k.size < n := by simp [Code.size] at hsz; omega
          simp only [bigNoNarrowCode, hSA, hPr, hdci, ih k.size hk k (Nat.le_refl _) jps]; rfl
        | jp j ps isRec b k =>
          have hb : b.size < n := by simp [Code.size] at hsz; omega
          have hk : k.size < n := by simp [Code.size] at hsz; omega
          simp only [bigNoNarrowCode, ih b.size hb b (Nat.le_refl _), ih k.size hk k (Nat.le_refl _)]
        | jmp _ _ => simp only [bigNoNarrowCode, hSA]; rfl
        | case _ alts d =>
          have halts : ∀ as : List Alt, Code.altsSize as < n →
              fAlts cx0 f (cx0.retRep f) jps as = bigNoNarrowAlts cx0 f (cx0.retRep f) jps as := by
            intro as; induction as with
            | nil => intro _; exact hA [] jps
            | cons a tl ihA =>
              intro ha; cases a with | mk _ b =>
                rw [hA]
                simp only [Code.altsSize] at ha
                simp only [bigNoNarrowAlts, ih b.size (by omega) b (Nat.le_refl _) jps, ihA (by omega)]
          have hd : fOpt cx0 f (cx0.retRep f) jps d = bigNoNarrowOpt cx0 f (cx0.retRep f) jps d := by
            rw [hO]
            cases d with
            | none => rfl
            | some c0 => simp only [Code.size, Code.optSize] at hsz; exact ih c0.size (by omega) c0 (Nat.le_refl _) jps
          simp only [Code.size] at hsz
          simp only [bigNoNarrowCode, halts alts (by omega), hd]
        | ret _ => simp only [bigNoNarrowCode, hSA]
        | tcall _ _ => simp only [bigNoNarrowCode, hSA]; rfl
        | trap => rfl
    rw [← hInd fd.body.size fd.body (Nat.le_refl _) []]
    exact hmem
  have h1 : bigNoNarrowCode cx0 f (cx0.retRep f) [] fd.body = true := by
    unfold noNarrowingCoerceBig at hnn
    have hmem := List.all_eq_true.mp hnn (f, fd) hf
    exact hStep _ _ _ _ _ _ hmem
      (fun a t => by cases a with | var _ | erased => rfl | lit l => cases l with | str _ => rfl | nat _ => cases t with | bigNat => rfl | base r => cases r <;> rfl)
      (fun op as t => by
        have hEqWrap :
            ∀ (fP : BigCx → FunId → Prim → List Arg → BigRep → Bool)
              (fAR : BigCx → FunId → Arg → BigRep) (fSA : BigCx → FunId → Arg → BigRep → Bool)
              (fBT : BigRep → Bool) (fWR : IxCC.Src.Width → Rep),
              fP cx0 f op as t = bigNoNarrowPrimOf fAR fSA fBT fWR cx0 f op as t →
              (∀ c g a, fAR c g a = bigArgRepOfPub c g a) →
              (∀ c g a r, fSA c g a r = isSafeArgCoerceBigPub c g a r) →
              (∀ r, fBT r = isBoolTargetBigPub r) →
              (∀ w, fWR w = bigWordRepOf w) →
              fP cx0 f op as t = bigNoNarrowPrim cx0 f op as t := by
          intro fP fAR fSA fBT fWR hdef h1 h2 h3 h4
          have h1' : fAR = bigArgRepOfPub := funext fun c => funext fun g => funext (h1 c g)
          have h2' : fSA = isSafeArgCoerceBigPub := funext fun c => funext fun g => funext fun a => funext (h2 c g a)
          have h3' : fBT = isBoolTargetBigPub := funext h3
          have h4' : fWR = bigWordRepOf := funext h4
          rw [hdef, h1', h2', h3', h4']
        exact hEqWrap _ _ _ _ _ rfl
          (fun _ _ a => by cases a with | var _ => rfl | lit l => cases l <;> rfl | erased => rfl)
          (fun _ _ a r => by cases a with | var _ | erased => rfl | lit l => cases l with | str _ => rfl | nat _ => cases r with | bigNat => rfl | base r' => cases r' <;> rfl)
          (fun r => by cases r with | bigNat => rfl | base r' => cases r' <;> rfl)
          (fun w => by cases w <;> rfl))
      (fun D k => ⟨_, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩)
      (fun c jps => by cases c <;> rfl)
      (fun alts jps => by cases alts with | nil => rfl | cons a _ => cases a; rfl)
      (fun o jps => by cases o <;> rfl)
  exact (bigNoNarrowCode_sched_indep cx0 cx rfl rfl rfl rfl f (cx0.retRep f) fd.body []).symm.trans h1


/-- Static discharge of `BigNatEvalWithinDom` when every unbounded `.nat` data field is `.bigNat`. -/
theorem bigNatEvalWithinDom_of_dataFieldsSafe {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hen : enumCtorsInTable P cert = true)
    (hsafe : bigDataFieldsSafe P cert plan = true) :
    BigNatEvalWithinDom P cert plan := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  intro hasBN d v _ hval hok hlim
  have hInd : ∀ (m : Nat) (d' : Nat) (u : Fir.Val), TypedForward.valDepth u ≤ m →
      fast.validDataArr.getD d' false = true →
      ValOk cert dummyEnc (.data d') u →
      (hasBN = false → ValWithinLimit u) →
      BigValFitsData P cert plan fast hasBN d' u := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro d' u hdep hvd hu hlimU
      cases hu with
      | @data _ D c fl fs hD hct hvals =>
        obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
        have hlen : fs.length = fl.length := (valsOk_length_eq hvals).symm
        have hmemD : (D, d') ∈ cert.datas.zipIdx := by
          have hget : cert.datas.zipIdx[d']? = some (D, d') := by
            rw [List.getElem?_zipIdx]; simpa [ShapeCert.data?] using hD
          exact List.mem_of_getElem? hget
        have hsafeD := List.all_eq_true.mp hsafe (D, d') hmemD
        simp only [fast, hvd, ↓reduceIte] at hsafeD
        have hmemCi : ((c.key, fl), ci) ∈ D.ctors.zipIdx := by
          have hget : D.ctors.zipIdx[ci]? = some ((c.key, fl), ci) := by
            rw [List.getElem?_zipIdx]; simp [hci]
          exact List.mem_of_getElem? hget
        have hsafeC := List.all_eq_true.mp hsafeD ((c.key, fl), ci) hmemCi
        have hvalAt : ∀ i (hi : i < fl.length),
            ValOk cert dummyEnc fl[i] (fs[i]'(hlen ▸ hi)) :=
          fun i hi => valsOk_getElem hvals i hi (hlen ▸ hi)
        have hlimAt : ∀ i (hi : i < fl.length),
            hasBN = false → ValWithinLimit (fs[i]'(hlen ▸ hi)) := by
          intro i hi hnb
          cases hlimU hnb with
          | ctor _ hfs => exact hfs _ (List.getElem_mem (hlen ▸ hi))
        have hrepAt : ∀ i (hi : i < fl.length),
            fast.repOf fl[i] = repOf P cert feat fl[i] ∧
            isNatCoreRep (repOf P cert feat fl[i]) = true :=
          fun i hi => (fastRepEnvOk_dataField hfok hD hct).2 fl[i] (List.getElem_mem hi)
        refine .ctor hD hci hlen ?_ ?_ ?_
        · intro i hi
          have hmemFi : (fl[i], i) ∈ fl.zipIdx := by
            have hget : fl.zipIdx[i]? = some (fl[i], i) := by rw [List.getElem?_zipIdx]; simp [hi]
            exact List.mem_of_getElem? hget
          have hsf := List.all_eq_true.mp hsafeC (fl[i], i) hmemFi
          dsimp only at hsf
          have hvo := hvalAt i hi
          obtain ⟨hrep, hcore⟩ := hrepAt i hi
          unfold bigDataFieldRep; rw [hrep]
          revert hsf hvo hcore
          generalize fl[i] = sh
          generalize fs[i]'(hlen ▸ hi) = v0
          intro hsf hvo hcore
          cases sh with
          | irr => cases hvo; simp [repOf, BigValFitsRep]
          | nat =>
            cases hvo
            simp [repOf, hsf, BigValFitsRep]
          | natLt b =>
            cases hvo with
            | natLt hnB =>
              cases hr : repOf P cert feat (.natLt b) with
              | w32 | w64 => rw [hr] at hcore; simp [isNatCoreRep] at hcore
              | nat b' =>
                by_cases hbig : plan.isBigDataField d' ci i = true
                · simp [hbig, BigValFitsRep]
                · have hbigF : plan.isBigDataField d' ci i = false := Bool.eq_false_iff.mpr hbig
                  simp only [hbigF, Bool.false_or, decide_eq_true_eq] at hsf
                  have hb' : b' = b := by
                    simp only [repOf] at hr
                    split at hr
                    · cases hr
                    · split at hr
                      · cases hr
                      · cases hr; rfl
                  simp only [hbigF, Bool.false_eq_true, ↓reduceIte, BigValFitsRep, hb']
                  exact Nat.lt_min.mpr ⟨hnB, lt_of_lt_of_le hnB hsf⟩
              | irr | w8 | w16 | «enum» _ | data _ | obj =>
                simp only [repOf] at hr
                split at hr
                · cases hr
                · split at hr
                  · cases hr
                  · split at hr <;> cases hr
          | word w =>
            cases hvo with
            | word hnW =>
              cases w with
              | w8 => simp [repOf, BigValFitsRep]; exact hnW
              | w16 => simp [repOf, BigValFitsRep]; exact hnW
              | w32 => simp [repOf, isNatCoreRep] at hcore
              | w64 => simp [repOf, isNatCoreRep] at hcore
          | «enum» ind =>
            cases hvo with
            | «enum» _ _ =>
              cases hv : validEnum P cert ind <;> simp [repOf, hv, BigValFitsRep]
          | data d2 =>
            cases hvo
            cases hv : validData P cert d2 <;> simp [repOf, hv, BigValFitsRep]
          | any | «fn» | inter _ _ | arr _ _ =>
            simp [repOf, BigValFitsRep]
        · intro i hi ind hfr
          have hvo := hvalAt i hi
          obtain ⟨hrep, _⟩ := hrepAt i hi
          unfold bigDataFieldRep at hfr; rw [hrep] at hfr
          have hrEq : repOf P cert feat fl[i] = .enum ind := by
            cases hr : repOf P cert feat fl[i] <;> rw [hr] at hfr <;> simp at hfr
            · split at hfr <;> cases hfr
            · cases hfr; rfl
          revert hvo hrEq
          generalize fl[i] = sh
          generalize fs[i]'(hlen ▸ hi) = v0
          intro hvo hrEq
          cases sh with
          | «enum» ind' =>
            cases hvo with
            | «enum» hE hmem =>
              simp only [repOf] at hrEq
              split at hrEq <;> cases hrEq
              obtain ⟨idx, entry, atIdx, keyEq, har0⟩ := enumCtorsInTable_lookup hen hE hmem
              exact ⟨_, _, idx, entry, hE, rfl, hmem, atIdx, keyEq, har0⟩
          | word w => cases w <;> simp [repOf] at hrEq
          | nat | irr | any | «fn» | inter _ _ | arr _ _ =>
            simp [repOf] at hrEq
          | natLt b =>
            simp only [repOf] at hrEq
            split at hrEq <;> [cases hrEq; (split at hrEq <;> [cases hrEq; (split at hrEq <;> cases hrEq)])]
          | data d2 =>
            simp only [repOf] at hrEq; split at hrEq <;> cases hrEq
        · intro i hi d2 hfr
          have hvo := hvalAt i hi
          obtain ⟨hrep, _⟩ := hrepAt i hi
          unfold bigDataFieldRep at hfr; rw [hrep] at hfr
          have hrEq : repOf P cert feat fl[i] = .data d2 := by
            cases hr : repOf P cert feat fl[i] <;> rw [hr] at hfr <;> simp at hfr
            · split at hfr <;> cases hfr
            · cases hfr; rfl
          have hvd2 : fast.validDataArr.getD d2 false = true :=
            (fastRepEnvOk_validData hfok d2).trans (TypedForward.repOf_eq_data_valid_fwd hrEq)
          have hshEq : fl[i] = .data d2 := by
            revert hrEq; generalize fl[i] = sh; intro hrEq
            cases sh with
            | data d2' =>
              simp only [repOf] at hrEq
              split at hrEq <;> cases hrEq; rfl
            | word w => cases w <;> simp [repOf] at hrEq
            | nat | irr | any | «fn» | inter _ _ | arr _ _ =>
              simp [repOf] at hrEq
            | natLt b =>
              simp only [repOf] at hrEq
              split at hrEq <;> [cases hrEq; (split at hrEq <;> [cases hrEq; (split at hrEq <;> cases hrEq)])]
            | «enum» ind' =>
              simp only [repOf] at hrEq; split at hrEq <;> cases hrEq
          have hdepLt : TypedForward.valDepth (fs[i]'(hlen ▸ hi)) < m :=
            lt_of_lt_of_le (TypedForward.valDepth_lt_ctor (List.getElem_mem (hlen ▸ hi))) hdep
          exact ih _ hdepLt d2 _ (Nat.le_refl _) hvd2 (hshEq ▸ hvo) (hlimAt i hi)
  exact hInd (TypedForward.valDepth v) d v (Nat.le_refl _) hval hok hlim


/-- Fully decidable static constructor for `BigNatForwardDom`. -/
theorem bigNatForwardDom_of_safe {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (hcore : bigCoreProgram P cert plan = true)
    (hlow : BigNatLower.forwardLowerable P cert plan = true)
    (hen : enumCtorsInTable P cert = true)
    (hnsj : noShadowJpProgram P = true)
    (hnrs : noRawNatSuccCtor P = true)
    (hsafe : (∀ d, usesObjToData P cert plan d = false) ∨ bigDataFieldsSafe P cert plan = true) :
    BigNatForwardDom P cert plan where
  core := hcore
  lowerable := hlow
  enumCtors := hen
  noShadowJp := hnsj
  noRawNatSucc := hnrs
  withinDom := hsafe.elim bigNatEvalWithinDom_of_noObjToData fun hs =>
    bigNatEvalWithinDom_of_dataFieldsSafe
      (by unfold bigCoreProgram at hcore; simp only [Bool.and_eq_true] at hcore; exact hcore.1.1.2)
      hen hs


private theorem bStateLe_mapM_tFunBigE {cx : BigCx} {wraps : List PtrEqWrapSpec} :
    ∀ {xs : List (FunId × Fun)} {st0 st1 : BState} {gs : List (List Lower.Fn)},
      (∀ f fd, (f, fd) ∈ xs → codeBigOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.funShapes f) fd.body = true) →
      xs.mapM (m := BLowerM) (fun (f, fd) => tFunBigE cx f fd (wraps.find? (·.fid == f))) st0 = .ok (gs, st1) →
      BStateLe st0 st1
  | [], st0, st1, _, _, hm => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨_, rfl⟩ := hm; exact BStateLe.refl _
  | (f, fd) :: tl, st0, st1, _, hok, hm => by
    rw [List.mapM_cons] at hm
    simp only [bind, StateT.bind, Except.bind] at hm
    cases h1 : tFunBigE cx f fd (wraps.find? (·.fid == f)) st0 with
    | error _ => simp [h1] at hm
    | ok r1 =>
      rcases r1 with ⟨g0, sa⟩; simp only [h1] at hm
      cases h2 : tl.mapM (m := BLowerM) (fun (f, fd) => tFunBigE cx f fd (wraps.find? (·.fid == f))) sa with
      | error _ => simp [h2] at hm
      | ok r2 =>
        rcases r2 with ⟨gtl, sb⟩
        simp only [h2, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨_, rfl⟩ := hm
        exact (tFunBigE_spec (hok f fd List.mem_cons_self) h1).1.trans
          (bStateLe_mapM_tFunBigE (fun f' fd' h' => hok f' fd' (List.mem_cons_of_mem _ h')) h2)


namespace Internal

theorem bStateLe_tEntryBigLimbE {cx : BigCx} {i : Nat} {f : FunId}
    {st0 st1 : BState} {res : Lower.Fn × BigRep}
    (h : tEntryBigLimbE cx i f st0 = .ok (res, st1)) : BStateLe st0 st1 := by
  have hDemObj : ∀ (d : Demand), DemandLe d { d with needObj := true } := fun d =>
    { DemandLe.refl d with needObj := fun _ => rfl }
  have hDemU64 : ∀ (d : Demand), DemandLe d { d with needU64Bitwise := true } := fun d =>
    { DemandLe.refl d with needU64Bitwise := fun _ => rfl }
  have hDemU56 : ∀ (d : Demand), DemandLe d { d with needCheckU56 := true } := fun d =>
    { DemandLe.refl d with needCheckU56 := fun _ => rfl }
  have hFlagBig : ∀ (s : BState), BFlagsLe s
      { s with needBigNat := true, base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } } := fun s =>
    { BFlagsLe.withBase s { s.base with demand := { s.base.demand with needU64Bitwise := true } } with
      needBigNat := fun _ => rfl }
  unfold tEntryBigLimbE at h
  have hStep :
      ∀ (fL : ∀ {α : Type}, Except String α → BLowerM α)
        (fMB : BLowerM Unit) (fM : (Demand → Demand) → BLowerM Unit) (fMR : BigRep → BLowerM Unit),
        (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
        (∀ s, fMB s = .ok ((), { s with needBigNat := true, base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
        (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
        (∀ r s, ∃ s', fMR r s = .ok ((), s') ∧ BStateLe s s') →
        (do
          let some fd := cx.base.P.fun? f | fL (throw s!"export {i}: function {f} is missing")
          unless f < cx.base.P.size do fL (throw s!"export {i}: function {f} outside program size")
          let paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
          let retR := cx.retRep f
          fMR retR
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
            result := cx.aiurTy retR
            body := callE (funName f) (paramPairs.map Prod.snd)
            isInline := false
          }, retR) : BLowerM _) st0 = .ok (res, st1) →
        BStateLe st0 st1 := by
    intro fL fMB fM fMR hfL hfMB hfM hfMR h0
    cases hfd : cx.base.P.fun? f with
    | none => simp [hfd, hfL, throw, throwThe, MonadExceptOf.throw] at h0
    | some fd =>
      simp only [hfd] at h0
      by_cases hlt : f < cx.base.P.size
      · simp only [hlt, ↓reduceIte, bind, StateT.bind, Except.bind] at h0
        obtain ⟨s1, hs1, hle1⟩ := hfMR (cx.retRep f) st0
        rw [hs1] at h0
        dsimp only at h0
        let stepFn : Nat × BigRep → BLowerM ((String × Lower.Ty) × Lower.Expr) := fun x =>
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
                fun ae => pure ((entryParamName x.1, (.field : Lower.Ty)), ae)
        have hStepLe : ∀ jp sA p sX, stepFn jp sA = .ok (p, sX) → BStateLe sA sX := by
          intro ⟨j, pr⟩ sA p sX hs
          dsimp only [stepFn] at hs
          cases pr with
          | bigNat =>
            simp only [StateT.bind, bind, Except.bind, hfMB, pure, StateT.pure, Except.pure] at hs
            cases hs
            exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hDemU64 _⟩, hFlagBig sA⟩
          | base rb =>
            cases rb with
            | w64 =>
              simp only [StateT.bind, bind, Except.bind, hfM, pure, StateT.pure, Except.pure] at hs
              cases hs
              exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hDemU64 _⟩, BFlagsLe.withBase _ _⟩
            | w32 =>
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
              obtain ⟨_, rfl⟩ := hs; exact BStateLe.refl _
            | irr | nat _ | w8 | w16 | «enum» _ | data _ | obj =>
              simp only [bind, StateT.bind, Except.bind, hfM] at hs
              set sA' : BState := { sA with base := { sA.base with demand := { sA.base.demand with needCheckU56 := true } } }
              cases hco : coerceBigE cx (.base (.nat natLimit)) (.base _)
                  (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j))) sA' with
              | error _ => rw [hco] at hs; cases hs
              | ok rc =>
                rcases rc with ⟨ae, sX'⟩
                rw [hco] at hs
                cases hs
                exact (⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hDemU56 _⟩, BFlagsLe.withBase _ _⟩ : BStateLe sA sA').trans
                  (coerceBigE_spec hco).1
        have hmapLe : ∀ (xs : List (Nat × BigRep)) sA sB ys,
            xs.mapM (m := BLowerM) stepFn sA = .ok (ys, sB) → BStateLe sA sB := by
          intro xs
          induction xs with
          | nil =>
            intro sA sB ys hm
            simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
            obtain ⟨_, rfl⟩ := hm; exact BStateLe.refl _
          | cons hd tl ih =>
            intro sA sB ys hm
            rw [List.mapM_cons] at hm
            simp only [bind, StateT.bind, Except.bind] at hm
            cases h1 : stepFn hd sA with
            | error _ => simp [h1] at hm
            | ok r1 =>
              rcases r1 with ⟨p0, sX⟩; simp only [h1] at hm
              cases h2 : tl.mapM (m := BLowerM) stepFn sX with
              | error _ => simp [h2] at hm
              | ok r2 =>
                rcases r2 with ⟨ptl, sY⟩
                simp only [h2, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                obtain ⟨_, rfl⟩ := hm
                exact (hStepLe hd sA p0 sX h1).trans (ih sX sY ptl h2)
        cases hm : List.mapM (m := BLowerM) stepFn
            ((List.range fd.params.length).zip ((fd.params.map (·.1)).map fun p => cx.varRep f p)) s1 with
        | error _ => rw [hm] at h0; cases h0
        | ok rm =>
          rcases rm with ⟨ys, s2⟩
          rw [hm] at h0; dsimp only at h0
          simp only [pure, StateT.pure, Except.pure] at h0
          cases h0
          exact hle1.trans (hmapLe _ s1 st1 ys hm)
      · simp only [hlt, ↓reduceIte, bind, StateT.bind, Except.bind] at h0
        rw [hfL] at h0; cases h0
  exact hStep _ _ _ _ (fun r _ => by cases r <;> rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun r s => by
      cases r with
      | bigNat => exact ⟨_, rfl, ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hDemU64 _⟩, hFlagBig s⟩⟩
      | base rb =>
        cases rb with
        | obj => exact ⟨_, rfl, ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hDemObj _⟩, BFlagsLe.withBase _ _⟩⟩
        | w64 => exact ⟨_, rfl, ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hDemU64 _⟩, BFlagsLe.withBase _ _⟩⟩
        | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ => exact ⟨_, rfl, BStateLe.refl _⟩) h


end Internal

private theorem bStateLe_mapM_entries {α : Type} {fE : Nat → FunId → BLowerM α}
    (hf : ∀ i f s0 a s1, fE i f s0 = .ok (a, s1) → BStateLe s0 s1) :
    ∀ {xs : List (Nat × FunId)} {s0 s1 : BState} {ys : List α},
      xs.mapM (m := BLowerM) (fun (i, f) => fE i f) s0 = .ok (ys, s1) → BStateLe s0 s1
  | [], s0, s1, _, hm => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨_, rfl⟩ := hm; exact BStateLe.refl _
  | (i, f) :: tl, s0, s1, _, hm => by
    rw [List.mapM_cons] at hm
    simp only [bind, StateT.bind, Except.bind] at hm
    cases h1 : fE i f s0 with
    | error _ => simp [h1] at hm
    | ok r1 =>
      rcases r1 with ⟨a, sa⟩; simp only [h1] at hm
      cases h2 : tl.mapM (m := BLowerM) (fun (i, f) => fE i f) sa with
      | error _ => simp [h2] at hm
      | ok r2 =>
        rcases r2 with ⟨ytl, sb⟩
        simp only [h2, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨_, rfl⟩ := hm
        exact (hf i f s0 a sa h1).trans (bStateLe_mapM_entries hf h2)


/-- Unified lowering inversion shared by non-empty `lowerProgramWithBigNat` (`tEntryBigE`)
and `lowerProgramWithBigNatPlanLimbEntry` (`tEntryBigLimbE`), extracting `BigFwdProgramState`
directly including `hHasObjBN` (with ZERO vacuity). -/
private theorem bigLower_inv_core {α : Type} {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (mkEntry : BigCx → Nat → FunId → BLowerM (Lower.Fn × α))
    (toBase : α → Rep)
    (hEntryLe : ∀ cx i f s0 a s1, mkEntry cx i f s0 = .ok (a, s1) → BStateLe s0 s1)
    (hcore : bigCoreProgram P cert plan = true)
    (hrun :
      (do
        unless allDistinct (P.ctors.map (·.key)) do
          throw "duplicate constructor key in constructor table"
        unless allDistinct (objCtorNames P) do
          throw "duplicate constructor name in constructor table"
        let feat := scanFeatures P
        let fast := buildFastRepEnv P cert feat
        let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
        let ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
        let repDataId (s : Shape) : Option Nat :=
          match fast.repOf s with | .data d => some d | _ => none
        let repEnumId (s : Shape) : Option IxCC.Src.CId :=
          match fast.repOf s with | .enum ind => some ind | _ => none
        let ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands
        let ((fns, entriesWithReps), st) ← (do
          for entry in cx.base.cert.datas.zipIdx do
            let D : IxCC.Shape.DataDecl CtorKey := entry.1
            let d : Nat := entry.2
            if cx.fast.validDataArr.getD d false then
              for ((_, fl), ci) in D.ctors.zipIdx do
                for (sh, fi) in fl.zipIdx do
                  (match cx.dataFieldRep d ci fi sh with
                   | .bigNat => fun (s : BState) => .ok ((), { s with
                       needBigNat := true
                       base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })
                   | .base .obj => fun (s : BState) => .ok ((), { s with
                       base := { s.base with demand := { s.base.demand with needObj := true } } })
                   | .base .w64 => fun (s : BState) => .ok ((), { s with
                       base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })
                   | .base _ => pure () : BLowerM Unit)
          let fnGroups ← P.funList.mapM fun (f, fd) =>
            tFunBigE cx f fd (ptrEqWraps.find? (·.fid == f))
          let entries ← ((List.range P.exports.length).zip P.exports).mapM fun (i, f) => mkEntry cx i f
          pure (fnGroups.flatten, entries) : BLowerM _).run {}
        let d := st.base.demand
        let needBigNat := st.needBigNat
        let usesRangeCheck :=
          d.needCheckU56 || d.needCheckU16 || d.needCheckU24 || d.needSubBorrow56 ||
          d.needMul56 || d.needDivMod56
        let tier :=
          if !sched.demandLink then .u64
          else if d.needU64Bitwise || needBigNat then .u64
          else tableTier feat sched usesRangeCheck
        let usePair := tier == .u32 || tier == .u64
        let helpers := demandedHelpers d usePair ++ objUnboxHelpersOf st ++ bigDemandedDataCoerceFns cx needBigNat d
        let enums :=
          TypedLower.enumDecls cx.base ++
          bigDataDecls cx ++
          (if d.needBytes || d.needObj then [Lower.bytesEnumDecl] else []) ++
          (if d.needObj then
            [if needBigNat then objEnumDeclWithBigNat P else Lower.objEnumDecl P]
           else [])
        let fns := fns.map IxCC.AiurBackend.Peephole.rewriteFn
        return ({
          program := { functions := entriesWithReps.map Prod.fst ++ fns ++ helpers, enums }
          tier
          exportReps := entriesWithReps.map fun (_, r) => toBase r
          demand := d
          cert
          exportIsBigNat := P.exports.map fun f => cx.retRep f == .bigNat
        }, plan) : Except String (LoweredProgram × BigNatPlan)) = .ok (lp, plan)) :
    ∃ (bps : BigFwdProgramState P cert sched lp plan) (entries : List (Lower.Fn × α)),
      bps.entryFns = entries.map Prod.fst ∧
      lp.exportReps = entries.map (fun (_, r) => toBase r) ∧
      lp.exportIsBigNat = P.exports.map (fun f => retBigRep P cert plan f == .bigNat) ∧
      (bps.stFinal.needBigNat = false → lpHasObjBN lp = false) ∧
      BigDataObjOk P cert plan bps.stFinal.base.demand ∧
      BStateLe bps.stFuns bps.stFinal ∧
      ((List.range P.exports.length).zip P.exports).mapM (m := BLowerM)
        (fun (i, f) => mkEntry
          { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } i f)
        bps.stFuns = .ok (entries, bps.stFinal) := by
  have hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true := by
    unfold bigCoreProgram at hcore; simp only [Bool.and_eq_true] at hcore; exact hcore.1.1.2
  have hcodeAll : ∀ f fd, (f, fd) ∈ P.funList →
      codeBigOk P cert (scanFeatures P) (bigFast P cert) (cert.fn f) fd.body = true := by
    unfold bigCoreProgram at hcore; simp only [Bool.and_eq_true] at hcore
    intro f fd hmem
    have h1 := List.all_eq_true.mp hcore.1.2 (f, fd) hmem
    simp only [Bool.and_eq_true] at h1; exact h1.2
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  let fMark : BigRep → BLowerM Unit := fun r =>
    match r with
    | .bigNat => fun s => .ok ((),
        { s with needBigNat := true, base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })
    | .base .obj => fun s => .ok ((), { s with base := { s.base with demand := { s.base.demand with needObj := true } } })
    | .base .w64 => fun s => .ok ((), { s with base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })
    | .base _ => StateT.pure ()
  have hMark : ∀ r s, ∃ s', fMark r s = .ok ((), s') ∧ s'.base.lifted = s.base.lifted ∧
      (s.needBigNat = true → s'.needBigNat = true) ∧ (r = .bigNat → s'.needBigNat = true) ∧
      (s.base.demand.needObj = true → s'.base.demand.needObj = true) ∧
      (r = .base .obj → s'.base.demand.needObj = true) := by
    intro r s; cases r with
    | bigNat => exact ⟨_, rfl, rfl, fun _ => rfl, fun _ => rfl, id, fun h => (by cases h)⟩
    | base rb =>
      cases rb with
      | obj => exact ⟨_, rfl, rfl, id, fun h => (by cases h), fun _ => rfl, fun _ => rfl⟩
      | w64 => exact ⟨_, rfl, rfl, id, fun h => (by cases h), id, fun h => (by cases h)⟩
      | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ =>
        exact ⟨_, rfl, rfl, id, fun h => (by cases h), id, fun h => (by cases h)⟩
  by_cases hk : allDistinct (P.ctors.map (·.key)) = true
  · simp only [hk, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hrun
    by_cases hn : allDistinct (objCtorNames P) = true
    · simp only [hn, ↓reduceIte] at hrun
      have hForS : ∀ {β : Type} (xs : List β) (hitB hitO : β → Prop) (body : β → BLowerM (ForInStep PUnit)),
          (∀ a s, ∃ s', body a s = .ok (ForInStep.yield PUnit.unit, s') ∧
            s'.base.lifted = s.base.lifted ∧ (s.needBigNat = true → s'.needBigNat = true) ∧
            (hitB a → s'.needBigNat = true) ∧
            (s.base.demand.needObj = true → s'.base.demand.needObj = true) ∧
            (hitO a → s'.base.demand.needObj = true)) →
          ∀ s, ∃ s', (forIn xs PUnit.unit (fun a _ => body a) : BLowerM PUnit) s =
            .ok (PUnit.unit, s') ∧ s'.base.lifted = s.base.lifted ∧
            (s.needBigNat = true → s'.needBigNat = true) ∧
            ((∃ a ∈ xs, hitB a) → s'.needBigNat = true) ∧
            (s.base.demand.needObj = true → s'.base.demand.needObj = true) ∧
            ((∃ a ∈ xs, hitO a) → s'.base.demand.needObj = true) := by
        intro β xs hitB hitO body hbody
        induction xs with
        | nil =>
          intro s
          exact ⟨s, rfl, rfl, id, fun ⟨_, hm, _⟩ => (by cases hm), id, fun ⟨_, hm, _⟩ => (by cases hm)⟩
        | cons a tl ih =>
          intro s
          obtain ⟨s1, h1, hlf1, hm1, hh1, ho1, hho1⟩ := hbody a s
          obtain ⟨s2, h2, hlf2, hm2, hh2, ho2, hho2⟩ := ih s1
          refine ⟨s2, ?_, hlf2.trans hlf1, fun hb => hm2 (hm1 hb), ?_, fun ho => ho2 (ho1 ho), ?_⟩
          · simp only [forIn, List.forIn'_cons, bind, StateT.bind, Except.bind, h1]; exact h2
          · rintro ⟨x, hx, hhit⟩
            rcases List.mem_cons.mp hx with rfl | htl
            · exact hm2 (hh1 hhit)
            · exact hh2 ⟨x, htl, hhit⟩
          · rintro ⟨x, hx, hhit⟩
            rcases List.mem_cons.mp hx with rfl | htl
            · exact ho2 (hho1 hhit)
            · exact hho2 ⟨x, htl, hhit⟩
      let datasLoop : BLowerM PUnit :=
        forIn cert.datas.zipIdx PUnit.unit fun entry _ =>
          if fast.validDataArr.getD entry.2 false = true then
            StateT.bind
              (forIn entry.1.ctors.zipIdx PUnit.unit fun x _ =>
                StateT.bind
                  (forIn x.1.2.zipIdx PUnit.unit fun x_1 _ =>
                    StateT.bind (fMark (cx.dataFieldRep entry.2 x.2 x_1.2 x_1.1)) fun _ =>
                      StateT.pure (ForInStep.yield PUnit.unit))
                  fun _ => StateT.pure (ForInStep.yield PUnit.unit))
              fun _ => StateT.pure (ForInStep.yield PUnit.unit)
          else StateT.pure (ForInStep.yield PUnit.unit)
      have hDatas : ∃ stDatas : BState,
          datasLoop {} = .ok (PUnit.unit, stDatas) ∧
          stDatas.base.lifted = [] ∧
          (∀ d D ci k fl fi sh, cert.data? d = some D → fast.validDataArr.getD d false = true →
            D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
            bigDataFieldRep plan fast d ci fi sh = .bigNat → stDatas.needBigNat = true) ∧
          BigDataObjOk P cert plan stDatas.base.demand := by
        have hOuter := hForS cert.datas.zipIdx
          (fun entry => fast.validDataArr.getD entry.2 false = true ∧
            ∃ ci k fl fi sh, entry.1.ctors[ci]? = some (k, fl) ∧ fl[fi]? = some sh ∧
              cx.dataFieldRep entry.2 ci fi sh = .bigNat)
          (fun entry => fast.validDataArr.getD entry.2 false = true ∧
            ∃ ci k fl fi sh, entry.1.ctors[ci]? = some (k, fl) ∧ fl[fi]? = some sh ∧
              cx.dataFieldRep entry.2 ci fi sh = .base .obj)
          (fun entry =>
            if fast.validDataArr.getD entry.2 false = true then
              StateT.bind
                (forIn entry.1.ctors.zipIdx PUnit.unit fun x _ =>
                  StateT.bind
                    (forIn x.1.2.zipIdx PUnit.unit fun x_1 _ =>
                      StateT.bind (fMark (cx.dataFieldRep entry.2 x.2 x_1.2 x_1.1)) fun _ =>
                        StateT.pure (ForInStep.yield PUnit.unit))
                    fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                fun _ => StateT.pure (ForInStep.yield PUnit.unit)
            else StateT.pure (ForInStep.yield PUnit.unit))
          (fun entry s => by
            by_cases hvd : fast.validDataArr.getD entry.2 false = true
            · simp only [hvd, ↓reduceIte]
              have hMid := hForS entry.1.ctors.zipIdx
                (fun x => ∃ fi sh, x.1.2[fi]? = some sh ∧ cx.dataFieldRep entry.2 x.2 fi sh = .bigNat)
                (fun x => ∃ fi sh, x.1.2[fi]? = some sh ∧ cx.dataFieldRep entry.2 x.2 fi sh = .base .obj)
                (fun x =>
                  StateT.bind
                    (forIn x.1.2.zipIdx PUnit.unit fun x_1 _ =>
                      StateT.bind (fMark (cx.dataFieldRep entry.2 x.2 x_1.2 x_1.1)) fun _ =>
                        StateT.pure (ForInStep.yield PUnit.unit))
                    fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                (fun x s1 => by
                  rcases x with ⟨⟨_, fl⟩, ci⟩
                  have hIn := hForS fl.zipIdx
                    (fun sf => cx.dataFieldRep entry.2 ci sf.2 sf.1 = .bigNat)
                    (fun sf => cx.dataFieldRep entry.2 ci sf.2 sf.1 = .base .obj)
                    (fun sf =>
                      StateT.bind (fMark (cx.dataFieldRep entry.2 ci sf.2 sf.1)) fun _ =>
                        StateT.pure (ForInStep.yield PUnit.unit))
                    (fun sf s2 => by
                      rcases sf with ⟨sh, fi⟩
                      obtain ⟨s3, h3, hlf3, hm3, hh3, ho3, hho3⟩ := hMark (cx.dataFieldRep entry.2 ci fi sh) s2
                      refine ⟨s3, ?_, hlf3, hm3, hh3, ho3, hho3⟩
                      simp only [StateT.bind, bind, Except.bind, StateT.pure, pure, Except.pure, h3])
                    s1
                  obtain ⟨s2, h2, hlf2, hm2, hh2, ho2, hho2⟩ := hIn
                  refine ⟨s2, ?_, hlf2, hm2, ?_, ho2, ?_⟩
                  · simp only [StateT.bind, bind, Except.bind, StateT.pure, pure, Except.pure, h2]
                  · rintro ⟨fi, sh, hfi, hbn⟩
                    apply hh2
                    refine ⟨(sh, fi), ?_, hbn⟩
                    have hget : fl.zipIdx[fi]? = some (sh, fi) := by rw [List.getElem?_zipIdx]; simp [hfi]
                    exact List.mem_of_getElem? hget
                  · rintro ⟨fi, sh, hfi, hobj⟩
                    apply hho2
                    refine ⟨(sh, fi), ?_, hobj⟩
                    have hget : fl.zipIdx[fi]? = some (sh, fi) := by rw [List.getElem?_zipIdx]; simp [hfi]
                    exact List.mem_of_getElem? hget)
                s
              obtain ⟨s1, h1, hlf1, hm1, hh1, ho1, hho1⟩ := hMid
              refine ⟨s1, ?_, hlf1, hm1, ?_, ho1, ?_⟩
              · simp only [StateT.bind, bind, Except.bind, StateT.pure, pure, Except.pure, h1]
              · rintro ⟨_, ci, k, fl, fi, sh, hci, hfi, hbn⟩
                apply hh1
                refine ⟨((k, fl), ci), ?_, fi, sh, hfi, hbn⟩
                have hget : entry.1.ctors.zipIdx[ci]? = some ((k, fl), ci) := by rw [List.getElem?_zipIdx]; simp [hci]
                exact List.mem_of_getElem? hget
              · rintro ⟨_, ci, k, fl, fi, sh, hci, hfi, hobj⟩
                apply hho1
                refine ⟨((k, fl), ci), ?_, fi, sh, hfi, hobj⟩
                have hget : entry.1.ctors.zipIdx[ci]? = some ((k, fl), ci) := by rw [List.getElem?_zipIdx]; simp [hci]
                exact List.mem_of_getElem? hget
            · simp only [hvd, Bool.false_eq_true, ↓reduceIte]
              exact ⟨s, rfl, rfl, id, fun ⟨h1, _⟩ => h1.elim, id, fun ⟨h1, _⟩ => h1.elim⟩)
          {}
        obtain ⟨stD, hDrun, hDlf, _, hDhitB, _, hDhitO⟩ := hOuter
        refine ⟨stD, hDrun, hDlf, fun d D ci k fl fi sh hD hvd hci hfi hfr => hDhitB ?_,
          fun d D ci k fl fi sh hD hvd hci hfi hfr => hDhitO ?_⟩
        · refine ⟨(D, d), ?_, hvd, ci, k, fl, fi, sh, hci, hfi, hfr⟩
          have hget : cert.datas.zipIdx[d]? = some (D, d) := by
            rw [List.getElem?_zipIdx]; simpa [ShapeCert.data?] using hD
          exact List.mem_of_getElem? hget
        · refine ⟨(D, d), ?_, hvd, ci, k, fl, fi, sh, hci, hfi, hfr⟩
          have hget : cert.datas.zipIdx[d]? = some (D, d) := by
            rw [List.getElem?_zipIdx]; simpa [ShapeCert.data?] using hD
          exact List.mem_of_getElem? hget
      obtain ⟨stDatas, hDatasRun, hlfD, hdmD, hdmO⟩ := hDatas
      split at hrun
      · cases hrun
      · rename_i v hRunV
        rcases v with ⟨⟨fns, entries⟩, stFinal⟩
        simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, _⟩ := hrun
        simp only [StateT.run, StateT.bind, bind, Except.bind, StateT.pure, pure, Except.pure] at hRunV
        rw [show (forIn cert.datas.zipIdx PUnit.unit fun entry _ =>
          if fast.validDataArr.getD entry.2 false = true then
            StateT.bind
              (forIn entry.1.ctors.zipIdx PUnit.unit fun x _ =>
                StateT.bind
                  (forIn x.1.2.zipIdx PUnit.unit fun x_1 _ =>
                    StateT.bind (fMark (cx.dataFieldRep entry.2 x.2 x_1.2 x_1.1)) fun _ =>
                      StateT.pure (ForInStep.yield PUnit.unit))
                  fun _ => StateT.pure (ForInStep.yield PUnit.unit))
              fun _ => StateT.pure (ForInStep.yield PUnit.unit)
          else StateT.pure (ForInStep.yield PUnit.unit)) {} = Except.ok (PUnit.unit, stDatas) from hDatasRun] at hRunV
        dsimp only at hRunV
        cases hfg : P.funList.mapM (m := BLowerM) (fun x =>
            tFunBigE cx x.1 x.2 ((PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData
              (fun s => match fast.repOf s with | .data d => some d | _ => none)
              (fun s => match fast.repOf s with | .enum ind => some ind | _ => none)
              (PtrEqReflect.discoverPtrEqCands P cert)).find? (·.fid == x.1))) stDatas with
        | error _ => rw [hfg] at hRunV; cases hRunV
        | ok r1 =>
          rcases r1 with ⟨fnGroups, stFuns⟩
          rw [hfg] at hRunV; dsimp only at hRunV
          cases hen : ((List.range P.exports.length).zip P.exports).mapM (m := BLowerM)
              (fun x => mkEntry cx x.1 x.2) stFuns with
          | error _ => rw [hen] at hRunV; cases hRunV
          | ok r2 =>
            rcases r2 with ⟨entries', stFinal'⟩
            rw [hen] at hRunV; dsimp only at hRunV
            cases hRunV
            have hleFF : BStateLe stFuns stFinal := bStateLe_mapM_entries (hEntryLe cx) hen
            have hleDF : BStateLe stDatas stFinal :=
              (bStateLe_mapM_tFunBigE hcodeAll hfg).trans hleFF
            refine ⟨{
              stDatas, stFuns, stFinal, fnGroups
              entryFns := entries.map Prod.fst
              keysNd := (Lower.allDistinct_iff_nodup _).mp hk
              namesNd := (Lower.allDistinct_iff_nodup _).mp hn
              liftedDatas := hlfD
              hDatasMarkBig := hdmD
              hDatasMarkFinal := fun d D ci k fl fi sh hD hvd hci hfi hfr =>
                hleDF.flags.needBigNat (hdmD d D ci k fl fi sh hD hvd hci hfi hfr)
              hDatasMarkW64 := fun d D ci k fl fi sh hD _ hci hfi hfr =>
                False.elim ((bigDataFieldRep_ne_w32_w64_of_fastOk hfok hD hci hfi).1 hfr)
              hDatasMarkW32 := fun d D ci k fl fi sh hD _ hci hfi hfr =>
                False.elim ((bigDataFieldRep_ne_w32_w64_of_fastOk hfok hD hci hfi).2 hfr)
              hFuns := hfg
              hDemand := rfl
              hCert := rfl
              hHasObjBN := fun hobj hbn => by
                apply lpHasObjBN_of_objEnumDeclWithBigNat
                simp only [hobj, hbn, ↓reduceIte, List.mem_append, List.mem_singleton]
                exact Or.inr rfl
              hTier := rfl
              hFuncs := rfl }, entries, rfl, rfl, rfl, ?_,
              fun d D ci k fl fi sh hD hvd hci hfi hfr =>
                hleDF.base.demand.needObj (hdmO d D ci k fl fi sh hD hvd hci hfi hfr),
              hleFF, hen⟩
            intro hbnF
            dsimp only at hbnF
            unfold lpHasObjBN
            rw [List.any_eq_false]
            intro ed hed
            dsimp only at hed
            simp only [List.mem_append] at hed
            have hneEnum : ∀ ind, enumName ind ≠ objName := fun ind heq => by
              have := congrArg (fun s => s.toList.head?) heq
              simp [enumName, objName] at this
            have hneData : ∀ d, dataName d ≠ objName := fun d heq => by
              have := congrArg (fun s => s.toList.head?) heq
              simp [dataName, objName] at this
            rcases hed with ((hE | hD) | hB) | hO
            · unfold TypedLower.enumDecls at hE
              obtain ⟨⟨ind, ks⟩, _, hfm⟩ := List.mem_filterMap.mp hE
              cases hve : validEnum P cert ind <;> simp [hve] at hfm
              subst hfm; simp [hneEnum]
            · unfold bigDataDecls at hD
              obtain ⟨⟨D, d⟩, _, hfm⟩ := List.mem_filterMap.mp hD
              cases hvd : (buildFastRepEnv P cert (scanFeatures P)).validDataArr.getD d false <;> simp [hvd] at hfm
              subst hfm; simp [hneData]
            · split at hB
              · simp only [List.mem_singleton] at hB; subst hB
                simp [Lower.bytesEnumDecl, bytesName, objName]
              · cases hB
            · split at hO
              · simp only [List.mem_singleton] at hO; subst hO
                intro hc
                rw [hbnF] at hc
                dsimp only [Lower.objEnumDecl] at hc
                have hObjEq : (objName == objName) = true := beq_self_eq_true objName
                rw [ite_eq_right (fun h => by cases h), hObjEq, Bool.true_and, List.any_eq_true] at hc
                obtain ⟨c, hcMem, hcEq⟩ := hc
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hcMem
                rcases hcMem with (rfl | rfl | rfl) | ⟨⟨e, idx⟩, _, rfl⟩
                · simp at hcEq
                · simp at hcEq
                · simp at hcEq
                · simp [ctorNameOf_ne_BN] at hcEq
              · cases hO
    · have hnf : allDistinct (objCtorNames P) = false := Bool.eq_false_iff.mpr hn
      simp [hnf, throw, throwThe, MonadExceptOf.throw] at hrun
  · have hkf : allDistinct (P.ctors.map (·.key)) = false := Bool.eq_false_iff.mpr hk
    simp [hkf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrun


/-- Extract `BigFwdProgramState` + `tEntryBigE` entries from non-empty `lowerProgramWithBigNat`. -/
theorem bigFwdProgramState_of_standard {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (h : lowerProgramWithBigNat P cert sched = .ok (lp, plan))
    (hne : plan.isEmpty = false)
    (hcore : bigCoreProgram P cert plan = true) :
    ∃ (bps : BigFwdProgramState P cert sched lp plan) (entries : List (Lower.Fn × Rep)),
      bps.entryFns = entries.map Prod.fst ∧
      lp.exportReps = entries.map Prod.snd ∧
      lp.exportIsBigNat = P.exports.map (fun f => retBigRep P cert plan f == .bigNat) ∧
      (bps.stFinal.needBigNat = false → lpHasObjBN lp = false) ∧
      BigDataObjOk P cert plan bps.stFinal.base.demand ∧
      BStateLe bps.stFuns bps.stFinal ∧
      ((List.range P.exports.length).zip P.exports).mapM (m := BLowerM)
        (fun (i, f) => tEntryBigE
          { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } i f)
        bps.stFuns = .ok (entries, bps.stFinal) := by
  have hplanEq : plan = BigNatLower.inferBigNatPlanFast P cert sched (bigFast P cert) :=
    (bigLowerProgram_inv h hne).1
  subst hplanEq
  unfold lowerProgramWithBigNat at h
  simp only [bigFast] at hne
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  exact bigLower_inv_core tEntryBigE id (fun _ _ _ _ _ _ he => (tEntryBigE_spec he).1) hcore h


/-- Extract `BigFwdProgramState` + `tEntryBigLimbE` entries from `lowerProgramWithBigNatPlanLimbEntry`. -/
theorem bigFwdProgramState_of_limbEntry {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (h : lowerProgramWithBigNatPlanLimbEntry P cert plan sched = .ok (lp, plan))
    (hcore : bigCoreProgram P cert plan = true) :
    ∃ (bps : BigFwdProgramState P cert sched lp plan) (entries : List (Lower.Fn × BigRep)),
      bps.entryFns = entries.map Prod.fst ∧
      lp.exportReps = entries.map (fun (_, r) => r.toBaseRep) ∧
      lp.exportIsBigNat = P.exports.map (fun f => retBigRep P cert plan f == .bigNat) ∧
      (bps.stFinal.needBigNat = false → lpHasObjBN lp = false) ∧
      BigDataObjOk P cert plan bps.stFinal.base.demand ∧
      BStateLe bps.stFuns bps.stFinal ∧
      ((List.range P.exports.length).zip P.exports).mapM (m := BLowerM)
        (fun (i, f) => tEntryBigLimbE
          { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } i f)
        bps.stFuns = .ok (entries, bps.stFinal) := by
  unfold lowerProgramWithBigNatPlanLimbEntry at h
  exact bigLower_inv_core tEntryBigLimbE BigRep.toBaseRep
    (fun _ _ _ _ _ _ he => bStateLe_tEntryBigLimbE he) hcore h


end


end IxCC.AiurBackend.BigNatForward
