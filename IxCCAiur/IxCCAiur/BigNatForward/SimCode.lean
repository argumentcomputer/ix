import IxCCAiur.BigNatForward.SimState
import IxCCAiur.BigNatForward.SimCoerce
import IxCCAiur.BigNatForward.SimScope

/-! # `BigNatForward` Forward Simulation Shard: `SimCode` -/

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

private theorem evalExprN_load_ptr_data_big_fwd {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F}
    {h : Heap F} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {z : Var} {nz : String} {did : Nat}
    (hlook : vm.lookup z = some (nz, .base (.data did)))
    (hptr : fast.isPtrData did = true)
    (henv : BEnvRel P cert plan fast h vm ρ locals)
    (hcov : BArgCovered vm locals (.var z)) :
    ∃ vz wNode, ρ.get? z = some vz ∧
      BigNatWholeProof.BTVRDataNode P cert plan fast h did vz wNode ∧
      EvalExprN world 0 [] locals (.load (.var nz)) h wNode h ∧
      (noObjBNHeap h = true → noObjBNVal wNode = true) := by
  obtain ⟨wz, hloc⟩ := hcov nz (.base (.data did)) hlook
  obtain ⟨vz, hρz, hbtvr⟩ := henv.rel z nz (.base (.data did)) wz hlook hloc
  rcases BigNatWholeProof.BTVR_data_unbox hbtvr with ⟨hnp, _⟩ | ⟨_, addr, wNode, rfl, hget, hnode⟩
  · rw [hptr] at hnp; cases hnp
  · refine ⟨vz, wNode, hρz, hnode,
      .load (value := .ptr (.enum (dataQName did)) addr) (.var hloc) (by
        have hty : wNode.type = .enum (dataQName did) := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hnode; simp
        simp [loadValue, hget, hty]),
      fun hh => ?_⟩
    exact noObjBNVals_mem hh (List.mem_of_getElem? hget)


private theorem preloadBigProj?_some_big {cx : BigCx} {vm : BVarMap} {loaded : LoadedMap}
    {x : Var} {r : Rhs} {k : Code} {z : Var} {nzNm : String} {d : Nat}
    (h : preloadBigProj? cx vm loaded x r k = some (z, nzNm, d)) :
    x ≠ z ∧ vm.lookup z = some (nzNm, .base (.data d)) ∧ cx.isPtrData d = true ∧
    ∃ c i, r = .proj z c i := by
  unfold preloadBigProj? at h
  cases r with
  | proj z0 c i =>
    simp only at h
    by_cases hcond : ((x != z0) && TypedLower.codeProjectsVar z0 k) = true
    · simp only [hcond, ↓reduceIte] at h
      cases hlook : vm.lookup z0 with
      | none => simp [hlook] at h
      | some nr =>
        rcases nr with ⟨nm0, r0⟩
        simp only [hlook] at h
        cases r0 with
        | bigNat => simp at h
        | base rb =>
          cases rb with
          | data d0 =>
            simp only at h
            by_cases hp : (cx.isPtrData d0 && (TypedLower.lookupLoaded loaded z0 d0).isNone) = true
            · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, bne_iff_ne] at hcond hp
              exact ⟨hcond.1, hlook, hp.1, c, i, rfl⟩
            · simp [hp] at h
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj => simp at h
    · simp [hcond] at h
  | arg _ | ctor _ _ | prim _ _ | call _ _ => simp at h


omit [DecidableEq F] in
private theorem arg_fwd_preconds_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {fid : FunId}
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {vm : BVarMap} {ρ : Env} {locals : Environment F Nat} {h : Heap F}
    {a : Arg} {v : Fir.Val} {σ : Shape} {target : BigRep}
    (hvmCore : BVarMapBigCore vm)
    (hvmDom : BVarMapDom vm ρ)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid vm)
    (hvmNotBig : bps.stFinal.needBigNat = false → ∀ p ∈ vm, p.2.2 ≠ .bigNat)
    (hvmValidData : ∀ p ∈ vm, ∀ d, p.2.2 = .base (.data d) → (bigFast P cert).validDataArr.getD d false = true)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgCovered vm locals a)
    (haEv : a.eval ρ = some v)
    (hvOk : ValOk cert dummyEnc σ v)
    (hrep : (bigFast P cert).repOf σ = repOf P cert (scanFeatures P) σ)
    (htCore : isBigCoreRep target = true)
    (htNotBig : bps.stFinal.needBigNat = false → target ≠ .bigNat)
    (htarg : target = .base ((bigFast P cert).repOf σ) ∨
             (target = .bigNat ∧ ∃ b, repOf P cert (scanFeatures P) σ = .nat b))
    (hsafe : isSafeArgCoerceBigPub { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid a target = true)
    (hlitFit : litFitsBigTargetPub a target = true)
    (huses : ∀ d, argUsesObjToData { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid d a target = true →
      usesObjToData P cert plan d = true)
    (hnoBN : bps.stFinal.needBigNat = false → NoObjBNEnv h locals) :
    BigArgSafe vm a target ∧
    (bps.stFinal.needBigNat = false → ValWithinLimit v) ∧
    BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target v := by
  let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  have hnoBigField : bps.stFinal.needBigNat = false → ∀ d D ci k fl fi sh, cert.data? d = some D →
      (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh ≠ .bigNat := fun hbnF d D ci k fl fi sh hD hvd hci hfi hEq =>
    absurd (bps.hDatasMarkFinal d D ci k fl fi sh hD hvd hci hfi hEq) (by rw [hbnF]; decide)
  have hArgSafe : BigArgSafe vm a target := by
    cases a with
    | var z =>
      intro nz rZ hl
      have hrEq := hvmMatch z nz rZ hl
      subst hrEq
      simpa [isSafeArgCoerceBigPub, bigArgRepOfPub] using hsafe
    | lit l =>
      cases l with
      | nat n =>
        cases target with
        | bigNat => trivial
        | base rb =>
          cases rb with
          | w64 => trivial
          | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
            simpa [BigArgSafe, isSafeArgCoerceBigPub, bigArgRepOfPub] using hsafe
      | str _ => simpa [BigArgSafe, isSafeArgCoerceBigPub, bigArgRepOfPub] using hsafe
    | erased => simpa [BigArgSafe, isSafeArgCoerceBigPub, bigArgRepOfPub] using hsafe
  have hLim : bps.stFinal.needBigNat = false → ValWithinLimit v := by
    intro hbnF
    cases a with
    | var z =>
      simp only [Fir.Arg.eval] at haEv
      have hdom := hvmDom z v haEv
      cases hl : vm.lookup z with
      | none => simp [hl] at hdom
      | some nr =>
        rcases nr with ⟨nz, rZ⟩
        obtain ⟨wz, hloc⟩ := hcov nz rZ hl
        obtain ⟨vz, hρz, hbtvr⟩ := henv.rel z nz rZ wz hl hloc
        rw [haEv, Option.some.injEq] at hρz; subst hρz
        have hnb := hnoBN hbnF
        exact btvr_valWithinLimit_of_noBN dom.fastOk (hnoBigField hbnF) hnb.1 hbtvr
          (hvmCore z nz rZ hl) (hvmNotBig hbnF (z, (nz, rZ)) (mem_of_lookup_eq_some_fwd hl))
          (hvmValidData (z, (nz, rZ)) (mem_of_lookup_eq_some_fwd hl)) (hnb.2 nz wz hloc)
    | lit l =>
      simp only [Fir.Arg.eval, Option.some.injEq] at haEv; subst haEv
      cases l with
      | str _ => exact .str _
      | nat n =>
        have htNB : target ≠ .bigNat := htNotBig hbnF
        cases target with
        | bigNat => exact False.elim (htNB rfl)
        | base rb =>
          cases rb with
          | w64 => simp [isBigCoreRep, isNatCoreRep] at htCore
          | w32 =>
            simp only [litFitsBigTargetPub, decide_eq_true_eq] at hlitFit
            exact .nat (lt_trans hlitFit (by decide))
          | w16 =>
            simp only [litFitsBigTargetPub, decide_eq_true_eq] at hlitFit
            exact .nat (lt_trans hlitFit (by decide))
          | w8 =>
            simp only [litFitsBigTargetPub, decide_eq_true_eq] at hlitFit
            exact .nat (lt_trans hlitFit (by decide))
          | nat b =>
            simp only [litFitsBigTargetPub, decide_eq_true_eq] at hlitFit
            exact .nat (lt_of_lt_of_le hlitFit (Nat.min_le_right b natLimit))
          | obj =>
            simp only [litFitsBigTargetPub, decide_eq_true_eq] at hlitFit
            exact .nat hlitFit
          | irr | «enum» _ | data _ =>
            rcases htarg with hEq | ⟨hEq, _⟩
            · have hEq' : (bigFast P cert).repOf σ = _ := BigRep.base.inj hEq.symm
              rw [hrep] at hEq'
              cases σ with
              | irr => cases hvOk
              | «enum» _ => cases hvOk
              | data _ => cases hvOk
              | nat | any | «fn» | inter _ _ | arr _ _ => simp [repOf] at hEq'
              | word w => cases w <;> simp [repOf] at hEq'
              | natLt _ =>
                simp only [repOf] at hEq'
                repeat (split at hEq' <;> try cases hEq')
                try cases hEq'
            · cases hEq
    | erased => simp only [Fir.Arg.eval, Option.some.injEq] at haEv; subst haEv; exact .erased
  refine ⟨hArgSafe, hLim, bFwdTargetOk_of_valOk_gen dom hvOk hrep htarg ?_⟩
  intro d htd
  cases a with
  | var z =>
    simp only [Fir.Arg.eval] at haEv
    have hdom := hvmDom z v haEv
    cases hl : vm.lookup z with
    | none => simp [hl] at hdom
    | some nr =>
      rcases nr with ⟨nz, rZ⟩
      have hrEq : rZ = cx.varRep fid z := hvmMatch z nz rZ hl
      have hs0 : isSafeCoerceBig rZ (.base (.data d)) = true := by
        simpa [htd] using hArgSafe nz rZ hl
      cases rZ with
      | bigNat => simp [isSafeCoerceBig] at hs0
      | base rb =>
        cases rb with
        | data d' =>
          by_cases hdd : d' = d
          · subst hdd
            obtain ⟨wz, hloc⟩ := hcov nz (.base (.data d')) hl
            obtain ⟨vz, hρz, hbtvr⟩ := henv.rel z nz (.base (.data d')) wz hl hloc
            rw [haEv, Option.some.injEq] at hρz; subst hρz
            exact Or.inr (bigValFitsData_of_btvr dom.fastOk bps.stFinal.needBigNat hbtvr)
          · simp [isSafeCoerceBig, hdd] at hs0
        | obj =>
          refine Or.inl ⟨huses d ?_, hLim⟩
          have hcxZ : ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).varRep fid z = .base .obj := hrEq.symm
          simp [argUsesObjToData, bigArgRepOfPub, hcxZ, htd]
        | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ => simp [isSafeCoerceBig] at hs0
  | lit l =>
    simp only [Fir.Arg.eval, Option.some.injEq] at haEv; subst haEv
    rcases htarg with hEq | ⟨hEq, _⟩
    · rw [htd] at hEq
      have hEq' : (bigFast P cert).repOf σ = .data d := BigRep.base.inj hEq.symm
      rw [hrep] at hEq'
      obtain ⟨_, hσ⟩ := validData_of_repOf_eq_data hEq'
      subst hσ; cases hvOk
    · rw [htd] at hEq; cases hEq
  | erased =>
    simp only [Fir.Arg.eval, Option.some.injEq] at haEv; subst haEv
    rcases htarg with hEq | ⟨hEq, _⟩
    · rw [htd] at hEq
      have hEq' : (bigFast P cert).repOf σ = .data d := BigRep.base.inj hEq.symm
      rw [hrep] at hEq'
      obtain ⟨_, hσ⟩ := validData_of_repOf_eq_data hEq'
      subst hσ; cases hvOk
    · rw [htd] at hEq; cases hEq


private theorem tAltsBigE_find_fwd {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {fid : FunId} {retR : BigRep}
    {vm : BVarMap} {jenv : List BJEntry} {jps : List (JoinId × List Var)}
    {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {scrut : Var} {scrutR : BigRep} {ck : CtorKey} :
    ∀ {alts : List Alt} {st st' : BState} {altEs : List (CtorKey × Lower.Expr)},
      let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      altsBigOk P cert (scanFeatures P) (bigFast P cert) (cert.fn fid) alts = true →
      tAltsBigE cx fid retR vm jenv nz offs loaded scrut scrutR alts st = .ok (altEs, st') →
      (∀ (p : CtorKey × Lower.Expr), altEs.find? (·.1 == ck) = some p →
        p.1 = ck ∧ ∃ (b : Code) (stA stB : BState),
          Alt.mk ck b ∈ alts ∧
          b.size ≤ Code.altsSize alts ∧
          tCodeBigE cx fid retR vm jenv
            (if (scrutR == .bigNat || scrutR.isFieldNat) && P.known.natSucc == some ck then
              if nz.contains scrut then nz else scrut :: nz else nz)
            offs loaded b stA = .ok (p.2, stB) ∧
          st.base.nextLocal ≤ stA.base.nextLocal ∧
          (∀ g ∈ stB.base.lifted, g ∈ st'.base.lifted) ∧
          DemandLe stB.base.demand st'.base.demand ∧
          BFlagsLe stB st' ∧
          (AltsOk P cert (cert.fn fid) alts → CodeOk P cert (cert.fn fid) b) ∧
          (TypedBackward.altsNarrowFree P cert (cert.fn fid) alts = true →
            TypedBackward.codeNarrowFree P cert (cert.fn fid) b = true) ∧
          (TypedBackward.altsParamsNodup alts = true → TypedBackward.codeParamsNodup b = true) ∧
          codeBigOk P cert (scanFeatures P) (bigFast P cert) (cert.fn fid) b = true ∧
          (altsNoRawNatSucc P alts = true → codeNoRawNatSucc P b = true) ∧
          (∀ bound, altsNoShadowJp bound alts = true → codeNoShadowJp bound b = true) ∧
          (bigOverflowFreeAlts cx fid retR jps alts = true → bigOverflowFreeCode cx fid retR jps b = true) ∧
          (bigNoNarrowAlts cx fid retR jps alts = true → bigNoNarrowCode cx fid retR jps b = true) ∧
          (∀ d, codeUsesObjToData cx fid retR jps d b = true → altsUsesObjToData cx fid retR jps d alts = true) ∧
          (∀ k ρ J dOpt, Fir.evalAlts P k ρ J ck alts dOpt = Fir.eval P k ρ J b)) ∧
      (altEs.find? (·.1 == ck) = none →
        ∀ k ρ J dOpt, Fir.evalAlts P k ρ J ck alts dOpt =
          match dOpt with | some c => Fir.eval P k ρ J c | none => .stuck)
  | [], st, st', altEs, _, halts => by
    unfold tAltsBigE at halts
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at halts
    obtain ⟨rfl, rfl⟩ := halts
    exact ⟨fun _ hf => by simp at hf, fun _ k ρ J dOpt => by cases dOpt <;> simp [Fir.evalAlts]⟩
  | .mk k0 b0 :: rest, st, st', altEs, hok, halts => by
    simp only [altsBigOk, Bool.and_eq_true] at hok
    unfold tAltsBigE at halts
    obtain ⟨be, s1, hb0, halts⟩ := bBind_ok_inv halts
    obtain ⟨re, s2, hrest, hret⟩ := bBind_ok_inv halts
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
    obtain ⟨rfl, rfl⟩ := hret
    have hleB0 := (tCodeBigE_spec hok.1.2 hb0).1
    have hleRest := (BigNatWholeProof.tAltsBigE_spec hok.2 hrest).1
    obtain ⟨ihSome, ihNone⟩ := tAltsBigE_find_fwd (ck := ck) hok.2 hrest
    constructor
    · intro p hf
      simp only [List.find?_cons] at hf
      by_cases hkeq : k0 = ck
      · subst hkeq
        simp only [beq_self_eq_true, Option.some.injEq] at hf
        subst hf
        refine ⟨rfl, b0, st, s1, List.mem_cons_self, by simp [Code.altsSize], hb0,
          Nat.le_refl _, hleRest.base.lifted, hleRest.base.demand, hleRest.flags,
          fun ha => by cases ha; assumption,
          fun hnf => by simp only [TypedBackward.altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf.1,
          fun hnd => by simp only [TypedBackward.altsParamsNodup, Bool.and_eq_true] at hnd; exact hnd.1,
          hok.1.2,
          fun hnr => by simp only [altsNoRawNatSucc, Bool.and_eq_true] at hnr; exact hnr.1,
          fun bound hns => by simp only [altsNoShadowJp, Bool.and_eq_true] at hns; exact hns.1,
          fun hof => by simp only [bigOverflowFreeAlts, Bool.and_eq_true] at hof; exact hof.1,
          fun hnn => by simp only [bigNoNarrowAlts, Bool.and_eq_true] at hnn; exact hnn.1,
          fun d hu => by simp only [altsUsesObjToData, Bool.or_eq_true]; exact Or.inl hu,
          fun k ρ J dOpt => by rw [Fir.evalAlts]; simp⟩
      · simp only [beq_false_of_ne hkeq] at hf
        obtain ⟨hp1, b, stA, stB, hmem, hsz, hcodeB, hnlA, hlifB, hdemB, hflB, hbOk, hbNf, hbNd, hbBig, hbNR, hbNS, hbOf, hbNn, hbU, hev⟩ := ihSome p hf
        refine ⟨hp1, b, stA, stB, List.mem_cons_of_mem _ hmem, by simp [Code.altsSize]; omega, hcodeB,
          Nat.le_trans hleB0.base.nextLocal hnlA, hlifB, hdemB, hflB,
          fun ha => hbOk (by cases ha; assumption),
          fun hnf => hbNf (by simp only [TypedBackward.altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf.2),
          fun hnd => hbNd (by simp only [TypedBackward.altsParamsNodup, Bool.and_eq_true] at hnd; exact hnd.2),
          hbBig,
          fun hnr => hbNR (by simp only [altsNoRawNatSucc, Bool.and_eq_true] at hnr; exact hnr.2),
          fun bound hns => hbNS bound (by simp only [altsNoShadowJp, Bool.and_eq_true] at hns; exact hns.2),
          fun hof => hbOf (by simp only [bigOverflowFreeAlts, Bool.and_eq_true] at hof; exact hof.2),
          fun hnn => hbNn (by simp only [bigNoNarrowAlts, Bool.and_eq_true] at hnn; exact hnn.2),
          fun d hu => by simp only [altsUsesObjToData, Bool.or_eq_true]; exact Or.inr (hbU d hu),
          fun k ρ J dOpt => by rw [Fir.evalAlts]; simp [hkeq, hev]⟩
    · intro hf k ρ J dOpt
      simp only [List.find?_cons] at hf
      by_cases hkeq : k0 = ck
      · subst hkeq; simp at hf
      · simp only [beq_false_of_ne hkeq] at hf
        rw [Fir.evalAlts]; simp only [hkeq, ↓reduceIte]; exact ihNone hf k ρ J dOpt


private theorem tOptBigE_some_inv_big {cx : BigCx} {fid : FunId} {retR : BigRep}
    {vm : BVarMap} {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {c : Code} {st st' : BState} {dE : Option Lower.Expr}
    (h : tOptBigE cx fid retR vm jenv nz offs loaded (some c) st = .ok (dE, st')) :
    ∃ ce, tCodeBigE cx fid retR vm jenv nz offs loaded c st = .ok (ce, st') ∧ dE = some ce := by
  unfold tOptBigE at h
  obtain ⟨ce, s1, hc, hret⟩ := bBind_ok_inv h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  obtain ⟨rfl, rfl⟩ := hret
  exact ⟨ce, hc, rfl⟩



private abbrev BCodeFwdMeasFor (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan)
    (enums : String → Option Aiur.EnumDecl) (world : World F)
    (bps : BigFwdProgramState P cert sched lp plan) (k m : Nat)
    (feat : Features) (fast : FastRepEnv) (cx : BigCx) (c : Code) : Prop :=
  ∀ J, c.size + Fir.jweight J = m →
    ∀ (fid : FunId) (retR : BigRep) (vm : BVarMap) (jenv : List BJEntry)
      (jps : List (JoinId × List Var)) (nz : List Var) (offs : OffMap) (loaded : LoadedMap)
      (st st' : BState) (e : Lower.Expr)
      (ρ : Env) (locals : Environment F Nat) (h : Heap F) (v : Fir.Val),
      retR = retBigRep P cert plan fid →
      fast.repOf (cert.fn fid).ret = repOf P cert feat (cert.fn fid).ret →
      isBigCoreRep retR = true →
      (bps.stFinal.needBigNat = false → retR ≠ .bigNat) →
      CodeOk P cert (cert.fn fid) c →
      TypedBackward.codeNarrowFree P cert (cert.fn fid) c = true →
      TypedBackward.codeParamsNodup c = true →
      codeBigOk P cert feat fast (cert.fn fid) c = true →
      codeNoRawNatSucc P c = true →
      codeNoShadowJp (jenv.map (·.id)) c = true →
      bigOverflowFreeCode cx fid retR jps c = true →
      bigNoNarrowCode cx fid retR jps c = true →
      (∀ d, codeUsesObjToData cx fid retR jps d c = true → usesObjToData P cert plan d = true) →
      BVarMapBigCore vm →
      BVarMapDom vm ρ →
      BVarMapMatches cx fid vm →
      (bps.stFinal.needBigNat = false → ∀ p ∈ vm, p.2.2 ≠ .bigNat) →
      (∀ p ∈ vm, ∀ d, p.2.2 = .base (.data d) → fast.validDataArr.getD d false = true) →
      JpsMatches cx fid jps jenv →
      tCodeBigE cx fid retR vm jenv nz offs loaded c st = .ok (e, st') →
      DemandLe st'.base.demand bps.stFinal.base.demand →
      BFlagsLe st' bps.stFinal →
      AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1) →
      AllLocalLt st.base.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
      AllLocalLt st.base.nextLocal (offs.map fun p => p.2.1) →
      AllLocalLt st.base.nextLocal (loaded.map fun p => p.2.1) →
      AllLocalLt st.base.nextLocal (locals.map Prod.fst) →
      (∀ g ∈ st'.base.lifted,
        isCleanNoU32 g.body = true ∧
        WorldProvidesFnWellFormed enums world (qualified g.name)
          (g.params.map fun (nm, ty) => (nm, bigTyToCore ty))
          (qualifyExprF F (Peephole.rewriteExpr g.body))) →
      EnvOk cert dummyEnc (cert.fn fid) ρ →
      NoRawNatSuccEnv P ρ →
      BEnvRel P cert plan fast h vm ρ locals →
      BScopeValsOk P cert enums vm jenv locals →
      BScopeCovered sched.filterJpCaptures vm jenv locals c →
      BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J locals →
      NzRel ρ nz →
      OffsFwdRel ρ locals offs →
      BLoadedRel P cert plan fast h ρ vm locals loaded →
      (bps.stFinal.needBigNat = false → NoObjBNEnv h locals) →
      Fir.eval P k ρ J c = .ok v →
      ∃ d w h', Heap.Extends h h' ∧
        EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        BTVR P cert plan fast h' retR v w ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
        NoRawNatSuccVal P v

private abbrev BCodeFwdMeas (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan)
    (enums : String → Option Aiur.EnumDecl) (world : World F)
    (bps : BigFwdProgramState P cert sched lp plan) (k m : Nat) : Prop :=
  ∀ c, BCodeFwdMeasFor P cert sched lp plan enums world bps k m
    (scanFeatures P) (bigFast P cert)
    { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } c

set_option maxHeartbeats 400000 in
private theorem eval_tCodeBigE_bind_arm
    (hRhs : TRhsBigEContract) (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    (hdataObj : BigDataObjOk P cert plan bps.stFinal.base.demand)
    {k m : Nat}
    (hFunFwd : BFunFwdAt P cert sched lp plan world bps k)
    (ihM : ∀ m' < m, BCodeFwdMeas P cert sched lp plan enums world bps k m')
    (x : Var) (r : Rhs) (kCont : Code) :
    BCodeFwdMeasFor P cert sched lp plan enums world bps k m
      (scanFeatures P) (bigFast P cert)
      { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      (.bind x r kCont) := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  change BCodeFwdMeasFor P cert sched lp plan enums world bps k m feat fast cx (.bind x r kCont)
  have hfok := dom.fastOk
  intro J hmeas fid retR vm jenv jps nz offs loaded st st' e ρ locals h v
    hretEq hretRep hretCore hretNB hCodeOk hnf hcpNd hbigCode hnoSuccC hnoShJp hof hnn huses
    hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hjm hcode hDemLe hFlLe
    hlocVm hlocJ hlocOffs hlocLoaded hlocLocals hLifted hEnvOk hnoSuccEnv
    henv hSVals hSCov hjenv hnz hoffs hloaded hnoBN heval
  cases TypedBackward.codeOk_bind_inv_of_narrowFree hCodeOk hnf with
  | intro hrhsOk hkOk =>
    simp only [TypedBackward.codeParamsNodup, codeBigOk, codeNoRawNatSucc, codeNoShadowJp,
      Bool.and_eq_true, beq_iff_eq] at hcpNd hbigCode hnoSuccC hnoShJp
    obtain ⟨⟨⟨hrAllow, hxRepEq⟩, hxCoreBase⟩, hkBig⟩ := hbigCode
    have hrxCore : isBigCoreRep (varBigRep P cert plan fid x) = true := by
      unfold varBigRep; change isBigCoreRep (match fast.repOf ((cert.fn fid).var x) with | .nat _ => _ | _ => _) = true
      rw [hxRepEq]
      cases hrr : repOf P cert feat ((cert.fn fid).var x) with
      | nat _ => by_cases hb : plan.isBigVar fid x = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => rw [hrr] at hxCoreBase; exact hxCoreBase
    have hrxValidData : ∀ d, varBigRep P cert plan fid x = .base (.data d) → fast.validDataArr.getD d false = true := by
      intro d hEq
      unfold varBigRep at hEq
      have hrep : fast.repOf ((cert.fn fid).var x) = repOf P cert feat ((cert.fn fid).var x) := hxRepEq
      change (match fast.repOf ((cert.fn fid).var x) with | .nat _ => _ | _ => _) = (.base (.data d) : BigRep) at hEq
      rw [hrep] at hEq
      have hrD : repOf P cert feat ((cert.fn fid).var x) = .data d := by
        cases hr0 : repOf P cert feat ((cert.fn fid).var x) with
        | nat _ => rw [hr0] at hEq; by_cases hb : plan.isBigVar fid x = true <;> simp [hb] at hEq
        | data d0 => rw [hr0] at hEq; cases hEq; rfl
        | irr | w8 | w16 | w32 | w64 | «enum» _ | obj => rw [hr0] at hEq; cases hEq
      rw [fastRepEnvOk_validData hfok]
      exact (validData_of_repOf_eq_data hrD).1
    have hofParts : bigOverflowFreeCode cx fid retR [] (.bind x r .trap) = true ∧
        bigOverflowFreeCode cx fid retR jps kCont = true := by
      simp only [bigOverflowFreeCode, Bool.and_eq_true] at hof ⊢
      exact ⟨⟨hof.1, trivial⟩, hof.2⟩
    have hnnParts : bigNoNarrowCode cx fid retR [] (.bind x r .trap) = true ∧
        bigNoNarrowCode cx fid retR jps kCont = true := by
      simp only [bigNoNarrowCode, Bool.and_eq_true] at hnn ⊢
      exact ⟨⟨hnn.1, trivial⟩, hnn.2⟩
    have husesR : ∀ d, codeUsesObjToData cx fid retR [] d (.bind x r .trap) = true →
        usesObjToData P cert plan d = true := by
      intro d hd
      simp only [codeUsesObjToData, Bool.or_false] at hd
      exact huses d (by simp [codeUsesObjToData, hd])
    have husesK : ∀ d, codeUsesObjToData cx fid retR jps d kCont = true →
        usesObjToData P cert plan d = true :=
      fun d hd => huses d (by simp [codeUsesObjToData, hd])
    -- Extract FIR step for `r` (either `.call` or non-`.call`) and continuation `kCont`.
    have hFirStep : ∃ vx,
        Fir.eval P k (ρ.insert x vx) J kCont = .ok v ∧
        (((∀ g as, r ≠ .call g as) ∧ Fir.evalRhs P ρ r = .ok vx) ∨
         (∃ g as argVs k', r = .call g as ∧ k' ≤ k ∧ Fir.evalArgs ρ as = some argVs ∧
           Fir.evalCall P k' g argVs = .ok vx)) := by
      by_cases hcallR : ∃ g as, r = .call g as
      · obtain ⟨g, as, rfl⟩ := hcallR
        rw [Fir.eval] at heval
        cases hargs : Fir.evalArgs ρ as with
        | none => simp [hargs] at heval
        | some argVs =>
          simp only [hargs] at heval
          cases hcall : Fir.evalCall P k g argVs with
          | ok vx =>
            simp only [hcall] at heval
            exact ⟨vx, heval, Or.inr ⟨g, as, argVs, k, rfl, Nat.le_refl k, hargs, hcall⟩⟩
          | timeout | resource _ | trap | stuck => simp [hcall] at heval
      · have hneCall : ∀ g as, r ≠ .call g as := fun g as h0 => hcallR ⟨g, as, h0⟩
        have hstepR : Fir.eval P k ρ J (.bind x r kCont) =
            match Fir.evalRhs P ρ r with
            | .ok vx => Fir.eval P k (ρ.insert x vx) J kCont
            | .timeout => .timeout | .resource e => .resource e | .trap => .trap | .stuck => .stuck := by
          cases r with
          | call g as => exact absurd rfl (hneCall g as)
          | arg a =>
            rw [Fir.eval]
            · rfl
            · exact hneCall
          | ctor c as =>
            rw [Fir.eval]
            · rfl
            · exact hneCall
          | proj z c i =>
            rw [Fir.eval]
            · rfl
            · exact hneCall
          | prim op as =>
            rw [Fir.eval]
            · rfl
            · exact hneCall
        rw [hstepR] at heval
        cases hrv : Fir.evalRhs P ρ r with
        | ok vx => simp only [hrv] at heval; exact ⟨vx, heval, Or.inl ⟨hneCall, rfl⟩⟩
        | timeout | resource _ | trap | stuck => simp [hrv] at heval
    obtain ⟨vx, hevalK, hstep⟩ := hFirStep
    -- Shared bind-core handler (used for both `preloadBigProj? = some` and `none`).
    have hBindCore :
        ∀ (s0 : BState) (loc0 : Environment F Nat) (ld0 : LoadedMap)
          (re : Lower.Expr) (xOff? : Option (String × Nat)) (sR sK : BState) (ke : Lower.Expr),
          tRhsBigE cx vm nz offs ld0 r (cx.varRep fid x) s0 = .ok ((re, xOff?), sR) →
          tCodeBigE cx fid retR ((x, localName sR.base.nextLocal, cx.varRep fid x) :: vm) jenv
            (nz.filter (· != x))
            (updateOffsBig offs x xOff?)
            (ld0.filter (·.1 != x)) kCont
            { sR with base := { sR.base with nextLocal := sR.base.nextLocal + 1 } } = .ok (ke, sK) →
          sK = st' →
          (bps.stFinal.needBigNat = false → cx.varRep fid x ≠ .bigNat) →
          (cx.varRep fid x = .base .obj → bps.stFinal.base.demand.needObj = true) →
          AllLocalLt s0.base.nextLocal (vm.map fun p => p.2.1) →
          AllLocalLt s0.base.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
          AllLocalLt s0.base.nextLocal (offs.map fun p => p.2.1) →
          AllLocalLt s0.base.nextLocal (ld0.map fun p => p.2.1) →
          AllLocalLt s0.base.nextLocal (loc0.map Prod.fst) →
          BEnvRel P cert plan fast h vm ρ loc0 →
          BScopeValsOk P cert enums vm jenv loc0 →
          BScopeCovered sched.filterJpCaptures vm jenv loc0 (.bind x r kCont) →
          BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J loc0 →
          OffsFwdRel ρ loc0 offs →
          BLoadedRel P cert plan fast h ρ vm loc0 ld0 →
          (bps.stFinal.needBigNat = false → NoObjBNEnv h loc0) →
          ∃ d w h', Heap.Extends h h' ∧
            EvalExprN world d [] loc0 (qualifyExprF F (letE (localName sR.base.nextLocal) re ke)) h w h' ∧
            BTVR P cert plan fast h' retR v w ∧
            (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
            NoRawNatSuccVal P v := by
      intro s0 loc0 ld0 re xOff? sR sK ke hrhs hk hsKEq hrxNB hrxObj
        hlocVm0 hlocJ0 hlocOffs0 hlocLd0 hlocLoc0 henv0 hSVals0 hSCov0 hjenv0 hoffs0 hld0 hnoBN0
      subst hsKEq
      have hleK := (tCodeBigE_spec hkBig hk).1
      have hsRDem : DemandLe sR.base.demand bps.stFinal.base.demand := hleK.base.demand.trans hDemLe
      have hsRFl : BFlagsLe sR bps.stFinal := (BFlagsLe.withBase sR _).trans (hleK.flags.trans hFlLe)
      let bpsR := bps.withFinalMeta sR.base.nextLocal sR.base.nextJp sR.base.lifted
      obtain ⟨hleR, hvxOk, hvxSucc, dR, wx, h1, ext1, evR, hbtvrX, hnbX, hOffSpec⟩ :=
        hRhs fc fw bpsR dom hFunFwd hrAllow (by cases r <;> exact hnoSuccC.1) hxRepEq hxCoreBase
          hrhsOk hEnvOk hnoSuccEnv hvmCore hvmDom hvmMatch hvmNotBig hvmValidData
          (allLocalLt_to_namesBelow hlocVm0) henv0 hnz hoffs0 hld0
          (bScopeCovered_bind_rhs hSCov0) hofParts.1 hnnParts.1 husesR hnoBN0 hrhs
          (bStateLe_withFinalMeta bps hsRDem hsRFl) hstep
      let nx := localName sR.base.nextLocal
      have hfreshVm : nx ∉ vm.map fun p => p.2.1 := (hlocVm0.mono hleR.base.nextLocal).not_mem (Nat.le_refl _)
      have hfreshJ : nx ∉ jenv.flatMap fun je => je.capVars.map Prod.fst :=
        (hlocJ0.mono hleR.base.nextLocal).not_mem (Nat.le_refl _)
      have hfreshOffs : nx ∉ offs.map fun p => p.2.1 := (hlocOffs0.mono hleR.base.nextLocal).not_mem (Nat.le_refl _)
      have hfreshLd : nx ∉ ld0.map fun p => p.2.1 := (hlocLd0.mono hleR.base.nextLocal).not_mem (Nat.le_refl _)
      have hvmCore1 : BVarMapBigCore ((x, nx, cx.varRep fid x) :: vm) := by
        intro y ny ry hl
        by_cases hyx : y = x
        · subst hyx; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
          rw [← hl.2]; exact hrxCore
        · simp only [List.lookup_cons, beq_false_of_ne hyx] at hl; exact hvmCore y ny ry hl
      have hvmDom1 : BVarMapDom ((x, nx, cx.varRep fid x) :: vm) (ρ.insert x vx) := by
        intro y vy hget
        by_cases hyx : y = x
        · subst hyx; simp [List.lookup]
        · rw [FirFacts.get?_insert_ne ρ vx (Ne.symm hyx)] at hget
          simp only [List.lookup_cons, beq_false_of_ne hyx]; exact hvmDom y vy hget
      have hvmMatch1 : BVarMapMatches cx fid ((x, nx, cx.varRep fid x) :: vm) := by
        intro y ny ry hl
        by_cases hyx : y = x
        · subst hyx; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
          exact hl.2.symm
        · simp only [List.lookup_cons, beq_false_of_ne hyx] at hl; exact hvmMatch y ny ry hl
      have hvmNotBig1 : bps.stFinal.needBigNat = false →
          ∀ p ∈ ((x, nx, cx.varRep fid x) :: vm), p.2.2 ≠ .bigNat := by
        intro hbnF p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact hrxNB hbnF
        · exact hvmNotBig hbnF p htl
      have hvmVD1 : ∀ p ∈ ((x, nx, cx.varRep fid x) :: vm),
          ∀ d, p.2.2 = .base (.data d) → fast.validDataArr.getD d false = true := by
        intro p hp d hd
        rcases List.mem_cons.mp hp with rfl | htl
        · exact hrxValidData d hd
        · exact hvmValidData p htl d hd
      have hlocVm1 : AllLocalLt (sR.base.nextLocal + 1) (((x, nx, cx.varRep fid x) :: vm).map fun p => p.2.1) := by
        intro s hs; rcases List.mem_cons.mp hs with rfl | htl
        · exact ⟨sR.base.nextLocal, Nat.lt_succ_self _, rfl⟩
        · exact (hlocVm0.mono (Nat.le_trans hleR.base.nextLocal (Nat.le_succ _))) s htl
      have hlocOffs1 : AllLocalLt (sR.base.nextLocal + 1)
          ((updateOffsBig offs x xOff?).map fun p => p.2.1) :=
        allLocalLt_offs_update_big hlocOffs0 (fun baseNm offD hEq => by
          obtain ⟨_, _, _, hlocB⟩ := hOffSpec baseNm offD hEq
          have hmem : baseNm ∈ loc0.map Prod.fst :=
            List.mem_map.mpr ⟨(baseNm, _), List.mem_of_find?_eq_some hlocB, rfl⟩
          exact (hlocLoc0.mono (Nat.le_trans hleR.base.nextLocal (Nat.le_succ _))) baseNm hmem)
          (Nat.le_trans hleR.base.nextLocal (Nat.le_succ _))
      have hoffs1 : OffsFwdRel (ρ.insert x vx) ((nx, wx) :: loc0) (updateOffsBig offs x xOff?) :=
        offsFwdRel_updateOffsBig hoffs0 hfreshOffs (fun baseNm offD hEq => by
          obtain ⟨n0, hvEq, hlt, hlocB⟩ := hOffSpec baseNm offD hEq
          have hneB : nx ≠ baseNm := fun heq => by
            have hmem : baseNm ∈ loc0.map Prod.fst :=
              List.mem_map.mpr ⟨(baseNm, _), List.mem_of_find?_eq_some hlocB, rfl⟩
            exact (hlocLoc0.mono hleR.base.nextLocal).not_mem (Nat.le_refl _) (by change nx ∈ _; rw [heq]; exact hmem)
          exact ⟨hneB, n0, hvEq, hlt, hlocB⟩)
      have hlocLoc1 : AllLocalLt (sR.base.nextLocal + 1) (((nx, wx) :: loc0).map Prod.fst) := by
        intro s hs; rcases List.mem_cons.mp hs with rfl | htl
        · exact ⟨sR.base.nextLocal, Nat.lt_succ_self _, rfl⟩
        · exact (hlocLoc0.mono (Nat.le_trans hleR.base.nextLocal (Nat.le_succ _))) s htl
      have hwxWf : Generic.wellFormed enums wx = true := by
        have hbnDisj : lpHasObjBN lp = true ∨ lp.demand.needObj = false ∨ noObjBNVal wx = true := by
          rw [bps.hDemand]
          by_cases hbnT : bps.stFinal.needBigNat = true
          · by_cases hoT : bps.stFinal.base.demand.needObj = true
            · exact Or.inl (bps.hHasObjBN hoT hbnT)
            · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr hoT))
          · exact Or.inr (Or.inr (hnbX (Bool.eq_false_iff.mpr hbnT)).2)
        exact BTVR.wellFormed_safe_valid fw.enumsOk hfok (bps.hDemand.symm ▸ hdataObj) hbtvrX
          (fun hobj => bps.hDemand.symm ▸ hrxObj hobj) hrxValidData hbnDisj
      have hSVals1 : BScopeValsOk P cert enums
          ((x, nx, cx.varRep fid x) :: vm) jenv ((nx, wx) :: loc0) :=
        bScopeValsOk_cons_bind hfreshVm hfreshJ (BigNatForward.BTVR.type_eq hbtvrX) hwxWf hSVals0
      have hnoBN1 : bps.stFinal.needBigNat = false → NoObjBNEnv h1 ((nx, wx) :: loc0) := fun hbnF =>
        ((hnoBN0 hbnF).extend_heap (hnbX hbnF).1).cons_local (hnbX hbnF).2
      have hnz1 : NzRel (ρ.insert x vx) (nz.filter (· != x)) := by
        intro y hy
        simp only [List.mem_filter, bne_iff_ne, ne_eq] at hy
        rw [FirFacts.get?_insert_ne ρ vx (Ne.symm hy.2)]
        exact hnz y hy.1
      have hkm : kCont.size + Fir.jweight J < m := by rw [← hmeas]; simp [Code.size]
      obtain ⟨dK, wOut, h2, ext2, evK, hbtvrOut, hnbOut, hvSuccOut⟩ :=
        ihM _ hkm kCont J rfl fid retR ((x, nx, cx.varRep fid x) :: vm) jenv jps
          (nz.filter (· != x)) _ (ld0.filter (·.1 != x)) _ sK ke
          (ρ.insert x vx) ((nx, wx) :: loc0) h1 v
          hretEq hretRep hretCore hretNB hkOk (TypedBackward.codeNarrowFree_bind hnf) hcpNd hkBig hnoSuccC.2 hnoShJp
          hofParts.2 hnnParts.2 husesK hvmCore1 hvmDom1 hvmMatch1 hvmNotBig1 hvmVD1 hjm hk hDemLe hFlLe
          hlocVm1 (hlocJ0.mono (Nat.le_trans hleR.base.nextLocal (Nat.le_succ _))) hlocOffs1
          (allLocalLt_loaded_filter_big hlocLd0 (Nat.le_trans hleR.base.nextLocal (Nat.le_succ _)))
          hlocLoc1 hLifted
          (Fir.Proof.Shape.envOk_insert hEnvOk hvxOk) (noRawNatSuccEnv_insert hnoSuccEnv hvxSucc)
          ((henv0.extend ext1).cons_fresh hfreshVm hbtvrX) hSVals1
          (bScopeCovered_bind_cont hSCov0) ((hjenv0.extend ext1).cons_unused hfreshJ)
          hnz1 hoffs1 ((hld0.extend ext1).filter_bind hfreshLd)
          hnoBN1 hevalK
      refine ⟨max dR dK, wOut, h2, ext1.trans ext2, ?_, hbtvrOut, hnbOut, hvSuccOut⟩
      simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
      exact mkF_let_bind (evR.mono (Nat.le_max_left _ _)) (evK.mono (Nat.le_max_right _ _))
    -- Unfold `tCodeBigE` on `.bind x r kCont` and dispatch `preloadBigProj?`.
    unfold tCodeBigE at hcode
    obtain ⟨_, s1, hmr, hcode⟩ := bBind_ok_inv hcode
    obtain ⟨hnl1, _, _, hle1, hrxBn, hrxObj1⟩ :=
      markBigRep_step_inv_fwd hmr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)
    have hs1DemFl : DemandLe s1.base.demand bps.stFinal.base.demand ∧ BFlagsLe s1 bps.stFinal := by
      have h1' : DemandLe s1.base.demand st'.base.demand ∧ BFlagsLe s1 st' := by
        cases hpre : preloadBigProj? cx vm loaded x r kCont with
        | none =>
          rw [hpre] at hcode
          obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := bBind_ok_inv hcode
          obtain ⟨nx, s3, hnx, hcode⟩ := bBind_ok_inv hcode
          obtain ⟨rfl, rfl⟩ := bFreshLocal_ok_inv hnx (fun _ => rfl)
          obtain ⟨ke, s4, hk, hret⟩ := bBind_ok_inv hcode
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
          obtain ⟨_, rfl⟩ := hret
          have hleR := (tRhsBigE_spec hrAllow hrhs).1
          have hleK := (tCodeBigE_spec hkBig hk).1
          exact ⟨hleR.base.demand.trans hleK.base.demand, hleR.flags.trans ((BFlagsLe.withBase s2 _).trans hleK.flags)⟩
        | some pre =>
          rcases pre with ⟨z, nzNm, d⟩
          rw [hpre] at hcode
          obtain ⟨vxNm, s2, hvx, hcode⟩ := bBind_ok_inv hcode
          obtain ⟨rfl, rfl⟩ := bFreshLocal_ok_inv hvx (fun _ => rfl)
          obtain ⟨⟨re, xOff?⟩, s3, hrhs, hcode⟩ := bBind_ok_inv hcode
          obtain ⟨nx, s4, hnx, hcode⟩ := bBind_ok_inv hcode
          obtain ⟨rfl, rfl⟩ := bFreshLocal_ok_inv hnx (fun _ => rfl)
          obtain ⟨ke, s5, hk, hret⟩ := bBind_ok_inv hcode
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
          obtain ⟨_, rfl⟩ := hret
          have hleR := (tRhsBigE_spec hrAllow hrhs).1
          have hleK := (tCodeBigE_spec hkBig hk).1
          exact ⟨hleR.base.demand.trans hleK.base.demand,
            (BFlagsLe.withBase s1 _).trans (hleR.flags.trans ((BFlagsLe.withBase s3 _).trans hleK.flags))⟩
      exact ⟨h1'.1.trans hDemLe, h1'.2.trans hFlLe⟩
    have hrxNB : bps.stFinal.needBigNat = false → cx.varRep fid x ≠ .bigNat := fun hbnF hEq =>
      absurd (hs1DemFl.2.needBigNat (hrxBn hEq)) (by rw [hbnF]; decide)
    have hrxObj : cx.varRep fid x = .base .obj → bps.stFinal.base.demand.needObj = true := fun hEq =>
      hs1DemFl.1.needObj (hrxObj1 hEq)
    cases hpre : preloadBigProj? cx vm loaded x r kCont with
    | none =>
      simp only [hpre] at hcode
      obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := bBind_ok_inv hcode
      obtain ⟨nx, s3, hnx, hcode⟩ := bBind_ok_inv hcode
      obtain ⟨rfl, rfl⟩ := bFreshLocal_ok_inv hnx (fun _ => rfl)
      obtain ⟨ke, s4, hk, hret⟩ := bBind_ok_inv hcode
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
      obtain ⟨rfl, rfl⟩ := hret
      exact hBindCore s1 locals loaded re xOff? s2 s4 ke hrhs hk rfl hrxNB hrxObj
        (hlocVm.mono hle1.base.nextLocal) (hlocJ.mono hle1.base.nextLocal)
        (hlocOffs.mono hle1.base.nextLocal) (hlocLoaded.mono hle1.base.nextLocal)
        (hlocLocals.mono hle1.base.nextLocal) henv hSVals hSCov hjenv hoffs hloaded hnoBN
    | some pre =>
      rcases pre with ⟨z, nzNm, d⟩
      simp only [hpre] at hcode
      obtain ⟨_, hlookZ, hptrD, c0, i0, hrEq⟩ := preloadBigProj?_some_big hpre
      obtain ⟨vxNm, s2, hvx, hcode⟩ := bBind_ok_inv hcode
      obtain ⟨rfl, rfl⟩ := bFreshLocal_ok_inv hvx (fun _ => rfl)
      obtain ⟨⟨re, xOff?⟩, s3, hrhs, hcode⟩ := bBind_ok_inv hcode
      obtain ⟨nx, s4, hnx, hcode⟩ := bBind_ok_inv hcode
      obtain ⟨rfl, rfl⟩ := bFreshLocal_ok_inv hnx (fun _ => rfl)
      obtain ⟨ke, s5, hk, hret⟩ := bBind_ok_inv hcode
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
      obtain ⟨rfl, rfl⟩ := hret
      have hcovZ : BArgCovered vm locals (.var z) := by
        have hc := bScopeCovered_bind_rhs hSCov
        rw [hrEq] at hc; exact hc
      obtain ⟨vz, wNode, hρz, hnode, evLoad, hnodeBN⟩ :=
        evalExprN_load_ptr_data_big_fwd (world := world) hlookZ hptrD henv hcovZ
      have hfrVm0 : localName s1.base.nextLocal ∉ vm.map fun p => p.2.1 :=
        (hlocVm.mono hle1.base.nextLocal).not_mem (Nat.le_refl _)
      have hfrJ0 : localName s1.base.nextLocal ∉ jenv.flatMap fun je => je.capVars.map Prod.fst :=
        (hlocJ.mono hle1.base.nextLocal).not_mem (Nat.le_refl _)
      have hfrOffs0 : localName s1.base.nextLocal ∉ offs.map fun p => p.2.1 :=
        (hlocOffs.mono hle1.base.nextLocal).not_mem (Nat.le_refl _)
      have hfrLd0 : localName s1.base.nextLocal ∉ loaded.map fun p => p.2.1 :=
        (hlocLoaded.mono hle1.base.nextLocal).not_mem (Nat.le_refl _)
      have hlocLoc0 : AllLocalLt (s1.base.nextLocal + 1) (((localName s1.base.nextLocal, wNode) :: locals).map Prod.fst) := by
        intro s hs; rcases List.mem_cons.mp hs with rfl | htl
        · exact ⟨s1.base.nextLocal, Nat.lt_succ_self _, rfl⟩
        · exact (hlocLocals.mono (Nat.le_trans hle1.base.nextLocal (Nat.le_succ _))) s htl
      have hnoBN0 : bps.stFinal.needBigNat = false → NoObjBNEnv h ((localName s1.base.nextLocal, wNode) :: locals) :=
        fun hbnF => (hnoBN hbnF).cons_local (hnodeBN (hnoBN hbnF).1)
      obtain ⟨dB, wOut, h', ext', evBody, hbtvrOut, hnbOut, hvSuccOut⟩ :=
        hBindCore { s1 with base := { s1.base with nextLocal := s1.base.nextLocal + 1 } }
          ((localName s1.base.nextLocal, wNode) :: locals)
          ((z, (localName s1.base.nextLocal, d)) :: loaded.filter (·.1 != z))
          re xOff? s3 s5 ke hrhs hk rfl hrxNB hrxObj
          (hlocVm.mono (Nat.le_trans hle1.base.nextLocal (Nat.le_succ _)))
          (hlocJ.mono (Nat.le_trans hle1.base.nextLocal (Nat.le_succ _)))
          (hlocOffs.mono (Nat.le_trans hle1.base.nextLocal (Nat.le_succ _)))
          (allLocalLt_loaded_insert_big hlocLoaded (Nat.lt_succ_self _) (Nat.le_trans hle1.base.nextLocal (Nat.le_succ _)))
          hlocLoc0
          (henv.cons_unused hfrVm0) (bScopeValsOk_cons_unused hfrVm0 hfrJ0 hSVals)
          (bScopeCovered_cons_unused hSCov) (hjenv.cons_unused hfrJ0)
          (hoffs.cons_unused hfrOffs0) (hloaded.insert hlookZ hptrD hρz hnode hfrLd0) hnoBN0
      refine ⟨dB, wOut, h', ext', ?_, hbtvrOut, hnbOut, hvSuccOut⟩
      have evBody' : EvalExprN world dB [] ((localName s1.base.nextLocal, wNode) :: locals)
          (qualifyExprF F (letE (localName s3.base.nextLocal) re ke)) h wOut h' := evBody
      simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at evBody' ⊢
      exact mkF_let_bind (by simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad.mono (Nat.zero_le _)) evBody'


private theorem bVarMapDom_bBindVmPub_bindAll
    {vm : BVarMap} {ρ : Env} {ps : List Var} {pns : List String} {paramReps : List BigRep}
    {vs : List Fir.Val}
    (hvmDom : BVarMapDom vm ρ)
    (hpnsLen : ps.length = pns.length)
    (hprLen : pns.length = paramReps.length) :
    BVarMapDom (bBindVmPub vm ps (pns.zip paramReps)) (Fir.bindAll ρ ps vs) := by
  intro y vy hget
  by_cases hyp : y ∈ ps
  · have hmemB : ∀ {vm0 : BVarMap} {ps0 : List Var} {nrs0 : List (String × BigRep)},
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
                | nil => intro _ _ h; exact h
                | cons q3 qt3 ih3 =>
                  intro ns hni3 hl3; cases ns with
                  | nil => exact hl3
                  | cons nr3 nrt3 =>
                    simp only [bBindVmPub]
                    have hne3 : y ≠ q3 := fun heq => hni3 (heq ▸ List.mem_cons_self)
                    exact ih3 ((q3, nr3) :: vm1) nrt3 (fun h3 => hni3 (List.mem_cons_of_mem _ h3))
                      (by simp only [List.lookup_cons, beq_false_of_ne hne3]; exact hl3)
              have hlu : (bBindVmPub ((y, nr) :: vm0) qt nrt).lookup y = some nr :=
                hpres ((y, nr) :: vm0) qt nrt hqt (by simp [List.lookup])
              simp [hlu]
          · exact ihp (Nat.succ.inj hlen) htl
    exact hmemB (by simp [hpnsLen, hprLen]) hyp
  · have hbindNe : ∀ (ρ0 : Env) (ps0 : List Var) (vs0 : List Fir.Val),
        y ∉ ps0 → (Fir.bindAll ρ0 ps0 vs0).get? y = ρ0.get? y := by
      intro ρ0 ps0; induction ps0 generalizing ρ0 with
      | nil => intro _ _; rfl
      | cons q qt ihb =>
        intro vs0 hni; cases vs0 with
        | nil => rfl
        | cons w wt =>
          simp only [Fir.bindAll]
          rw [ihb (ρ0.insert q w) wt (fun hm => hni (List.mem_cons_of_mem _ hm))]
          exact FirFacts.get?_insert_ne ρ0 w (Ne.symm (fun heq => hni (heq ▸ List.mem_cons_self)))
    have hρy : ρ.get? y = some vy := by rw [hbindNe ρ ps vs hyp] at hget; exact hget
    have hpres : ∀ (vm1 : BVarMap) (qs : List Var) (ns : List (String × BigRep)),
        y ∉ qs → (vm1.lookup y).isSome = true → ((bBindVmPub vm1 qs ns).lookup y).isSome = true := by
      intro vm1 qs; induction qs generalizing vm1 with
      | nil => intro _ _ h; exact h
      | cons q3 qt3 ih3 =>
        intro ns hni3 hl3; cases ns with
        | nil => exact hl3
        | cons nr3 nrt3 =>
          simp only [bBindVmPub]
          have hne3 : y ≠ q3 := fun heq => hni3 (heq ▸ List.mem_cons_self)
          exact ih3 ((q3, nr3) :: vm1) nrt3 (fun h3 => hni3 (List.mem_cons_of_mem _ h3))
            (by simp only [List.lookup_cons, beq_false_of_ne hne3]; exact hl3)
    exact hpres vm ps (pns.zip paramReps) hyp (hvmDom y vy hρy)

set_option maxHeartbeats 600000 in
private theorem eval_tCodeBigE_jp_jiComplete
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    (hdataObj : BigDataObjOk P cert plan bps.stFinal.base.demand)
    {k m : Nat}
    (ihK : ∀ k' < k, BCodeFwdAt P cert sched lp plan enums world bps k')
    (ihM : ∀ m' < m, BCodeFwdMeas P cert sched lp plan enums world bps k m')
    {j : JoinId} {ps : List Var} {isRec : Bool} {body kCont : Code}
    {J : List Fir.JEntry}
    (hmeas : (Code.jp j ps isRec body kCont).size + Fir.jweight J = m)
    {fid : FunId} {retR : BigRep} {vm : BVarMap} {jenv : List BJEntry}
    {jps : List (JoinId × List Var)} {nz : List Var}
    {st s4 s6 : BState} {bodyExpr : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h : Heap F}
    {capVars : List (String × BigRep)} {bodyVm : BVarMap}
    (hretEq : retR = retBigRep P cert plan fid)
    (hretRep : (bigFast P cert).repOf (cert.fn fid).ret = repOf P cert (scanFeatures P) (cert.fn fid).ret)
    (hretCore : isBigCoreRep retR = true)
    (hretNB : bps.stFinal.needBigNat = false → retR ≠ .bigNat)
    (hpsOk : ParamsOk (cert.fn fid) ps ((cert.fn fid).join j))
    (hbodyOk : CodeOk P cert (cert.fn fid) body)
    (hnfBody : TypedBackward.codeNarrowFree P cert (cert.fn fid) body = true)
    (hcpNdBody : TypedBackward.codeParamsNodup body = true)
    (hbigBody : codeBigOk P cert (scanFeatures P) (bigFast P cert) (cert.fn fid) body = true)
    (hnoSuccBodyC : codeNoRawNatSucc P body = true)
    (hofBody : bigOverflowFreeCode
      { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid retR ((j, ps) :: jps) body = true)
    (hnnBody : bigNoNarrowCode
      { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid retR ((j, ps) :: jps) body = true)
    (hpsNodup : ps.Nodup)
    (hpsFast : ∀ p ∈ ps, (bigFast P cert).repOf ((cert.fn fid).var p) = repOf P cert (scanFeatures P) ((cert.fn fid).var p) ∧
        isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn fid).var p)) = true)
    (husesBody : ∀ d, codeUsesObjToData
      { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid retR ((j, ps) :: jps) d body = true → usesObjToData P cert plan d = true)
    (hvmDom : BVarMapDom vm ρ)
    (hEnvOk : EnvOk cert dummyEnc (cert.fn fid) ρ)
    (hnoSuccEnv : NoRawNatSuccEnv P ρ)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hSVals : BScopeValsOk P cert enums vm jenv locals)
    (hjenv : BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J locals)
    (hnz : NzRel ρ nz)
    (hcapEqPub : capVars = collectBigJpCapturesPub vm jenv ps j isRec body sched.filterJpCaptures)
    (hbodyVmEq : bodyVm = bBindVmPub vm ps
      (((List.range ps.length).map fun idx => localName (s4.base.nextLocal + idx)).zip
       (ps.map fun p => ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).varRep fid p)))
    (hcapNodup : (capVars.map Prod.fst).Nodup)
    (hlePre : BStateLe st s4)
    (hs6Dem : DemandLe s6.base.demand bps.stFinal.base.demand)
    (hs6Fl : BFlagsLe s6 bps.stFinal)
    (hparamObjR : ∀ r ∈ ps.map fun p => ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).varRep fid p,
      r = .base .obj → bps.stFinal.base.demand.needObj = true)
    (hparamNB : bps.stFinal.needBigNat = false →
      ∀ r ∈ ps.map fun p => ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).varRep fid p,
      r ≠ .bigNat)
    (hparamVD : ∀ r ∈ ps.map fun p => ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).varRep fid p,
      ∀ did, r = .base (.data did) → (bigFast P cert).validDataArr.getD did false = true)
    (hlocCap : AllLocalLt st.base.nextLocal (capVars.map Prod.fst))
    (hcapValOk : ∀ q ∈ capVars, BLocalValOk P cert enums locals q.1 q.2)
    (hpnsLen : ps.length = ((List.range ps.length).map fun idx => localName (s4.base.nextLocal + idx)).length)
    (hpnsNodup : ((List.range ps.length).map fun idx => localName (s4.base.nextLocal + idx)).Nodup)
    (hpnsLt : AllLocalLt (s4.base.nextLocal + ps.length) ((List.range ps.length).map fun idx => localName (s4.base.nextLocal + idx)))
    (hpnsNotInCap : ∀ p ∈ (List.range ps.length).map fun idx => localName (s4.base.nextLocal + idx), p ∉ capVars.map Prod.fst)
    (hpnsNotInVm : ∀ p ∈ (List.range ps.length).map fun idx => localName (s4.base.nextLocal + idx), p ∉ vm.map fun q => q.2.1)
    (hpnsNotInJ : ∀ p ∈ (List.range ps.length).map fun idx => localName (s4.base.nextLocal + idx), p ∉ jenv.flatMap fun je => je.capVars.map Prod.fst)
    (hwfLiftedBody : ∀ g ∈ s6.base.lifted,
        isCleanNoU32 g.body = true ∧
        WorldProvidesFnWellFormed enums world (qualified g.name)
          (g.params.map fun (nm, ty) => (nm, bigTyToCore ty))
          (qualifyExprF F (Peephole.rewriteExpr g.body)))
    (hbodyClean : isCleanNoU32 bodyExpr = true)
    (hwfJp : WorldProvidesFnWellFormed enums world (qualified (jpFunName fid st.base.nextJp))
        (((capVars.map (fun (nm, r) => (nm, ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).aiurTy r)) ++
          (((List.range ps.length).map fun idx => localName (s4.base.nextLocal + idx)).zip
            (ps.map fun p => ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).varRep fid p)).map
            (fun (nm, r) => (nm, ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).aiurTy r))) : List (String × Lower.Ty)).map
          fun (nm, ty) => (nm, bigTyToCore ty))
        (qualifyExprF F (Peephole.rewriteExpr bodyExpr)))
    (hbodyVmCore : BVarMapBigCore bodyVm)
    (hbodyVmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid bodyVm)
    (hbodyVmNB : bps.stFinal.needBigNat = false → ∀ p ∈ bodyVm, p.2.2 ≠ .bigNat)
    (hbodyVmVD : ∀ p ∈ bodyVm, ∀ d, p.2.2 = .base (.data d) → (bigFast P cert).validDataArr.getD d false = true)
    (hlocVmBody : AllLocalLt (s4.base.nextLocal + ps.length) (bodyVm.map fun p => p.2.1))
    (hlocJBody : AllLocalLt (s4.base.nextLocal + ps.length)
        ((if isRec then (⟨j, jpFunName fid st.base.nextJp, capVars,
            ps.map fun p => ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).varRep fid p, retR⟩ : BJEntry) :: jenv
          else jenv).flatMap fun je => je.capVars.map Prod.fst))
    (hlocOffsBody : AllLocalLt (s4.base.nextLocal + ps.length)
        (((ps.zip (((List.range ps.length).map fun idx => localName (s4.base.nextLocal + idx)).zip
          (ps.map fun p => ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).varRep fid p))).filterMap fun (p, nm, r) =>
            match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none).map fun p => p.2.1))
    (hjmBody : JpsMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid ((j, ps) :: jps)
        (if isRec then (⟨j, jpFunName fid st.base.nextJp, capVars,
            ps.map fun p => ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).varRep fid p, retR⟩ : BJEntry) :: jenv
          else jenv))
    (hnoShBody : codeNoShadowJp
        ((if isRec then (⟨j, jpFunName fid st.base.nextJp, capVars,
            ps.map fun p => ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).varRep fid p, retR⟩ : BJEntry) :: jenv
          else jenv).map (·.id)) body = true)
    (hbody' : tCodeBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid retR bodyVm
      (if isRec then (⟨j, jpFunName fid st.base.nextJp, capVars,
          ps.map fun p => ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).varRep fid p, retR⟩ : BJEntry) :: jenv
        else jenv)
      (nz.filter fun v => !ps.contains v)
      ((ps.zip (((List.range ps.length).map fun idx => localName (s4.base.nextLocal + idx)).zip
        (ps.map fun p => ({ base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } : BigCx).varRep fid p))).filterMap fun (p, nm, r) =>
          match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none)
      [] body { s4 with base := { s4.base with nextLocal := s4.base.nextLocal + ps.length } } = .ok (bodyExpr, s6)) :
    let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
    let paramReps := ps.map fun p => cx.varRep fid p
    let ji : BJEntry := ⟨j, jpFunName fid st.base.nextJp, capVars, paramReps, retR⟩
    let je : Fir.JEntry := { id := j, charged := false, env := ρ, params := ps, body := body, isRec := isRec }
    ∀ k1, k1 ≤ k →
      ∀ {h1 : Heap F} {vs : List Fir.Val} {ws capWs : List (SourceValue F)} {v1 : Fir.Val},
        Heap.Extends h h1 →
        EvalCapArgs locals (ji.capVars.map Prod.fst) capWs →
        BTVRs P cert plan (bigFast P cert) h1 ji.paramReps vs ws →
        ValsOk cert dummyEnc ((cert.fn fid).join j) vs →
        (∀ u ∈ vs, NoRawNatSuccVal P u) →
        (bps.stFinal.needBigNat = false →
          noObjBNHeap h1 = true ∧ noObjBNVals capWs = true ∧ noObjBNVals ws = true) →
        Fir.eval P k1 (Fir.bindAll ρ ps vs) (je.after J) body = .ok v1 →
        ∃ d w h2, Heap.Extends h1 h2 ∧
          EvalFnN world d (qualified ji.fnName) (capWs ++ ws) h1 w h2 ∧
          BTVR P cert plan (bigFast P cert) h2 retR v1 w ∧
          (bps.stFinal.needBigNat = false → noObjBNHeap h2 = true ∧ noObjBNVal w = true) ∧
          NoRawNatSuccVal P v1 := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  let jpName := jpFunName fid st.base.nextJp
  let paramReps := ps.map fun p => cx.varRep fid p
  let pns := (List.range ps.length).map fun idx => localName (s4.base.nextLocal + idx)
  let ji : BJEntry := ⟨j, jpName, capVars, paramReps, retR⟩
  let bodyJenv := if isRec then ji :: jenv else jenv
  let bodyNz := nz.filter fun v => !ps.contains v
  let bodyOffs : OffMap :=
    (ps.zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
      match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
  let je : Fir.JEntry := { id := j, charged := false, env := ρ, params := ps, body := body, isRec := isRec }
  have hfok := dom.fastOk
  dsimp only
  intro k1
  induction k1 using Nat.strongRecOn with
  | _ k1 ihK1 =>
    intro hk1Le h1 vs ws capWs v1 ext1 hcapDef hbtvrs hvsOk hvsSucc hnbCall hevB
    have hcapLen : capWs.length = (capVars.map Prod.fst).length := hcapDef.length_eq
    have hwsLen : ws.length = pns.length := by
      have := hbtvrs.length_eq
      simp only [List.length_map] at this; simp [pns, this]
    have henvCap : BEnvRel P cert plan fast h1 vm ρ ((capVars.map Prod.fst).zip capWs) :=
      (henv.extend ext1).of_capZip hcapNodup hcapDef
    have hpnsDisjBase : ∀ p ∈ pns, p ∉ ((capVars.map Prod.fst).zip capWs).map Prod.fst := by
      intro p hp hmem; rw [List.map_fst_zip (by omega)] at hmem; exact hpnsNotInCap p hp hmem
    have henvBody : BEnvRel P cert plan fast h1 bodyVm (Fir.bindAll ρ ps vs)
        ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) := by
      rw [hbodyVmEq]
      exact BEnvRel.bBindVmPub_append hpnsLen hpnsNodup hpnsDisjBase hpnsNotInVm henvCap hbtvrs
    have hbodyVmDom : BVarMapDom bodyVm (Fir.bindAll ρ ps vs) := by
      rw [hbodyVmEq]
      exact bVarMapDom_bBindVmPub_bindAll hvmDom hpnsLen (by simp [List.length_map])
    have hdisjJExtra : ∀ p ∈ pns.zip ws,
        p.1 ∉ jenv.flatMap fun je => je.capVars.map Prod.fst :=
      fun p hp => hpnsNotInJ p.1 (List.of_mem_zip hp).1
    have hjenvBase : BJEnvFwdRel P cert sched lp plan enums world bps k1 fid retR h1 jenv J
        ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) :=
      (((hjenv.extend ext1).mono_clock hk1Le).of_capZip hcapNodup hcapDef).append_right hdisjJExtra
    have hjenvBody : BJEnvFwdRel P cert sched lp plan enums world bps k1 fid retR h1 bodyJenv (je.after J)
        ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) := by
      dsimp only [bodyJenv]
      cases hrec : isRec with
      | false => simpa [je, Fir.JEntry.after, hrec] using hjenvBase
      | true =>
        simp only [je, Fir.JEntry.after, hrec, ↓reduceIte]
        refine .cons rfl (qualifyName_jpFunName fid st.base.nextJp) rfl rfl hpsFast hparamNB hpsOk hcapNodup ?_ hjenvBase
        intro h1' vs' ws' capWs' v1' k2 hk2Le ext1' hch hcapSub hbtvrs' hvsOk' hvsSucc' hnb' hevRec
        have hk2Lt : k2 < k1 := hch rfl
        have hcapOrig : EvalCapArgs locals (ji.capVars.map Prod.fst) capWs' :=
          evalCapArgs_of_capZip hcapNodup hcapDef
            (evalCapArgs_of_append_right (fun nm hnm hmem => by
              rw [List.map_fst_zip (by omega)] at hmem; exact hpnsNotInCap nm hmem hnm) hcapSub)
        exact ihK1 k2 hk2Lt (Nat.le_trans (Nat.le_of_lt hk2Lt) hk1Le)
          (ext1.trans ext1') hcapOrig hbtvrs' hvsOk' hvsSucc' hnb'
          (by simpa [je, Fir.JEntry.after, hrec] using hevRec)
    have hEnvOkBody : EnvOk cert dummyEnc (cert.fn fid) (Fir.bindAll ρ ps vs) :=
      Fir.Proof.Shape.envOk_bindAll ps ((cert.fn fid).join j) vs ρ hEnvOk hpsOk hvsOk
    have hnoSuccBody : NoRawNatSuccEnv P (Fir.bindAll ρ ps vs) :=
      noRawNatSuccEnv_bindAll hnoSuccEnv hvsSucc
    have hnzBody : NzRel (Fir.bindAll ρ ps vs) bodyNz := hnz.filter_bindAll ps vs
    have hoffsBody : OffsFwdRel (Fir.bindAll ρ ps vs)
        ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) bodyOffs :=
      offsFwdRel_of_initBigOffs hpsNodup hpnsLen hpnsNodup hpnsDisjBase hbtvrs
    have hlocLocBody : AllLocalLt (s4.base.nextLocal + ps.length)
        (((capVars.map Prod.fst).zip capWs ++ pns.zip ws).map Prod.fst) := by
      rw [List.map_append, List.map_fst_zip (by omega), List.map_fst_zip (by omega)]
      intro s hs; rcases List.mem_append.mp hs with h1' | h2'
      · exact (hlocCap.mono (Nat.le_trans hlePre.base.nextLocal (Nat.le_add_right _ _))) s h1'
      · exact hpnsLt s h2'
    have hSValsBody : BScopeValsOk P cert enums bodyVm bodyJenv
        ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) := by
      have hcapFstMap : ((capVars.map Prod.fst).zip capWs).map Prod.fst = capVars.map Prod.fst :=
        List.map_fst_zip (by omega)
      have hpnsFstMap : (pns.zip ws).map Prod.fst = pns := List.map_fst_zip (by omega)
      constructor
      · intro p hp
        rw [hbodyVmEq] at hp
        rcases bBindVmPub_mem_big hp with hvmM | ⟨_, nr, hnr, rfl⟩
        · exact bLocalValOk_of_capZip_append hcapNodup hcapDef
            (by rw [hpnsFstMap]; intro hm; exact hpnsNotInVm p.2.1 hm (List.mem_map.mpr ⟨p, hvmM, rfl⟩))
            (hSVals.1 p hvmM)
        · intro w' hfind
          have hnrMem : nr ∈ pns.zip paramReps := (List.of_mem_zip hnr).2
          have hpnMem : nr.1 ∈ pns := (List.of_mem_zip hnrMem).1
          have hright := find?_append_right_of_not_mem_big
            (by rw [hcapFstMap]; exact hpnsNotInCap nr.1 hpnMem) hfind
          exact bLocalValOk_zip_pns fw bps hfok (bps.hDemand.symm ▸ hdataObj) (by simp [List.length_map]) hpnsNodup
            (fun r hr ho => bps.hDemand.symm ▸ hparamObjR r hr ho) hparamVD
            (fun hbnF => ⟨(hnbCall hbnF).1, (hnbCall hbnF).2.2⟩) hbtvrs nr hnrMem w' hright
      · intro je' hje' q hq
        have hqOk : BLocalValOk P cert enums locals q.1 q.2 := by
          dsimp only [bodyJenv] at hje'
          cases isRec with
          | false => exact hSVals.2 je' hje' q hq
          | true =>
            rcases List.mem_cons.mp hje' with rfl | htl
            · exact hcapValOk q hq
            · exact hSVals.2 je' htl q hq
        have hqNi : q.1 ∉ (pns.zip ws).map Prod.fst := by
          rw [hpnsFstMap]; intro hm
          dsimp only [bodyJenv] at hje'
          cases isRec with
          | false => exact hpnsNotInJ q.1 hm (List.mem_flatMap.mpr ⟨je', hje', List.mem_map.mpr ⟨q, hq, rfl⟩⟩)
          | true =>
            rcases List.mem_cons.mp hje' with rfl | htl
            · exact hpnsNotInCap q.1 hm (List.mem_map.mpr ⟨q, hq, rfl⟩)
            · exact hpnsNotInJ q.1 hm (List.mem_flatMap.mpr ⟨je', htl, List.mem_map.mpr ⟨q, hq, rfl⟩⟩)
        exact bLocalValOk_of_capZip_append hcapNodup hcapDef hqNi hqOk
    have hSCovBody : BScopeCovered sched.filterJpCaptures bodyVm bodyJenv
        ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) body := by
      rw [hbodyVmEq]
      exact bScopeCovered_jp_body rfl hcapEqPub hpnsLen (by simp [List.length_map])
        (by simpa [List.length_map] using hcapLen.symm) hwsLen.symm
    have hnoBNBody : bps.stFinal.needBigNat = false →
        NoObjBNEnv h1 ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) := fun hbnF =>
      let ⟨hh1, hc1, hw1⟩ := hnbCall hbnF
      noObjBNEnv_of_capZip_append_big hh1 hc1 hw1
    have hBodyRes : ∃ dB wB h2, Heap.Extends h1 h2 ∧
        EvalExprN world dB [] ((capVars.map Prod.fst).zip capWs ++ pns.zip ws)
          (qualifyExprF F bodyExpr) h1 wB h2 ∧
        BTVR P cert plan fast h2 retR v1 wB ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h2 = true ∧ noObjBNVal wB = true) ∧
        NoRawNatSuccVal P v1 := by
      by_cases hkLt : k1 < k
      · exact ihK k1 hkLt fid retR bodyVm bodyJenv ((j, ps) :: jps) bodyNz bodyOffs [] body _ s6 bodyExpr
          (Fir.bindAll ρ ps vs) (je.after J) ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) h1 v1
          hretEq hretRep hretCore hretNB hbodyOk hnfBody hcpNdBody hbigBody hnoSuccBodyC hnoShBody
          hofBody hnnBody husesBody hbodyVmCore hbodyVmDom hbodyVmMatch hbodyVmNB hbodyVmVD hjmBody
          hbody' hs6Dem hs6Fl hlocVmBody hlocJBody hlocOffsBody (fun _ hm => by simp at hm)
          hlocLocBody hwfLiftedBody hEnvOkBody hnoSuccBody henvBody hSValsBody hSCovBody
          hjenvBody hnzBody hoffsBody .nil hnoBNBody hevB
      · have hkEq : k1 = k := Nat.le_antisymm hk1Le (Nat.not_lt.mp hkLt)
        subst hkEq
        have hbodyMeas : body.size + Fir.jweight (je.after J) < m := by
          rw [Fir.JEntry.jweight_after, ← hmeas]; simp [Code.size]
        exact ihM _ hbodyMeas body (je.after J) rfl fid retR bodyVm bodyJenv ((j, ps) :: jps)
          bodyNz bodyOffs [] _ s6 bodyExpr (Fir.bindAll ρ ps vs)
          ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) h1 v1
          hretEq hretRep hretCore hretNB hbodyOk hnfBody hcpNdBody hbigBody hnoSuccBodyC hnoShBody
          hofBody hnnBody husesBody hbodyVmCore hbodyVmDom hbodyVmMatch hbodyVmNB hbodyVmVD hjmBody
          hbody' hs6Dem hs6Fl hlocVmBody hlocJBody hlocOffsBody (fun _ hm => by simp at hm)
          hlocLocBody hwfLiftedBody hEnvOkBody hnoSuccBody henvBody hSValsBody hSCovBody
          hjenvBody hnzBody hoffsBody .nil hnoBNBody hevB
    obtain ⟨dB, wB, h2, ext2, evBody, hbtvrB, hnbB, hv1Succ⟩ := hBodyRes
    have evBodyR := evalExprN_to_rewriteExpr_clean hbodyClean evBody
    obtain ⟨hcapTys, hcapWf⟩ := evalCapArgs_bigTypes_wellFormed hcapValOk hcapDef
    have hwsTys : ws.map Value.type = paramReps.map (bigRepCoreTy fast) := BTVRs.types_eq hbtvrs
    have hbnWs2 : lpHasObjBN lp = true ∨ lp.demand.needObj = false ∨ noObjBNVals ws = true := by
      by_cases hbnT : bps.stFinal.needBigNat = true
      · by_cases hoT : lp.demand.needObj = true
        · exact Or.inl (bps.hHasObjBN (bps.hDemand ▸ hoT) hbnT)
        · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr hoT))
      · exact Or.inr (Or.inr (hnbCall (Bool.eq_false_iff.mpr hbnT)).2.2)
    have hwsWf : (ws.map (Generic.wellFormed enums)).all id = true :=
      BTVRs.wellFormed_safe_valid fw.enumsOk hfok (bps.hDemand.symm ▸ hdataObj) hbtvrs
        (fun r hr ho => bps.hDemand.symm ▸ hparamObjR r hr ho) hparamVD hbnWs2
    have hAllTys : (capWs ++ ws).map Value.type =
        (((capVars.map (fun (nm, r) => (nm, cx.aiurTy r)) ++
          (pns.zip paramReps).map (fun (nm, r) => (nm, cx.aiurTy r))) : List (String × Lower.Ty)).map
          fun (nm, ty) => (nm, bigTyToCore ty)).map Prod.snd := by
      simp only [List.map_append, List.map_map, hcapTys, hwsTys]
      congr 1
      · simp only [Function.comp_def, bigTyToCore_cxAiurTy]; rfl
      · have hlenZ : pns.length = paramReps.length := by simp only [pns, paramReps, List.length_map, List.length_range]
        have hsnd : (pns.zip paramReps).map Prod.snd = paramReps := List.map_snd_zip (Nat.le_of_eq hlenZ.symm)
        conv_lhs => rw [← hsnd]
        rw [List.map_map]; simp only [Function.comp_def, bigTyToCore_cxAiurTy]; rfl
    have hAllWf : ((capWs ++ ws).map (Generic.wellFormed enums)).all id = true := by
      simp [List.map_append, List.all_append, hcapWf, hwsWf]
    have hprep := hwfJp (capWs ++ ws) hAllTys hAllWf
    have hliftedFst : (((capVars.map (fun (nm, r) => (nm, cx.aiurTy r)) ++
          (pns.zip paramReps).map (fun (nm, r) => (nm, cx.aiurTy r))) : List (String × Lower.Ty)).map
          fun (nm, ty) => (nm, bigTyToCore ty)).map Prod.fst =
        capVars.map Prod.fst ++ pns := by
      simp only [List.map_append, List.map_map]
      congr 1
      have hlenZ : pns.length = paramReps.length := by simp only [pns, paramReps, List.length_map, List.length_range]
      change (pns.zip paramReps).map Prod.fst = pns
      exact List.map_fst_zip (Nat.le_of_eq hlenZ)
    rw [hliftedFst, List.zip_append (by omega)] at hprep
    exact ⟨dB, wB, h2, ext2, .intro hprep evBodyR, hbtvrB, hnbB, hv1Succ⟩


set_option maxHeartbeats 600000 in
private theorem eval_tCodeBigE_jp_arm
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    (hdataObj : BigDataObjOk P cert plan bps.stFinal.base.demand)
    {k m : Nat}
    (ihK : ∀ k' < k, BCodeFwdAt P cert sched lp plan enums world bps k')
    (ihM : ∀ m' < m, BCodeFwdMeas P cert sched lp plan enums world bps k m')
    (j : JoinId) (ps : List Var) (isRec : Bool) (body kCont : Code) :
    BCodeFwdMeasFor P cert sched lp plan enums world bps k m
      (scanFeatures P) (bigFast P cert)
      { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      (.jp j ps isRec body kCont) := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  change BCodeFwdMeasFor P cert sched lp plan enums world bps k m feat fast cx (.jp j ps isRec body kCont)
  have hfok := dom.fastOk
  intro J hmeas fid retR vm jenv jps nz offs loaded st st' e ρ locals h v
    hretEq hretRep hretCore hretNB hCodeOk hnf hcpNd hbigCode hnoSuccC hnoShJp hof hnn huses
    hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hjm hcode hDemLe hFlLe
    hlocVm hlocJ hlocOffs hlocLoaded hlocLocals hLifted hEnvOk hnoSuccEnv
    henv hSVals hSCov hjenv hnz hoffs hloaded hnoBN heval
  cases hCodeOk with
  | jp hpsOk hbodyOk hkOk =>
    rw [Fir.eval] at heval
    simp only [TypedBackward.codeParamsNodup, codeBigOk, codeNoRawNatSucc, codeNoShadowJp,
      bigOverflowFreeCode, bigNoNarrowCode, Bool.and_eq_true] at hcpNd hbigCode hnoSuccC hnoShJp hof hnn
    have hpsNodup : ps.Nodup := (Lower.allDistinct_iff_nodup ps).mp hcpNd.1.1
    have hpsFast : ∀ p ∈ ps, fast.repOf ((cert.fn fid).var p) = repOf P cert feat ((cert.fn fid).var p) ∧
        isNatCoreRep (repOf P cert feat ((cert.fn fid).var p)) = true := by
      intro p hp
      have h1 := List.all_eq_true.mp hbigCode.1.1 p hp
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1
    have husesBody : ∀ d, codeUsesObjToData cx fid retR ((j, ps) :: jps) d body = true →
        usesObjToData P cert plan d = true := fun d hd => huses d (by simp [codeUsesObjToData, hd])
    have husesK : ∀ d, codeUsesObjToData cx fid retR ((j, ps) :: jps) d kCont = true →
        usesObjToData P cert plan d = true := fun d hd => huses d (by simp [codeUsesObjToData, hd])
    unfold tCodeBigE at hcode
    obtain ⟨uid, s1, hujp, hcode⟩ := bBind_ok_inv hcode
    obtain ⟨rfl, rfl⟩ := bFreshJp_ok_inv hujp (fun _ => rfl)
    obtain ⟨_, s2, hmCap, hcode⟩ := bBind_ok_inv hcode
    obtain ⟨hnl2, _, _, hle2, _, _⟩ :=
      forIn_markBigRep_snd_step_inv_fwd hmCap (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)
    obtain ⟨_, s3, hmPar, hcode⟩ := bBind_ok_inv hcode
    obtain ⟨hnl3, _, _, hle3, hParBN, hParObj⟩ :=
      forIn_markBigRep_id_step_inv_fwd hmPar (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)
    obtain ⟨_, s4, hmRet, hcode⟩ := bBind_ok_inv hcode
    obtain ⟨hnl4, _, _, hle4, _, _⟩ :=
      markBigRep_step_inv_fwd hmRet (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)
    obtain ⟨pnsRaw, s5, hpns, hcode⟩ := bBind_ok_inv hcode
    obtain ⟨rfl, rfl⟩ := bFreshLocals_ok_inv_fwd hpns (fun _ => rfl) (fun _ _ => rfl)
    obtain ⟨bodyExpr, s6, hbody, hcode⟩ := bBind_ok_inv hcode
    obtain ⟨_, s7, hemit, hk⟩ := bBind_ok_inv hcode
    obtain rfl := bEmitLifted_ok_inv hemit (fun _ _ => rfl)
    -- Abstract private `collectBigJpCaptures` and `bBindVm` cleanly via `hCapSpec`.
    have hCapSpec :
        ∀ (fCap : BVarMap → List BJEntry → List Var → JoinId → Bool → Code → Bool → List (String × BigRep)),
        (∀ vm0 je0 ps0 j0 ir0 b0 fc0,
          fCap vm0 je0 ps0 j0 ir0 b0 fc0 = collectBigJpCapturesPub vm0 je0 ps0 j0 ir0 b0 fc0) →
        ∀ (fBV : BVarMap → List Var → List (String × BigRep) → BVarMap),
        (∀ vm0 ps0 nrs0, fBV vm0 ps0 nrs0 = bBindVmPub vm0 ps0 nrs0) →
        let capVars := fCap vm jenv ps j isRec body cx.base.sched.filterJpCaptures
        let jpName := jpFunName fid st.base.nextJp
        let paramReps := ps.map fun p => cx.varRep fid p
        let pns := (List.range ps.length).map fun idx => localName (s4.base.nextLocal + idx)
        let ji : BJEntry := ⟨j, jpName, capVars, paramReps, retR⟩
        let bodyVm := fBV vm ps (pns.zip paramReps)
        let bodyJenv := if isRec then ji :: jenv else jenv
        let bodyNz := nz.filter fun v => !ps.contains v
        let bodyOffs : OffMap :=
          (ps.zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
            match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
        let liftedFn : Lower.Fn := {
          name := jpName
          params := capVars.map (fun (nm, r) => (nm, cx.aiurTy r)) ++
            (pns.zip paramReps).map (fun (nm, r) => (nm, cx.aiurTy r))
          result := cx.aiurTy retR
          body := bodyExpr
          isInline := shouldInlineJp cx.base.sched j isRec body kCont (cx.base.sched.forFun fid).splitFastpath
        }
        tCodeBigE cx fid retR bodyVm bodyJenv bodyNz bodyOffs [] body
          { s4 with base := { s4.base with nextLocal := s4.base.nextLocal + ps.length } } = .ok (bodyExpr, s6) →
        tCodeBigE cx fid retR vm (ji :: jenv) nz offs loaded kCont
          { s6 with base := { s6.base with lifted := s6.base.lifted ++ [liftedFn] } } = .ok (e, st') →
        ∃ d w h', Heap.Extends h h' ∧
          EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
          BTVR P cert plan fast h' retR v w ∧
          (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
          NoRawNatSuccVal P v := by
      intro fCap hCapEq fBV hBVEq capVars jpName paramReps pns ji bodyVm bodyJenv bodyNz bodyOffs
        liftedFn hbody' hk'
      have hcapEqPub : capVars = collectBigJpCapturesPub vm jenv ps j isRec body cx.base.sched.filterJpCaptures :=
        hCapEq _ _ _ _ _ _ _
      have hbodyVmEq : bodyVm = bBindVmPub vm ps (pns.zip paramReps) := hBVEq _ _ _
      have hcapNodup : (capVars.map Prod.fst).Nodup := hcapEqPub ▸ collectBigJpCapturesPub_nodup _ _ _ _ _ _ _
      have hcapSub : ∀ q ∈ capVars, (∃ p ∈ vm, p.2 = q) ∨ ∃ je ∈ jenv, q ∈ je.capVars := fun q hq =>
        collectBigJpCapturesPub_subset_scope _ _ _ _ _ _ _ (hcapEqPub ▸ hq)
      have hle1 : BStateLe st { st with base := { st.base with nextJp := st.base.nextJp + 1 } } :=
        ⟨⟨Nat.le_refl _, Nat.le_succ _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase st _⟩
      have hlePre : BStateLe st s4 := ((hle1.trans hle2).trans hle3).trans hle4
      have hle5 : BStateLe s4 { s4 with base := { s4.base with nextLocal := s4.base.nextLocal + ps.length } } :=
        ⟨⟨Nat.le_add_right _ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase s4 _⟩
      have hle6 := (tCodeBigE_spec hbigCode.1.2 hbody').1
      have hle8 := (tCodeBigE_spec hbigCode.2 hk').1
      have hs6Dem : DemandLe s6.base.demand bps.stFinal.base.demand := hle8.base.demand.trans hDemLe
      have hs6Fl : BFlagsLe s6 bps.stFinal := (BFlagsLe.withBase s6 _).trans (hle8.flags.trans hFlLe)
      have hs3Dem : DemandLe s3.base.demand bps.stFinal.base.demand := (hle4.base.demand.trans hle6.base.demand).trans hs6Dem
      have hs3Fl : BFlagsLe s3 bps.stFinal := (hle4.flags.trans ((BFlagsLe.withBase s4 _).trans hle6.flags)).trans hs6Fl
      have hparamObjR : ∀ r ∈ paramReps, r = .base .obj → bps.stFinal.base.demand.needObj = true :=
        fun r hr hobj => hs3Dem.needObj (hParObj r hr hobj)
      have hparamNB : bps.stFinal.needBigNat = false → ∀ r ∈ paramReps, r ≠ .bigNat :=
        fun hbnF r hr hbig => absurd (hs3Fl.needBigNat (hParBN r hr hbig)) (by rw [hbnF]; decide)
      have hparamVD : ∀ r ∈ paramReps, ∀ did, r = .base (.data did) → fast.validDataArr.getD did false = true := by
        intro r hr did hEq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        have hfp := (hpsFast p hp).1
        unfold BigCx.varRep at hEq; dsimp only [cx, TypedLower.TCx.funShapes] at hEq; rw [hfp] at hEq
        have hrD : repOf P cert feat ((cert.fn fid).var p) = .data did := by
          cases hr0 : repOf P cert feat ((cert.fn fid).var p) with
          | nat _ => rw [hr0] at hEq; by_cases hb : plan.isBigVar fid p = true <;> simp [hb] at hEq
          | data d0 => rw [hr0] at hEq; cases hEq; rfl
          | irr | w8 | w16 | w32 | w64 | «enum» _ | obj => rw [hr0] at hEq; cases hEq
        rw [fastRepEnvOk_validData hfok]; exact (validData_of_repOf_eq_data hrD).1
      have hparamCore : ∀ r ∈ paramReps, isBigCoreRep r = true := by
        intro r hr; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        obtain ⟨hfp, hcr⟩ := hpsFast p hp
        unfold BigCx.varRep; dsimp only [cx, TypedLower.TCx.funShapes]; rw [hfp]
        cases hrr : repOf P cert feat ((cert.fn fid).var p) with
        | nat _ => by_cases hb : plan.isBigVar fid p = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => rw [hrr] at hcr; exact hcr
      have hlocCap : AllLocalLt st.base.nextLocal (capVars.map Prod.fst) := by
        intro s hs; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
        rcases hcapSub q hq with ⟨p, hp, rfl⟩ | ⟨je, hje, hqe⟩
        · exact hlocVm _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        · exact hlocJ _ (List.mem_flatMap.mpr ⟨je, hje, List.mem_map.mpr ⟨q, hqe, rfl⟩⟩)
      have hcapValOk : ∀ q ∈ capVars, BLocalValOk P cert enums locals q.1 q.2 := by
        intro q hq
        rcases hcapSub q hq with ⟨p, hp, rfl⟩ | ⟨je, hje, hqe⟩
        · exact hSVals.1 p hp
        · exact hSVals.2 je hje q hqe
      have hpnsLen : ps.length = pns.length := by simp [pns]
      have hpnsNodup : pns.Nodup :=
        List.Nodup.map (fun _ _ heq => by have := localName_inj heq; omega) List.nodup_range
      have hpnsLt : AllLocalLt (s4.base.nextLocal + ps.length) pns := by
        intro s hs; simp only [pns, List.mem_map, List.mem_range] at hs
        obtain ⟨idx, hidx, rfl⟩ := hs; exact ⟨s4.base.nextLocal + idx, by omega, rfl⟩
      have hpnsNotInCap : ∀ p ∈ pns, p ∉ capVars.map Prod.fst := by
        intro p hp hmem; simp only [pns, List.mem_map, List.mem_range] at hp
        obtain ⟨idx, _, rfl⟩ := hp
        exact (hlocCap.mono hlePre.base.nextLocal).not_mem (by omega) hmem
      have hpnsNotInVm : ∀ p ∈ pns, p ∉ vm.map fun q => q.2.1 := by
        intro p hp hmem; simp only [pns, List.mem_map, List.mem_range] at hp
        obtain ⟨idx, _, rfl⟩ := hp
        exact (hlocVm.mono hlePre.base.nextLocal).not_mem (by omega) hmem
      have hpnsNotInJ : ∀ p ∈ pns, p ∉ jenv.flatMap fun je => je.capVars.map Prod.fst := by
        intro p hp hmem; simp only [pns, List.mem_map, List.mem_range] at hp
        obtain ⟨idx, _, rfl⟩ := hp
        exact (hlocJ.mono hlePre.base.nextLocal).not_mem (by omega) hmem
      have hwfLiftedBody : ∀ g ∈ s6.base.lifted,
          isCleanNoU32 g.body = true ∧
          WorldProvidesFnWellFormed enums world (qualified g.name)
            (g.params.map fun (nm, ty) => (nm, bigTyToCore ty))
            (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
        fun g hg => hLifted g (hle8.base.lifted g (List.mem_append_left _ hg))
      have hwfJpRaw := hLifted liftedFn (hle8.base.lifted liftedFn (List.mem_append_right _ List.mem_cons_self))
      have hbodyClean : isCleanNoU32 bodyExpr = true := hwfJpRaw.1
      have hbodyVmCore : BVarMapBigCore bodyVm := by
        rw [hbodyVmEq]; intro y ny ry hl
        rcases bBindVmPub_lookup_spec hpnsLen (by simp [pns, paramReps]) y ny ry hl with hny | ⟨_, hl'⟩
        · rcases bBindVmPub_mem_big (mem_of_lookup_eq_some_fwd hl) with h1 | ⟨_, nr, hnr, hEq⟩
          · exact False.elim (hpnsNotInVm ny hny (List.mem_map.mpr ⟨(y, (ny, ry)), h1, rfl⟩))
          · have hrEq : ry = nr.2 := congrArg (fun q => q.2.2) hEq
            rw [hrEq]; exact hparamCore nr.2 (List.of_mem_zip (List.of_mem_zip hnr).2).2
        · exact hvmCore y ny ry hl'
      have hbodyVmMatch : BVarMapMatches cx fid bodyVm := by
        rw [hbodyVmEq]; intro y ny ry hl
        rcases bBindVmPub_lookup_spec hpnsLen (by simp [pns, paramReps]) y ny ry hl with hny | ⟨_, hl'⟩
        · rcases bBindVmPub_mem_big (mem_of_lookup_eq_some_fwd hl) with h1 | ⟨z, nr, hnr, hEq⟩
          · exact False.elim (hpnsNotInVm ny hny (List.mem_map.mpr ⟨(y, (ny, ry)), h1, rfl⟩))
          · obtain ⟨rfl, hnrEq⟩ := Prod.mk.inj hEq
            have hidx := List.mem_iff_getElem.mp hnr
            obtain ⟨i, hi, hiEq⟩ := hidx
            have hiPs : i < ps.length := by simp at hi; exact hi.1
            have hiPns : i < pns.length := by omega
            have hiPrs : i < paramReps.length := by simp [paramReps]; omega
            have hzEq : ps[i] = y := by simpa [List.getElem_zip] using congrArg Prod.fst hiEq
            have hnr2Eq : paramReps[i] = nr.2 := by simpa [List.getElem_zip] using congrArg (fun q => q.2.2) hiEq
            have hry : ry = nr.2 := congrArg Prod.snd hnrEq
            rw [hry, ← hnr2Eq, ← hzEq]; simp [paramReps]
        · exact hvmMatch y ny ry hl'
      have hbodyVmNB : bps.stFinal.needBigNat = false → ∀ p ∈ bodyVm, p.2.2 ≠ .bigNat := by
        intro hbnF p hp
        rw [hbodyVmEq] at hp
        rcases bBindVmPub_mem_big hp with h1 | ⟨_, nr, hnr, rfl⟩
        · exact hvmNotBig hbnF p h1
        · exact hparamNB hbnF nr.2 (List.of_mem_zip (List.of_mem_zip hnr).2).2
      have hbodyVmVD : ∀ p ∈ bodyVm, ∀ d, p.2.2 = .base (.data d) → fast.validDataArr.getD d false = true := by
        intro p hp d hd
        rw [hbodyVmEq] at hp
        rcases bBindVmPub_mem_big hp with h1 | ⟨_, nr, hnr, rfl⟩
        · exact hvmValidData p h1 d hd
        · exact hparamVD nr.2 (List.of_mem_zip (List.of_mem_zip hnr).2).2 d hd
      have hlocVmBody : AllLocalLt (s4.base.nextLocal + ps.length) (bodyVm.map fun p => p.2.1) := by
        rw [hbodyVmEq]
        exact allLocalLt_bBindVmPub_big hlocVm (fun s hs => by
          obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp hs; exact hpnsLt _ (List.of_mem_zip hnr).1)
          (Nat.le_trans hlePre.base.nextLocal (Nat.le_add_right _ _))
      have hlocJBody : AllLocalLt (s4.base.nextLocal + ps.length)
          (bodyJenv.flatMap fun je => je.capVars.map Prod.fst) := by
        dsimp only [bodyJenv]
        cases isRec with
        | false => exact hlocJ.mono (Nat.le_trans hlePre.base.nextLocal (Nat.le_add_right _ _))
        | true =>
          intro s hs; rcases List.mem_append.mp hs with h1 | h2
          · exact (hlocCap.mono (Nat.le_trans hlePre.base.nextLocal (Nat.le_add_right _ _))) s h1
          · exact (hlocJ.mono (Nat.le_trans hlePre.base.nextLocal (Nat.le_add_right _ _))) s h2
      have hlocOffsBody : AllLocalLt (s4.base.nextLocal + ps.length) (bodyOffs.map fun p => p.2.1) :=
        allLocalLt_initBigOffs_big hpnsLt
      have hjmK : JpsMatches cx fid ((j, ps) :: jps) (ji :: jenv) :=
        jpsMatches_cons hjm rfl rfl
      have hjmBody : JpsMatches cx fid ((j, ps) :: jps) bodyJenv := by
        dsimp only [bodyJenv]
        cases hrec : isRec with
        | true => exact hjmK
        | false =>
          have hni : j ∉ jenv.map (·.id) := by
            have h1 := hnoShJp.1.1
            simp only [hrec, Bool.false_or, Bool.not_eq_true'] at h1
            intro hm
            have ht : (jenv.map (·.id)).contains j = true := List.contains_iff_mem.mpr hm
            rw [ht] at h1; cases h1
          exact jpsMatches_cons_unused hjm hni
      have hnoShBody : codeNoShadowJp (bodyJenv.map (·.id)) body = true := by
        dsimp only [bodyJenv]
        cases hrec : isRec with
        | true => simpa [hrec, ji] using hnoShJp.1.2
        | false => simpa [hrec] using hnoShJp.1.2
      have hnoShK : codeNoShadowJp ((ji :: jenv).map (·.id)) kCont = true := by
        simpa [ji] using hnoShJp.2
      set je : Fir.JEntry := { id := j, charged := false, env := ρ, params := ps, body := body, isRec := isRec }
      have jiComplete := eval_tCodeBigE_jp_jiComplete fw bps dom hdataObj ihK ihM hmeas
        hretEq hretRep hretCore hretNB hpsOk hbodyOk (TypedBackward.codeNarrowFree_jp hnf).1
        hcpNd.1.2 hbigCode.1.2 hnoSuccC.1 hof.1 hnn.1 hpsNodup hpsFast husesBody hvmDom
        hEnvOk hnoSuccEnv henv hSVals hjenv hnz hcapEqPub hbodyVmEq hcapNodup hlePre
        hs6Dem hs6Fl hparamObjR hparamNB hparamVD hlocCap hcapValOk hpnsLen hpnsNodup
        hpnsLt hpnsNotInCap hpnsNotInVm hpnsNotInJ hwfLiftedBody hbodyClean hwfJpRaw.2
        hbodyVmCore hbodyVmMatch hbodyVmNB hbodyVmVD hlocVmBody hlocJBody hlocOffsBody
        hjmBody hnoShBody hbody'
      -- Recurse into continuation `kCont` with `ji :: jenv` and `je :: J`.
      have hst6Ge : st.base.nextLocal ≤ s6.base.nextLocal :=
        Nat.le_trans (Nat.le_trans hlePre.base.nextLocal (Nat.le_add_right _ _)) hle6.base.nextLocal
      have hlocJK : AllLocalLt s6.base.nextLocal ((ji :: jenv).flatMap fun je => je.capVars.map Prod.fst) := by
        intro s hs; simp only [List.flatMap_cons, List.mem_append] at hs
        rcases hs with h1 | h2
        · exact hlocCap.mono hst6Ge s h1
        · exact hlocJ.mono hst6Ge s h2
      have hSValsK : BScopeValsOk P cert enums vm (ji :: jenv) locals := by
        refine ⟨hSVals.1, fun je' hje' q hq => ?_⟩
        rcases List.mem_cons.mp hje' with rfl | htl
        · exact hcapValOk q hq
        · exact hSVals.2 je' htl q hq
      have hSCovK : BScopeCovered sched.filterJpCaptures vm (ji :: jenv) locals kCont :=
        (bScopeCovered_jp_caps_and_k rfl hcapEqPub hSCov).2
      have hjenvK : BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h (ji :: jenv) (je :: J) locals :=
        .cons rfl (qualifyName_jpFunName fid st.base.nextJp) rfl rfl hpsFast hparamNB hpsOk hcapNodup
          (fun hk1 ext1 _ => jiComplete _ hk1 ext1) hjenv
      have hkContMeas : kCont.size + Fir.jweight (je :: J) < m := by
        rw [← hmeas]; simp [Code.size, Fir.jweight, je, Fir.JEntry.weight]; omega
      exact ihM _ hkContMeas kCont (je :: J) rfl fid retR vm (ji :: jenv) ((j, ps) :: jps)
        nz offs loaded _ st' e ρ locals h v
        hretEq hretRep hretCore hretNB hkOk (TypedBackward.codeNarrowFree_jp hnf).2 hcpNd.2 hbigCode.2 hnoSuccC.2 hnoShK
        hof.2 hnn.2 husesK hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hjmK hk' hDemLe hFlLe
        (hlocVm.mono hst6Ge) hlocJK (hlocOffs.mono hst6Ge) (hlocLoaded.mono hst6Ge)
        (hlocLocals.mono hst6Ge) hLifted hEnvOk hnoSuccEnv henv hSValsK hSCovK hjenvK
        hnz hoffs hloaded hnoBN heval
    exact hCapSpec _
      (collectBigJpCaptures_eq_pub_poly _ _ (fun _ _ _ _ _ _ _ => rfl)
        (freeCodeNamesBAcc_eq_poly _ _ _ _ _ _ _
          (fun _ _ _ _ c => by cases c <;> rfl)
          (fun _ _ _ _ alts => by cases alts with | nil => rfl | cons a _ => cases a; rfl)
          (fun _ _ _ _ d => by cases d <;> rfl)
          (fun _ _ r => by cases r <;> rfl)
          (fun _ _ _ => rfl)
          (fun _ _ a => by cases a <;> rfl)
          (fun _ _ => rfl)))
      _ (bBindVm_eq_pub_poly _ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))
      hbody hk


private theorem eval_tCodeBigE_jmp_arm
    (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {k m : Nat}
    (j : JoinId) (as : List Arg) :
    BCodeFwdMeasFor P cert sched lp plan enums world bps k m
      (scanFeatures P) (bigFast P cert)
      { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      (.jmp j as) := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  change BCodeFwdMeasFor P cert sched lp plan enums world bps k m feat fast cx (.jmp j as)
  have hfok := dom.fastOk
  intro J hmeas fid retR vm jenv jps nz offs loaded st st' e ρ locals h v
    hretEq hretRep hretCore hretNB hCodeOk hnf hcpNd hbigCode hnoSuccC hnoShJp hof hnn huses
    hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hjm hcode hDemLe hFlLe
    hlocVm hlocJ hlocOffs hlocLoaded hlocLocals hLifted hEnvOk hnoSuccEnv
    henv hSVals hSCov hjenv hnz hoffs hloaded hnoBN heval
  cases hCodeOk with
  | jmp hArgsOk =>
    rw [Fir.eval] at heval
    split at heval
    · rename_i je Jtail vs hlookJ hargs
      obtain ⟨ji, hfindJi, hidEq, hqualJi, hretJi, hpRepsEq, hpRF, hpNB, hParamsOk, hcapNd, hJComp⟩ :=
        bJEnvFwdRel_lookup hjenv hlookJ
      unfold tCodeBigE at hcode
      simp only [hfindJi] at hcode
      by_cases hlenV : vs.length = je.params.length
      · simp only [hlenV, ↓reduceIte] at heval
        have harEq : as.length = ji.paramReps.length := by
          have h1 := Fir.evalArgs_length ρ hargs
          simp only [hpRepsEq, List.length_map]; omega
        have har : (as.length == ji.paramReps.length) = true := beq_iff_eq.mpr harEq
        simp only [har, ↓reduceIte] at hcode
        obtain ⟨argEs, s1, hmap, hret⟩ := bBind_ok_inv hcode
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
        obtain ⟨rfl, rfl⟩ := hret
        obtain ⟨psSyn, hpsLook, hpsSynReps⟩ := hjm j ji hfindJi
        have hpsLen : as.length = psSyn.length := by
          rw [harEq, hpsSynReps, List.length_map]
        simp only [bigOverflowFreeCode, hpsLook, hpsLen, beq_self_eq_true, Bool.true_and,
          List.all_eq_true] at hof
        simp only [bigNoNarrowCode, hpsLook, hpsLen, beq_self_eq_true, Bool.true_and,
          List.all_eq_true] at hnn
        have husesArg : ∀ i (hi : i < as.length) (hp : i < psSyn.length) (d : Nat),
            argUsesObjToData cx fid d as[i] (cx.varRep fid psSyn[i]) = true →
            usesObjToData P cert plan d = true := by
          intro i hi hp d hd
          apply huses d
          simp only [codeUsesObjToData, hpsLook, List.any_eq_true]
          exact ⟨(psSyn[i], as[i]), mem_zip_of_getElem_big psSyn as i hp hi, hd⟩
        have hvsOk : ValsOk cert dummyEnc ((cert.fn fid).join je.id) vs := by
          have hjEq : je.id = j := by
            have hjiId : ji.id = j := by simpa using List.find?_some hfindJi
            rw [← hidEq]; exact hjiId
          rw [hjEq]
          exact Fir.Proof.Shape.argsSound hEnvOk as ((cert.fn fid).join j) vs hArgsOk hargs
        have hJoinEq : (cert.fn fid).join je.id = je.params.map (cert.fn fid).var :=
          BigNatWholeProof.paramsOk_eq_map_b hParamsOk
        have hjiCore : ∀ r ∈ ji.paramReps, isBigCoreRep r = true := by
          intro r hr; rw [hpRepsEq] at hr
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
          obtain ⟨hfp, hcr⟩ := hpRF p hp
          unfold varBigRep; change isBigCoreRep (match fast.repOf ((cert.fn fid).var p) with | .nat _ => _ | _ => _) = true
          rw [hfp]
          cases hrr : repOf P cert feat ((cert.fn fid).var p) with
          | nat _ => by_cases hb : plan.isBigVar fid p = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
          | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => rw [hrr] at hcr; exact hcr
        obtain ⟨hcovArgs, hcovCaps⟩ := bScopeCovered_jmp hfindJi hSCov
        obtain ⟨capWs, hcapCur, hcapLen⟩ := evalCapArgs_of_all_bound hcovCaps
        have hArgPre : ∀ i (ha : i < as.length) (ht : i < ji.paramReps.length),
            BigArgSafe vm as[i] ji.paramReps[i] ∧
            (bps.stFinal.needBigNat = false → ∀ (hvi : i < vs.length), ValWithinLimit vs[i]) ∧
            (∀ (hvi : i < vs.length), BFwdTargetOk P cert plan fast bps.stFinal.needBigNat ji.paramReps[i] vs[i]) := by
          intro i ha ht
          have hiPsSyn : i < psSyn.length := by omega
          have hiJe : i < je.params.length := by rw [hpRepsEq, List.length_map] at ht; exact ht
          have hiVs : i < vs.length := by have := Fir.evalArgs_length ρ hargs; omega
          have hpaMem : (psSyn[i], as[i]) ∈ psSyn.zip as :=
            mem_zip_of_getElem_big psSyn as i hiPsSyn ha
          have hofI := hof (psSyn[i], as[i]) hpaMem
          simp only [Bool.and_eq_true] at hofI
          have hnnI := hnn (psSyn[i], as[i]) hpaMem
          have htEqSyn : ji.paramReps[i] = cx.varRep fid psSyn[i] := by
            have hget1 : (psSyn.map (cx.varRep fid))[i]? = some (ji.paramReps[i]'ht) :=
              hpsSynReps ▸ List.getElem?_eq_getElem ht
            have hget2 : (psSyn.map (cx.varRep fid))[i]? = some (cx.varRep fid psSyn[i]) := by
              rw [List.getElem?_map, List.getElem?_eq_getElem hiPsSyn]; rfl
            rw [hget1] at hget2; exact Option.some.inj hget2
          have htEqJe : ji.paramReps[i] = varBigRep P cert plan fid je.params[i] := by
            have hget1 : (je.params.map (varBigRep P cert plan fid))[i]? = some (ji.paramReps[i]'ht) :=
              hpRepsEq ▸ List.getElem?_eq_getElem ht
            have hget2 : (je.params.map (varBigRep P cert plan fid))[i]? = some (varBigRep P cert plan fid je.params[i]) := by
              rw [List.getElem?_map, List.getElem?_eq_getElem hiJe]; rfl
            rw [hget1] at hget2; exact Option.some.inj hget2
          have haEvI : as[i].eval ρ = some vs[i] :=
            evalArgs_getElem_big hargs i ha hiVs
          have hvOkI : ValOk cert dummyEnc ((cert.fn fid).var je.params[i]) vs[i] := by
            have hσLen : i < ((cert.fn fid).join je.id).length := by rw [hJoinEq, List.length_map]; exact hiJe
            have hv := valsOk_getElem hvsOk i hσLen hiVs
            have hσEq : ((cert.fn fid).join je.id)[i] = (cert.fn fid).var je.params[i] := by
              have h1 : (je.params.map (cert.fn fid).var)[i]? = some (((cert.fn fid).join je.id)[i]'hσLen) :=
                hJoinEq ▸ List.getElem?_eq_getElem hσLen
              have h2 : (je.params.map (cert.fn fid).var)[i]? = some ((cert.fn fid).var je.params[i]) := by
                rw [List.getElem?_map, List.getElem?_eq_getElem hiJe]; rfl
              rw [h1] at h2; exact Option.some.inj h2
            rw [hσEq] at hv; exact hv
          have hfpI := (hpRF je.params[i] (List.getElem_mem hiJe)).1
          have htForm : ji.paramReps[i] = .base (fast.repOf ((cert.fn fid).var je.params[i])) ∨
              (ji.paramReps[i] = .bigNat ∧ ∃ b, repOf P cert feat ((cert.fn fid).var je.params[i]) = .nat b) := by
            rw [htEqJe]; unfold varBigRep
            cases hr0 : (bigFast P cert).repOf ((cert.fn fid).var je.params[i]) with
            | nat b =>
              by_cases hb : plan.isBigVar fid je.params[i] = true
              · exact Or.inr ⟨by change (match (bigFast P cert).repOf ((cert.fn fid).var je.params[i]) with | .nat _ => if plan.isBigVar fid je.params[i] then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _; rw [hr0]; simp [hb], b, hfpI.symm.trans hr0⟩
              · exact Or.inl (by change (match (bigFast P cert).repOf ((cert.fn fid).var je.params[i]) with | .nat _ => if plan.isBigVar fid je.params[i] then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _; rw [hr0]; simp [hb])
            | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
              exact Or.inl (by change (match (bigFast P cert).repOf ((cert.fn fid).var je.params[i]) with | .nat _ => if plan.isBigVar fid je.params[i] then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _; rw [hr0])
          obtain ⟨hAS, hLm, hTok⟩ := arg_fwd_preconds_big bps dom hvmCore hvmDom hvmMatch hvmNotBig hvmValidData henv
            (hcovArgs as[i] (List.getElem_mem ha)) haEvI hvOkI hfpI
            (hjiCore ji.paramReps[i] (List.getElem_mem ht))
            (fun hbnF => hpNB hbnF ji.paramReps[i] (List.getElem_mem ht))
            htForm (htEqSyn.symm ▸ hnnI) (htEqSyn.symm ▸ hofI.1)
            (fun d hd => husesArg i ha hiPsSyn d (htEqSyn ▸ hd)) hnoBN
          exact ⟨hAS, fun hbnF _ => hLm hbnF, fun _ => hTok⟩
        have hlimVs : bps.stFinal.needBigNat = false → ∀ u ∈ vs, ValWithinLimit u := by
          intro hbnF u hu
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
          have ha : i < as.length := by have := Fir.evalArgs_length ρ hargs; omega
          have ht : i < ji.paramReps.length := by omega
          exact (hArgPre i ha ht).2.1 hbnF hi
        let bpsJ := bps.withFinalMeta s1.base.nextLocal s1.base.nextJp s1.base.lifted
        obtain ⟨_, dArgs, argWs, h1, ext1, evArgs, hbtvrsArgs, hnbArgs⟩ :=
          eval_tArgBigEs_fwd fc fw bpsJ hfok hvmCore harEq hjiCore henv hcovArgs
            (fun i ha ht => (hArgPre i ha ht).1) hmap (bStateLe_withFinalMeta bps hDemLe hFlLe) hargs hnoBN hlimVs
            (fun i ht hvi => (hArgPre i (by omega) ht).2.2 hvi)
        have hvsSucc : ∀ u ∈ vs, NoRawNatSuccVal P u := noRawNatSuccVal_of_args hnoSuccEnv hargs
        have hnbCall : bps.stFinal.needBigNat = false →
            noObjBNHeap h1 = true ∧ noObjBNVals capWs = true ∧ noObjBNVals argWs = true := fun hbnF =>
          ⟨(hnbArgs hbnF).1, noObjBNVals_of_evalCapArgs_big (hnoBN hbnF) hcapCur, (hnbArgs hbnF).2⟩
        have hCallRes : ∃ dFn wOut h2, Heap.Extends h1 h2 ∧
            EvalFnN world dFn (qualified ji.fnName) (capWs ++ argWs) h1 wOut h2 ∧
            BTVR P cert plan fast h2 retR v wOut ∧
            (bps.stFinal.needBigNat = false → noObjBNHeap h2 = true ∧ noObjBNVal wOut = true) ∧
            NoRawNatSuccVal P v := by
          by_cases hch : je.charged = true
          · simp only [hch, ↓reduceDIte] at heval
            cases k with
            | zero => cases heval
            | succ kPred =>
              exact hJComp (Nat.le_succ kPred) ext1 (fun _ => Nat.lt_succ_self kPred)
                hcapCur hbtvrsArgs hvsOk hvsSucc hnbCall heval
          · simp only [hch] at heval
            exact hJComp (Nat.le_refl k) ext1 (fun h => absurd h hch) hcapCur hbtvrsArgs hvsOk hvsSucc hnbCall heval
        obtain ⟨dFn, wOut, h2, ext2, evFn, hbtvrOut, hnbOut, hvSuccOut⟩ := hCallRes
        have evCaps : EvalArgsN world 0 [] locals ((ji.capVars.map Prod.fst).map fun nm => qualifyExprF F (vE nm)) h capWs h :=
          evalArgsN_of_evalCapArgs_big hcapCur
        have hcapMap : (ji.capVars.map fun (p : String × BigRep) => vE p.1).map (qualifyExprF F) =
            (ji.capVars.map Prod.fst).map fun nm => qualifyExprF F (vE nm) := by
          simp only [List.map_map]; rfl
        have evAllArgs : EvalArgsN world (max dArgs (dFn + 1)) [] locals
            ((ji.capVars.map (fun (p : String × BigRep) => vE p.1) ++ argEs).map (qualifyExprF F))
            h (capWs ++ argWs) h1 := by
          rw [List.map_append, hcapMap]
          exact evalArgsN_append_big (evCaps.mono (Nat.zero_le _)) (evArgs.mono (Nat.le_max_left _ _))
        refine ⟨max dArgs (dFn + 1), wOut, h2, ext1.trans ext2, ?_, hbtvrOut, hnbOut, hvSuccOut⟩
        simp only [callE, qualifyExprF, qualifyExpr, hqualJi, Option.map_some, Aiur.Generic.Expr.map]
        rw [map_qualifyExprF_fwd]
        exact .call (Nat.lt_of_lt_of_le (Nat.lt_succ_self dFn) (Nat.le_max_right _ _))
          evAllArgs (by simpa [instanceName, Instance.symbol] using evFn)
      · simp [hlenV] at heval
    · cases heval


set_option maxHeartbeats 400000 in
private theorem eval_tCodeBigE_case_arm
    (hCase : TCaseBigEContract) (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {k m : Nat}
    (ihM : ∀ m' < m, BCodeFwdMeas P cert sched lp plan enums world bps k m')
    (x : Var) (alts : List Alt) (dOpt : Option Code) :
    BCodeFwdMeasFor P cert sched lp plan enums world bps k m
      (scanFeatures P) (bigFast P cert)
      { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      (.case x alts dOpt) := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  change BCodeFwdMeasFor P cert sched lp plan enums world bps k m feat fast cx (.case x alts dOpt)
  intro J hmeas fid retR vm jenv jps nz offs loaded st st' e ρ locals h v
    hretEq hretRep hretCore hretNB hCodeOk hnf hcpNd hbigCode hnoSuccC hnoShJp hof hnn huses
    hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hjm hcode hDemLe hFlLe
    hlocVm hlocJ hlocOffs hlocLoaded hlocLocals hLifted hEnvOk hnoSuccEnv
    henv hSVals hSCov hjenv hnz hoffs hloaded hnoBN heval
  cases hCodeOk with
  | case hAltsOk hOptOk =>
    simp only [TypedBackward.codeParamsNodup, codeBigOk, codeNoRawNatSucc, codeNoShadowJp,
      bigOverflowFreeCode, bigNoNarrowCode, Bool.and_eq_true] at hcpNd hbigCode hnoSuccC hnoShJp hof hnn
    unfold tCodeBigE at hcode
    cases hlook : vm.lookup x with
    | none => simp only [hlook] at hcode; exact False.elim (bLift_err_elim hcode (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hlook] at hcode
      have hrxCore : isBigCoreRep rx = true := hvmCore x nx rx hlook
      rw [Fir.eval] at heval
      have hCaseCore :
          ∀ (scrutNm : String) (ld0 : LoadedMap) (s0 s1 s2 : BState)
            (altEs : List (CtorKey × Lower.Expr)) (dE : Option Lower.Expr) (ce : Lower.Expr)
            (loc0 : Environment F Nat) (wx : SourceValue F) (vx : Fir.Val),
            tAltsBigE cx fid retR vm jenv nz offs ld0 x rx alts s0 = .ok (altEs, s1) →
            tOptBigE cx fid retR vm jenv nz offs ld0 dOpt s1 = .ok (dE, s2) →
            tCaseBigE cx scrutNm rx retR altEs dE s2 = .ok (ce, st') →
            ρ.get? x = some vx →
            loc0.find? (·.1 == scrutNm) = some (scrutNm, wx) →
            BigNatWholeProof.BTVRScrut P cert plan fast h rx vx wx →
            AllLocalLt s0.base.nextLocal (vm.map fun p => p.2.1) →
            AllLocalLt s0.base.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
            AllLocalLt s0.base.nextLocal (offs.map fun p => p.2.1) →
            AllLocalLt s0.base.nextLocal (ld0.map fun p => p.2.1) →
            AllLocalLt s0.base.nextLocal (loc0.map Prod.fst) →
            BEnvRel P cert plan fast h vm ρ loc0 →
            BScopeValsOk P cert enums vm jenv loc0 →
            BScopeCovered sched.filterJpCaptures vm jenv loc0 (.case x alts dOpt) →
            BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J loc0 →
            OffsFwdRel ρ loc0 offs →
            BLoadedRel P cert plan fast h ρ vm loc0 ld0 →
            (bps.stFinal.needBigNat = false → NoObjBNEnv h loc0) →
            ∃ d w h', Heap.Extends h h' ∧
              EvalExprN world d [] loc0 (qualifyExprF F ce) h w h' ∧
              BTVR P cert plan fast h' retR v w ∧
              (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
              NoRawNatSuccVal P v := by
        intro scrutNm ld0 s0 s1 s2 altEs dE ce loc0 wx vx
          halts hdOpt hcase hρx hlocx hscrut
          hlocVm0 hlocJ0 hlocOffs0 hlocLd0 hlocLoc0 henv0 hSVals0 hSCov0 hjenv0 hoffs0 hld0 hnoBN0
        simp only [hρx] at heval
        cases hasCtor : vx.asCtor P.known with
        | none => simp [hasCtor] at heval
        | some ckfs =>
          rcases ckfs with ⟨ck, scrutFs⟩
          simp only [hasCtor] at heval
          have hleAlts := (BigNatWholeProof.tAltsBigE_spec hbigCode.1 halts).1
          have hleOpt := (BigNatWholeProof.tOptBigE_spec hbigCode.2 hdOpt).1
          have hleCase := (BigNatWholeProof.tCaseBigE_spec hcase).1
          have hs2Dem : DemandLe s2.base.demand bps.stFinal.base.demand := hleCase.base.demand.trans hDemLe
          have hs2Fl : BFlagsLe s2 bps.stFinal := hleCase.flags.trans hFlLe
          have hs1Dem : DemandLe s1.base.demand bps.stFinal.base.demand := hleOpt.base.demand.trans hs2Dem
          have hs1Fl : BFlagsLe s1 bps.stFinal := hleOpt.flags.trans hs2Fl
          have hlifS2 : ∀ g ∈ s2.base.lifted,
              isCleanNoU32 g.body = true ∧
              WorldProvidesFnWellFormed enums world (qualified g.name)
                (g.params.map fun (nm, ty) => (nm, bigTyToCore ty))
                (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
            fun g hg => hLifted g (hleCase.base.lifted ▸ hg)
          have hlifS1 : ∀ g ∈ s1.base.lifted,
              isCleanNoU32 g.body = true ∧
              WorldProvidesFnWellFormed enums world (qualified g.name)
                (g.params.map fun (nm, ty) => (nm, bigTyToCore ty))
                (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
            fun g hg => hlifS2 g (hleOpt.base.lifted g hg)
          obtain ⟨hSome, hNone⟩ := tAltsBigE_find_fwd (jps := jps) (ck := ck) hbigCode.1 halts
          have hRunCase : ∀ (selectedE : Lower.Expr)
              (hSel : (altEs.find? (·.1 == ck) = some (ck, selectedE)) ∨
                      (altEs.find? (·.1 == ck) = none ∧ dE = some selectedE))
              (hEvSel : ∀ h1, Heap.Extends h h1 → (bps.stFinal.needBigNat = false → h1 = h) →
                ∃ dBody wOut h', Heap.Extends h1 h' ∧
                  EvalExprN world dBody [] loc0 (qualifyExprF F selectedE) h1 wOut h' ∧
                  BTVR P cert plan fast h' retR v wOut ∧
                  (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal wOut = true) ∧
                  NoRawNatSuccVal P v),
              ∃ d wOut h', Heap.Extends h h' ∧
                EvalExprN world d [] loc0 (qualifyExprF F ce) h wOut h' ∧
                BTVR P cert plan fast h' retR v wOut ∧
                (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal wOut = true) ∧
                NoRawNatSuccVal P v := by
            intro selectedE hSel hEvSel
            have hvSuccOut : NoRawNatSuccVal P v :=
              let ⟨_, _, _, _, _, _, _, hs⟩ := hEvSel h (Heap.Extends.refl h) (fun _ => rfl)
              hs
            let bpsC := bps.withFinalMeta st'.base.nextLocal st'.base.nextJp st'.base.lifted
            obtain ⟨d0, w0, h0, ext0, ev0, hbt0, hnb0⟩ :=
              hCase fc fw bpsC dom hrxCore hlocx hscrut hasCtor hcase
                (bStateLe_withFinalMeta bps hDemLe hFlLe) hSel (fun extra h1 ext1 h1Eq hExtra => by
                obtain ⟨dBody, wOut, h', ext2, evB, hbtvrOut, hnbOut, _⟩ := hEvSel h1 ext1 h1Eq
                refine ⟨dBody, wOut, h', ext2, ?_, hbtvrOut, hnbOut⟩
                apply evalExprN_prepend_disjoint (fun p hp hmem => ?_) evB
                obtain ⟨idx, hidxGe, hpEq⟩ := hExtra p hp
                have hs0LeS2 : s0.base.nextLocal ≤ s2.base.nextLocal := (hleAlts.trans hleOpt).base.nextLocal
                exact (hlocLoc0.mono (Nat.le_trans hs0LeS2 hidxGe)).not_mem (Nat.le_refl _) (hpEq ▸ hmem))
            exact ⟨d0, w0, h0, ext0, ev0, hbt0, hnb0, hvSuccOut⟩
          cases hfind : altEs.find? (·.1 == ck) with
          | some p =>
            have hp1 : p.1 = ck := beq_iff_eq.mp (by simpa using List.find?_some hfind)
            have hfind' : altEs.find? (·.1 == ck) = some (ck, p.2) := by
              cases p; simp only at hp1; subst hp1; exact hfind
            obtain ⟨_, b, stA, stB, hbMem, hbSz, hbCode, hnlA, hlifB, hdemB, hflB, hbOk, hbNf, hbNd, hbBig, hbNR, hbNS, hbOf, hbNn, hbU, hevAlts⟩ :=
              hSome (ck, p.2) hfind'
            rw [hevAlts] at heval
            have hnzB : NzRel ρ (if (rx == .bigNat || rx.isFieldNat) && P.known.natSucc == some ck then
                if nz.contains x then nz else x :: nz else nz) := by
              by_cases hcond : ((rx == .bigNat || rx.isFieldNat) && P.known.natSucc == some ck) = true
              · simp only [hcond, ↓reduceIte]
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
                obtain ⟨hrxNat, hks⟩ := hcond
                have hpos : ∃ n, vx = .lit (.nat n) ∧ 0 < n := by
                  cases rx with
                  | bigNat =>
                    cases hscrut with
                    | bigNat _ =>
                      rename_i n0 _
                      cases n0 with
                      | zero =>
                        simp only [Fir.Val.asCtor] at hasCtor
                        cases hkz : P.known.natZero with
                        | none => simp [hkz] at hasCtor
                        | some kz =>
                          simp only [hkz] at hasCtor; cases hasCtor
                          have hnp := bigCoreProgram_natPinsDistinct dom.core
                          simp [TypedBackward.natPinsDistinct, hkz, hks] at hnp
                      | succ m0 => exact ⟨m0 + 1, rfl, Nat.succ_pos m0⟩
                  | base rb =>
                    cases rb with
                    | nat _ | w8 | w16 =>
                      cases hscrut
                      rename_i n0 _
                      cases n0 with
                      | zero =>
                        simp only [Fir.Val.asCtor] at hasCtor
                        cases hkz : P.known.natZero with
                        | none => simp [hkz] at hasCtor
                        | some kz =>
                          simp only [hkz] at hasCtor; cases hasCtor
                          have hnp := bigCoreProgram_natPinsDistinct dom.core
                          simp [TypedBackward.natPinsDistinct, hkz, hks] at hnp
                      | succ m0 => exact ⟨m0 + 1, rfl, Nat.succ_pos m0⟩
                    | irr | w32 | w64 | «enum» _ | data _ | obj =>
                      rcases hrxNat with h1 | h2
                      · simp at h1
                      · cases h2
                obtain ⟨n0, rfl, hn0Pos⟩ := hpos
                split
                · exact hnz
                · exact hnz.cons hρx hn0Pos
              · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hnz
            have hbMeas : b.size + Fir.jweight J < m := by rw [← hmeas]; simp [Code.size]; omega
            refine hRunCase p.2 (Or.inl hfind') (fun h1 ext1 h1Eq => ?_)
            exact ihM _ hbMeas b J rfl fid retR vm jenv jps _ offs ld0 stA stB p.2 ρ loc0 h1 v
              hretEq hretRep hretCore hretNB (hbOk hAltsOk) (hbNf (TypedBackward.codeNarrowFree_case hnf).1) (hbNd hcpNd.1) hbBig (hbNR hnoSuccC.1)
              (hbNS _ hnoShJp.1) (hbOf hof.1) (hbNn hnn.1)
              (fun d hd => huses d (by simp only [codeUsesObjToData, Bool.or_eq_true]; exact Or.inl (hbU d hd)))
              hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hjm hbCode (hdemB.trans hs1Dem) (hflB.trans hs1Fl)
              (hlocVm0.mono hnlA) (hlocJ0.mono hnlA) (hlocOffs0.mono hnlA)
              (hlocLd0.mono hnlA) (hlocLoc0.mono hnlA)
              (fun g hg => hlifS1 g (hlifB g hg))
              hEnvOk hnoSuccEnv (henv0.extend ext1) hSVals0 (bScopeCovered_case_alt hbMem hSCov0)
              (hjenv0.extend ext1) hnzB hoffs0 (hld0.extend ext1)
              (fun hbnF => h1Eq hbnF ▸ hnoBN0 hbnF) heval
          | none =>
            rw [hNone hfind] at heval
            cases dOpt with
            | none => cases heval
            | some dc =>
              obtain ⟨de, hcodeD, hdSome⟩ := tOptBigE_some_inv_big hdOpt
              cases hOptOk with
              | present hdcOk =>
                have hdcMeas : dc.size + Fir.jweight J < m := by rw [← hmeas]; simp [Code.size, Code.optSize]; omega
                refine hRunCase de (Or.inr ⟨hfind, hdSome⟩) (fun h1 ext1 h1Eq => ?_)
                exact ihM _ hdcMeas dc J rfl fid retR vm jenv jps nz offs ld0 s1 s2 de ρ loc0 h1 v
                  hretEq hretRep hretCore hretNB hdcOk
                  (by simpa only [TypedBackward.optNarrowFree] using (TypedBackward.codeNarrowFree_case hnf).2) hcpNd.2 hbigCode.2 hnoSuccC.2 hnoShJp.2
                  hof.2 hnn.2 (fun d hd => huses d (by simp only [codeUsesObjToData, optUsesObjToData, Bool.or_eq_true]; exact Or.inr hd))
                  hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hjm hcodeD hs2Dem hs2Fl
                  (hlocVm0.mono hleAlts.base.nextLocal) (hlocJ0.mono hleAlts.base.nextLocal)
                  (hlocOffs0.mono hleAlts.base.nextLocal) (hlocLd0.mono hleAlts.base.nextLocal)
                  (hlocLoc0.mono hleAlts.base.nextLocal) hlifS2
                  hEnvOk hnoSuccEnv (henv0.extend ext1) hSVals0 (bScopeCovered_case_dflt hSCov0)
                  (hjenv0.extend ext1) hnz hoffs0 (hld0.extend ext1)
                  (fun hbnF => h1Eq hbnF ▸ hnoBN0 hbnF) heval
      -- Dispatch `rx`: `.base (.data did)` with/without pointer load, or non-data.
      cases rx with
      | base rb =>
        cases rb with
        | data did =>
          by_cases hptr : fast.isPtrData did = true
          · have hptrCx : cx.isPtrData did = true := hptr
            simp only [hptrCx, ↓reduceIte] at hcode
            cases hll : TypedLower.lookupLoaded loaded x did with
            | some vxNm =>
              simp only [hll] at hcode
              obtain ⟨altEs, s1, halts, hcode⟩ := bBind_ok_inv hcode
              obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_ok_inv hcode
              obtain ⟨_, vxFir, nd0, _, _, hρx, hlocVx, hnd0⟩ :=
                hloaded x vxNm did (TypedBackward.lookupLoaded_eq_some hll)
              exact hCaseCore vxNm loaded st s1 s2 altEs dE e locals nd0 vxFir
                halts hdOpt hcase hρx hlocVx hnd0
                hlocVm hlocJ hlocOffs hlocLoaded hlocLocals henv hSVals hSCov hjenv hoffs hloaded hnoBN
            | none =>
              simp only [hll] at hcode
              obtain ⟨vxNm, s0, hvx, hcode⟩ := bBind_ok_inv hcode
              obtain ⟨rfl, rfl⟩ := bFreshLocal_ok_inv hvx (fun _ => rfl)
              obtain ⟨altEs, s1, halts, hcode⟩ := bBind_ok_inv hcode
              obtain ⟨dE, s2, hdOpt, hcode⟩ := bBind_ok_inv hcode
              obtain ⟨ce, s3, hcase, hret⟩ := bBind_ok_inv hcode
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
              obtain ⟨rfl, rfl⟩ := hret
              obtain ⟨vxFir, wNode, hρx, hnd0, evLoad, hnodeBN⟩ :=
                evalExprN_load_ptr_data_big_fwd (world := world) hlook hptr henv (bScopeCovered_case_scrut hSCov)
              have hfrVm0 : localName st.base.nextLocal ∉ vm.map fun p => p.2.1 := hlocVm.not_mem (Nat.le_refl _)
              have hfrJ0 : localName st.base.nextLocal ∉ jenv.flatMap fun je => je.capVars.map Prod.fst := hlocJ.not_mem (Nat.le_refl _)
              have hfrOffs0 : localName st.base.nextLocal ∉ offs.map fun p => p.2.1 := hlocOffs.not_mem (Nat.le_refl _)
              have hfrLd0 : localName st.base.nextLocal ∉ loaded.map fun p => p.2.1 := hlocLoaded.not_mem (Nat.le_refl _)
              have hlocLoc1 : AllLocalLt (st.base.nextLocal + 1) (((localName st.base.nextLocal, wNode) :: locals).map Prod.fst) := by
                intro s hs; rcases List.mem_cons.mp hs with rfl | htl
                · exact ⟨st.base.nextLocal, Nat.lt_succ_self _, rfl⟩
                · exact (hlocLocals.mono (Nat.le_succ _)) s htl
              have hnoBN1 : bps.stFinal.needBigNat = false → NoObjBNEnv h ((localName st.base.nextLocal, wNode) :: locals) :=
                fun hbnF => (hnoBN hbnF).cons_local (hnodeBN (hnoBN hbnF).1)
              obtain ⟨dC, wOut, h', ext', evCase, hbtvrOut, hnbOut, hvSuccOut⟩ :=
                hCaseCore (localName st.base.nextLocal)
                  ((x, (localName st.base.nextLocal, did)) :: loaded.filter (·.1 != x))
                  { st with base := { st.base with nextLocal := st.base.nextLocal + 1 } } s1 s2 altEs dE ce
                  ((localName st.base.nextLocal, wNode) :: locals) wNode vxFir
                  halts hdOpt hcase hρx (by simp) hnd0
                  (hlocVm.mono (Nat.le_succ _)) (hlocJ.mono (Nat.le_succ _))
                  (hlocOffs.mono (Nat.le_succ _))
                  (allLocalLt_loaded_insert_big hlocLoaded (Nat.lt_succ_self _) (Nat.le_succ _))
                  hlocLoc1
                  (henv.cons_unused hfrVm0) (bScopeValsOk_cons_unused hfrVm0 hfrJ0 hSVals)
                  (bScopeCovered_cons_unused hSCov) (hjenv.cons_unused hfrJ0)
                  (hoffs.cons_unused hfrOffs0) (hloaded.insert hlook hptr hρx hnd0 hfrLd0) hnoBN1
              refine ⟨dC, wOut, h', ext', ?_, hbtvrOut, hnbOut, hvSuccOut⟩
              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
              exact mkF_let_bind (by simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad.mono (Nat.zero_le _)) evCase
          · have hptrF : fast.isPtrData did = false := Bool.eq_false_iff.mpr hptr
            have hptrCx : cx.isPtrData did = false := hptrF
            simp only [hptrCx, Bool.false_eq_true, ↓reduceIte] at hcode
            obtain ⟨altEs, s1, halts, hcode⟩ := bBind_ok_inv hcode
            obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_ok_inv hcode
            obtain ⟨wx, hlocx⟩ := bScopeCovered_case_scrut hSCov nx (.base (.data did)) hlook
            obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx (.base (.data did)) wx hlook hlocx
            have hnd0 : BigNatWholeProof.BTVRDataNode P cert plan fast h did vxFir wx := by
              rcases BigNatWholeProof.BTVR_data_unbox hbtvrX with ⟨_, hnd⟩ | ⟨hpT, _⟩
              · exact hnd
              · rw [hptrF] at hpT; cases hpT
            exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
              halts hdOpt hcase hρx hlocx hnd0
              hlocVm hlocJ hlocOffs hlocLoaded hlocLocals henv hSVals hSCov hjenv hoffs hloaded hnoBN
        | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
          obtain ⟨altEs, s1, halts, hcode⟩ := bBind_ok_inv hcode
          obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_ok_inv hcode
          obtain ⟨wx, hlocx⟩ := bScopeCovered_case_scrut hSCov nx _ hlook
          obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx _ wx hlook hlocx
          exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
            halts hdOpt hcase hρx hlocx hbtvrX
            hlocVm hlocJ hlocOffs hlocLoaded hlocLocals henv hSVals hSCov hjenv hoffs hloaded hnoBN
      | bigNat =>
        obtain ⟨altEs, s1, halts, hcode⟩ := bBind_ok_inv hcode
        obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_ok_inv hcode
        obtain ⟨wx, hlocx⟩ := bScopeCovered_case_scrut hSCov nx .bigNat hlook
        obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx .bigNat wx hlook hlocx
        exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
          halts hdOpt hcase hρx hlocx hbtvrX
          hlocVm hlocJ hlocOffs hlocLoaded hlocLocals henv hSVals hSCov hjenv hoffs hloaded hnoBN


private theorem eval_tCodeBigE_ret_arm
    (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {k m : Nat}
    (a : Arg) :
    BCodeFwdMeasFor P cert sched lp plan enums world bps k m
      (scanFeatures P) (bigFast P cert)
      { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      (.ret a) := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  change BCodeFwdMeasFor P cert sched lp plan enums world bps k m feat fast cx (.ret a)
  have hfok := dom.fastOk
  intro J hmeas fid retR vm jenv jps nz offs loaded st st' e ρ locals h v
    hretEq hretRep hretCore hretNB hCodeOk hnf hcpNd hbigCode hnoSuccC hnoShJp hof hnn huses
    hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hjm hcode hDemLe hFlLe
    hlocVm hlocJ hlocOffs hlocLoaded hlocLocals hLifted hEnvOk hnoSuccEnv
    henv hSVals hSCov hjenv hnz hoffs hloaded hnoBN heval
  cases hCodeOk with
  | ret hArgOk =>
    unfold tCodeBigE at hcode
    rw [Fir.eval] at heval
    have haEv : a.eval ρ = some v := Fir.Proof.Shape.ofOption_ok heval
    have hvOk : ValOk cert dummyEnc (cert.fn fid).ret v := Fir.Proof.Shape.argSound hEnvOk hArgOk haEv
    simp only [bigOverflowFreeCode, Bool.and_eq_true] at hof
    simp only [bigNoNarrowCode] at hnn
    have hretForm : retR = .base (fast.repOf (cert.fn fid).ret) ∨
        (retR = .bigNat ∧ ∃ b, repOf P cert feat (cert.fn fid).ret = .nat b) := by
      rw [hretEq]; unfold retBigRep
      cases hr0 : (bigFast P cert).repOf (cert.fn fid).ret with
      | nat b =>
        by_cases hb : plan.isBigRet fid = true
        · exact Or.inr ⟨by change (match (bigFast P cert).repOf (cert.fn fid).ret with | .nat _ => if plan.isBigRet fid then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _; rw [hr0]; simp [hb], b, hretRep.symm.trans hr0⟩
        · exact Or.inl (by change (match (bigFast P cert).repOf (cert.fn fid).ret with | .nat _ => if plan.isBigRet fid then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _; rw [hr0]; simp [hb])
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
        exact Or.inl (by change (match (bigFast P cert).repOf (cert.fn fid).ret with | .nat _ => if plan.isBigRet fid then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _; rw [hr0])
    obtain ⟨hAS, hLm, hTok⟩ := arg_fwd_preconds_big bps dom hvmCore hvmDom hvmMatch hvmNotBig hvmValidData henv
      (bScopeCovered_ret hSCov) haEv hvOk hretRep hretCore hretNB hretForm hnn hof.1
      (fun d hd => huses d (by simpa [codeUsesObjToData] using hd)) hnoBN
    let bpsRet := bps.withFinalMeta st'.base.nextLocal st'.base.nextJp st'.base.lifted
    obtain ⟨_, d, w, h', ext', ev, hbtvr, hnbOut⟩ :=
      eval_tArgBigE_fwd fc fw bpsRet hfok henv (bScopeCovered_ret hSCov) hvmCore hretCore
        hAS hcode (bStateLe_withFinalMeta bps hDemLe hFlLe) haEv hnoBN hLm hTok
    exact ⟨d, w, h', ext', ev, hbtvr, hnbOut, noRawNatSuccVal_of_arg hnoSuccEnv haEv⟩


private theorem eval_tCodeBigE_tcall_arm
    (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    (hFunsLe : BStateLe bps.stFuns bps.stFinal)
    {k m : Nat}
    (hFunFwd : BFunFwdAt P cert sched lp plan world bps k)
    (g : FunId) (as : List Arg) :
    BCodeFwdMeasFor P cert sched lp plan enums world bps k m
      (scanFeatures P) (bigFast P cert)
      { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      (.tcall g as) := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  change BCodeFwdMeasFor P cert sched lp plan enums world bps k m feat fast cx (.tcall g as)
  have hchk := dom.checked
  have hfok := dom.fastOk
  intro J hmeas fid retR vm jenv jps nz offs loaded st st' e ρ locals h v
    hretEq hretRep hretCore hretNB hCodeOk hnf hcpNd hbigCode hnoSuccC hnoShJp hof hnn huses
    hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hjm hcode hDemLe hFlLe
    hlocVm hlocJ hlocOffs hlocLoaded hlocLocals hLifted hEnvOk hnoSuccEnv
    henv hSVals hSCov hjenv hnz hoffs hloaded hnoBN heval
  cases hCodeOk with
  | tcall hArgsOk hRetLe =>
    unfold tCodeBigE at hcode
    rw [Fir.eval] at heval
    cases hargs : Fir.evalArgs ρ as with
    | none => simp [hargs] at heval
    | some vs =>
      simp only [hargs] at heval
      cases hfunG : P.fun? g with
      | none => rw [Fir.evalCall, hfunG] at heval; cases heval
      | some gd =>
        simp only [cx, hfunG] at hcode
        by_cases hszG : g < P.size
        · have hlenV : vs.length = gd.params.length := by
            rw [Fir.evalCall, hfunG] at heval
            by_cases hl : vs.length = gd.params.length
            · exact hl
            · simp [hl] at heval
          have harEq : as.length = gd.params.length := by
            have := Fir.evalArgs_length ρ hargs; omega
          have har : (as.length == gd.params.length) = true := beq_iff_eq.mpr harEq
          simp only [hszG, ↓reduceIte, har] at hcode
          obtain ⟨argEs, s1, hmap, hco⟩ := bBind_ok_inv hcode
          have hleCo := (coerceBigE_spec hco).1
          have hs1Dem : DemandLe s1.base.demand bps.stFinal.base.demand := hleCo.base.demand.trans hDemLe
          have hs1Fl : BFlagsLe s1 bps.stFinal := hleCo.flags.trans hFlLe
          obtain ⟨hgParamsOk, _⟩ := hchk.funs g gd hfunG
          have hgParamsEq : (cert.fn g).params = (gd.params.map Prod.fst).map (cert.fn g).var :=
            BigNatWholeProof.paramsOk_eq_map_b hgParamsOk
          obtain ⟨_, _, hgParamInfo, hgRepRet, hgRetCoreBase, _⟩ :=
            BigNatWholeProof.bigCoreProgram_funInfo dom.core hfunG hszG
          have hgRetCore : isBigCoreRep (retBigRep P cert plan g) = true := by
            unfold retBigRep; change isBigCoreRep (match fast.repOf (cert.fn g).ret with | .nat _ => _ | _ => _) = true
            rw [hgRepRet]
            cases hrr : repOf P cert feat (cert.fn g).ret with
            | nat _ => by_cases hb : plan.isBigRet g = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
            | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => rw [hrr] at hgRetCoreBase; exact hgRetCoreBase
          have hgParamCore : ∀ r ∈ ((gd.params.map Prod.fst).map fun p => cx.varRep g p), isBigCoreRep r = true := by
            intro r hr; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
            obtain ⟨hfp, hcr⟩ := hgParamInfo p hp
            unfold BigCx.varRep; dsimp only [cx, TypedLower.TCx.funShapes]; rw [hfp]
            cases hrr : repOf P cert feat ((cert.fn g).var p) with
            | nat _ => by_cases hb : plan.isBigVar g p = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
            | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => rw [hrr] at hcr; exact hcr
          have hgMarks := (fun_reps_marked_of_bps bps hFunsLe dom.core hfunG hszG).1
          have hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs :=
            Fir.Proof.Shape.argsSound hEnvOk as (cert.fn g).params vs hArgsOk hargs
          simp only [bigOverflowFreeCode, cx, hfunG, har, Bool.true_and, Bool.and_eq_true, List.all_eq_true] at hof
          simp only [bigNoNarrowCode, cx, hfunG, har, Bool.true_and, Bool.and_eq_true, List.all_eq_true] at hnn
          have hArgPre : ∀ i (ha : i < as.length) (ht : i < ((gd.params.map Prod.fst).map fun p => cx.varRep g p).length),
              BigArgSafe vm as[i] (((gd.params.map Prod.fst).map fun p => cx.varRep g p)[i]) ∧
              (bps.stFinal.needBigNat = false → ∀ (hvi : i < vs.length), ValWithinLimit vs[i]) ∧
              (∀ (hvi : i < vs.length), BFwdTargetOk P cert plan fast bps.stFinal.needBigNat
                (((gd.params.map Prod.fst).map fun p => cx.varRep g p)[i]) vs[i]) := by
            intro i ha ht
            have hiGp : i < (gd.params.map Prod.fst).length := by simp at ht ⊢; exact ht
            have hiVs : i < vs.length := by omega
            let gp := (gd.params.map Prod.fst)[i]
            have hgaMem : (gp, as[i]) ∈ (gd.params.map Prod.fst).zip as :=
              mem_zip_of_getElem_big (gd.params.map Prod.fst) as i hiGp ha
            have hofI := hof.1 (gp, as[i]) hgaMem
            have hnnI := hnn.1 (gp, as[i]) hgaMem
            have htEqGp : ((gd.params.map Prod.fst).map fun p => cx.varRep g p)[i] = cx.varRep g gp := by
              simp [gp]
            have haEvI : as[i].eval ρ = some vs[i] := evalArgs_getElem_big hargs i ha hiVs
            have hvOkI : ValOk cert dummyEnc ((cert.fn g).var gp) vs[i] := by
              have hσLen : i < (cert.fn g).params.length := by rw [hgParamsEq, List.length_map]; exact hiGp
              have hv := valsOk_getElem hvsOk i hσLen hiVs
              have hσEq : (cert.fn g).params[i] = (cert.fn g).var gp := by
                have h1 : ((gd.params.map Prod.fst).map (cert.fn g).var)[i]? = some ((cert.fn g).params[i]'hσLen) :=
                  hgParamsEq ▸ List.getElem?_eq_getElem hσLen
                have h2 : ((gd.params.map Prod.fst).map (cert.fn g).var)[i]? = some ((cert.fn g).var gp) := by
                  rw [List.getElem?_map, List.getElem?_eq_getElem hiGp]; rfl
                rw [h1] at h2; exact Option.some.inj h2
              rw [hσEq] at hv; exact hv
            have hfpI := (hgParamInfo gp (List.getElem_mem hiGp)).1
            have hcxGpEq : cx.varRep g gp = varBigRep P cert plan g gp := rfl
            have htForm : varBigRep P cert plan g gp = .base (fast.repOf ((cert.fn g).var gp)) ∨
                (varBigRep P cert plan g gp = .bigNat ∧ ∃ b, repOf P cert feat ((cert.fn g).var gp) = .nat b) := by
              unfold varBigRep
              cases hr0 : (bigFast P cert).repOf ((cert.fn g).var gp) with
              | nat b =>
                by_cases hb : plan.isBigVar g gp = true
                · exact Or.inr ⟨by change (match (bigFast P cert).repOf ((cert.fn g).var gp) with | .nat _ => if plan.isBigVar g gp then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _; rw [hr0]; simp [hb], b, hfpI.symm.trans hr0⟩
                · exact Or.inl (by change (match (bigFast P cert).repOf ((cert.fn g).var gp) with | .nat _ => if plan.isBigVar g gp then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _; rw [hr0]; simp [hb])
              | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
                exact Or.inl (by change (match (bigFast P cert).repOf ((cert.fn g).var gp) with | .nat _ => if plan.isBigVar g gp then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _; rw [hr0])
            have husesI : ∀ d, argUsesObjToData cx fid d as[i] (varBigRep P cert plan g gp) = true →
                usesObjToData P cert plan d = true := by
              intro d hd; apply huses d
              simp only [codeUsesObjToData, cx, hfunG, Bool.or_eq_true, List.any_eq_true]
              exact Or.inl ⟨(gp, as[i]), hgaMem, hd⟩
            have hgpCore : isBigCoreRep (varBigRep P cert plan g gp) = true := by
              have hmemGp := hgParamCore _ (List.getElem_mem ht)
              rw [htEqGp] at hmemGp; exact hmemGp
            obtain ⟨hAS, hLm, hTok⟩ := arg_fwd_preconds_big bps dom hvmCore hvmDom hvmMatch hvmNotBig hvmValidData henv
              (bScopeCovered_tcall hSCov as[i] (List.getElem_mem ha)) haEvI hvOkI hfpI
              hgpCore (fun hbnF => (hgMarks hbnF).1 gp (List.getElem_mem hiGp))
              htForm hnnI hofI.1 husesI hnoBN
            exact ⟨(htEqGp.trans hcxGpEq).symm ▸ hAS, fun hbnF _ => hLm hbnF, fun _ => (htEqGp.trans hcxGpEq).symm ▸ hTok⟩
          have hlimVs : bps.stFinal.needBigNat = false → ∀ u ∈ vs, ValWithinLimit u := by
            intro hbnF u hu
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
            exact (hArgPre i (by omega) (by simp; omega)).2.1 hbnF hi
          let bpsS1 := bps.withFinalMeta s1.base.nextLocal s1.base.nextJp s1.base.lifted
          obtain ⟨_, dArgs, argWs, h1, ext1, evArgs, hbtvrsArgs, hnbArgs⟩ :=
            eval_tArgBigEs_fwd fc fw bpsS1 hfok hvmCore (by simp [harEq]) hgParamCore henv
              (bScopeCovered_tcall hSCov) (fun i ha ht => (hArgPre i ha ht).1)
              hmap (bStateLe_withFinalMeta bps hs1Dem hs1Fl) hargs hnoBN hlimVs
              (fun i ht hvi => (hArgPre i (by simp at ht; omega) ht).2.2 hvi)
          have hvsSucc : ∀ u ∈ vs, NoRawNatSuccVal P u := noRawNatSuccVal_of_args hnoSuccEnv hargs
          obtain ⟨dCall, wCall, h2, ext2, evCall, hbtvrCall, hnbCall, hgRetNB, hvSuccOut⟩ :=
            hFunFwd k (Nat.le_refl k) g gd hfunG hszG vs argWs h1 v hbtvrsArgs hvsOk hvsSucc hnbArgs heval
          have hvOk : ValOk cert dummyEnc (cert.fn fid).ret v :=
            Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hRetLe
              (Fir.Proof.Shape.checkSound P cert hchk g k vs v hszG hvsOk heval)
          have hgRetVD : ∀ d, retBigRep P cert plan g = .base (.data d) → fast.validDataArr.getD d false = true := by
            intro d hEq
            unfold retBigRep at hEq
            change (match fast.repOf (cert.fn g).ret with | .nat _ => _ | _ => _) = (.base (.data d) : BigRep) at hEq
            rw [hgRepRet] at hEq
            have hrD : repOf P cert feat (cert.fn g).ret = .data d := by
              cases hr0 : repOf P cert feat (cert.fn g).ret with
              | nat _ => rw [hr0] at hEq; by_cases hb : plan.isBigRet g = true <;> simp [hb] at hEq
              | data d0 => rw [hr0] at hEq; cases hEq; rfl
              | irr | w8 | w16 | w32 | w64 | «enum» _ | obj => rw [hr0] at hEq; cases hEq
            rw [fastRepEnvOk_validData hfok]; exact (validData_of_repOf_eq_data hrD).1
          have hlimV : bps.stFinal.needBigNat = false → ValWithinLimit v := fun hbnF =>
            btvr_valWithinLimit_of_noBN hfok
              (fun d D ci k fl fi sh hD hvd hci hfi hEq =>
                absurd (bps.hDatasMarkFinal d D ci k fl fi sh hD hvd hci hfi hEq) (by rw [hbnF]; decide))
              (hnbCall hbnF).1 hbtvrCall hgRetCore (hgRetNB hbnF) hgRetVD (hnbCall hbnF).2
          have hretForm : retR = .base (fast.repOf (cert.fn fid).ret) ∨
              (retR = .bigNat ∧ ∃ b, repOf P cert feat (cert.fn fid).ret = .nat b) := by
            rw [hretEq]; unfold retBigRep
            cases hr0 : (bigFast P cert).repOf (cert.fn fid).ret with
            | nat b =>
              by_cases hb : plan.isBigRet fid = true
              · exact Or.inr ⟨by change (match (bigFast P cert).repOf (cert.fn fid).ret with | .nat _ => if plan.isBigRet fid then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _; rw [hr0]; simp [hb], b, hretRep.symm.trans hr0⟩
              · exact Or.inl (by change (match (bigFast P cert).repOf (cert.fn fid).ret with | .nat _ => if plan.isBigRet fid then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _; rw [hr0]; simp [hb])
            | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
              exact Or.inl (by change (match (bigFast P cert).repOf (cert.fn fid).ret with | .nat _ => if plan.isBigRet fid then BigRep.bigNat else BigRep.base _ | _ => BigRep.base _) = _; rw [hr0])
          have htokRet : BFwdTargetOk P cert plan fast bps.stFinal.needBigNat retR v := by
            refine bFwdTargetOk_of_valOk_gen dom hvOk hretRep hretForm (fun d htd => ?_)
            have hsafeRet : isSafeCoerceBig (retBigRep P cert plan g) (.base (.data d)) = true := by
              have hnn2 : isSafeCoerceBig (retBigRep P cert plan g) retR = true := hnn.2
              rwa [htd] at hnn2
            cases hrG : retBigRep P cert plan g with
            | bigNat => rw [hrG] at hsafeRet; simp [isSafeCoerceBig] at hsafeRet
            | base rb =>
              cases rb with
              | data d' =>
                by_cases hdd : d' = d
                · subst hdd; rw [hrG] at hbtvrCall
                  exact Or.inr (bigValFitsData_of_btvr hfok bps.stFinal.needBigNat hbtvrCall)
                · rw [hrG] at hsafeRet; simp [isSafeCoerceBig, hdd] at hsafeRet
              | obj =>
                refine Or.inl ⟨huses d ?_, hlimV⟩
                have hcxRetG : ({ base := { P, cert, feat, sched }, bigPlan := plan, fast } : BigCx).retRep g = .base .obj := hrG
                simp only [codeUsesObjToData, cx, hfunG, Bool.or_eq_true]
                exact Or.inr (by simp [hcxRetG, htd])
              | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ =>
                rw [hrG] at hsafeRet; simp [isSafeCoerceBig] at hsafeRet
          have evCallExpr : EvalExprN world (max dArgs (dCall + 1)) [] locals
              (qualifyExprF F (callE (funName g) argEs)) h wCall h2 := by
            simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName,
              Option.map_some, Aiur.Generic.Expr.map]
            rw [map_qualifyExprF_fwd]
            exact .call (Nat.lt_of_lt_of_le (Nat.lt_succ_self dCall) (Nat.le_max_right _ _))
              (evArgs.mono (Nat.le_max_left _ _)) (by simpa [instanceName, Instance.symbol] using evCall)
          let bpsTc := bps.withFinalMeta st'.base.nextLocal st'.base.nextJp st'.base.lifted
          obtain ⟨dCo, wOut, h3, _, ext3, evCo, hbtvrOut, hnbOut⟩ :=
            eval_coerceBigE_fwd fc fw bpsTc hfok hco hgRetCore hretCore hnn.2
              (bStateLe_withFinalMeta bps hDemLe hFlLe) hnbCall hlimV htokRet
              evCallExpr hbtvrCall
          exact ⟨dCo, wOut, h3, (ext1.trans ext2).trans ext3, evCo, hbtvrOut, hnbOut, hvSuccOut⟩
        · simp only [hszG, ↓reduceIte] at hcode
          obtain ⟨_, _, htr, _⟩ := bBind_ok_inv hcode
          exact False.elim (bLift_err_elim htr (fun _ _ => rfl))


/-- **Clock-Indexed Constructive Forward Simulation of `BigNatLower.tCodeBigE`** across all 7 FIR
constructors (`.bind` with/without preload, recursive & non-recursive `.jp`, `.jmp`, `.case`
with/without pointer-data load, `.ret`, `.tcall`, `.trap`). -/
theorem eval_tCodeBigE_complete_of (hRhs : TRhsBigEContract) (hCase : TCaseBigEContract) (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    (hdataObj : BigDataObjOk P cert plan bps.stFinal.base.demand)
    (hFunsLe : BStateLe bps.stFuns bps.stFinal)
    {k : Nat}
    (ihK : ∀ k' < k, BCodeFwdAt P cert sched lp plan enums world bps k')
    (hFunFwd : BFunFwdAt P cert sched lp plan world bps k) :
    BCodeFwdAt P cert sched lp plan enums world bps k := by
  have byMeas : ∀ m, BCodeFwdMeas P cert sched lp plan enums world bps k m := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ihM =>
      intro c
      cases c with
      | bind x r kCont =>
        exact eval_tCodeBigE_bind_arm hRhs fc fw bps dom hdataObj hFunFwd ihM x r kCont
      | jp j ps isRec body kCont =>
        exact eval_tCodeBigE_jp_arm fw bps dom hdataObj ihK ihM j ps isRec body kCont
      | jmp j as =>
        exact eval_tCodeBigE_jmp_arm fc fw bps dom j as
      | case x alts dOpt =>
        exact eval_tCodeBigE_case_arm hCase fc fw bps dom ihM x alts dOpt
      | ret a =>
        exact eval_tCodeBigE_ret_arm fc fw bps dom a
      | tcall g as =>
        exact eval_tCodeBigE_tcall_arm fc fw bps dom hFunsLe hFunFwd g as
      | trap =>
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heval
        rw [Fir.eval] at heval; cases heval
  intro fid retR vm jenv jps nz offs loaded c st st' e ρ J locals h v
  exact byMeas (c.size + Fir.jweight J) c J rfl fid retR vm jenv jps nz offs loaded st st' e ρ locals h v


end


end IxCC.AiurBackend.BigNatForward
