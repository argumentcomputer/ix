import IxCCAiur.BigNatForward.SimPrim
import IxCCAiur.BigNatForward.SimRhs
import IxCCAiur.BigNatForward.SimCase
import IxCCAiur.BigNatForward.SimCode
import IxCCAiur.BigNatForward.SimEntry

/-! # `BigNatForward` Forward Simulation Shard: `Sim` -/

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


section JoinedSimTheorems

variable {F : Type} [Field F] [DecidableEq F]

theorem eval_tRhsBigE_noncall_complete (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {fid : FunId} {y : Var} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {h : Heap F} {r : Rhs} {v : Fir.Val}
    {e : Lower.Expr} {xOff? : Option (String × Nat)} {st st' : BState}
    (hallow : bigAllowedRhs P (bigFast P cert) r = true)
    (hnoSucc : (match r with | .ctor c _ => P.known.natSucc != some c.key | _ => true) = true)
    (hrepY : (bigFast P cert).repOf ((cert.fn fid).var y) = repOf P cert (scanFeatures P) ((cert.fn fid).var y))
    (hcoreY : isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn fid).var y)) = true)
    (hrhsOk : RhsOk P cert (cert.fn fid) r ((cert.fn fid).var y))
    (henvOk : EnvOk cert dummyEnc (cert.fn fid) ρ)
    (hnoSuccEnv : NoRawNatSuccEnv P ρ)
    (hvmCore : BVarMapBigCore vm)
    (hvmDom : BVarMapDom vm ρ)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid vm)
    (hvmNotBig : bps.stFinal.needBigNat = false → ∀ p ∈ vm, p.2.2 ≠ .bigNat)
    (hvmValidData : ∀ p ∈ vm, ∀ d, p.2.2 = .base (.data d) → (bigFast P cert).validDataArr.getD d false = true)
    (hfreshVm : TypedForward.NamesBelow (vm.map fun p => p.2.1) st.base.nextLocal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hnz : NzRel ρ nz)
    (hoffs : OffsFwdRel ρ locals offs)
    (hloaded : BLoadedRel P cert plan (bigFast P cert) h ρ vm locals loaded)
    (hcov : BRhsCovered vm locals r)
    (hof : bigOverflowFreeCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y r .trap) = true)
    (hnn : bigNoNarrowCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y r .trap) = true)
    (huses : ∀ d, codeUsesObjToData { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] d (.bind y r .trap) = true → usesObjToData P cert plan d = true)
    (hnoBN : bps.stFinal.needBigNat = false → NoObjBNEnv h locals)
    (hrhs : tRhsBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm nz offs loaded r (varBigRep P cert plan fid y) st = .ok ((e, xOff?), st'))
    (hBLe : BStateLe st' bps.stFinal)
    (heval : Fir.evalRhs P ρ r = .ok v) :
    BStateLe st st' ∧
    ValOk cert dummyEnc ((cert.fn fid).var y) v ∧
    NoRawNatSuccVal P v ∧
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' (varBigRep P cert plan fid y) v w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
      (∀ baseNm offD, xOff? = some (baseNm, offD) →
        ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
          locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) :=
  eval_tRhsBigE_noncall_complete_of (fun fc => eval_tPrimBigE_complete fc) fc fw bps dom
    hallow hnoSucc hrepY hcoreY hrhsOk henvOk hnoSuccEnv hvmCore hvmDom hvmMatch hvmNotBig
    hvmValidData hfreshVm henv hnz hoffs hloaded hcov hof hnn huses hnoBN hrhs hBLe heval

theorem eval_tRhsBigE_complete (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {k : Nat} (hFunFwd : BFunFwdAt P cert sched lp plan world bps k)
    {fid : FunId} {y : Var} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {h : Heap F} {r : Rhs} {v : Fir.Val}
    {e : Lower.Expr} {xOff? : Option (String × Nat)} {st st' : BState}
    (hallow : bigAllowedRhs P (bigFast P cert) r = true)
    (hnoSucc : (match r with | .ctor c _ => P.known.natSucc != some c.key | _ => true) = true)
    (hrepY : (bigFast P cert).repOf ((cert.fn fid).var y) = repOf P cert (scanFeatures P) ((cert.fn fid).var y))
    (hcoreY : isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn fid).var y)) = true)
    (hrhsOk : RhsOk P cert (cert.fn fid) r ((cert.fn fid).var y))
    (henvOk : EnvOk cert dummyEnc (cert.fn fid) ρ)
    (hnoSuccEnv : NoRawNatSuccEnv P ρ)
    (hvmCore : BVarMapBigCore vm)
    (hvmDom : BVarMapDom vm ρ)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid vm)
    (hvmNotBig : bps.stFinal.needBigNat = false → ∀ p ∈ vm, p.2.2 ≠ .bigNat)
    (hvmValidData : ∀ p ∈ vm, ∀ d, p.2.2 = .base (.data d) → (bigFast P cert).validDataArr.getD d false = true)
    (hfreshVm : TypedForward.NamesBelow (vm.map fun p => p.2.1) st.base.nextLocal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hnz : NzRel ρ nz)
    (hoffs : OffsFwdRel ρ locals offs)
    (hloaded : BLoadedRel P cert plan (bigFast P cert) h ρ vm locals loaded)
    (hcov : BRhsCovered vm locals r)
    (hof : bigOverflowFreeCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y r .trap) = true)
    (hnn : bigNoNarrowCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y r .trap) = true)
    (huses : ∀ d, codeUsesObjToData { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] d (.bind y r .trap) = true → usesObjToData P cert plan d = true)
    (hnoBN : bps.stFinal.needBigNat = false → NoObjBNEnv h locals)
    (hrhs : tRhsBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm nz offs loaded r (varBigRep P cert plan fid y) st = .ok ((e, xOff?), st'))
    (hBLe : BStateLe st' bps.stFinal)
    (hstep : ((∀ g as, r ≠ .call g as) ∧ Fir.evalRhs P ρ r = .ok v) ∨
             (∃ g as argVs k', r = .call g as ∧ k' ≤ k ∧ Fir.evalArgs ρ as = some argVs ∧
                Fir.evalCall P k' g argVs = .ok v)) :
    BStateLe st st' ∧
    ValOk cert dummyEnc ((cert.fn fid).var y) v ∧
    NoRawNatSuccVal P v ∧
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' (varBigRep P cert plan fid y) v w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
      (∀ baseNm offD, xOff? = some (baseNm, offD) →
        ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
          locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) :=
  eval_tRhsBigE_complete_of (fun fc => eval_tPrimBigE_complete fc) fc fw bps dom hFunFwd
    hallow hnoSucc hrepY hcoreY hrhsOk henvOk hnoSuccEnv hvmCore hvmDom hvmMatch hvmNotBig
    hvmValidData hfreshVm henv hnz hoffs hloaded hcov hof hnn huses hnoBN hrhs hBLe hstep

theorem eval_tCodeBigE_complete (fc : FieldCompatible64 F)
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
    BCodeFwdAt P cert sched lp plan enums world bps k :=
  eval_tCodeBigE_complete_of
    (by
      intro F _ _ fc P cert sched lp plan enums world fw bps dom k hFunFwd
        fid y vm ρ locals nz offs loaded h r v e xOff? st st' hallow hnoSucc
      exact eval_tRhsBigE_complete fc fw bps dom hFunFwd hallow (by cases r <;> exact hnoSucc))
    (fun fc => eval_tCaseBigE_complete fc)
    fc fw bps dom hdataObj hFunsLe ihK hFunFwd

end JoinedSimTheorems

section
variable {F : Type} [Field F] [DecidableEq F]

/-- Combined outer strong induction on FIR clock `k`: proves `BCodeFwdAt ... k` for every `k`. -/
theorem eval_tCodeBigE_all (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    (hdataObj : BigDataObjOk P cert plan bps.stFinal.base.demand)
    (hFunsLe : BStateLe bps.stFuns bps.stFinal) :
    ∀ k, BCodeFwdAt P cert sched lp plan enums world bps k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    exact eval_tCodeBigE_complete fc fw bps dom hdataObj hFunsLe ih
      (tFunFwd_of_tCodeFwd_big fc fw bps dom hdataObj hFunsLe ih)


/-- Whole-program `BFunFwdAt` for any `BigFwdProgramState`. -/
theorem typed_forward_sound_big_bps (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    (hdataObj : BigDataObjOk P cert plan bps.stFinal.base.demand)
    (hFunsLe : BStateLe bps.stFuns bps.stFinal) :
    ∀ k, BFunFwdAt P cert sched lp plan world bps k :=
  fun _k => tFunFwd_of_tCodeFwd_big fc fw bps dom hdataObj hFunsLe
    (fun k' _ => eval_tCodeBigE_all fc fw bps dom hdataObj hFunsLe k')


/-- **Depth-Bounded Whole-Program `BigNatLower` Forward Simulation (`EvalFnN`)**:
covers both standard non-empty `lowerProgramWithBigNat` and structured limb-entry
`lowerProgramWithBigNatPlanLimbEntry` (any `plan`, empty or non-empty!), with ZERO 56-bit bound
on `.bigNat` values! -/
theorem typed_forward_sound_big_N (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (dom : BigNatForwardDom P cert plan)
    (hActive : ∀ hstd, fw.lowered = .standard hstd → plan.isEmpty = false)
    {k : Nat} {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h : Heap F} {v : Fir.Val}
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h
      ((fd.params.map Prod.fst).map fun p => varBigRep P cert plan f p) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (hvsSucc : ∀ u ∈ vs, NoRawNatSuccVal P u)
    (hnoBN : lpHasObjBN lp = false → noObjBNHeap h = true ∧ noObjBNVals ws = true)
    (hcall : Fir.evalCall P k f vs = .ok v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalFnN world d (qualified (funName f)) ws h w h' ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep P cert plan f) v w := by
  have hBps : ∃ bps : BigFwdProgramState P cert sched lp plan,
      (bps.stFinal.needBigNat = false → lpHasObjBN lp = false) ∧
      BigDataObjOk P cert plan bps.stFinal.base.demand ∧
      BStateLe bps.stFuns bps.stFinal := by
    cases hlow : fw.lowered with
    | standard hstd =>
      obtain ⟨bps, _, _, _, _, hnoBNLp, hdataObj, hFunsLe, _⟩ :=
        bigFwdProgramState_of_standard hstd (hActive hstd hlow) dom.core
      exact ⟨bps, hnoBNLp, hdataObj, hFunsLe⟩
    | limbEntry hlimb =>
      obtain ⟨bps, _, _, _, _, hnoBNLp, hdataObj, hFunsLe, _⟩ :=
        bigFwdProgramState_of_limbEntry hlimb dom.core
      exact ⟨bps, hnoBNLp, hdataObj, hFunsLe⟩
  obtain ⟨bps, hnoBNLp, hdataObj, hFunsLe⟩ := hBps
  obtain ⟨d, w, h', ext', evN, hbtvr, _, _, _⟩ :=
    typed_forward_sound_big_bps fc fw bps dom hdataObj hFunsLe k k (Nat.le_refl k)
      f fd hfun hsz vs ws h v hbtvrs hvsOk hvsSucc (fun hF => hnoBN (hnoBNLp hF)) hcall
  exact ⟨d, w, h', ext', evN, hbtvr⟩


/-- **Whole-Program `BigNatLower` Forward Simulation (`EvalFn`)**:
any terminating `Fir.evalCall P k f vs = .ok v` on `BTVRs`-related arguments `vs, ws`
constructively produces `EvalFn world (qualified (funName f)) ws h w h'` with `Heap.Extends h h'`
and `BTVR P cert plan (bigFast P cert) h' (retBigRep P cert plan f) v w` — with ZERO 56-bit
bound on arbitrary-precision `.bigNat` values! -/
theorem typed_forward_sound_big (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (dom : BigNatForwardDom P cert plan)
    (hActive : ∀ hstd, fw.lowered = .standard hstd → plan.isEmpty = false)
    {k : Nat} {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h : Heap F} {v : Fir.Val}
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h
      ((fd.params.map Prod.fst).map fun p => varBigRep P cert plan f p) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (hvsSucc : ∀ u ∈ vs, NoRawNatSuccVal P u)
    (hnoBN : lpHasObjBN lp = false → noObjBNHeap h = true ∧ noObjBNVals ws = true)
    (hcall : Fir.evalCall P k f vs = .ok v) :
    ∃ w h', Heap.Extends h h' ∧
      EvalFn world (qualified (funName f)) ws h w h' ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep P cert plan f) v w := by
  obtain ⟨_, w, h', ext', evN, hbtvr⟩ :=
    typed_forward_sound_big_N fc fw dom hActive hfun hsz hbtvrs hvsOk hvsSucc hnoBN hcall
  exact ⟨w, h', ext', evN.toEvalFn, hbtvr⟩


/-- **Standard `< 2^56` Entrypoint Forward Simulation (`Prog::main<i>` via `tEntryBigE`)**:
given any terminating `Fir.run P k f (ns.map (.lit ∘ .nat)) = .ok v` for `< 2^56` `Nat`
arguments `ns` on an exported function `P.exports[i]? = some f` lowered by non-empty
`lowerProgramWithBigNat`, constructively produces `EvalFn` of `Prog::main<i>` on raw `Field`
inputs `ns.map (.field ∘ Nat.cast)` returning `w` with `BTVR` at `retBigRep P cert plan f`
(including arbitrary-precision `.bigNat` return values!), exact `exportReps[i]?`, and exact
`exportIsBigNat[i]?`. -/
theorem typed_entry_forward_sound_big (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (dom : BigNatForwardDom P cert plan)
    (hstd : lowerProgramWithBigNat P cert sched = .ok (lp, plan))
    (hne : plan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P cert = true)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {ns : List Nat} {k : Nat} {v : Fir.Val}
    (hns : ∀ n ∈ ns, n < natLimit)
    (hrun : Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v) :
    ∃ d w h',
      lp.exportReps[i]? = some (retBigRep P cert plan f).toBaseRep ∧
      lp.exportIsBigNat[i]? = some (retBigRep P cert plan f == .bigNat) ∧
      EvalFnN world d (qualified (entryName i)) (ns.map fun (n : Nat) => .field (n : F)) [] w h' ∧
      EvalFn world (qualified (entryName i)) (ns.map fun (n : Nat) => .field (n : F)) [] w h' ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep P cert plan f) v w := by
  obtain ⟨bps, entries, hEntFns, hExpReps, hExpBN, hnoBNLp, hdataObj, hFunsLe, hEntries⟩ :=
    bigFwdProgramState_of_standard hstd hne dom.core
  have hchk := dom.checked
  have hiLt : i < P.exports.length := (List.getElem?_eq_some_iff.mp hexp).1
  have hget : P.exports[i] = f := (List.getElem?_eq_some_iff.mp hexp).2
  have hzipGet : ((List.range P.exports.length).zip P.exports)[i]? = some (i, f) :=
    List.getElem?_eq_some_iff.mpr ⟨by simp [hiLt], by simp [hget]⟩
  obtain ⟨⟨ef, retBase⟩, s0, s2, hentGet, hentE, _, hle2Final⟩ :=
    getElem?_mapM_stateT_B_fwd (fun _ _ _ _ _ he => (tEntryBigE_spec he).1) hEntries i (i, f) hzipGet
  obtain ⟨_, fd, st1, argEs, hfun, hsz, rfl, _, hchk56, hmap, hefEq⟩ := tEntryBigE_spec hentE
  have hrepGet : lp.exportReps[i]? = some (retBigRep P cert plan f).toBaseRep := by
    rw [hExpReps, List.getElem?_map, hentGet]; rfl
  have hbnGet : lp.exportIsBigNat[i]? = some (retBigRep P cert plan f == .bigNat) := by
    rw [hExpBN, List.getElem?_map, hexp]; rfl
  have hdem2 : DemandLe s2.base.demand bps.stFinal.base.demand := hle2Final.base.demand
  have hfl2 : BFlagsLe s2 bps.stFinal := hle2Final.flags
  have hchk56Final : fd.params.length > 0 → bps.stFinal.base.demand.needCheckU56 = true := by
    intro hpos
    obtain ⟨hmapLe, _, _⟩ := mem_mapM_stateT_B_fwd (fun _ _ _ _ _ hco => (coerceBigE_spec hco).1) hmap
    exact hdem2.needCheckU56 (hmapLe.base.demand.needCheckU56 (hchk56 hpos))
  have hmemEf : ef ∈ lp.program.functions := by
    rw [bps.hFuncs]
    apply List.mem_append_left
    apply List.mem_append_left
    rw [hEntFns]
    exact List.mem_map.mpr ⟨(ef, _), List.mem_of_getElem? hentGet, rfl⟩
  have hprovEnt := fw.providesFn ef hmemEf
  rw [hefEq] at hprovEnt
  obtain ⟨_, _, hparamInfo, _, _, _⟩ := BigNatWholeProof.bigCoreProgram_funInfo dom.core hfun hsz
  obtain ⟨hpsOk, _⟩ := hchk.funs f fd hfun
  have hparamsEq : (cert.fn f).params = (fd.params.map Prod.fst).map (cert.fn f).var :=
    BigNatWholeProof.paramsOk_eq_map_b hpsOk
  have hcall : Fir.evalCall P k f (ns.map fun n => .lit (.nat n)) = .ok v := by
    simpa [Fir.run_eq] using hrun
  have hnsLen : ns.length = fd.params.length := by
    cases k with
    | zero =>
      rw [Fir.evalCall_of P 0 hfun] at hcall
      unfold Fir.callFun at hcall
      split at hcall <;> simp [Sem.later] at hcall
    | succ k' =>
      rw [Fir.evalCall_of P (k' + 1) hfun] at hcall
      unfold Fir.callFun at hcall
      split at hcall
      · rename_i hlen; simpa using hlen
      · cases hcall
  set pVars := fd.params.map Prod.fst
  have hlenPV : pVars.length = fd.params.length := by simp [pVars]
  have hitemsMap :
      (((List.range fd.params.length).zip pVars).map fun (j, pv) => (j, varBigRep P cert plan f pv)) =
      (List.range fd.params.length).zip (pVars.map fun pv => varBigRep P cert plan f pv) := by
    have hzm : ∀ {α β γ : Type} (l1 : List α) (l2 : List β) (g : β → γ),
        (l1.zip l2).map (fun (a, b) => (a, g b)) = l1.zip (l2.map g) := by
      intro _ _ _ l1; induction l1 with
      | nil => intro _ _; rfl
      | cons _ tl ih => intro l2 g; cases l2 with | nil => rfl | cons _ tl2 => simp [ih]
    exact hzm _ _ _
  have hmap' : ((((List.range fd.params.length).zip pVars).map fun (j, pv) => (j, varBigRep P cert plan f pv)).mapM (m := BLowerM)
      fun (j, pr) =>
        coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
          (.base (.nat natLimit)) pr
          (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) st1 = .ok (argEs, s2) := by
    rw [hitemsMap]; exact hmap
  have hchk56Items : ((List.range fd.params.length).zip pVars) ≠ [] → bps.stFinal.base.demand.needCheckU56 = true := by
    intro hneZ; apply hchk56Final
    cases hlen0 : fd.params.length with
    | zero => simp [hlen0] at hneZ
    | succ _ => omega
  have hallItems : ∀ p ∈ (List.range fd.params.length).zip pVars,
      (Shape.natLt natLimit).le ((cert.fn f).var p.2) = true ∧
      (bigFast P cert).repOf ((cert.fn f).var p.2) = repOf P cert (scanFeatures P) ((cert.fn f).var p.2) ∧
      isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn f).var p.2)) = true := by
    intro p hp
    have hpMem : p.2 ∈ pVars := (List.of_mem_zip hp).2
    exact ⟨BigNatWholeProof.exportParam_le_of_exportParamsOk hexpOk hexp hfun p.2 hpMem,
      (hparamInfo p.2 hpMem).1, (hparamInfo p.2 hpMem).2⟩
  set fieldArgs : List (SourceValue F) := ns.map fun (n : Nat) => .field (n : F)
  set entLocals : Environment F Nat := ((List.range fd.params.length).map entryParamName).zip fieldArgs
  have hlocsF2 : List.Forall₂ (fun (p : Nat × Var) (n : Nat) =>
      entLocals.find? (·.1 == entryParamName p.1) = some (entryParamName p.1, .field (n : F)))
      ((List.range fd.params.length).zip pVars) ns := by
    have hndEnt : ((List.range fd.params.length).map entryParamName).Nodup :=
      List.Nodup.map (fun _ _ heq => entryParamName_inj heq) List.nodup_range
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlenPV, hnsLen], fun idx hi1 hi2 => ?_⟩
    have hiFd : idx < fd.params.length := by simp [hlenPV] at hi1; exact hi1
    simp only [List.get_eq_getElem, List.getElem_zip, List.getElem_range]
    apply TypedBackward.find?_zip_of_nodup hndEnt
    have hidxZip : idx < entLocals.length := by simp [entLocals, fieldArgs, hnsLen, hiFd]
    have hmemZip : entLocals[idx] ∈ entLocals := List.getElem_mem hidxZip
    simpa [entLocals, fieldArgs, List.getElem_zip] using hmemZip
  obtain ⟨dArgs, ws, hm, _, evArgs, hbtvrs, hnbArgs⟩ :=
    eval_tEntryBig_args_fwd fc fw bps dom (h := []) (by simp [hlenPV, hnsLen]) hchk56Items hallItems hns hlocsF2
      hmap' hdem2 hfl2 (fun _ => rfl)
  have hmapSnd : ((List.range fd.params.length).zip pVars).map Prod.snd = pVars :=
    List.map_snd_zip (by simp [hlenPV])
  have hbtvrs' : BTVRs P cert plan (bigFast P cert) hm
      (pVars.map fun pv => varBigRep P cert plan f pv) (ns.map fun n => .lit (.nat n)) ws := by
    have hmapR : (((List.range fd.params.length).zip pVars).map fun p => varBigRep P cert plan f p.2) =
        pVars.map fun pv => varBigRep P cert plan f pv := by
      have : (((List.range fd.params.length).zip pVars).map fun p => varBigRep P cert plan f p.2) =
          (((List.range fd.params.length).zip pVars).map Prod.snd).map (varBigRep P cert plan f) := by
        rw [List.map_map]; rfl
      rw [this, hmapSnd]
    rwa [← hmapR]
  have hvsOk : ValsOk cert dummyEnc (cert.fn f).params (ns.map fun n => .lit (.nat n)) := by
    rw [hparamsEq]
    have hgo : ∀ (ps : List Var) (ms : List Nat),
        ps.length = ms.length →
        (∀ p ∈ ps, (Shape.natLt natLimit).le ((cert.fn f).var p) = true) →
        (∀ m ∈ ms, m < natLimit) →
        ValsOk cert dummyEnc (ps.map (cert.fn f).var) (ms.map fun n => .lit (.nat n)) := by
      intro ps; induction ps with
      | nil => intro ms hl _ _; cases ms with | nil => exact .nil | cons _ _ => cases hl
      | cons p pt ih =>
        intro ms hl hle hm; cases ms with
        | nil => cases hl
        | cons m mt =>
          exact .cons
            (Fir.Proof.Shape.leSound dummyEnc cert _ _ _ (hle p List.mem_cons_self) (.natLt (hm m List.mem_cons_self)))
            (ih mt (Nat.succ.inj hl) (fun q hq => hle q (List.mem_cons_of_mem _ hq))
              (fun k hk => hm k (List.mem_cons_of_mem _ hk)))
    exact hgo pVars ns (by simp [pVars, hnsLen])
      (BigNatWholeProof.exportParam_le_of_exportParamsOk hexpOk hexp hfun) hns
  have hvsSucc : ∀ u ∈ (ns.map fun n => Fir.Val.lit (.nat n)), NoRawNatSuccVal P u := by
    intro u hu; obtain ⟨n, _, rfl⟩ := List.mem_map.mp hu; simp [NoRawNatSuccVal]
  obtain ⟨dFun, wOut, h', _, evFun, hbtvrOut, _, _, _⟩ :=
    typed_forward_sound_big_bps fc fw bps dom hdataObj hFunsLe k k (Nat.le_refl k)
      f fd hfun hsz (ns.map fun n => .lit (.nat n)) ws hm v hbtvrs' hvsOk hvsSucc hnbArgs hcall
  have hfieldTys : fieldArgs.map Value.type =
      (((List.range fd.params.length).map fun j => (entryParamName j, (.field : Lower.Ty))).map
        fun (nm, ty) => (nm, bigTyToCore ty)).map Prod.snd := by
    simp only [fieldArgs, List.map_map, Function.comp_def, Value.type, bigTyToCore,
      List.map_const', List.length_range, hnsLen]
  have hfieldWf : (fieldArgs.map (Generic.wellFormed enums)).all id = true := by
    simp [fieldArgs, Generic.wellFormed]
  have hprepEnt := hprovEnt fieldArgs hfieldTys hfieldWf
  have hentFst : ((((List.range fd.params.length).map fun j => (entryParamName j, (.field : Lower.Ty))).map
      fun (nm, ty) => (nm, bigTyToCore ty)).map Prod.fst) =
      (List.range fd.params.length).map entryParamName := by
    simp [List.map_map, Function.comp_def]
  rw [hentFst] at hprepEnt
  have evEntryN : EvalFnN world (max dArgs (dFun + 1)) (qualified (entryName i)) fieldArgs [] wOut h' := by
    refine .intro hprepEnt ?_
    simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName, Option.map_some,
      Aiur.Generic.Expr.map]
    rw [map_qualifyExprF_fwd]
    exact .call (Nat.lt_of_lt_of_le (Nat.lt_succ_self dFun) (Nat.le_max_right _ _))
      (evArgs.mono (Nat.le_max_left _ _)) (by simpa [instanceName, Instance.symbol] using evFun)
  exact ⟨max dArgs (dFun + 1), wOut, h', hrepGet, hbnGet, evEntryN, evEntryN.toEvalFn, hbtvrOut⟩


/-- **Structured Arbitrary-Precision Limb Entrypoint Forward Simulation (`Prog::main<i>` via `tEntryBigLimbE`)**:
works for ANY `plan` (empty or non-empty!) lowered by `lowerProgramWithBigNatPlanLimbEntry`:
accepts arbitrary-precision `Lists::List<UInt64::U64>` inputs (`RepLimbs h n w`) for `.bigNat`
parameters — **handling `n ≥ 2^56` (and `n ≥ 2^64`, `n ≥ 2^256`, ...) with ZERO 56-bit trap** —
and constructively produces `EvalFn world (qualified (entryName i)) entryWs h w h'` with
`Heap.Extends h h'`, exact `exportReps[i]?`, exact `exportIsBigNat[i]? = some (retBigRep == .bigNat)`,
and `BTVR P cert plan (bigFast P cert) h' (retBigRep P cert plan f) v w`! -/
theorem typed_entry_limb_forward_sound_big (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (dom : BigNatForwardDom P cert plan)
    (hlimb : lowerProgramWithBigNatPlanLimbEntry P cert plan sched = .ok (lp, plan))
    {i : Nat} {f : FunId} {fd : Fun}
    (hexp : P.exports[i]? = some f) (hfun : P.fun? f = some fd)
    {ns : List Nat} {entryWs : List (SourceValue F)} {h : Heap F} {k : Nat} {v : Fir.Val}
    (hargs : BigLimbEntryArgs h ((fd.params.map Prod.fst).map fun p => varBigRep P cert plan f p) ns entryWs)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params (ns.map fun n => .lit (.nat n)))
    (hFieldParamsOk : ∀ p ∈ fd.params.map Prod.fst,
      varBigRep P cert plan f p ≠ .bigNat →
      varBigRep P cert plan f p ≠ .base .w64 →
      varBigRep P cert plan f p ≠ .base .w32 →
      (Shape.natLt natLimit).le ((cert.fn f).var p) = true)
    (hnoBN : lpHasObjBN lp = false → noObjBNHeap h = true)
    (hrun : Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v) :
    ∃ d w h', Heap.Extends h h' ∧
      lp.exportReps[i]? = some (retBigRep P cert plan f).toBaseRep ∧
      lp.exportIsBigNat[i]? = some (retBigRep P cert plan f == .bigNat) ∧
      EvalFnN world d (qualified (entryName i)) entryWs h w h' ∧
      EvalFn world (qualified (entryName i)) entryWs h w h' ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep P cert plan f) v w := by
  obtain ⟨bps, entries, hEntFns, hExpReps, hExpBN, hnoBNLp, hdataObj, hFunsLe, hEntries⟩ :=
    bigFwdProgramState_of_limbEntry hlimb dom.core
  have hiLt : i < P.exports.length := (List.getElem?_eq_some_iff.mp hexp).1
  have hget : P.exports[i] = f := (List.getElem?_eq_some_iff.mp hexp).2
  have hzipGet : ((List.range P.exports.length).zip P.exports)[i]? = some (i, f) :=
    List.getElem?_eq_some_iff.mpr ⟨by simp [hiLt], by simp [hget]⟩
  obtain ⟨⟨ef, retR⟩, s0, s2, hentGet, hentE, _, hle2Final⟩ :=
    getElem?_mapM_stateT_B_fwd (fun _ _ _ _ _ he => bStateLe_tEntryBigLimbE he) hEntries i (i, f) hzipGet
  obtain ⟨fd', st1, paramPairs, hfun', hsz, rfl, hmap, hefEq⟩ := tEntryBigLimbE_spec hentE
  have hfdEq : fd' = fd := Option.some.inj (hfun'.symm.trans hfun)
  subst fd'
  have hrepGet : lp.exportReps[i]? = some (retBigRep P cert plan f).toBaseRep := by
    rw [hExpReps, List.getElem?_map, hentGet]; rfl
  have hbnGet : lp.exportIsBigNat[i]? = some (retBigRep P cert plan f == .bigNat) := by
    rw [hExpBN, List.getElem?_map, hexp]; rfl
  have hdem2 : DemandLe s2.base.demand bps.stFinal.base.demand := hle2Final.base.demand
  have hfl2 : BFlagsLe s2 bps.stFinal := hle2Final.flags
  have hmemEf : ef ∈ lp.program.functions := by
    rw [bps.hFuncs]
    apply List.mem_append_left
    apply List.mem_append_left
    rw [hEntFns]
    exact List.mem_map.mpr ⟨(ef, _), List.mem_of_getElem? hentGet, rfl⟩
  have hprovEnt := fw.providesFn ef hmemEf
  rw [hefEq] at hprovEnt
  obtain ⟨_, _, hparamInfo, _, _, _⟩ := BigNatWholeProof.bigCoreProgram_funInfo dom.core hfun hsz
  have hcall : Fir.evalCall P k f (ns.map fun n => .lit (.nat n)) = .ok v := by
    simpa [Fir.run_eq] using hrun
  set pVars := fd.params.map Prod.fst
  have hlenPV : pVars.length = fd.params.length := by simp [pVars]
  have hlenNsWs := hargs.length_eq
  have hlenEw : entryWs.length = fd.params.length := by
    have h1 := hlenNsWs.1; have h2 := hlenNsWs.2; simp at h1; omega
  have hitemsMap :
      (((List.range fd.params.length).zip pVars).map fun (j, pv) => (j, varBigRep P cert plan f pv)) =
      (List.range fd.params.length).zip (pVars.map fun pv => varBigRep P cert plan f pv) := by
    have hzm : ∀ {α β γ : Type} (l1 : List α) (l2 : List β) (g : β → γ),
        (l1.zip l2).map (fun (a, b) => (a, g b)) = l1.zip (l2.map g) := by
      intro _ _ _ l1; induction l1 with
      | nil => intro _ _; rfl
      | cons _ tl ih => intro l2 g; cases l2 with | nil => rfl | cons _ tl2 => simp [ih]
    exact hzm _ _ _
  have hmap' : ((((List.range fd.params.length).zip pVars).map fun (j, pv) => (j, varBigRep P cert plan f pv)).mapM (m := BLowerM)
      (tEntryBigLimbStepPub { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert })) st1 =
      .ok (paramPairs, s2) := by
    rw [hitemsMap]; exact hmap
  have hmapSnd : ((List.range fd.params.length).zip pVars).map Prod.snd = pVars :=
    List.map_snd_zip (by simp [hlenPV])
  have hmapRepsEq : (((List.range fd.params.length).zip pVars).map fun p => varBigRep P cert plan f p.2) =
      pVars.map fun pv => varBigRep P cert plan f pv := by
    have : (((List.range fd.params.length).zip pVars).map fun p => varBigRep P cert plan f p.2) =
        (((List.range fd.params.length).zip pVars).map Prod.snd).map (varBigRep P cert plan f) := by
      rw [List.map_map]; rfl
    rw [this, hmapSnd]
  set entLocals : Environment F Nat := ((List.range fd.params.length).map entryParamName).zip entryWs
  have hlocsF2 : List.Forall₂ (fun (p : Nat × Var) (w : SourceValue F) =>
      entLocals.find? (·.1 == entryParamName p.1) = some (entryParamName p.1, w))
      ((List.range fd.params.length).zip pVars) entryWs := by
    have hndEnt : ((List.range fd.params.length).map entryParamName).Nodup :=
      List.Nodup.map (fun _ _ heq => entryParamName_inj heq) List.nodup_range
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlenPV, hlenEw], fun idx hi1 hi2 => ?_⟩
    have hiFd : idx < fd.params.length := by simp [hlenPV] at hi1; exact hi1
    simp only [List.get_eq_getElem, List.getElem_zip, List.getElem_range]
    apply TypedBackward.find?_zip_of_nodup hndEnt
    have hidxZip : idx < entLocals.length := by simp [entLocals, hlenEw, hiFd]
    have hmemZip : entLocals[idx] ∈ entLocals := List.getElem_mem hidxZip
    simpa [entLocals, List.getElem_zip] using hmemZip
  have hallItems : ∀ p ∈ (List.range fd.params.length).zip pVars,
      (bigFast P cert).repOf ((cert.fn f).var p.2) = repOf P cert (scanFeatures P) ((cert.fn f).var p.2) ∧
      isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn f).var p.2)) = true ∧
      (varBigRep P cert plan f p.2 ≠ .bigNat →
       varBigRep P cert plan f p.2 ≠ .base .w64 →
       varBigRep P cert plan f p.2 ≠ .base .w32 →
       (Shape.natLt natLimit).le ((cert.fn f).var p.2) = true) := by
    intro p hp
    have hpMem : p.2 ∈ pVars := (List.of_mem_zip hp).2
    exact ⟨(hparamInfo p.2 hpMem).1, (hparamInfo p.2 hpMem).2, hFieldParamsOk p.2 hpMem⟩
  obtain ⟨hppFst, htyEw, hwfEw, dArgs, ws, hm, ext1, evArgs, hbtvrs, hnbArgs⟩ :=
    eval_tEntryBigLimb_args_fwd fc fw bps dom hdataObj (hmapRepsEq.symm ▸ hargs) hallItems hlocsF2 hmap' hdem2 hfl2
      (fun hF => hnoBN (hnoBNLp hF))
  have hbtvrs' : BTVRs P cert plan (bigFast P cert) hm
      (pVars.map fun pv => varBigRep P cert plan f pv) (ns.map fun n => .lit (.nat n)) ws :=
    hmapRepsEq ▸ hbtvrs
  have hvsSucc : ∀ u ∈ (ns.map fun n => Fir.Val.lit (.nat n)), NoRawNatSuccVal P u := by
    intro u hu; obtain ⟨n, _, rfl⟩ := List.mem_map.mp hu; simp [NoRawNatSuccVal]
  obtain ⟨dFun, wOut, h', ext2, evFun, hbtvrOut, _, _, _⟩ :=
    typed_forward_sound_big_bps fc fw bps dom hdataObj hFunsLe k k (Nat.le_refl k)
      f fd hfun hsz (ns.map fun n => .lit (.nat n)) ws hm v hbtvrs' hvsOk hvsSucc hnbArgs hcall
  have hEwTys : entryWs.map Value.type =
      ((paramPairs.map Prod.fst).map fun (nm, ty) => (nm, bigTyToCore ty)).map Prod.snd := by
    rw [htyEw, List.map_map, List.map_map]; rfl
  have hprepEnt := hprovEnt entryWs hEwTys hwfEw
  have hentFst : (((paramPairs.map Prod.fst).map fun (nm, ty) => (nm, bigTyToCore ty)).map Prod.fst) =
      (List.range fd.params.length).map entryParamName := by
    rw [hppFst, List.map_map, List.map_map]
    have hfst : ((List.range fd.params.length).zip pVars).map Prod.fst = List.range fd.params.length :=
      List.map_fst_zip (by simp [hlenPV])
    conv_rhs => rw [← hfst]
    rw [List.map_map]; rfl
  rw [hentFst] at hprepEnt
  have evEntryN : EvalFnN world (max dArgs (dFun + 1)) (qualified (entryName i)) entryWs h wOut h' := by
    refine .intro hprepEnt ?_
    simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName, Option.map_some,
      Aiur.Generic.Expr.map]
    rw [map_qualifyExprF_fwd]
    exact .call (Nat.lt_of_lt_of_le (Nat.lt_succ_self dFun) (Nat.le_max_right _ _))
      (evArgs.mono (Nat.le_max_left _ _)) (by simpa [instanceName, Instance.symbol] using evFun)
  exact ⟨max dArgs (dFun + 1), wOut, h', ext1.trans ext2, hrepGet, hbnGet, evEntryN, evEntryN.toEvalFn, hbtvrOut⟩


end

/-! ## Axiom Hygiene Fences -/

/-- info: 'IxCC.AiurBackend.BigNatForward.typed_forward_sound_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_forward_sound_big

/-- info: 'IxCC.AiurBackend.BigNatForward.typed_entry_forward_sound_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_entry_forward_sound_big

/-- info: 'IxCC.AiurBackend.BigNatForward.typed_entry_limb_forward_sound_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_entry_limb_forward_sound_big



end IxCC.AiurBackend.BigNatForward
