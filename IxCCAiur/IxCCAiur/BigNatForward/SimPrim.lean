import IxCCAiur.BigNatForward.SimCoerce
import IxCCAiur.BigNatForward.SimBasePrim

/-! # `BigNatForward` Forward Simulation Shard: `SimPrim` -/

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

private theorem bMark_ok_inv {fM : (Demand → Demand) → BLowerM Unit}
    {u : Demand → Demand} {st st' : BState} {r : Unit}
    (h : fM u st = .ok (r, st'))
    (hf : ∀ f s, fM f s = .ok ((), { s with base := { s.base with demand := f s.base.demand } })) :
    st' = { st with base := { st.base with demand := u st.base.demand } } := by
  rw [hf] at h; exact (Prod.mk.inj (Except.ok.inj h)).2.symm


private theorem bMarkState_ok_inv {fM : (BState → BState) → BLowerM Unit}
    {u : BState → BState} {st st' : BState} {r : Unit}
    (h : fM u st = .ok (r, st'))
    (hf : ∀ f s, fM f s = .ok ((), f s)) :
    st' = u st := by
  rw [hf] at h; exact (Prod.mk.inj (Except.ok.inj h)).2.symm


private theorem bMarkObjToKlimbs_ok_inv {fM : BLowerM Unit} {st st' : BState} {r : Unit}
    (h : fM st = .ok (r, st'))
    (hf : ∀ s, fM s = .ok ((), { s with needBigNat := true, needObjToKlimbs := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) :
    st' = { st with needBigNat := true, needObjToKlimbs := true, base := { st.base with demand := { st.base.demand with needObj := true, needU64Bitwise := true } } } := by
  rw [hf] at h; exact (Prod.mk.inj (Except.ok.inj h)).2.symm


private theorem bFlagsLe_updBase (s : BState) (b : TState) : BFlagsLe s { s with base := b } := by
  constructor <;> exact id


private theorem word_eval_arity_eq {P : Program} {ρ : Env} {w : IxCC.Src.Width}
    {wop : IxCC.Src.WordOp} {as : List Arg} {v : Fir.Val}
    (heval : Fir.evalRhs P ρ (.prim (.word w wop) as) = .ok v) :
    as.length = wop.arity := by
  have hlenEq : ∀ {xs : List Arg} {vs : List Fir.Val},
      Fir.evalArgs ρ xs = some vs → xs.length = vs.length := by
    intro xs; induction xs with
    | nil => intro vs h; simp [Fir.evalArgs] at h; subst h; rfl
    | cons a tl ih =>
      intro vs h; simp only [Fir.evalArgs] at h
      cases ha : a.eval ρ with
      | none => simp [ha] at h
      | some va =>
        cases htl : Fir.evalArgs ρ tl with
        | none => simp [ha, htl] at h
        | some vtl => simp only [ha, htl, Option.some.injEq] at h; subst h; simp [ih htl]
  have hnatLen : ∀ {vs : List Fir.Val} {ns : List Nat},
      Fir.natArgs vs = some ns → vs.length = ns.length := by
    intro vs; induction vs with
    | nil => intro ns h; simp [Fir.natArgs] at h; subst h; rfl
    | cons u tl ih =>
      intro ns h; cases u with
      | lit l => cases l with
        | nat n =>
          simp only [Fir.natArgs] at h
          cases htl : Fir.natArgs tl with
          | none => simp [htl] at h
          | some ntl => simp only [htl, Option.map_some, Option.some.injEq] at h; subst h; simp [ih htl]
        | str _ => simp [Fir.natArgs] at h
      | ctor _ _ | erased => simp [Fir.natArgs] at h
  cases h1 : Fir.evalArgs ρ as with
  | none => simp [Fir.evalRhs, h1] at heval
  | some vs =>
    simp only [Fir.evalRhs, h1, primResult] at heval
    cases hna : Fir.natArgs vs with
    | none => simp [hna, Fir.arrResult] at heval
    | some ns =>
      simp only [hna, Prim.sem, Lam.wordSem] at heval
      rw [hlenEq h1, hnatLen hna]
      rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
      · simp [Fir.arrResult] at heval
      · by_cases ha1 : wop.arity = 1
        · exact ha1.symm
        · simp [ha1, Fir.arrResult] at heval
      · by_cases ha2 : wop.arity = 2
        · exact ha2.symm
        · simp [ha2, Fir.arrResult] at heval
      · by_cases ha3 : wop.arity = 3
        · exact ha3.symm
        · simp [ha3, Fir.arrResult] at heval
      · simp [Fir.arrResult] at heval


private theorem ite_natPred_base_elim {vm : BVarMap} {as : List Arg} {st st' : BState} {e : Lower.Expr}
    {fBig fObj fW64 : BVarMap → Arg → Bool} {k1 k2 k3 : BLowerM Lower.Expr}
    (h1 : ∀ a, fBig vm a = isBigArgPub vm a) (h2 : ∀ a, fObj vm a = isObjArgPub vm a)
    (h3 : ∀ a, fW64 vm a = isW64ArgPub vm a)
    (hno : ∀ a ∈ as, isBigArgPub vm a = false ∧ isObjArgPub vm a = false ∧ isW64ArgPub vm a = false)
    (h : (if (false || as.any (fBig vm) || as.any (fW64 vm)) = true then k1
          else if as.any (fObj vm) = true then k2 else k3) st = .ok (e, st')) :
    k3 st = .ok (e, st') := by
  have hb : as.any (fBig vm) = false := List.any_eq_false.mpr (fun a ha => by rw [h1 a, (hno a ha).1]; decide)
  have ho : as.any (fObj vm) = false := List.any_eq_false.mpr (fun a ha => by rw [h2 a, (hno a ha).2.1]; decide)
  have hw : as.any (fW64 vm) = false := List.any_eq_false.mpr (fun a ha => by rw [h3 a, (hno a ha).2.2]; decide)
  simpa [hb, ho, hw] using h


private theorem ite_natBin_base_elim {vm : BVarMap} {as : List Arg} {bOp : Bool}
    {st st' : BState} {e : Lower.Expr}
    {fBig fObj fW64 : BVarMap → Arg → Bool} {k1 k2 k3 : BLowerM Lower.Expr}
    (h1 : ∀ a, fBig vm a = isBigArgPub vm a) (h2 : ∀ a, fObj vm a = isObjArgPub vm a)
    (h3 : ∀ a, fW64 vm a = isW64ArgPub vm a)
    (hno : ∀ a ∈ as, isBigArgPub vm a = false ∧ isObjArgPub vm a = false ∧ isW64ArgPub vm a = false)
    (h : (if (false || as.any (fBig vm) || as.any (fW64 vm) || (bOp && as.any (fObj vm))) = true then k1
          else if as.any (fObj vm) = true then k2 else k3) st = .ok (e, st')) :
    k3 st = .ok (e, st') := by
  have hb : as.any (fBig vm) = false := List.any_eq_false.mpr (fun a ha => by rw [h1 a, (hno a ha).1]; decide)
  have ho : as.any (fObj vm) = false := List.any_eq_false.mpr (fun a ha => by rw [h2 a, (hno a ha).2.1]; decide)
  have hw : as.any (fW64 vm) = false := List.any_eq_false.mpr (fun a ha => by rw [h3 a, (hno a ha).2.2]; decide)
  simpa [hb, ho, hw] using h


private theorem ite_natCmp_elim {vm : BVarMap} {a b : Arg} {st st' : BState} {e : Lower.Expr}
    {fBig fObj : BVarMap → Arg → Bool} {k1 k2 k3 : BLowerM Lower.Expr}
    (h1 : ∀ x, fBig vm x = isBigArgPub vm x) (h2 : ∀ x, fObj vm x = isObjArgPub vm x)
    (h : (if [a, b].any (fBig vm) = true then k1
          else if [a, b].any (fObj vm) = true then k2 else k3) st = .ok (e, st')) :
    (if (isBigArgPub vm a || isBigArgPub vm b) = true then k1
     else if (isObjArgPub vm a || isObjArgPub vm b) = true then k2 else k3) st = .ok (e, st') := by
  have hb : [a, b].any (fBig vm) = (isBigArgPub vm a || isBigArgPub vm b) := by simp [List.any, h1]
  have ho : [a, b].any (fObj vm) = (isObjArgPub vm a || isObjArgPub vm b) := by simp [List.any, h2]
  rwa [hb, ho] at h


private theorem ite_ofNat_elim {vm : BVarMap} {a : Arg} {st st' : BState} {e : Lower.Expr}
    {fBig fW64 fObj : BVarMap → Arg → Bool} {k1 k2 k3 k4 : BLowerM Lower.Expr}
    (h1 : fBig vm a = isBigArgPub vm a) (h2 : fW64 vm a = isW64ArgPub vm a)
    (h3 : fObj vm a = isObjArgPub vm a) (hW64F : isW64ArgPub vm a = false)
    (h : (if fBig vm a = true then k1
          else if fW64 vm a = true then k2
          else if fObj vm a = true then k3 else k4) st = .ok (e, st')) :
    (if isBigArgPub vm a = true then k1
     else if isObjArgPub vm a = true then k3 else k4) st = .ok (e, st') := by
  simpa [h1, h2, h3, hW64F] using h


private theorem ite_w8Bit_false_elim {vm : BVarMap} {as : List Arg} {st st' : BState} {e : Lower.Expr}
    {fObj fBig : BVarMap → Arg → Bool} {k1 k2 : BLowerM Lower.Expr}
    (h1 : ∀ x, fObj vm x = isObjArgPub vm x) (h2 : ∀ x, fBig vm x = isBigArgPub vm x)
    (hno : ∀ a ∈ as, isObjArgPub vm a = false ∧ isBigArgPub vm a = false)
    (h : (if (as.any fun a => fObj vm a || fBig vm a) = true then k1 else k2) st = .ok (e, st')) :
    k2 st = .ok (e, st') := by
  have ha : (as.any fun a => fObj vm a || fBig vm a) = false :=
    List.any_eq_false.mpr (fun a hm => by rw [h1 a, h2 a, (hno a hm).1, (hno a hm).2]; decide)
  simpa [ha] using h


private theorem isW64ArgPub_false_of_bvmCore {vm : BVarMap}
    (hvmCore : BVarMapBigCore vm) (a : Arg) : isW64ArgPub vm a = false := by
  cases a with
  | lit _ | erased => rfl
  | var x =>
    simp only [isW64ArgPub]
    cases hl : vm.lookup x with
    | none => rfl
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      have hc := hvmCore x nx rx hl
      cases rx with
      | bigNat => rfl
      | base r => cases r with | w64 => simp [isBigCoreRep, isNatCoreRep] at hc | _ => rfl


private theorem isBigArgPub_eq_static {cx : BigCx} {f : FunId} {vm : BVarMap} {ρ : Env}
    {a : Arg} {v : Fir.Val}
    (hvmDom : BVarMapDom vm ρ) (hvmMatch : BVarMapMatches cx f vm)
    (he : a.eval ρ = some v) :
    isBigArgPub vm a = (bigArgRepOfPub cx f a == .bigNat) := by
  cases a with
  | var x =>
    have hsome := hvmDom x v he
    cases hl : vm.lookup x with
    | none => simp [hl] at hsome
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      have hrx := hvmMatch x nx rx hl
      simp only [isBigArgPub, hl, bigArgRepOfPub, hrx]
      cases cx.varRep f x <;> rfl
  | lit l =>
    cases l with
    | nat n =>
      simp only [isBigArgPub, bigArgRepOfPub]
      by_cases hlt : n < natLimit
      · have hnge : ¬ n ≥ natLimit := by omega
        simp [hlt, hnge]
      · have hge : n ≥ natLimit := by omega
        simp [hlt, hge]
    | str _ => rfl
  | erased => rfl


private theorem isObjArgPub_eq_static_nat {cx : BigCx} {f : FunId} {vm : BVarMap} {ρ : Env}
    {a : Arg} {n : Nat}
    (hvmDom : BVarMapDom vm ρ) (hvmMatch : BVarMapMatches cx f vm)
    (he : a.eval ρ = some (.lit (.nat n))) :
    isObjArgPub vm a = (bigArgRepOfPub cx f a == .base .obj) := by
  cases a with
  | var x =>
    have hsome := hvmDom x _ he
    cases hl : vm.lookup x with
    | none => simp [hl] at hsome
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      have hrx := hvmMatch x nx rx hl
      simp only [isObjArgPub, hl, bigArgRepOfPub, hrx]
      cases cx.varRep f x with
      | bigNat => rfl
      | base r => cases r <;> rfl
  | lit l =>
    cases l with
    | nat m =>
      simp only [isObjArgPub, bigArgRepOfPub]
      split <;> rfl
    | str _ => simp [Arg.eval] at he
  | erased => simp [Arg.eval] at he


private theorem isSafeArgCoerceBigPub_w8_not_bigObj {cx : BigCx} {f : FunId} {a : Arg}
    (hsafe : isSafeArgCoerceBigPub cx f a (.base .w8) = true) :
    (bigArgRepOfPub cx f a == .bigNat) = false ∧ (bigArgRepOfPub cx f a == .base .obj) = false := by
  have hco : isSafeCoerceBig (bigArgRepOfPub cx f a) (.base .w8) = true := by
    unfold isSafeArgCoerceBigPub at hsafe
    cases a with | lit l => cases l <;> exact hsafe | var _ | erased => exact hsafe
  cases hr : bigArgRepOfPub cx f a with
  | bigNat => rw [hr] at hco; simp [isSafeCoerceBig] at hco
  | base r =>
    cases r with
    | obj => rw [hr] at hco; simp [isSafeCoerceBig] at hco
    | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ => exact ⟨rfl, rfl⟩


/-- Branch 1 of `tPrimBigE` (`target = .bigNat`) for `.natPred` and all 12 binary `Nat` ops:
calls `KernelPrim::klimbs_*` directly with arbitrary-precision inputs/outputs (no 56-bit cap!). -/
private theorem eval_tPrimBigE_natArith_big_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    {f : FunId} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {op : Prim} {as : List Arg} {v : Fir.Val} {e : Lower.Expr} {st st' : BState}
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgsCovered vm locals as)
    (hvmCore : BVarMapBigCore vm)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f vm)
    (hprim : tPrimBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm op as .bigNat st = .ok (e, st'))
    (hBLe : BStateLe st' bps.stFinal)
    (heval : Fir.evalRhs P ρ (.prim op as) = .ok v)
    (hnn : bigNoNarrowPrim { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f op as .bigNat = true)
    (hop : op = .natPred ∨ op = .natAdd ∨ op = .natSub ∨ op = .natMul ∨ op = .natDiv ∨ op = .natMod ∨
           op = .natPow ∨ op = .natGcd ∨ op = .natLand ∨ op = .natLor ∨ op = .natXor ∨ op = .natShl ∨ op = .natShr) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' .bigNat v w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) := by
  let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  have hCoerceId : ∀ {e0 : Lower.Expr} {s0 s1 : BState},
      coerceBigE cx .bigNat .bigNat e0 s0 = .ok (e, s1) → e = e0 ∧ s1 = s0 := by
    intro e0 s0 s1 hco
    unfold coerceBigE at hco
    simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
    exact ⟨hco.1.symm, hco.2.symm⟩
  -- Shared 1-arg `klimbs_dec` / `klimbs_succ` helper
  have hUnary : ∀ {a : Arg} {na resN : Nat} {fnName : String} {xa : Lower.Expr} {s1 s2 : BState},
      s1.needBigNat = true →
      a.eval ρ = some (.lit (.nat na)) →
      BArgCovered vm locals a →
      isSafeArgCoerceBigPub cx f a .bigNat = true →
      tArgBigE cx vm a .bigNat s1 = .ok (xa, s2) →
      coerceBigE cx .bigNat .bigNat (callE fnName [xa]) s2 = .ok (e, st') →
      qualifyName fnName = fnName →
      (∀ (kp : KernelPrimFwdContracts world) (pA : SourceValue F) (h1 : Heap F),
        RepLimbs h1 na pA →
        ∃ dK pK h2, Heap.Extends h1 h2 ∧ EvalFnN world dK fnName [pA] h1 pK h2 ∧ RepLimbs h2 resN pK) →
      ∃ d w h', Heap.Extends h h' ∧
        EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        BTVR P cert plan (bigFast P cert) h' .bigNat (.lit (.nat resN)) w ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) := by
    intro a na resN fnName xa s1 s2 hbn1 heA hcovA hsafeA hargA hco hqFn hOp
    obtain ⟨rfl, rfl⟩ := hCoerceId hco
    have hle12 : BStateLe s1 st' := (BigNatWholeProof.tArgBigE_spec hargA).1
    have hbnF : bps.stFinal.needBigNat = true := (hle12.trans hBLe).flags.needBigNat hbn1
    have hNotF : ∀ {Q : Prop}, bps.stFinal.needBigNat = false → Q := fun hF => absurd hbnF (by rw [hF]; decide)
    obtain ⟨_, dA, pA, h1, ext1, evA, hbtvrA, _⟩ :=
      eval_tArgBigE_fwd fc fw bps hfok henv hcovA hvmCore rfl
        (bigArgSafe_of_static hvmMatch rfl hsafeA) hargA hBLe heA hNotF hNotF trivial
    cases hbtvrA with
    | bigNat hlimA =>
      have kp := fw.kprim (Or.inr (Or.inr (bps.tier_eq_u64_of_needBigNat hbnF)))
      obtain ⟨dK, pK, h2, ext2, hfnK, hlimK⟩ := hOp kp pA h1 hlimA
      refine ⟨max dA dK + 1, pK, h2, ext1.trans ext2, ?_, .bigNat hlimK, hNotF⟩
      simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqFn]
      exact mkF_call' hfnK (.cons (evA.mono (by omega)) .nil) (by omega)
  -- Shared 2-arg `klimbs_*` helper
  have hBinary : ∀ {a b : Arg} {na nb resN : Nat} {fnName : String} {xa xb : Lower.Expr} {s1 s2 s3 : BState},
      s1.needBigNat = true →
      a.eval ρ = some (.lit (.nat na)) → b.eval ρ = some (.lit (.nat nb)) →
      BArgCovered vm locals a → BArgCovered vm locals b →
      isSafeArgCoerceBigPub cx f a .bigNat = true → isSafeArgCoerceBigPub cx f b .bigNat = true →
      tArgBigE cx vm a .bigNat s1 = .ok (xa, s2) →
      tArgBigE cx vm b .bigNat s2 = .ok (xb, s3) →
      coerceBigE cx .bigNat .bigNat (callE fnName [xa, xb]) s3 = .ok (e, st') →
      qualifyName fnName = fnName →
      (∀ (kp : KernelPrimFwdContracts world) (pA pB : SourceValue F) (h2 : Heap F),
        RepLimbs h2 na pA → RepLimbs h2 nb pB →
        ∃ dK pK h3, Heap.Extends h2 h3 ∧ EvalFnN world dK fnName [pA, pB] h2 pK h3 ∧ RepLimbs h3 resN pK) →
      ∃ d w h', Heap.Extends h h' ∧
        EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        BTVR P cert plan (bigFast P cert) h' .bigNat (.lit (.nat resN)) w ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) := by
    intro a b na nb resN fnName xa xb s1 s2 s3 hbn1 heA heB hcovA hcovB hsafeA hsafeB hargA hargB hco hqFn hOp
    obtain ⟨rfl, rfl⟩ := hCoerceId hco
    have hle12 : BStateLe s1 s2 := (BigNatWholeProof.tArgBigE_spec hargA).1
    have hle23 : BStateLe s2 st' := (BigNatWholeProof.tArgBigE_spec hargB).1
    have hbnF : bps.stFinal.needBigNat = true := ((hle12.trans hle23).trans hBLe).flags.needBigNat hbn1
    have hNotF : ∀ {Q : Prop}, bps.stFinal.needBigNat = false → Q := fun hF => absurd hbnF (by rw [hF]; decide)
    obtain ⟨_, dA, pA, h1, ext1, evA, hbtvrA, _⟩ :=
      eval_tArgBigE_fwd fc fw bps hfok henv hcovA hvmCore rfl
        (bigArgSafe_of_static hvmMatch rfl hsafeA) hargA (hle23.trans hBLe) heA hNotF hNotF trivial
    obtain ⟨_, dB, pB, h2, ext2, evB, hbtvrB, _⟩ :=
      eval_tArgBigE_fwd fc fw bps hfok (henv.extend ext1) hcovB hvmCore rfl
        (bigArgSafe_of_static hvmMatch rfl hsafeB) hargB hBLe heB hNotF hNotF trivial
    cases hbtvrA with
    | bigNat hlimA =>
      cases hbtvrB with
      | bigNat hlimB =>
        have kp := fw.kprim (Or.inr (Or.inr (bps.tier_eq_u64_of_needBigNat hbnF)))
        obtain ⟨dK, pK, h3, ext3, hfnK, hlimK⟩ := hOp kp pA pB h2 (repLimbs_mono ext2 hlimA) hlimB
        refine ⟨max (max dA dB) dK + 1, pK, h3, (ext1.trans ext2).trans ext3, ?_, .bigNat hlimK, hNotF⟩
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqFn]
        exact mkF_call' hfnK
          (.cons (evA.mono (by omega)) (.cons (evB.mono (by omega)) .nil)) (by omega)
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `.natPred`
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
    · unfold tPrimBigE at hprim; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      exact False.elim (bLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, heA, hpr⟩ := prim_eval1_inv heval
      obtain ⟨na, rfl, hsem⟩ := prim_natOp1_inv rfl hpr
      simp only [Prim.sem, Src.PrimOp.eval2] at hsem; subst hsem
      unfold bigNoNarrowPrim bigNoNarrowPrimOf at hnn
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hnn
      unfold tPrimBigE at hprim
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      obtain ⟨_, s1, hm1, hbind⟩ := bBind_ok_inv hprim
      have hs1 := bMarkBigNat_ok_inv hm1 (fun _ => rfl)
      obtain ⟨xa, s2, hargA, hco⟩ := bBind_ok_inv hbind
      exact hUnary (hs1 ▸ rfl) heA (hcov a List.mem_cons_self) hnn.1 hargA hco rfl
        (fun kp pA h1 hlA => by
          obtain ⟨dK, pK, h2, ext2, hfn, hlc⟩ := kp.klimbs_dec_mk na pA h1 hlA
          exact ⟨dK, pK, h2, ext2, hfn, repLimbsC_toRepLimbs hlc⟩)
    · unfold tPrimBigE at hprim; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      exact False.elim (bLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natAdd` (including `a + 1` and `1 + b` `klimbs_succ` fastpaths!)
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold tPrimBigE at hprim; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      exact False.elim (bLift_err_elim hprim (fun _ _ => rfl))
    · unfold tPrimBigE at hprim; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      exact False.elim (bLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
      unfold bigNoNarrowPrim bigNoNarrowPrimOf at hnn
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hnn
      unfold tPrimBigE at hprim
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      obtain ⟨_, s1, hm1, hbind⟩ := bBind_ok_inv hprim
      have hs1 := bMarkBigNat_ok_inv hm1 (fun _ => rfl)
      have hAddGen : (tArgBigE cx vm a .bigNat >>= fun xa =>
          tArgBigE cx vm b .bigNat >>= fun xb =>
          coerceBigE cx .bigNat .bigNat (callE "KernelPrim::klimbs_add" [xa, xb])) s1 = .ok (e, st') →
          ∃ d w h', Heap.Extends h h' ∧
            EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
            BTVR P cert plan (bigFast P cert) h' .bigNat (.lit (.nat (na + nb))) w ∧
            (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) := fun hb => by
        obtain ⟨xa, sA, hargA, hb⟩ := bBind_ok_inv hb
        obtain ⟨xb, sB, hargB, hco⟩ := bBind_ok_inv hb
        exact hBinary (hs1 ▸ rfl) heA heB (hcov a List.mem_cons_self)
          (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.1 hnn.1.2 hargA hargB hco rfl
          (fun kp pA pB h2 hlA hlB => kp.klimbs_add_mk na nb pA pB h2 hlA hlB)
      cases b with
      | lit lb =>
        cases lb with
        | nat kb =>
          cases kb with
          | succ kb' =>
            cases kb' with
            | zero =>
              simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at heB; subst nb
              obtain ⟨xa, sA, hargA, hco⟩ := bBind_ok_inv hbind
              exact hUnary (hs1 ▸ rfl) heA (hcov a List.mem_cons_self) hnn.1.1 hargA hco rfl
                (fun kp pA h1 hlA => kp.klimbs_succ_mk na pA h1 hlA)
            | succ _ =>
              cases a with
              | lit la =>
                cases la with
                | nat ka =>
                  cases ka with
                  | succ ka' =>
                    cases ka' with
                    | zero =>
                      simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at heA; subst na
                      obtain ⟨xb, sB, hargB, hco⟩ := bBind_ok_inv hbind
                      simpa [Nat.add_comm] using hUnary (hs1 ▸ rfl) heB (hcov _ (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.2 hargB hco rfl
                        (fun kp pB h1 hlB => kp.klimbs_succ_mk nb pB h1 hlB)
                    | succ _ => exact hAddGen hbind
                  | zero => exact hAddGen hbind
                | str _ => exact hAddGen hbind
              | var _ | erased => exact hAddGen hbind
          | zero =>
            cases a with
            | lit la =>
              cases la with
              | nat ka =>
                cases ka with
                | succ ka' =>
                  cases ka' with
                  | zero =>
                    simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at heA; subst na
                    obtain ⟨xb, sB, hargB, hco⟩ := bBind_ok_inv hbind
                    simpa [Nat.add_comm] using hUnary (hs1 ▸ rfl) heB (hcov _ (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.2 hargB hco rfl
                      (fun kp pB h1 hlB => kp.klimbs_succ_mk nb pB h1 hlB)
                  | succ _ => exact hAddGen hbind
                | zero => exact hAddGen hbind
              | str _ => exact hAddGen hbind
            | var _ | erased => exact hAddGen hbind
        | str _ => simp [Arg.eval] at heB
      | var _ | erased =>
        cases a with
        | lit la =>
          cases la with
          | nat ka =>
            cases ka with
            | succ ka' =>
              cases ka' with
              | zero =>
                simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at heA; subst na
                obtain ⟨xb, sB, hargB, hco⟩ := bBind_ok_inv hbind
                simpa [Nat.add_comm] using hUnary (hs1 ▸ rfl) heB (hcov _ (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.2 hargB hco rfl
                  (fun kp pB h1 hlB => kp.klimbs_succ_mk nb pB h1 hlB)
              | succ _ => exact hAddGen hbind
            | zero => exact hAddGen hbind
          | str _ => simp [Arg.eval] at heA
        | var _ | erased => exact hAddGen hbind
    · unfold tPrimBigE at hprim; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      exact False.elim (bLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natSub` (including `a - 1` `klimbs_dec` fastpath!)
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold tPrimBigE at hprim; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      exact False.elim (bLift_err_elim hprim (fun _ _ => rfl))
    · unfold tPrimBigE at hprim; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      exact False.elim (bLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
      unfold bigNoNarrowPrim bigNoNarrowPrimOf at hnn
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hnn
      unfold tPrimBigE at hprim
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      obtain ⟨_, s1, hm1, hbind⟩ := bBind_ok_inv hprim
      have hs1 := bMarkBigNat_ok_inv hm1 (fun _ => rfl)
      have hSubGen : (tArgBigE cx vm a .bigNat >>= fun xa =>
          tArgBigE cx vm b .bigNat >>= fun xb =>
          coerceBigE cx .bigNat .bigNat (callE "KernelPrim::klimbs_sub" [xa, xb])) s1 = .ok (e, st') →
          ∃ d w h', Heap.Extends h h' ∧
            EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
            BTVR P cert plan (bigFast P cert) h' .bigNat (.lit (.nat (na - nb))) w ∧
            (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) := fun hb => by
        obtain ⟨xa, sA, hargA, hb⟩ := bBind_ok_inv hb
        obtain ⟨xb, sB, hargB, hco⟩ := bBind_ok_inv hb
        exact hBinary (hs1 ▸ rfl) heA heB (hcov a List.mem_cons_self)
          (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.1 hnn.1.2 hargA hargB hco rfl
          (fun kp pA pB h2 hlA hlB => by
            obtain ⟨dK, pK, h3, ext3, hfn, hlc⟩ := kp.klimbs_sub_mk na nb pA pB h2 hlA hlB
            exact ⟨dK, pK, h3, ext3, hfn, repLimbsC_toRepLimbs hlc⟩)
      cases b with
      | lit lb =>
        cases lb with
        | nat kb =>
          cases kb with
          | succ kb' =>
            cases kb' with
            | zero =>
              simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at heB; subst nb
              obtain ⟨xa, sA, hargA, hco⟩ := bBind_ok_inv hbind
              exact hUnary (hs1 ▸ rfl) heA (hcov a List.mem_cons_self) hnn.1.1 hargA hco rfl
                (fun kp pA h1 hlA => by
                  obtain ⟨dK, pK, h2, ext2, hfn, hlc⟩ := kp.klimbs_dec_mk na pA h1 hlA
                  exact ⟨dK, pK, h2, ext2, hfn, repLimbsC_toRepLimbs hlc⟩)
            | succ _ => exact hSubGen hbind
          | zero => exact hSubGen hbind
        | str _ => simp [Arg.eval] at heB
      | var _ | erased => exact hSubGen hbind
    · unfold tPrimBigE at hprim; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      exact False.elim (bLift_err_elim hprim (fun _ _ => rfl))
  -- Remaining 10 binary ops (`.natMul`, `.natDiv`, `.natMod`, `.natPow`, `.natGcd`, `.natLand`, `.natLor`, `.natXor`, `.natShl`, `.natShr`):
  all_goals
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold tPrimBigE at hprim; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      exact False.elim (bLift_err_elim hprim (fun _ _ => rfl))
    · unfold tPrimBigE at hprim; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      exact False.elim (bLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      unfold bigNoNarrowPrim bigNoNarrowPrimOf at hnn
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hnn
      unfold tPrimBigE at hprim
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      obtain ⟨_, s1, hm1, hbind⟩ := bBind_ok_inv hprim
      have hs1 := bMarkBigNat_ok_inv hm1 (fun _ => rfl)
      obtain ⟨xa, sA, hargA, hbind⟩ := bBind_ok_inv hbind
      obtain ⟨xb, sB, hargB, hco⟩ := bBind_ok_inv hbind
      first
      | (simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
         exact hBinary (hs1 ▸ rfl) heA heB (hcov a List.mem_cons_self)
           (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.1 hnn.1.2 hargA hargB hco rfl
           (fun kp pA pB h2 hlA hlB => kp.klimbs_mul_mk na nb pA pB h2 hlA hlB))
      | (have hveq : v = .lit (.nat (na / nb)) := by
           simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
           by_cases h0 : nb = 0 <;> simp [h0] at hsem ⊢ <;> exact hsem
         subst hveq
         exact hBinary (hs1 ▸ rfl) heA heB (hcov a List.mem_cons_self)
           (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.1 hnn.1.2 hargA hargB hco rfl
           (fun kp pA pB h2 hlA hlB => by
             obtain ⟨dK, pK, h3, ext3, hfn, hlc⟩ := kp.klimbs_div_mk na nb pA pB h2 hlA hlB
             exact ⟨dK, pK, h3, ext3, hfn, repLimbsC_toRepLimbs hlc⟩))
      | (have hveq : v = .lit (.nat (na % nb)) := by
           simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
           by_cases h0 : nb = 0 <;> simp [h0] at hsem ⊢ <;> exact hsem
         subst hveq
         exact hBinary (hs1 ▸ rfl) heA heB (hcov a List.mem_cons_self)
           (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.1 hnn.1.2 hargA hargB hco rfl
           (fun kp pA pB h2 hlA hlB => by
             obtain ⟨dK, pK, h3, ext3, hfn, hlc⟩ := kp.klimbs_mod_mk na nb pA pB h2 hlA hlB
             exact ⟨dK, pK, h3, ext3, hfn, repLimbsC_toRepLimbs hlc⟩))
      | (simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
         exact hBinary (hs1 ▸ rfl) heA heB (hcov a List.mem_cons_self)
           (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.1 hnn.1.2 hargA hargB hco rfl
           (fun kp pA pB h2 hlA hlB => kp.klimbs_pow_mk na nb pA pB h2 hlA hlB))
      | (simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
         exact hBinary (hs1 ▸ rfl) heA heB (hcov a List.mem_cons_self)
           (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.1 hnn.1.2 hargA hargB hco rfl
           (fun kp pA pB h2 hlA hlB => kp.klimbs_gcd_mk na nb pA pB h2 hlA hlB))
      | (simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
         exact hBinary (hs1 ▸ rfl) heA heB (hcov a List.mem_cons_self)
           (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.1 hnn.1.2 hargA hargB hco rfl
           (fun kp pA pB h2 hlA hlB => kp.klimbs_land_mk na nb pA pB h2 hlA hlB))
      | (simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
         exact hBinary (hs1 ▸ rfl) heA heB (hcov a List.mem_cons_self)
           (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.1 hnn.1.2 hargA hargB hco rfl
           (fun kp pA pB h2 hlA hlB => kp.klimbs_lor_mk na nb pA pB h2 hlA hlB))
      | (simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
         exact hBinary (hs1 ▸ rfl) heA heB (hcov a List.mem_cons_self)
           (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.1 hnn.1.2 hargA hargB hco rfl
           (fun kp pA pB h2 hlA hlB => kp.klimbs_xor_mk na nb pA pB h2 hlA hlB))
      | (simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
         have hres := hBinary (hs1 ▸ rfl) heA heB (hcov a List.mem_cons_self)
           (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.1 hnn.1.2 hargA hargB hco rfl
           (fun kp pA pB h2 hlA hlB => kp.klimbs_shl_mk na nb pA pB h2 hlA hlB)
         simpa [Nat.shiftLeft_eq] using hres)
      | (have hveq : v = .lit (.nat (Nat.shiftRight na nb)) := by
           simpa [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, natShr_sem_eq_shiftRight] using hsem
         subst hveq
         exact hBinary (hs1 ▸ rfl) heA heB (hcov a List.mem_cons_self)
           (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hnn.1.1 hnn.1.2 hargA hargB hco rfl
           (fun kp pA pB h2 hlA hlB => by
             obtain ⟨dK, pK, h3, ext3, hfn, hlc⟩ := kp.klimbs_shr_mk na nb pA pB h2 hlA hlB
             exact ⟨dK, pK, h3, ext3, hfn, repLimbsC_toRepLimbs hlc⟩))
    · unfold tPrimBigE at hprim; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hprim
      exact False.elim (bLift_err_elim hprim (fun _ _ => rfl))


/-- **Full Forward Simulation of `BigNatLower.tPrimBigE`**:
dispatches arbitrary-precision `KernelPrim::klimbs_*` ops, `Obj`-polymorphic comparisons &
`obj_low_u8`, `UInt8` word ops, and base 56-bit `TypedLower.tPrimE` with zero vacuity. -/
theorem eval_tPrimBigE_complete (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    {f : FunId} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {op : Prim} {as : List Arg} {target : BigRep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : BState}
    (hfreshVm : TypedForward.NamesBelow (vm.map fun p => p.2.1) st.base.nextLocal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgsCovered vm locals as)
    (hvmCore : BVarMapBigCore vm)
    (hvmDom : BVarMapDom vm ρ)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f vm)
    (htCore : isBigCoreRep target = true)
    (hallow : bigAllowedPrim op = true)
    (hprim : tPrimBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm op as target st = .ok (e, st'))
    (hBLe : BStateLe st' bps.stFinal)
    (heval : Fir.evalRhs P ρ (.prim op as) = .ok v)
    (hov : bigOverflowFreePrim { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f op as target = true)
    (hnn : bigNoNarrowPrim { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f op as target = true)
    (hnoBN : bps.stFinal.needBigNat = false → NoObjBNEnv h locals)
    (htok : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target v) :
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' target v w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) := by
  let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  -- Helper for all 13 `Nat` arithmetic prims when `target = .base tr`:
  -- `bigOverflowFreePrim` guarantees all args are field-nats, so `tPrimBigE` delegates to `liftBase (TypedLower.tPrimE ...)`.
  have hNatArithBase : ∀ (tr : Rep), target = .base tr →
      (op = .natPred ∨ op = .natAdd ∨ op = .natSub ∨ op = .natMul ∨ op = .natDiv ∨ op = .natMod ∨
       op = .natPow ∨ op = .natGcd ∨ op = .natLand ∨ op = .natLor ∨ op = .natXor ∨ op = .natShl ∨ op = .natShr) →
      ∃ d w h', Heap.Extends h h' ∧
        EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        BTVR P cert plan (bigFast P cert) h' target v w ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) := by
    intro tr htEq hop
    subst htEq
    have htrCore : isNatCoreRep tr = true := htCore
    -- Every arg in `as` evaluates to a Nat and has `isFieldNat = true`, hence `isBigArg = isObjArg = isW64Arg = false`.
    have hAllNoBWO : ∀ a ∈ as, isBigArgPub vm a = false ∧ isObjArgPub vm a = false ∧ isW64ArgPub vm a = false := by
      have hArity : ∀ a ∈ as, ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ (bigArgRepOfPub cx f a).isFieldNat = true := by
        rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
          · unfold bigOverflowFreePrim bigOverflowFreePrimOf at hov; cases hov
          · obtain ⟨va, heA, hpr⟩ := prim_eval1_inv heval
            obtain ⟨na, rfl, _⟩ := prim_natOp1_inv rfl hpr
            have hfa := bigOverflowFreePrim_natArith_args_fieldNat hov
            intro x hx; rcases List.mem_singleton.mp hx with rfl; exact ⟨na, heA, hfa⟩
          · unfold bigOverflowFreePrim bigOverflowFreePrimOf at hov; cases hov
        all_goals
          rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
          · unfold bigOverflowFreePrim bigOverflowFreePrimOf at hov; cases hov
          · unfold bigOverflowFreePrim bigOverflowFreePrimOf at hov; cases hov
          · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
            obtain ⟨na, nb, rfl, rfl, _⟩ := prim_natOp2_inv rfl hpr
            have hfab : (bigArgRepOfPub cx f a).isFieldNat = true ∧ (bigArgRepOfPub cx f b).isFieldNat = true := by
              have h0 := bigOverflowFreePrim_natArith_args_fieldNat hov
              first | exact ⟨h0.1, h0.2.1⟩ | exact ⟨h0.1, h0.2⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨na, heA, hfab.1⟩
            · rcases List.mem_singleton.mp hx' with rfl; exact ⟨nb, heB, hfab.2⟩
          · unfold bigOverflowFreePrim bigOverflowFreePrimOf at hov; cases hov
      intro a ha
      obtain ⟨na, heA, hfnA⟩ := hArity a ha
      obtain ⟨hnb, hnw, hno⟩ := bigRep_isFieldNat_ne_bwo hfnA
      refine ⟨?_, ?_, isW64ArgPub_false_of_bvmCore hvmCore a⟩
      · rw [isBigArgPub_eq_static hvmDom hvmMatch heA]; exact hnb
      · rw [isObjArgPub_eq_static_nat hvmDom hvmMatch heA]
        have hfnA' := hfnA
        cases hr : bigArgRepOfPub cx f a with
        | bigNat => rfl
        | base r =>
          rw [hr] at hfnA'
          cases r <;> simp [BigRep.isFieldNat, Rep.isFieldNat] at hfnA' ⊢
    -- Collapse `tPrimBigE` directly to `liftBase (TypedLower.tPrimE ...)`
    have hbase : TypedLower.tPrimE cx.base (bvmToTvmPub vm) op as tr st.base = .ok (e, st'.base) := by
      have hfBig : ∀ (fBig : BVarMap → Arg → Bool),
          (∀ x, fBig vm x = isBigArgPub vm x) → ∀ x, fBig vm x = isBigArgPub vm x := fun _ h => h
      rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · unfold tPrimBigE at hprim
        have h3 := ite_natPred_base_elim
          (fun a => by cases a with | var x => cases vm.lookup x <;> rfl | lit l => cases l <;> rfl | erased => rfl)
          (fun a => by cases a with | var x => cases vm.lookup x <;> rfl | lit l => cases l <;> rfl | erased => rfl)
          (fun a => by cases a with | var x => cases vm.lookup x <;> rfl | lit l => cases l <;> rfl | erased => rfl)
          hAllNoBWO hprim
        exact bLiftBase_ok_inv h3 (fun _ _ => rfl)
      all_goals
        unfold tPrimBigE at hprim
        have h3 := ite_natBin_base_elim
          (fun a => by cases a with | var x => cases vm.lookup x <;> rfl | lit l => cases l <;> rfl | erased => rfl)
          (fun a => by cases a with | var x => cases vm.lookup x <;> rfl | lit l => cases l <;> rfl | erased => rfl)
          (fun a => by cases a with | var x => cases vm.lookup x <;> rfl | lit l => cases l <;> rfl | erased => rfl)
          hAllNoBWO hprim
        exact bLiftBase_ok_inv h3 (fun _ _ => rfl)
    have hdem : DemandLe st'.base.demand bps.stFinal.base.demand := hBLe.base.demand
    have hbaseDom : baseNatPrimDom cx f op as tr := by
      rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨hov, hnn⟩
    obtain ⟨_, d, w, ev, hbtvr, hwnb⟩ := eval_baseNatPrimE_complete fc fw bps hfreshVm henv hcov hvmCore
      hvmMatch htrCore hallow (fun a ha => ⟨(hAllNoBWO a ha).1, (hAllNoBWO a ha).2.1⟩)
      hbase hdem heval hbaseDom htok
    exact ⟨d, w, h, Heap.Extends.refl h, ev, hbtvr, fun hF => ⟨(hnoBN hF).1, hwnb⟩⟩
  cases op with
  | natPred =>
    cases target with
    | bigNat => exact eval_tPrimBigE_natArith_big_fwd fc fw bps hfok henv hcov hvmCore hvmMatch hprim hBLe heval hnn (Or.inl rfl)
    | base tr => exact hNatArithBase tr rfl (Or.inl rfl)
  | natAdd =>
    cases target with
    | bigNat => exact eval_tPrimBigE_natArith_big_fwd fc fw bps hfok henv hcov hvmCore hvmMatch hprim hBLe heval hnn (Or.inr (Or.inl rfl))
    | base tr => exact hNatArithBase tr rfl (Or.inr (Or.inl rfl))
  | natSub =>
    cases target with
    | bigNat => exact eval_tPrimBigE_natArith_big_fwd fc fw bps hfok henv hcov hvmCore hvmMatch hprim hBLe heval hnn (Or.inr (Or.inr (Or.inl rfl)))
    | base tr => exact hNatArithBase tr rfl (Or.inr (Or.inr (Or.inl rfl)))
  | natMul =>
    cases target with
    | bigNat => exact eval_tPrimBigE_natArith_big_fwd fc fw bps hfok henv hcov hvmCore hvmMatch hprim hBLe heval hnn (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | base tr => exact hNatArithBase tr rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | natDiv =>
    cases target with
    | bigNat => exact eval_tPrimBigE_natArith_big_fwd fc fw bps hfok henv hcov hvmCore hvmMatch hprim hBLe heval hnn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | base tr => exact hNatArithBase tr rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | natMod =>
    cases target with
    | bigNat => exact eval_tPrimBigE_natArith_big_fwd fc fw bps hfok henv hcov hvmCore hvmMatch hprim hBLe heval hnn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | base tr => exact hNatArithBase tr rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | natPow =>
    cases target with
    | bigNat => exact eval_tPrimBigE_natArith_big_fwd fc fw bps hfok henv hcov hvmCore hvmMatch hprim hBLe heval hnn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    | base tr => exact hNatArithBase tr rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | natGcd =>
    cases target with
    | bigNat => exact eval_tPrimBigE_natArith_big_fwd fc fw bps hfok henv hcov hvmCore hvmMatch hprim hBLe heval hnn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    | base tr => exact hNatArithBase tr rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  | natLand =>
    cases target with
    | bigNat => exact eval_tPrimBigE_natArith_big_fwd fc fw bps hfok henv hcov hvmCore hvmMatch hprim hBLe heval hnn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    | base tr => exact hNatArithBase tr rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  | natLor =>
    cases target with
    | bigNat => exact eval_tPrimBigE_natArith_big_fwd fc fw bps hfok henv hcov hvmCore hvmMatch hprim hBLe heval hnn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
    | base tr => exact hNatArithBase tr rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  | natXor =>
    cases target with
    | bigNat => exact eval_tPrimBigE_natArith_big_fwd fc fw bps hfok henv hcov hvmCore hvmMatch hprim hBLe heval hnn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
    | base tr => exact hNatArithBase tr rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  | natShl =>
    cases target with
    | bigNat => exact eval_tPrimBigE_natArith_big_fwd fc fw bps hfok henv hcov hvmCore hvmMatch hprim hBLe heval hnn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
    | base tr => exact hNatArithBase tr rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  | natShr =>
    cases target with
    | bigNat => exact eval_tPrimBigE_natArith_big_fwd fc fw bps hfok henv hcov hvmCore hvmMatch hprim hBLe heval hnn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))
    | base tr => exact hNatArithBase tr rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))
  | natBeq | natBle | natBlt =>
    -- Comparison prims: Branch 1 (`hasBig`), Branch 2 (`hasObj`), Branch 3 (`liftBase`)
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold bigOverflowFreePrim bigOverflowFreePrimOf at hov; cases hov
    · unfold bigOverflowFreePrim bigOverflowFreePrimOf at hov; cases hov
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      have hbt : isBoolTargetBigPub target = true := by
        unfold bigOverflowFreePrim bigOverflowFreePrimOf at hov; exact hov
      have hEqBigA := isBigArgPub_eq_static hvmDom hvmMatch heA
      have hEqBigB := isBigArgPub_eq_static hvmDom hvmMatch heB
      have hEqObjA := isObjArgPub_eq_static_nat hvmDom hvmMatch heA
      have hEqObjB := isObjArgPub_eq_static_nat hvmDom hvmMatch heB
      have hprimCmp := ite_natCmp_elim
        (fun x => by cases x with | var y => cases vm.lookup y <;> rfl | lit l => cases l <;> rfl | erased => rfl)
        (fun x => by cases x with | var y => cases vm.lookup y <;> rfl | lit l => cases l <;> rfl | erased => rfl)
        (by unfold tPrimBigE at hprim; exact hprim)
      -- Helper to prove `BStateLe s3 st'` across `wrapBigBool`
      have hWrapLe : ∀ {condE : Lower.Expr} {s3 : BState}
          (fL : ∀ {α : Type}, Except String α → BLowerM α) (fM : (Demand → Demand) → BLowerM Unit),
          (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e) →
          (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
          (match target with
           | .base (.enum ind) =>
             match cx.base.boolEnum? with
             | some (bind_, tt, ff) =>
               if bind_ == ind then
                 pure (matchE condE
                   [(.literal 0, Aiur.Generic.Expr.construct (enumName ind) (some []) ff []),
                    (.wildcard, Aiur.Generic.Expr.construct (enumName ind) (some []) tt [])])
               else fL (throw "wrapBigBool: enum mismatch")
             | none => fL (throw "wrapBigBool: Bool enum missing")
           | .base .obj => do
             fM fun d0 => { d0 with needObj := true }
             let some (tt, ff) := (Lower.Cx.mk cx.base.P).boolNames | fL (throw "wrapBigBool: Bool pins missing")
             pure (matchE condE [(.literal 0, mk ff []), (.wildcard, mk tt [])])
           | _ => fL (throw s!"wrapBigBool: unexpected target rep {reprStr target}")) s3 = .ok (e, st') →
          BStateLe s3 st' := by
        intro condE s3 fL fM hfL hfM hwb
        cases target with
        | bigNat => simp [isBoolTargetBigPub] at hbt
        | base r =>
          cases r with
          | «enum» ind =>
            cases hbe : cx.base.boolEnum? with
            | none => simp [hbe, hfL, throw, throwThe, MonadExceptOf.throw] at hwb
            | some triple =>
              rcases triple with ⟨bind_, tt, ff⟩
              simp only [hbe] at hwb
              by_cases hbi : (bind_ == ind) = true
              · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb
                obtain ⟨_, rfl⟩ := hwb; exact BStateLe.refl _
              · simp [hbi, hfL, throw, throwThe, MonadExceptOf.throw] at hwb
          | obj =>
            obtain ⟨_, s4, hm4, hwb⟩ := bBind_ok_inv hwb
            have hs4 := bMark_ok_inv hm4 hfM
            cases hbn : (Lower.Cx.mk cx.base.P).boolNames with
            | none => simp [hbn, hfL, throw, throwThe, MonadExceptOf.throw] at hwb
            | some pr =>
              simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb
              obtain ⟨_, rfl⟩ := hwb
              rw [hs4]
              exact ⟨⟨le_refl _, le_refl _, rfl, { DemandLe.refl _ with needObj := fun _ => rfl }⟩, bFlagsLe_updBase _ _⟩
          | irr | nat _ | w8 | w16 | w32 | w64 | data _ => simp [isBoolTargetBigPub] at hbt
      by_cases hHasBig : (isBigArgPub vm a || isBigArgPub vm b) = true
      · -- Branch 1: `klimbs_beq / klimbs_le / klimbs_lt`
        have hnnB : isSafeArgCoerceBigPub cx f a .bigNat = true ∧ isSafeArgCoerceBigPub cx f b .bigNat = true := by
          unfold bigNoNarrowPrim bigNoNarrowPrimOf at hnn
          simp only [List.any_cons, List.any_nil, Bool.or_false, ← hEqBigA, ← hEqBigB, hHasBig, ↓reduceIte,
            List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hnn
          exact hnn.1
        simp only [hHasBig, ↓reduceIte] at hprimCmp
        obtain ⟨_, s1, hm1, hprimCmp⟩ := bBind_ok_inv hprimCmp
        have hs1 := bMarkBigNat_ok_inv hm1 (fun _ => rfl)
        obtain ⟨xa, s2, hargA, hprimCmp⟩ := bBind_ok_inv hprimCmp
        obtain ⟨xb, s3, hargB, hwb⟩ := bBind_ok_inv hprimCmp
        have hle12 : BStateLe s1 s2 := (BigNatWholeProof.tArgBigE_spec hargA).1
        have hle23 : BStateLe s2 s3 := (BigNatWholeProof.tArgBigE_spec hargB).1
        have hle3f : BStateLe s3 st' := hWrapLe _ _ (fun _ _ => rfl) (fun _ _ => rfl) hwb
        have hbnF : bps.stFinal.needBigNat = true := ((hle12.trans (hle23.trans hle3f)).trans hBLe).flags.needBigNat (hs1 ▸ rfl)
        have hNotF : ∀ {Q : Prop}, bps.stFinal.needBigNat = false → Q := fun hF => absurd hbnF (by rw [hF]; decide)
        obtain ⟨_, dA, pA, h1, ext1, evA, hbtvrA, _⟩ :=
          eval_tArgBigE_fwd fc fw bps hfok henv (hcov a List.mem_cons_self) hvmCore rfl
            (bigArgSafe_of_static hvmMatch rfl hnnB.1) hargA ((hle23.trans hle3f).trans hBLe) heA hNotF hNotF trivial
        obtain ⟨_, dB, pB, h2, ext2, evB, hbtvrB, _⟩ :=
          eval_tArgBigE_fwd fc fw bps hfok (henv.extend ext1) (hcov b (List.mem_cons_of_mem _ List.mem_cons_self))
            hvmCore rfl (bigArgSafe_of_static hvmMatch rfl hnnB.2) hargB (hle3f.trans hBLe) heB hNotF hNotF trivial
        cases hbtvrA with
        | bigNat hlimA =>
          cases hbtvrB with
          | bigNat hlimB =>
            have kp := fw.kprim (Or.inr (Or.inr (bps.tier_eq_u64_of_needBigNat hbnF)))
            have hlimA2 := repLimbs_mono ext2 hlimA
            simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
            first
            | (obtain ⟨dK, h3, ext3, hfnK⟩ := kp.klimbs_beq_mk na nb pA pB h2 hlimA2 hlimB
               have evC : EvalExprN world (max (max dA dB) dK + 1) [] locals
                   (qualifyExprF F (callE "KernelPrim::klimbs_beq" [xa, xb])) h
                   (.field (if (na == nb) = true then (1 : F) else 0)) h3 := by
                 simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                 have hq : qualifyName "KernelPrim::klimbs_beq" = "KernelPrim::klimbs_beq" := rfl
                 rw [hq]
                 have hEqIf : (if (na == nb) = true then (1 : F) else 0) = (if na = nb then 1 else 0) := by
                   by_cases hE : na = nb <;> simp [hE]
                 rw [hEqIf]
                 exact mkF_call' hfnK (.cons (evA.mono (by omega)) (.cons (evB.mono (by omega)) .nil)) (by omega)
               obtain ⟨w, evW, hbtvrW, _⟩ :=
                 eval_wrapBigBool_poly _ _ (fun _ _ => rfl) (fun _ _ => rfl) hbt hwb evC hsem htok
               exact ⟨_, w, h3, (ext1.trans ext2).trans ext3, evW, hbtvrW, hNotF⟩)
            | (obtain ⟨dK, h3, ext3, hfnK⟩ := kp.klimbs_le_mk na nb pA pB h2 hlimA2 hlimB
               have evC : EvalExprN world (max (max dA dB) dK + 1) [] locals
                   (qualifyExprF F (callE "KernelPrim::klimbs_le" [xa, xb])) h
                   (.field (if decide (na ≤ nb) = true then (1 : F) else 0)) h3 := by
                 simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                 have hq : qualifyName "KernelPrim::klimbs_le" = "KernelPrim::klimbs_le" := rfl
                 rw [hq]
                 have hEqIf : (if decide (na ≤ nb) = true then (1 : F) else 0) = (if na ≤ nb then 1 else 0) := by
                   by_cases hE : na ≤ nb <;> simp [hE]
                 rw [hEqIf]
                 exact mkF_call' hfnK (.cons (evA.mono (by omega)) (.cons (evB.mono (by omega)) .nil)) (by omega)
               obtain ⟨w, evW, hbtvrW, _⟩ :=
                 eval_wrapBigBool_poly _ _ (fun _ _ => rfl) (fun _ _ => rfl) hbt hwb evC hsem htok
               exact ⟨_, w, h3, (ext1.trans ext2).trans ext3, evW, hbtvrW, hNotF⟩)
            | (obtain ⟨dK, h3, ext3, hfnK⟩ := kp.klimbs_lt_mk na nb pA pB h2 hlimA2 hlimB
               have evC : EvalExprN world (max (max dA dB) dK + 1) [] locals
                   (qualifyExprF F (callE "KernelPrim::klimbs_lt" [xa, xb])) h
                   (.field (if decide (na < nb) = true then (1 : F) else 0)) h3 := by
                 simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                 have hq : qualifyName "KernelPrim::klimbs_lt" = "KernelPrim::klimbs_lt" := rfl
                 rw [hq]
                 have hEqIf : (if decide (na < nb) = true then (1 : F) else 0) = (if na < nb then 1 else 0) := by
                   by_cases hE : na < nb <;> simp [hE]
                 rw [hEqIf]
                 exact mkF_call' hfnK (.cons (evA.mono (by omega)) (.cons (evB.mono (by omega)) .nil)) (by omega)
               obtain ⟨w, evW, hbtvrW, _⟩ :=
                 eval_wrapBigBool_poly _ _ (fun _ _ => rfl) (fun _ _ => rfl) hbt hwb evC hsem htok
               exact ⟨_, w, h3, (ext1.trans ext2).trans ext3, evW, hbtvrW, hNotF⟩)
      · have hHasBigF : (isBigArgPub vm a || isBigArgPub vm b) = false := Bool.eq_false_iff.mpr hHasBig
        by_cases hHasObj : (isObjArgPub vm a || isObjArgPub vm b) = true
        · -- Branch 2: `obj_nat_beq / obj_nat_ble / obj_nat_blt`
          have hnnO : isSafeArgCoerceBigPub cx f a (.base .obj) = true ∧ isSafeArgCoerceBigPub cx f b (.base .obj) = true := by
            unfold bigNoNarrowPrim bigNoNarrowPrimOf at hnn
            simp only [List.any_cons, List.any_nil, Bool.or_false, ← hEqBigA, ← hEqBigB, ← hEqObjA, ← hEqObjB,
              hHasBigF, hHasObj, Bool.false_eq_true, ↓reduceIte,
              List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hnn
            exact hnn.1
          simp only [hHasBigF, hHasObj, Bool.false_eq_true, ↓reduceIte] at hprimCmp
          obtain ⟨_, s1, hm1, hprimCmp⟩ := bBind_ok_inv hprimCmp
          have hs1 := bMarkObjToKlimbs_ok_inv hm1 (fun _ => rfl)
          obtain ⟨xa, s2, hargA, hprimCmp⟩ := bBind_ok_inv hprimCmp
          obtain ⟨xb, s3, hargB, hprimCmp⟩ := bBind_ok_inv hprimCmp
          have hle12 : BStateLe s1 s2 := (BigNatWholeProof.tArgBigE_spec hargA).1
          have hle23 : BStateLe s2 s3 := (BigNatWholeProof.tArgBigE_spec hargB).1
          -- Each comparison branch (`beq`, `ble`, `blt`) marks its flag(s) and invokes `wrapBigBool`:
          first
          | (obtain ⟨_, s4, hmA, hwb⟩ := bBind_ok_inv hprimCmp
             have hs4 := bMarkState_ok_inv hmA (fun _ _ => rfl)
             have hle34 : BStateLe s3 s4 := by
               rw [hs4]; exact ⟨TypedBackward.TStateLe.refl _, by constructor <;> first | exact id | exact fun _ => rfl⟩
             have hle4f : BStateLe s4 st' := hWrapLe _ _ (fun _ _ => rfl) (fun _ _ => rfl) hwb
             have hle1f : BStateLe s1 bps.stFinal := ((hle12.trans (hle23.trans (hle34.trans hle4f))).trans hBLe)
             have hbnF : bps.stFinal.needBigNat = true := hle1f.flags.needBigNat (hs1 ▸ rfl)
             have ho2kF : bps.stFinal.needObjToKlimbs = true := hle1f.flags.needObjToKlimbs (hs1 ▸ rfl)
             have hobjF : lp.demand.needObj = true := bps.hDemand ▸ hle1f.base.demand.needObj (hs1 ▸ rfl)
             have hneedBeq : bps.stFinal.needObjNatBeq = true := (hle4f.trans hBLe).flags.needObjNatBeq (hs4 ▸ rfl)
             have hNotF : ∀ {Q : Prop}, bps.stFinal.needBigNat = false → Q := fun hF => absurd hbnF (by rw [hF]; decide)
             obtain ⟨_, dA, wa, h1, ext1, evA, hbtvrA, _⟩ :=
               eval_tArgBigE_fwd fc fw bps hfok henv (hcov a List.mem_cons_self) hvmCore rfl
                 (bigArgSafe_of_static hvmMatch rfl hnnO.1) hargA (((hle23.trans hle34).trans hle4f).trans hBLe)
                 heA hNotF hNotF trivial
             obtain ⟨_, dB, wb, h2, ext2, evB, hbtvrB, _⟩ :=
               eval_tArgBigE_fwd fc fw bps hfok (henv.extend ext1) (hcov b (List.mem_cons_of_mem _ List.mem_cons_self))
                 hvmCore rfl (bigArgSafe_of_static hvmMatch rfl hnnO.2) hargB ((hle34.trans hle4f).trans hBLe)
                 heB hNotF hNotF trivial
             have hbtvrA2 := hbtvrA.extend ext2
             have hwfA := BTVR.wellFormed_safe fw.enumsOk hbtvrA2 hobjF (Or.inl (bps.hHasObjBN (bps.hDemand.symm ▸ hobjF) hbnF))
             have hwfB := BTVR.wellFormed_safe fw.enumsOk hbtvrB hobjF (Or.inl (bps.hHasObjBN (bps.hDemand.symm ▸ hobjF) hbnF))
             cases hbtvrA2 with
             | obj hbvrA =>
               cases hbtvrB with
               | obj hbvrB =>
                 have kp := fw.kprim (Or.inr (Or.inr (bps.tier_eq_u64_of_needBigNat hbnF)))
                 have hpO2K := bps.providesObjToKlimbs fw (Or.inl ho2kF)
                 simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
                 obtain ⟨dK, h3, ext3, hfnK⟩ := evalFnN_objNatBeq_fwd fc kp hpO2K
                   (bps.providesObjNatBeq fw hneedBeq) hwfA hwfB hbvrA hbvrB
                 have evC : EvalExprN world (max (max dA dB) dK + 1) [] locals
                     (qualifyExprF F (callE "obj_nat_beq" [xa, xb])) h
                     (.field (if (na == nb) = true then (1 : F) else 0)) h3 := by
                   simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                   have hq : qualifyName "obj_nat_beq" = qualified "obj_nat_beq" := rfl
                   rw [hq]
                   have hEqIf : (if (na == nb) = true then (1 : F) else 0) = (if na = nb then 1 else 0) := by
                     by_cases hE : na = nb <;> simp [hE]
                   rw [hEqIf]
                   exact mkF_call' hfnK (.cons (evA.mono (by omega)) (.cons (evB.mono (by omega)) .nil)) (by omega)
                 obtain ⟨w, evW, hbtvrW, _⟩ :=
                   eval_wrapBigBool_poly _ _ (fun _ _ => rfl) (fun _ _ => rfl) hbt hwb evC hsem htok
                 exact ⟨_, w, h3, (ext1.trans ext2).trans ext3, evW, hbtvrW, hNotF⟩)
          | (obtain ⟨_, s3a, hmA, hprimCmp⟩ := bBind_ok_inv hprimCmp
             have hs3a := bMark_ok_inv hmA (fun _ _ => rfl)
             obtain ⟨_, s4, hmB, hwb⟩ := bBind_ok_inv hprimCmp
             have hs4 := bMarkState_ok_inv hmB (fun _ _ => rfl)
             have hle34 : BStateLe s3 s4 := by
               rw [hs4, hs3a]
               exact ⟨⟨le_refl _, le_refl _, rfl, { DemandLe.refl _ with needSubBorrow56 := fun _ => rfl }⟩,
                 by constructor <;> first | exact id | exact fun _ => rfl⟩
             have hle4f : BStateLe s4 st' := hWrapLe _ _ (fun _ _ => rfl) (fun _ _ => rfl) hwb
             have hle1f : BStateLe s1 bps.stFinal := ((hle12.trans (hle23.trans (hle34.trans hle4f))).trans hBLe)
             have hbnF : bps.stFinal.needBigNat = true := hle1f.flags.needBigNat (hs1 ▸ rfl)
             have ho2kF : bps.stFinal.needObjToKlimbs = true := hle1f.flags.needObjToKlimbs (hs1 ▸ rfl)
             have hobjF : lp.demand.needObj = true := bps.hDemand ▸ hle1f.base.demand.needObj (hs1 ▸ rfl)
             have hneedSB : bps.stFinal.base.demand.needSubBorrow56 = true :=
               (hle4f.trans hBLe).base.demand.needSubBorrow56 (by rw [hs4, hs3a])
             have hNotF : ∀ {Q : Prop}, bps.stFinal.needBigNat = false → Q := fun hF => absurd hbnF (by rw [hF]; decide)
             obtain ⟨_, dA, wa, h1, ext1, evA, hbtvrA, _⟩ :=
               eval_tArgBigE_fwd fc fw bps hfok henv (hcov a List.mem_cons_self) hvmCore rfl
                 (bigArgSafe_of_static hvmMatch rfl hnnO.1) hargA (((hle23.trans hle34).trans hle4f).trans hBLe)
                 heA hNotF hNotF trivial
             obtain ⟨_, dB, wb, h2, ext2, evB, hbtvrB, _⟩ :=
               eval_tArgBigE_fwd fc fw bps hfok (henv.extend ext1) (hcov b (List.mem_cons_of_mem _ List.mem_cons_self))
                 hvmCore rfl (bigArgSafe_of_static hvmMatch rfl hnnO.2) hargB ((hle34.trans hle4f).trans hBLe)
                 heB hNotF hNotF trivial
             have hbtvrA2 := hbtvrA.extend ext2
             have hwfA := BTVR.wellFormed_safe fw.enumsOk hbtvrA2 hobjF (Or.inl (bps.hHasObjBN (bps.hDemand.symm ▸ hobjF) hbnF))
             have hwfB := BTVR.wellFormed_safe fw.enumsOk hbtvrB hobjF (Or.inl (bps.hHasObjBN (bps.hDemand.symm ▸ hobjF) hbnF))
             cases hbtvrA2 with
             | obj hbvrA =>
               cases hbtvrB with
               | obj hbvrB =>
                 have kp := fw.kprim (Or.inr (Or.inr (bps.tier_eq_u64_of_needBigNat hbnF)))
                 have hpO2K := bps.providesObjToKlimbs fw (Or.inl ho2kF)
                 have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hneedSB]))
                 have hSB : ∀ {x y : Nat}, x < natLimit → y < natLimit → ∀ (h0 : Heap F),
                     EvalFnN world 2 (qualified "sub_borrow_56") [.field (x : F), .field (y : F)] h0
                       (.tuple [.field ((x - y : Nat) : F), .field ((if y ≤ x then 1 else 0 : Nat) : F)]) h0 :=
                   fun hx hy h0 => evalFnN_sub_borrow_56_mk fw.hints hbc (bps.providesSubBorrow56 fw hneedSB) hx hy h0
                 simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
                 first
                 | (have hneedBle : bps.stFinal.needObjNatBle = true := (hle4f.trans hBLe).flags.needObjNatBle (hs4 ▸ rfl)
                    obtain ⟨dK, h3, ext3, hfnK⟩ := evalFnN_objNatBle_fwd kp hSB hpO2K
                      (bps.providesObjNatBle fw hneedBle) hwfA hwfB hbvrA hbvrB
                    have evC : EvalExprN world (max (max dA dB) dK + 1) [] locals
                        (qualifyExprF F (callE "obj_nat_ble" [xa, xb])) h
                        (.field (if decide (na ≤ nb) = true then (1 : F) else 0)) h3 := by
                      simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                      have hq : qualifyName "obj_nat_ble" = qualified "obj_nat_ble" := rfl
                      rw [hq]
                      have hEqIf : (if decide (na ≤ nb) = true then (1 : F) else 0) = (if na ≤ nb then 1 else 0) := by
                        by_cases hE : na ≤ nb <;> simp [hE]
                      rw [hEqIf]
                      exact mkF_call' hfnK (.cons (evA.mono (by omega)) (.cons (evB.mono (by omega)) .nil)) (by omega)
                    obtain ⟨w, evW, hbtvrW, _⟩ :=
                      eval_wrapBigBool_poly _ _ (fun _ _ => rfl) (fun _ _ => rfl) hbt hwb evC hsem htok
                    exact ⟨_, w, h3, (ext1.trans ext2).trans ext3, evW, hbtvrW, hNotF⟩)
                 | (have hneedBlt : bps.stFinal.needObjNatBlt = true := (hle4f.trans hBLe).flags.needObjNatBlt (hs4 ▸ rfl)
                    obtain ⟨dK, h3, ext3, hfnK⟩ := evalFnN_objNatBlt_fwd kp hSB hpO2K
                      (bps.providesObjNatBlt fw hneedBlt) hwfA hwfB hbvrA hbvrB
                    have evC : EvalExprN world (max (max dA dB) dK + 1) [] locals
                        (qualifyExprF F (callE "obj_nat_blt" [xa, xb])) h
                        (.field (if decide (na < nb) = true then (1 : F) else 0)) h3 := by
                      simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                      have hq : qualifyName "obj_nat_blt" = qualified "obj_nat_blt" := rfl
                      rw [hq]
                      have hEqIf : (if decide (na < nb) = true then (1 : F) else 0) = (if na < nb then 1 else 0) := by
                        by_cases hE : na < nb <;> simp [hE]
                      rw [hEqIf]
                      exact mkF_call' hfnK (.cons (evA.mono (by omega)) (.cons (evB.mono (by omega)) .nil)) (by omega)
                    obtain ⟨w, evW, hbtvrW, _⟩ :=
                      eval_wrapBigBool_poly _ _ (fun _ _ => rfl) (fun _ _ => rfl) hbt hwb evC hsem htok
                    exact ⟨_, w, h3, (ext1.trans ext2).trans ext3, evW, hbtvrW, hNotF⟩))
        · -- Branch 3: base field-nat comparison via `liftBase (TypedLower.tPrimE ...)`
          have hHasObjF : (isObjArgPub vm a || isObjArgPub vm b) = false := Bool.eq_false_iff.mpr hHasObj
          cases target with
          | bigNat => simp [isBoolTargetBigPub] at hbt
          | base tr =>
            simp only [hHasBigF, hHasObjF, Bool.false_eq_true, ↓reduceIte] at hprimCmp
            have hbase := bLiftBase_ok_inv hprimCmp (fun _ _ => rfl)
            have hdem : DemandLe st'.base.demand bps.stFinal.base.demand := hBLe.base.demand
            have hnoBO : ∀ x ∈ [a, b], isBigArgPub vm x = false ∧ isObjArgPub vm x = false := by
              simp only [Bool.or_eq_false_iff] at hHasBigF hHasObjF
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨hHasBigF.1, hHasObjF.1⟩
              · rcases List.mem_singleton.mp hx' with rfl; exact ⟨hHasBigF.2, hHasObjF.2⟩
            obtain ⟨_, d, w, ev, hbtvr, hwnb⟩ := eval_baseNatPrimE_complete fc fw bps hfreshVm henv hcov hvmCore
              hvmMatch htCore hallow hnoBO hbase hdem heval ⟨hov, hnn⟩ htok
            exact ⟨d, w, h, Heap.Extends.refl h, ev, hbtvr, fun hF => ⟨(hnoBN hF).1, hwnb⟩⟩
    · unfold bigOverflowFreePrim bigOverflowFreePrimOf at hov; cases hov
  | word w wop =>
    cases w with
    | w16 | w32 | w64 => simp [bigAllowedPrim] at hallow
    | w8 =>
      cases wop with
      | ofNat =>
        rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
        · have := word_eval_arity_eq heval; simp [Src.WordOp.arity] at this
        · obtain ⟨va, heA, hpr⟩ := prim_eval1_inv heval
          obtain ⟨na, rfl, hsem⟩ := prim_natOp1_inv rfl hpr
          have hveq : v = .lit (.nat (na % 256)) := by
            simpa [Prim.sem, Lam.wordSem, Src.WordOp.arity, Src.WordOp.isDecision, Src.WordOp.eval,
              Src.Width.size, Src.Width.bits, Src.WordResult.val] using hsem
          subst hveq
          have hSafeOut : isSafeCoerceBig (.base .w8) target = true := by
            unfold bigNoNarrowPrim bigNoNarrowPrimOf at hnn; exact hnn
          have hmod256 : na % 256 < 256 := Nat.mod_lt na (by omega)
          have hlimMod : ValWithinLimit (.lit (.nat (na % 256))) :=
            .nat (lt_trans hmod256 (by unfold natLimit; omega))
          cases a with
          | lit l =>
            cases l with
            | nat n =>
              simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at heA; subst n
              unfold tPrimBigE at hprim; dsimp only at hprim
              have evLit : EvalExprN world 0 [] locals (qualifyExprF F (litE (na % 256))) h
                  (.field ((na % 256 : Nat) : F)) h := by
                simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .literal
              obtain ⟨d1, w', h', _, ext1, ev1, hbtvr1, hnb1⟩ :=
                eval_coerceBigE_fwd fc fw bps hfok hprim rfl htCore hSafeOut hBLe
                  (fun hF => ⟨(hnoBN hF).1, rfl⟩) (fun _ => hlimMod) htok evLit (.w8 hmod256)
              exact ⟨d1, w', h', ext1, ev1, hbtvr1, hnb1⟩
            | str _ => simp [Arg.eval] at heA
          | var x =>
            have hW64F : isW64ArgPub vm (.var x) = false := isW64ArgPub_false_of_bvmCore hvmCore (.var x)
            have hprimOf := ite_ofNat_elim
              (by cases vm.lookup x <;> rfl)
              (by cases vm.lookup x <;> rfl)
              (by cases vm.lookup x <;> rfl)
              hW64F
              (by unfold tPrimBigE at hprim; dsimp only at hprim; exact hprim)
            by_cases hBig : isBigArgPub vm (.var x) = true
            · simp only [hBig, ↓reduceIte] at hprimOf
              obtain ⟨_, s1, hm1, hprimOf⟩ := bBind_ok_inv hprimOf
              have hs1 := bMarkBigNat_ok_inv hm1 (fun _ => rfl)
              obtain ⟨xa, s2, hargA, hco⟩ := bBind_ok_inv hprimOf
              have hle12 : BStateLe s1 s2 := (BigNatWholeProof.tArgBigE_spec hargA).1
              have hle2f : BStateLe s2 st' := (BigNatWholeProof.coerceBigE_spec hco).1
              have hbnF : bps.stFinal.needBigNat = true := ((hle12.trans hle2f).trans hBLe).flags.needBigNat (hs1 ▸ rfl)
              have hNotF : ∀ {Q : Prop}, bps.stFinal.needBigNat = false → Q := fun hF => absurd hbnF (by rw [hF]; decide)
              have hSafeA : BigArgSafe vm (.var x) .bigNat := fun nx rx hl => by
                simp only [isBigArgPub, hl] at hBig
                cases rx with | bigNat => rfl | base _ => cases hBig
              obtain ⟨_, dA, pA, h1, ext1, evA, hbtvrA, _⟩ :=
                eval_tArgBigE_fwd fc fw bps hfok henv (hcov (.var x) List.mem_cons_self) hvmCore rfl
                  hSafeA hargA (hle2f.trans hBLe) heA hNotF hNotF trivial
              cases hbtvrA with
              | bigNat hlimA =>
                have kp := fw.kprim (Or.inr (Or.inr (bps.tier_eq_u64_of_needBigNat hbnF)))
                obtain ⟨dK, h2, ext2, hfnK⟩ := kp.klimbs_low_u8_mk na pA h1 hlimA
                have evLow : EvalExprN world (max dA dK + 1) [] locals
                    (qualifyExprF F (callE "KernelPrim::klimbs_low_u8" [xa])) h
                    (.field ((na % 256 : Nat) : F)) h2 := by
                  simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                  have hq : qualifyName "KernelPrim::klimbs_low_u8" = "KernelPrim::klimbs_low_u8" := rfl
                  rw [hq]
                  exact mkF_call' hfnK (.cons (evA.mono (by omega)) .nil) (by omega)
                obtain ⟨d1, w', h', _, ext3, ev1, hbtvr1, _⟩ :=
                  eval_coerceBigE_fwd fc fw bps hfok hco rfl htCore hSafeOut hBLe
                    hNotF hNotF htok evLow (.w8 hmod256)
                exact ⟨d1, w', h', (ext1.trans ext2).trans ext3, ev1, hbtvr1, hNotF⟩
            · have hBigF : isBigArgPub vm (.var x) = false := Bool.eq_false_iff.mpr hBig
              simp only [hBigF, Bool.false_eq_true, ↓reduceIte] at hprimOf
              by_cases hObj : isObjArgPub vm (.var x) = true
              · simp only [hObj, ↓reduceIte] at hprimOf
                obtain ⟨_, s1, hm1, hprimOf⟩ := bBind_ok_inv hprimOf
                have hs1 := bMarkBigNat_ok_inv hm1 (fun _ => rfl)
                obtain ⟨_, s2, hm2, hprimOf⟩ := bBind_ok_inv hprimOf
                have hs2 := bMark_ok_inv hm2 (fun _ _ => rfl)
                obtain ⟨xa, s3, hargA, hprimOf⟩ := bBind_ok_inv hprimOf
                obtain ⟨_, s3a, hm3, hco⟩ := bBind_ok_inv hprimOf
                have hs3a := bMarkState_ok_inv hm3 (fun _ _ => rfl)
                have hle12 : BStateLe s1 s2 := by
                  rw [hs2]; exact ⟨⟨le_refl _, le_refl _, rfl, { DemandLe.refl _ with needObj := fun _ => rfl }⟩, bFlagsLe_updBase _ _⟩
                have hle23 : BStateLe s2 s3 := (BigNatWholeProof.tArgBigE_spec hargA).1
                have hle34 : BStateLe s3 s3a := by
                  rw [hs3a]; exact ⟨TypedBackward.TStateLe.refl _, by constructor <;> first | exact id | exact fun _ => rfl⟩
                have hle4f : BStateLe s3a st' := (BigNatWholeProof.coerceBigE_spec hco).1
                have hbnF : bps.stFinal.needBigNat = true :=
                  ((hle12.trans (hle23.trans (hle34.trans hle4f))).trans hBLe).flags.needBigNat (hs1 ▸ rfl)
                have hobjF : lp.demand.needObj = true :=
                  bps.hDemand ▸ ((hle23.trans (hle34.trans hle4f)).trans hBLe).base.demand.needObj (hs2 ▸ rfl)
                have hlowF : bps.stFinal.needObjLowU8 = true :=
                  (hle4f.trans hBLe).flags.needObjLowU8 (hs3a ▸ rfl)
                have hNotF : ∀ {Q : Prop}, bps.stFinal.needBigNat = false → Q := fun hF => absurd hbnF (by rw [hF]; decide)
                have hSafeA : BigArgSafe vm (.var x) (.base .obj) := fun nx rx hl => by
                  simp only [isObjArgPub, hl] at hObj
                  cases rx with
                  | bigNat => cases hObj
                  | base r => cases r with | obj => rfl | _ => cases hObj
                obtain ⟨_, dA, wa, h1, ext1, evA, hbtvrA, _⟩ :=
                  eval_tArgBigE_fwd fc fw bps hfok henv (hcov (.var x) List.mem_cons_self) hvmCore rfl
                    hSafeA hargA ((hle34.trans hle4f).trans hBLe) heA hNotF hNotF trivial
                have hwfA := BTVR.wellFormed_safe fw.enumsOk hbtvrA hobjF (Or.inl (bps.hHasObjBN (bps.hDemand.symm ▸ hobjF) hbnF))
                cases hbtvrA with
                | obj hbvrA =>
                  have ht64 := bps.tier_eq_u64_of_needBigNat hbnF
                  obtain ⟨dK, h2, ext2, hfnK⟩ := evalFnN_objLowU8_fwd (fw.kprim (Or.inr (Or.inr ht64)))
                    (fw.u8u64 ht64) (bps.providesObjLowU8 fw hlowF) hwfA hbvrA
                  have evLow : EvalExprN world (max dA dK + 1) [] locals
                      (qualifyExprF F (callE "obj_low_u8" [xa])) h
                      (.field ((na % 256 : Nat) : F)) h2 := by
                    simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                    have hq : qualifyName "obj_low_u8" = qualified "obj_low_u8" := rfl
                    rw [hq]
                    exact mkF_call' hfnK (.cons (evA.mono (by omega)) .nil) (by omega)
                  obtain ⟨d1, w', h', _, ext3, ev1, hbtvr1, _⟩ :=
                    eval_coerceBigE_fwd fc fw bps hfok hco rfl htCore hSafeOut hBLe
                      hNotF hNotF htok evLow (.w8 hmod256)
                  exact ⟨d1, w', h', (ext1.trans ext2).trans ext3, ev1, hbtvr1, hNotF⟩
              · have hObjF : isObjArgPub vm (.var x) = false := Bool.eq_false_iff.mpr hObj
                simp only [hObjF, Bool.false_eq_true, ↓reduceIte] at hprimOf
                obtain ⟨e0, s1, hlb, hco⟩ := bBind_ok_inv hprimOf
                have hbase := bLiftBase_ok_inv hlb (fun _ _ => rfl)
                have hle1f : BStateLe s1 st' := (BigNatWholeProof.coerceBigE_spec hco).1
                have hdem1 : DemandLe s1.base.demand bps.stFinal.base.demand := (hle1f.trans hBLe).base.demand
                have hnoBO : ∀ y ∈ [Arg.var x], isBigArgPub vm y = false ∧ isObjArgPub vm y = false := by
                  intro y hy; rcases List.mem_singleton.mp hy with rfl; exact ⟨hBigF, hObjF⟩
                obtain ⟨_, d0, w0, ev0, hbtvr0, hwnb0⟩ :=
                  eval_baseNatPrimE_complete fc fw bps hfreshVm henv hcov hvmCore hvmMatch rfl hallow hnoBO
                    hbase hdem1 heval ⟨rfl, trivial⟩ trivial
                obtain ⟨d1, w', h', _, ext1, ev1, hbtvr1, hnb1⟩ :=
                  eval_coerceBigE_fwd fc fw bps hfok hco rfl htCore hSafeOut hBLe
                    (fun hF => ⟨(hnoBN hF).1, hwnb0⟩) (fun _ => hlimMod) htok ev0 hbtvr0
                exact ⟨d1, w', h', ext1, ev1, hbtvr1, hnb1⟩
          | erased => simp [Arg.eval] at heA
        · have := word_eval_arity_eq heval; simp [Src.WordOp.arity] at this
      | toNat =>
        rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
        · have := word_eval_arity_eq heval; simp [Src.WordOp.arity] at this
        · obtain ⟨va, heA, hpr⟩ := prim_eval1_inv heval
          obtain ⟨na, rfl, hsem⟩ := prim_natOp1_inv rfl hpr
          simp only [Prim.sem, Lam.wordSem, Src.WordOp.arity, Src.WordOp.isDecision, Src.WordOp.eval,
            Src.Width.size, Src.Width.bits, Src.WordResult.val,
            show (1 != 1 || false) = false by decide, Bool.false_eq_true, ↓reduceIte,
            show (2 ^ 8 : Nat) = 256 from rfl] at hsem
          have hna256 : na < 256 := by
            by_cases hlt : na < 256
            · exact hlt
            · simp [hlt] at hsem
          have hveq : v = .lit (.nat na) := by simpa [hna256] using hsem
          subst hveq
          unfold bigNoNarrowPrim bigNoNarrowPrimOf at hnn
          simp only [bigWordRepOf, Bool.and_eq_true] at hnn
          unfold tPrimBigE at hprim; dsimp only at hprim
          obtain ⟨xa, s1, hargA, hco⟩ := bBind_ok_inv hprim
          have hle1f : BStateLe s1 st' := (BigNatWholeProof.coerceBigE_spec hco).1
          have hlimNa : ValWithinLimit (.lit (.nat na)) := .nat (lt_trans hna256 (by unfold natLimit; omega))
          obtain ⟨_, d0, w0, h1, ext1, ev0, hbtvr0, hnb0⟩ :=
            eval_tArgBigE_fwd fc fw bps hfok henv (hcov a List.mem_cons_self) hvmCore rfl
              (bigArgSafe_of_static hvmMatch rfl hnn.1) hargA (hle1f.trans hBLe) heA
              hnoBN (fun _ => hlimNa) trivial
          obtain ⟨d1, w', h', _, ext2, ev1, hbtvr1, hnb1⟩ :=
            eval_coerceBigE_fwd fc fw bps hfok hco rfl htCore hnn.2 hBLe
              hnb0 (fun _ => hlimNa) htok ev0 hbtvr0
          exact ⟨d1, w', h', ext1.trans ext2, ev1, hbtvr1, hnb1⟩
        · have := word_eval_arity_eq heval; simp [Src.WordOp.arity] at this
      | land | lor | xor =>
        rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · have := word_eval_arity_eq heval; simp [Src.WordOp.arity] at this
        · have := word_eval_arity_eq heval; simp [Src.WordOp.arity] at this
        · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
          obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
          unfold bigNoNarrowPrim bigNoNarrowPrimOf at hnn
          simp only [bigWordRepOf, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Src.WordOp.isDecision,
            Bool.false_eq_true, ↓reduceIte] at hnn
          obtain ⟨hnbA, hnoA⟩ := isSafeArgCoerceBigPub_w8_not_bigObj hnn.1.1
          obtain ⟨hnbB, hnoB⟩ := isSafeArgCoerceBigPub_w8_not_bigObj hnn.1.2
          have hBigAF : isBigArgPub vm a = false := by rw [isBigArgPub_eq_static hvmDom hvmMatch heA]; exact hnbA
          have hBigBF : isBigArgPub vm b = false := by rw [isBigArgPub_eq_static hvmDom hvmMatch heB]; exact hnbB
          have hObjAF : isObjArgPub vm a = false := by rw [isObjArgPub_eq_static_nat hvmDom hvmMatch heA]; exact hnoA
          have hObjBF : isObjArgPub vm b = false := by rw [isObjArgPub_eq_static_nat hvmDom hvmMatch heB]; exact hnoB
          have hnoOB : ∀ y ∈ [a, b], isObjArgPub vm y = false ∧ isBigArgPub vm y = false := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact ⟨hObjAF, hBigAF⟩
            · rcases List.mem_singleton.mp hy' with rfl; exact ⟨hObjBF, hBigBF⟩
          have hprimW := ite_w8Bit_false_elim
            (fun y => by cases y with | var z => cases vm.lookup z <;> rfl | lit l => cases l <;> rfl | erased => rfl)
            (fun y => by cases y with | var z => cases vm.lookup z <;> rfl | lit l => cases l <;> rfl | erased => rfl)
            hnoOB (by unfold tPrimBigE at hprim; exact hprim)
          obtain ⟨e0, s1, hlb, hco⟩ := bBind_ok_inv hprimW
          have hbase := bLiftBase_ok_inv hlb (fun _ _ => rfl)
          have hle1f : BStateLe s1 st' := (BigNatWholeProof.coerceBigE_spec hco).1
          have hdem1 : DemandLe s1.base.demand bps.stFinal.base.demand := (hle1f.trans hBLe).base.demand
          have hnoBO : ∀ y ∈ [a, b], isBigArgPub vm y = false ∧ isObjArgPub vm y = false :=
            fun y hy => ⟨(hnoOB y hy).2, (hnoOB y hy).1⟩
          have hv256 : ∃ m, v = .lit (.nat m) ∧ m < 256 := by
            simp only [Prim.sem, Lam.wordSem, Src.WordOp.arity, Src.WordOp.isDecision, Src.WordOp.eval,
              Src.Width.size, Src.Width.bits, Src.WordResult.val,
              show (2 != 2 || false) = false by decide, Bool.false_eq_true, ↓reduceIte,
              show (2 ^ 8 : Nat) = 256 from rfl] at hsem
            by_cases hlt : (decide (na < 256) && decide (nb < 256)) = true
            · simp only [hlt, ↓reduceIte] at hsem
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
              first
              | exact ⟨na &&& nb, hsem, Nat.and_lt_two_pow na (n := 8) hlt.2⟩
              | exact ⟨na ||| nb, hsem, Nat.or_lt_two_pow (n := 8) hlt.1 hlt.2⟩
              | exact ⟨na ^^^ nb, hsem, Nat.xor_lt_two_pow (n := 8) hlt.1 hlt.2⟩
            · simp [hlt] at hsem
          obtain ⟨m, hvEq, hm256⟩ := hv256
          have htokW8 : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat (.base .w8) v := trivial
          have hlimV : ValWithinLimit v := by
            rw [hvEq]; exact .nat (lt_trans hm256 (by unfold natLimit; omega))
          obtain ⟨_, d0, w0, ev0, hbtvr0, hwnb0⟩ :=
            eval_baseNatPrimE_complete fc fw bps hfreshVm henv hcov hvmCore hvmMatch rfl hallow hnoBO
              hbase hdem1 heval ⟨rfl, by simp [baseW8PrimDom, hnn.1.1, hnn.1.2]⟩ htokW8
          obtain ⟨d1, w', h', _, ext1, ev1, hbtvr1, hnb1⟩ :=
            eval_coerceBigE_fwd fc fw bps hfok hco rfl htCore hnn.2 hBLe
              (fun hF => ⟨(hnoBN hF).1, hwnb0⟩) (fun _ => hlimV) htok ev0 hbtvr0
          exact ⟨d1, w', h', ext1, ev1, hbtvr1, hnb1⟩
        · have := word_eval_arity_eq heval; simp [Src.WordOp.arity] at this
      | add | sub | mul | div | mod | shiftLeft | shiftRight | complement | neg
      | decEq | decLt | decLe | convert _ | clz64 | mulWideLo | mulWideHi
      | divWideQ | divWideR | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
        simp [bigAllowedPrim] at hallow
  | arr _ => simp [bigAllowedPrim] at hallow


end


end IxCC.AiurBackend.BigNatForward
