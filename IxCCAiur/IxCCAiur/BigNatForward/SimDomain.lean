import IxCCAiur.BigNatForward.World
import IxCCAiur.TypedForward.Case
import IxCCAiur.TypedBackward

/-! # `BigNatForward` Forward Simulation Shard: `SimDomain` -/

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


namespace Internal
end Internal
open Internal

section

/-- Public mirror of `BigNatLower.wordRepOf`. -/
def bigWordRepOf : IxCC.Src.Width → Rep
  | .w8 => .w8
  | .w16 => .w16
  | .w32 => .w32
  | .w64 => .w64


/-- Public mirror of `BigNatLower.bigArgRepOf`. -/
def bigArgRepOfPub (cx : BigCx) (f : FunId) : Arg → BigRep
  | .var x => cx.varRep f x
  | .lit (.nat n) => if n < natLimit then .base (.nat (n + 1)) else .bigNat
  | .lit (.str _) => .base .obj
  | .erased => .base .irr


/-- Public mirror of `BigNatLower.isBoolTargetBig`. -/
def isBoolTargetBigPub : BigRep → Bool
  | .base (.enum _) | .base .obj => true
  | _ => false


/-- Public mirror of `BigNatLower.isSafeArgCoerceBig`. -/
def isSafeArgCoerceBigPub (cx : BigCx) (f : FunId) (a : Arg) (target : BigRep) : Bool :=
  match a, target with
  | .lit (.nat _), .bigNat => true
  | .lit (.nat n), .base .w64 => decide (n < 2 ^ 64)
  | _, _ => isSafeCoerceBig (bigArgRepOfPub cx f a) target


/-- Public mirror of `BigNatLower.litFitsBigTarget`. -/
def litFitsBigTargetPub (a : Arg) (target : BigRep) : Bool :=
  match a, target with
  | .lit (.nat _), .bigNat => true
  | .lit (.nat n), .base .w64 => decide (n < 2 ^ 64)
  | .lit (.nat n), .base .w32 => decide (n < 2 ^ 32)
  | .lit (.nat n), .base .w16 => decide (n < 65536)
  | .lit (.nat n), .base .w8 => decide (n < 256)
  | .lit (.nat n), .base (.nat b) => decide (n < min b natLimit)
  | .lit (.nat n), .base .obj => decide (n < natLimit)
  | _, _ => true


/-- Parameterized mirror of `BigNatLower.overflowFreePrim` (abstracting private helpers). -/
def bigOverflowFreePrimOf (fAR : BigCx → FunId → Arg → BigRep) (fLF : Arg → BigRep → Bool)
    (fBT : BigRep → Bool) (fWR : IxCC.Src.Width → Rep)
    (cx : BigCx) (f : FunId) (op : Prim) (as : List Arg) (target : BigRep) : Bool :=
  let hasBigOrW64OrObj := as.any fun a =>
    match fAR cx f a with
    | .bigNat | .base .w64 | .base .obj => true
    | _ => false
  match op with
  | .natAdd =>
    match as with
    | [a, b] =>
      if target == .bigNat then true
      else if hasBigOrW64OrObj then false
      else
        let ra := fAR cx f a
        let rb := fAR cx f b
        ra.isFieldNat && rb.isFieldNat &&
        (ra.fieldBound + rb.fieldBound ≤ natLimit ||
         TypedLower.isLitNat 0 a || TypedLower.isLitNat 0 b)
    | _ => false
  | .natMul =>
    match as with
    | [a, b] =>
      if target == .bigNat then true
      else if hasBigOrW64OrObj then false
      else
        let ra := fAR cx f a
        let rb := fAR cx f b
        ra.isFieldNat && rb.isFieldNat &&
        (ra.fieldBound * rb.fieldBound ≤ natLimit ||
         TypedLower.isLitNat 0 a || TypedLower.isLitNat 0 b ||
         TypedLower.isLitNat 1 a || TypedLower.isLitNat 1 b)
    | _ => false
  | .natPow =>
    match as with
    | [a, b] =>
      if target == .bigNat then true
      else if hasBigOrW64OrObj then false
      else
        let ra := fAR cx f a
        let rb := fAR cx f b
        ra.isFieldNat && rb.isFieldNat &&
        (TypedLower.isLitNat 0 b || TypedLower.isLitNat 1 b ||
         TypedLower.isLitNat 0 a || TypedLower.isLitNat 1 a)
    | _ => false
  | .natShl =>
    match as with
    | [a, b] =>
      if target == .bigNat then true
      else if hasBigOrW64OrObj then false
      else
        let ra := fAR cx f a
        let rb := fAR cx f b
        ra.isFieldNat && rb.isFieldNat &&
        (TypedLower.isLitNat 0 a || TypedLower.isLitNat 0 b ||
         match b with
         | .lit (.nat k) => k < 56 && ra.fieldBound * (2 ^ k) ≤ natLimit
         | _ => false)
    | _ => false
  | .natPred =>
    match as with
    | [a] =>
      if target == .bigNat then true
      else !hasBigOrW64OrObj && (fAR cx f a).isFieldNat
    | _ => false
  | .natSub | .natDiv | .natMod | .natGcd | .natLand | .natLor | .natXor | .natShr =>
    match as with
    | [a, b] =>
      if target == .bigNat then true
      else !hasBigOrW64OrObj && (fAR cx f a).isFieldNat && (fAR cx f b).isFieldNat
    | _ => false
  | .natBeq | .natBle | .natBlt =>
    match as with
    | [_, _] => fBT target
    | _ => false
  | .word w wop =>
    let wr : BigRep := .base (fWR w)
    match wop, as with
    | .ofNat, [a] =>
      match a with
      | .lit (.nat _) => true
      | _ =>
        match fAR cx f a with
        | .bigNat | .base .w64 | .base .w32 | .base .w16 | .base .w8 | .base (.nat _) | .base .obj => true
        | _ => false
    | .toNat, [a] =>
      fLF a wr &&
      match w with
      | .w64 => target == .bigNat || target == .base .w64 || target == .base .obj
      | _ => true
    | .convert w', [a] =>
      fLF a wr &&
      match w' with
      | .w64 => target == .bigNat || target == .base .w64 || target == .base .obj
      | _ => true
    | _, _ =>
      as.all (fLF · wr) &&
      (if wop.isDecision then fBT target
       else match w with
         | .w64 => target == .bigNat || target == .base .w64 || target == .base .obj
         | _ => true)
  | .arr _ => false


/-- Public mirror of `BigNatLower.overflowFreePrim`. -/
abbrev bigOverflowFreePrim :=
  bigOverflowFreePrimOf bigArgRepOfPub litFitsBigTargetPub isBoolTargetBigPub bigWordRepOf


mutual

/-- Public mirror of `BigNatLower.overflowFreeCode`. -/
def bigOverflowFreeCode (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) : Code → Bool
  | .bind y r k =>
    let target := cx.varRep f y
    let rhsOk : Bool := match r with
      | .arg a =>
        litFitsBigTargetPub a target &&
        (match bigArgRepOfPub cx f a, target with
         | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
         | _, _ => true)
      | .prim op as => bigOverflowFreePrim cx f op as target
      | .ctor c as =>
        match target with
        | .base (.data d) =>
          match cx.fast.datasArr[d]? with
          | some D =>
            match dataCtorIdxPub D c.key with
            | some (ci, fl) =>
              as.length == fl.length &&
              ((as.zip fl).zipIdx).all fun ((a, sh), fi) =>
                let fr := cx.dataFieldRep d ci fi sh
                litFitsBigTargetPub a fr &&
                (match bigArgRepOfPub cx f a, fr with
                 | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
                 | _, _ => true)
            | none => false
          | none => false
        | .base (.nat _) =>
          if cx.base.P.known.natSucc == some c.key then
            match as with
            | [a] =>
              let ra := bigArgRepOfPub cx f a
              ra.isFieldNat && ra.fieldBound < natLimit
            | _ => false
          else true
        | .base (.enum _) => as.isEmpty
        | _ => as.all (litFitsBigTargetPub · (.base .obj))
      | .proj z c i =>
        match cx.varRep f z with
        | .bigNat => target == .bigNat || target == .base .obj
        | .base (.data d) =>
          match cx.fast.datasArr[d]? with
          | some D =>
            match dataCtorIdxPub D c with
            | some (ci, fl) =>
              match fl[i]? with
              | some sh =>
                match cx.dataFieldRep d ci i sh, target with
                | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
                | _, _ => true
              | none => false
            | none => false
          | none => false
        | _ => true
      | .call g as =>
        match cx.base.P.fun? g with
        | some gfd =>
          as.length == gfd.params.length &&
          ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
            let pr := cx.varRep g gp
            litFitsBigTargetPub a pr &&
            (match bigArgRepOfPub cx f a, pr with
             | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
             | _, _ => true)) &&
          (match cx.retRep g, target with
           | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
           | _, _ => true)
        | none => false
    rhsOk && bigOverflowFreeCode cx f retR jps k
  | .jp j ps _ b k =>
    let jps' := (j, ps) :: jps
    bigOverflowFreeCode cx f retR jps' b && bigOverflowFreeCode cx f retR jps' k
  | .jmp j as =>
    match jps.lookup j with
    | some ps =>
      as.length == ps.length &&
      (ps.zip as).all fun (p, a) =>
        let pr := cx.varRep f p
        litFitsBigTargetPub a pr &&
        (match bigArgRepOfPub cx f a, pr with
         | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
         | _, _ => true)
    | none => false
  | .case _ alts d =>
    bigOverflowFreeAlts cx f retR jps alts && bigOverflowFreeOpt cx f retR jps d
  | .ret a =>
    litFitsBigTargetPub a retR &&
    (match bigArgRepOfPub cx f a, retR with
     | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
     | _, _ => true)
  | .tcall g as =>
    match cx.base.P.fun? g with
    | some gfd =>
      as.length == gfd.params.length &&
      ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
        let pr := cx.varRep g gp
        litFitsBigTargetPub a pr &&
        (match bigArgRepOfPub cx f a, pr with
         | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
         | _, _ => true)) &&
      (match cx.retRep g, retR with
       | .bigNat, .base (.nat _) | .base .w64, .base (.nat _) => false
       | _, _ => true)
    | none => false
  | .trap => true

def bigOverflowFreeAlts (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    bigOverflowFreeCode cx f retR jps b && bigOverflowFreeAlts cx f retR jps rest

def bigOverflowFreeOpt (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) : Option Code → Bool
  | none => true
  | some c => bigOverflowFreeCode cx f retR jps c

end


/-- Parameterized mirror of `BigNatLower.noNarrowPrimBig` (abstracting private helpers). -/
def bigNoNarrowPrimOf (fAR : BigCx → FunId → Arg → BigRep)
    (fSA : BigCx → FunId → Arg → BigRep → Bool) (fBT : BigRep → Bool)
    (fWR : IxCC.Src.Width → Rep) (cx : BigCx) (f : FunId) (op : Prim)
    (as : List Arg) (target : BigRep) : Bool :=
  let hasBig := as.any fun a => fAR cx f a == .bigNat
  let hasW64 := as.any fun a => fAR cx f a == .base .w64
  let hasObj := as.any fun a => fAR cx f a == .base .obj
  match op with
  | .natPred | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natPow | .natGcd
  | .natLand | .natLor | .natXor | .natShl | .natShr =>
    if target == .bigNat || hasBig || hasW64 ||
       ((op == .natPow || op == .natShl) && hasObj) then
      as.all (fSA cx f · .bigNat) && isSafeCoerceBig .bigNat target
    else if hasObj then
      as.all (fSA cx f · (.base .obj)) && isSafeCoerceBig (.base .obj) target
    else
      let outB : Nat := match op, as with
        | .natPred, [a] => (fAR cx f a).fieldBound
        | .natSub, [a, _] | .natDiv, [a, _] | .natShr, [a, _] => (fAR cx f a).fieldBound
        | .natAdd, [a, b] =>
          let ba := (fAR cx f a).fieldBound
          let bb := (fAR cx f b).fieldBound
          if ba + bb ≤ natLimit then ba + bb else natLimit
        | .natMul, [a, b] =>
          let ba := (fAR cx f a).fieldBound
          let bb := (fAR cx f b).fieldBound
          if ba * bb ≤ natLimit then ba * bb else natLimit
        | .natLand, [a, b] | .natLor, [a, b] | .natXor, [a, b] =>
          if (fAR cx f a).fieldBound ≤ 256 && (fAR cx f b).fieldBound ≤ 256 then
            256
          else natLimit
        | _, _ => natLimit
      as.all (fSA cx f · (.base (.nat natLimit))) &&
      isSafeCoerceBig (.base (.nat outB)) target
  | .natBeq | .natBle | .natBlt =>
    if hasBig then
      as.all (fSA cx f · .bigNat) && fBT target
    else if hasObj then
      as.all (fSA cx f · (.base .obj)) && fBT target
    else if hasW64 then
      as.all (fSA cx f · (.base .w64)) && fBT target
    else
      as.all (fSA cx f · (.base (.nat natLimit))) && fBT target
  | .word w wop =>
    let wr : BigRep := .base (fWR w)
    match wop, as with
    | .ofNat, [_] => isSafeCoerceBig wr target
    | .toNat, [a] => fSA cx f a wr && isSafeCoerceBig wr target
    | .convert w', [a] =>
      fSA cx f a wr && isSafeCoerceBig (.base (fWR w')) target
    | _, _ =>
      as.all (fSA cx f · wr) &&
      (if wop.isDecision then fBT target else isSafeCoerceBig wr target)
  | .arr _ => false


/-- Public mirror of `BigNatLower.noNarrowPrimBig`. -/
abbrev bigNoNarrowPrim :=
  bigNoNarrowPrimOf bigArgRepOfPub isSafeArgCoerceBigPub isBoolTargetBigPub bigWordRepOf


mutual

/-- Public mirror of `BigNatLower.noNarrowCodeBig`. -/
def bigNoNarrowCode (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) : Code → Bool
  | .bind y r k =>
    let target := cx.varRep f y
    let rhsOk : Bool := match r with
      | .arg a => isSafeArgCoerceBigPub cx f a target
      | .prim op as => bigNoNarrowPrim cx f op as target
      | .ctor c as =>
        match target with
        | .base (.enum _) => as.isEmpty
        | .base (.data d) =>
          match cx.fast.datasArr[d]? with
          | some D =>
            match dataCtorIdxPub D c.key with
            | some (ci, fl) =>
              as.length == fl.length &&
              ((as.zip fl).zipIdx).all fun ((a, sh), fi) =>
                isSafeArgCoerceBigPub cx f a (cx.dataFieldRep d ci fi sh)
            | none => false
          | none => false
        | _ =>
          as.all (isSafeArgCoerceBigPub cx f · (.base .obj)) &&
          isSafeCoerceBig (.base .obj) target
      | .proj z c i =>
        match cx.varRep f z with
        | .bigNat => isSafeCoerceBig .bigNat target
        | .base (.nat b) => isSafeCoerceBig (.base (.nat (min b natLimit))) target
        | .base .w8 => isSafeCoerceBig (.base (.nat 256)) target
        | .base .w16 => isSafeCoerceBig (.base (.nat 65536)) target
        | .base (.data d) =>
          match cx.fast.datasArr[d]? with
          | some D =>
            match dataCtorIdxPub D c with
            | some (ci, fl) =>
              match fl[i]? with
              | some sh => isSafeCoerceBig (cx.dataFieldRep d ci i sh) target
              | none => false
            | none => false
          | none => false
        | .base .obj => isSafeCoerceBig (.base .obj) target
        | _ => false
      | .call g as =>
        match cx.base.P.fun? g with
        | some gfd =>
          as.length == gfd.params.length &&
          ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
            isSafeArgCoerceBigPub cx f a (cx.varRep g gp)) &&
          isSafeCoerceBig (cx.retRep g) target
        | none => false
    rhsOk && bigNoNarrowCode cx f retR jps k
  | .jp j ps _ b k =>
    let jps' := (j, ps) :: jps
    bigNoNarrowCode cx f retR jps' b && bigNoNarrowCode cx f retR jps' k
  | .jmp j as =>
    match jps.lookup j with
    | some ps =>
      as.length == ps.length &&
      (ps.zip as).all fun (p, a) => isSafeArgCoerceBigPub cx f a (cx.varRep f p)
    | none => false
  | .case _ alts d =>
    bigNoNarrowAlts cx f retR jps alts && bigNoNarrowOpt cx f retR jps d
  | .ret a => isSafeArgCoerceBigPub cx f a retR
  | .tcall g as =>
    match cx.base.P.fun? g with
    | some gfd =>
      as.length == gfd.params.length &&
      ((gfd.params.map (·.1)).zip as).all (fun (gp, a) =>
        isSafeArgCoerceBigPub cx f a (cx.varRep g gp)) &&
      isSafeCoerceBig (cx.retRep g) retR
    | none => false
  | .trap => true

def bigNoNarrowAlts (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    bigNoNarrowCode cx f retR jps b && bigNoNarrowAlts cx f retR jps rest

def bigNoNarrowOpt (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) : Option Code → Bool
  | none => true
  | some c => bigNoNarrowCode cx f retR jps c

end


/-- Decidable check that every constructor key in `cert.enums` exists in `P.ctors` with arity `0`. -/
def enumCtorsInTable (P : Program) (cert : ShapeCert) : Bool :=
  cert.enums.all fun (_, ks) =>
    ks.all fun k =>
      match Lower.ctorEntry? P k with
      | some (_, entry) => entry.arity == 0
      | none => false


/-- Check whether `arg` coerced to `target` emits an `.base .obj → .base (.data d)` coercion. -/
def argUsesObjToData (cx : BigCx) (f : FunId) (d : Nat) (a : Arg) (target : BigRep) : Bool :=
  bigArgRepOfPub cx f a == .base .obj && target == .base (.data d)


mutual

/-- Decidable check whether `c` ever emits a `.base .obj → .base (.data d)` coercion. -/
def codeUsesObjToData (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) (d : Nat) : Code → Bool
  | .bind y r k =>
    let target := cx.varRep f y
    let rhsUses : Bool := match r with
      | .arg a => argUsesObjToData cx f d a target
      | .prim _ _ => false
      | .ctor c as =>
        match target with
        | .base (.data d0) =>
          match cx.fast.datasArr[d0]? with
          | some D =>
            match dataCtorIdxPub D c.key with
            | some (ci, fl) =>
              ((as.zip fl).zipIdx).any fun ((a, sh), fi) =>
                argUsesObjToData cx f d a (cx.dataFieldRep d0 ci fi sh)
            | none => false
          | none => false
        | _ => target == .base (.data d)
      | .proj z c i =>
        match cx.varRep f z with
        | .base .obj => target == .base (.data d)
        | .base (.data d0) =>
          match cx.fast.datasArr[d0]? with
          | some D =>
            match dataCtorIdxPub D c with
            | some (ci, fl) =>
              match fl[i]? with
              | some sh => cx.dataFieldRep d0 ci i sh == .base .obj && target == .base (.data d)
              | none => false
            | none => false
          | none => false
        | _ => false
      | .call g as =>
        match cx.base.P.fun? g with
        | some gfd =>
          ((gfd.params.map (·.1)).zip as).any (fun (gp, a) =>
            argUsesObjToData cx f d a (cx.varRep g gp)) ||
          (cx.retRep g == .base .obj && target == .base (.data d))
        | none => false
    rhsUses || codeUsesObjToData cx f retR jps d k
  | .jp j ps _ b k =>
    let jps' := (j, ps) :: jps
    codeUsesObjToData cx f retR jps' d b || codeUsesObjToData cx f retR jps' d k
  | .jmp j as =>
    match jps.lookup j with
    | some ps => (ps.zip as).any fun (p, a) => argUsesObjToData cx f d a (cx.varRep f p)
    | none => false
  | .case _ alts dflt =>
    altsUsesObjToData cx f retR jps d alts || optUsesObjToData cx f retR jps d dflt
  | .ret a => argUsesObjToData cx f d a retR
  | .tcall g as =>
    match cx.base.P.fun? g with
    | some gfd =>
      ((gfd.params.map (·.1)).zip as).any (fun (gp, a) =>
        argUsesObjToData cx f d a (cx.varRep g gp)) ||
      (cx.retRep g == .base .obj && retR == .base (.data d))
    | none => false
  | .trap => false

def altsUsesObjToData (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) (d : Nat) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest =>
    codeUsesObjToData cx f retR jps d b || altsUsesObjToData cx f retR jps d rest

def optUsesObjToData (cx : BigCx) (f : FunId) (retR : BigRep)
    (jps : List (JoinId × List Var)) (d : Nat) : Option Code → Bool
  | none => false
  | some c => codeUsesObjToData cx f retR jps d c

end


/-- Whole-program decidable check whether `(P, cert, plan)` emits any `.obj → .data d` coercion. -/
def usesObjToData (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (d : Nat) : Bool :=
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched := {} }, bigPlan := plan, fast }
  P.funList.any fun (f, fd) => codeUsesObjToData cx f (cx.retRep f) [] d fd.body


/-- Decidable check that every valid data field of unbounded `.nat` / `.natLt (> natLimit)`
shape is upgraded to `.bigNat` in `plan` (so `ValOk` alone guarantees `BigValFitsData`!). -/
def bigDataFieldsSafe (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  let fast := bigFast P cert
  cert.datas.zipIdx.all fun (D, d) =>
    if fast.validDataArr.getD d false then
      D.ctors.zipIdx.all fun ((_, fl), ci) =>
        fl.zipIdx.all fun (sh, fi) =>
          match sh with
          | .nat => plan.isBigDataField d ci fi
          | .natLt b => plan.isBigDataField d ci fi || decide (b ≤ natLimit)
          | _ => true
    else true


/-- Semantic evaluation-domain predicate for `BigNatLower` forward simulation:
at any `.obj → .data d` coercion present in `(P, cert, plan)`, every shape-valid value of
type `.data d` fits its per-field `BigRep` bounds (unbounded on `.bigNat` fields; `< 2^56`
only on non-`.bigNat` bounded `.nat` fields). Discharged completely statically whenever
`usesObjToData = false` or `bigDataFieldsSafe = true`. -/
def BigNatEvalWithinDom (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Prop :=
  ∀ (hasBN : Bool) (d : Nat) (v : Fir.Val),
    usesObjToData P cert plan d = true →
    (bigFast P cert).validDataArr.getD d false = true →
    ValOk cert dummyEnc (.data d) v →
    (hasBN = false → ValWithinLimit v) →
    BigValFitsData P cert plan (bigFast P cert) hasBN d v


mutual

/-- Decidable check that no non-recursive join point shadows an already in-scope `JoinId`,
so static `jps` tracking in `overflowFree` / `noNarrowingCoerceBig` / `usesObjToData` agrees
with dynamic `jenv` at every reachable `.jmp`. -/
def codeNoShadowJp (bound : List JoinId) : Code → Bool
  | .bind _ _ k => codeNoShadowJp bound k
  | .jp j _ isRec b k =>
    (isRec || !bound.contains j) &&
    codeNoShadowJp (if isRec then j :: bound else bound) b &&
    codeNoShadowJp (j :: bound) k
  | .case _ alts d => altsNoShadowJp bound alts && optNoShadowJp bound d
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => true

def altsNoShadowJp (bound : List JoinId) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeNoShadowJp bound b && altsNoShadowJp bound rest

def optNoShadowJp (bound : List JoinId) : Option Code → Bool
  | none => true
  | some c => codeNoShadowJp bound c

end


/-- Whole-program decidable non-recursive join-point non-shadowing check. -/
def noShadowJpProgram (P : Program) : Bool :=
  P.funList.all fun (_, fd) => codeNoShadowJp [] fd.body


mutual

/-- Decidable check that `P` never constructs a raw `.ctor` with key `P.known.natSucc`
(Lean/FIR represents `Nat.succ` values as `.lit (.nat (m + 1))`, matching `tRhsBigE`'s
`Obj::N` / `Obj::BN` dispatch on `.proj x natSucc 0`). -/
def codeNoRawNatSucc (P : Program) : Code → Bool
  | .bind _ r k =>
    (match r with | .ctor c _ => P.known.natSucc != some c.key | _ => true) &&
    codeNoRawNatSucc P k
  | .jp _ _ _ b k => codeNoRawNatSucc P b && codeNoRawNatSucc P k
  | .case _ alts d => altsNoRawNatSucc P alts && optNoRawNatSucc P d
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => true

def altsNoRawNatSucc (P : Program) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeNoRawNatSucc P b && altsNoRawNatSucc P rest

def optNoRawNatSucc (P : Program) : Option Code → Bool
  | none => true
  | some c => codeNoRawNatSucc P c

end


/-- Whole-program decidable check that `P` has no raw `natSucc` constructors and `natSucc`
does not collide with `boolTrue`/`boolFalse`. -/
def noRawNatSuccCtor (P : Program) : Bool :=
  (match P.known.natSucc with
   | none => true
   | some ks => P.known.boolTrue != some ks && P.known.boolFalse != some ks) &&
  P.funList.all fun (_, fd) => codeNoRawNatSucc P fd.body


/-- Value-level invariant: no constructor node carries the pinned `P.known.natSucc` key. -/
def NoRawNatSuccVal (P : Program) : Fir.Val → Prop
  | .lit _ | .erased => True
  | .ctor c fs => P.known.natSucc ≠ some c.key ∧ ∀ v ∈ fs, NoRawNatSuccVal P v
termination_by v => TypedForward.valDepth v
decreasing_by
  exact TypedForward.valDepth_lt_ctor ‹v ∈ fs›


/-- Environment-level `NoRawNatSuccVal` invariant. -/
def NoRawNatSuccEnv (P : Program) (ρ : Env) : Prop :=
  ∀ x v, ρ.get? x = some v → NoRawNatSuccVal P v


/-- Complete forward-simulation domain bundle for `BigNatLower`:
combines `bigCoreProgram`, `BigNatLower.forwardLowerable`, `enumCtorsInTable`,
`noShadowJpProgram`, `noRawNatSuccCtor`, and `BigNatEvalWithinDom`.
Imposes ZERO 56-bit bound on `.bigNat` values! -/
structure BigNatForwardDom (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Prop where
  core : bigCoreProgram P cert plan = true
  lowerable : BigNatLower.forwardLowerable P cert plan = true
  enumCtors : enumCtorsInTable P cert = true
  noShadowJp : noShadowJpProgram P = true
  noRawNatSucc : noRawNatSuccCtor P = true
  withinDom : BigNatEvalWithinDom P cert plan


theorem BigNatForwardDom.checked {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (dom : BigNatForwardDom P cert plan) : Checked P cert :=
  bigCoreProgram_checked dom.core


theorem BigNatForwardDom.overflowFree {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (dom : BigNatForwardDom P cert plan) : BigNatLower.overflowFree P cert plan = true := by
  have h := dom.lowerable
  unfold BigNatLower.forwardLowerable at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2


theorem BigNatForwardDom.noNarrowing {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (dom : BigNatForwardDom P cert plan) : BigNatLower.noNarrowingCoerceBig P cert plan = true := by
  have h := dom.lowerable
  unfold BigNatLower.forwardLowerable at h
  simp only [Bool.and_eq_true] at h
  exact h.2


theorem BigNatForwardDom.fastOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (dom : BigNatForwardDom P cert plan) :
    fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true := by
  have h := dom.core
  unfold bigCoreProgram at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2


theorem enumCtorsInTable_lookup {P : Program} {cert : ShapeCert}
    (hen : enumCtorsInTable P cert = true) {ind : IxCC.Src.CId} {ks : List CtorKey} {k : CtorKey}
    (hE : cert.enum? ind = some ks) (hmem : k ∈ ks) :
    ∃ (idx : Nat) (entry : Lam.CtorInfo), P.ctors[idx]? = some entry ∧ entry.key = k ∧ entry.arity = 0 := by
  have hfind : cert.enums.find? (·.1 == ind) = some (ind, ks) := by
    unfold ShapeCert.enum? at hE
    cases hf : cert.enums.find? (·.1 == ind) with
    | none => simp [hf] at hE
    | some p =>
      rw [hf] at hE; simp only [Option.map_some, Option.some.injEq] at hE
      have h1 : p.1 = ind := by simpa using List.find?_some hf
      cases p; simp_all
  have h1 := List.all_eq_true.mp hen (ind, ks) (List.mem_of_find?_eq_some hfind)
  have h2 := List.all_eq_true.mp h1 k hmem
  cases hce : Lower.ctorEntry? P k with
  | none => simp [hce] at h2
  | some ie =>
    rcases ie with ⟨idx, entry⟩
    simp only [hce, beq_iff_eq] at h2
    obtain ⟨atIdx, keyEq⟩ := ctorEntry?_sound hce
    exact ⟨idx, entry, atIdx, keyEq, h2⟩


/-- Static discharge of `BigNatEvalWithinDom` when no `.obj → .data d` coercion occurs in `P`. -/
theorem bigNatEvalWithinDom_of_noObjToData {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (hno : ∀ d, usesObjToData P cert plan d = false) :
    BigNatEvalWithinDom P cert plan := by
  intro _ d _ huse; rw [hno d] at huse; cases huse


namespace Internal

theorem valsOk_getElem {cert : ShapeCert} :
    ∀ {shs : List Shape} {vs : List Fir.Val},
      ValsOk cert dummyEnc shs vs →
      ∀ (i : Nat) (hs : i < shs.length) (hv : i < vs.length),
        ValOk cert dummyEnc shs[i] vs[i]
  | [], [], .nil, _, hs, _ => by simp at hs
  | _ :: _, _ :: _, .cons hd _, 0, _, _ => hd
  | _ :: _, _ :: _, .cons _ tl, i + 1, hs, hv =>
    valsOk_getElem tl i (Nat.lt_of_succ_lt_succ hs) (Nat.lt_of_succ_lt_succ hv)


end Internal

namespace Internal

theorem bigDataFieldRep_ne_w32_w64_of_fastOk {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    {d ci fi : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape}
    (hD : cert.data? d = some D) (hci : D.ctors[ci]? = some (k, fl)) (hfi : fl[fi]? = some sh) :
    bigDataFieldRep plan (bigFast P cert) d ci fi sh ≠ .base .w64 ∧
    bigDataFieldRep plan (bigFast P cert) d ci fi sh ≠ .base .w32 := by
  obtain ⟨hrep, hcore⟩ := (fastRepEnvOk_dataField hfok hD (List.mem_of_getElem? hci)).2 sh
    (List.mem_of_getElem? hfi)
  unfold bigDataFieldRep; rw [hrep]
  cases hr : repOf P cert (scanFeatures P) sh with
  | nat _ =>
    by_cases hb : plan.isBigDataField d ci fi = true <;> simp [hb]
  | w32 | w64 => rw [hr] at hcore; simp [isNatCoreRep] at hcore
  | irr | w8 | w16 | «enum» _ | data _ | obj => simp


end Internal

/-- Every valid `Data` constructor field whose `bigDataFieldRep` is `.base .obj` forces
`d.needObj = true` (established during the initial data-field marking loop of `BigNatLower`). -/
def BigDataObjOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (d : Demand) : Prop :=
  ∀ did D ci k fl fi sh, cert.data? did = some D →
    (bigFast P cert).validDataArr.getD did false = true →
    D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
    bigDataFieldRep plan (bigFast P cert) did ci fi sh = .base .obj → d.needObj = true


end

section
variable {F : Type} [Field F] [DecidableEq F]

private theorem providesFieldHelper {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (g : Lower.Fn) (ps : List String)
    (hmem : g ∈ demandedHelpers bps.stFinal.base.demand (lp.tier == .u32 || lp.tier == .u64))
    (hps : g.params = ps.map fun p => (p, (.field : Lower.Ty))) :
    WorldProvidesFnTyped world (qualified g.name) (ps.map fun p => (p, .field)) (qualifyExprF F g.body) := by
  have hwf := bps.providesHelper fw g hmem
  rw [hps, List.map_map] at hwf
  have hmap : (fun (p : String) => ((p, (.field : Lower.Ty)).1, bigTyToCore (p, (.field : Lower.Ty)).2)) =
      fun p => (p, (Aiur.Ty.field : Aiur.Ty)) := by funext p; simp [bigTyToCore]
  have hwf' : WorldProvidesFnWellFormed enums world (qualified g.name)
      (ps.map fun p => (p, .field)) (qualifyExprF F g.body) := by
    simpa [Function.comp_def, hmap] using hwf
  refine hwf'.toTyped ?_
  simp only [List.all_eq_true, List.mem_map]
  rintro _ ⟨_, _, rfl⟩; rfl


theorem BigFwdProgramState.providesCheckU24 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needCheckU24 = true ∨ bps.stFinal.base.demand.needMul56 = true) :
    WorldProvidesFnTyped world (qualified "check_u24") [("x", .field)]
      (qualifyExprF F (TypedLower.checkU24Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hor : (bps.stFinal.base.demand.needCheckU24 || bps.stFinal.base.demand.needMul56) = true := by
    rcases h with h1 | h2 <;> simp [*]
  exact providesFieldHelper fw bps (TypedLower.checkU24Fn _) ["x"]
    (by unfold demandedHelpers; simp [hor]) rfl


theorem BigFwdProgramState.providesCheckU56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needCheckU56 = true ∨ bps.stFinal.base.demand.needMul56 = true ∨
         bps.stFinal.base.demand.needDivMod56 = true) :
    WorldProvidesFnTyped world (qualified "check_u56") [("x", .field)]
      (qualifyExprF F (TypedLower.checkU56Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hor : (bps.stFinal.base.demand.needCheckU56 || bps.stFinal.base.demand.needMul56 ||
      bps.stFinal.base.demand.needDivMod56) = true := by
    rcases h with h1 | h2 | h3 <;> simp [*]
  exact providesFieldHelper fw bps (TypedLower.checkU56Fn _) ["x"]
    (by unfold demandedHelpers; simp [hor]) rfl


theorem BigFwdProgramState.providesSubBorrow56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needSubBorrow56 = true) :
    WorldProvidesFnTyped world (qualified "sub_borrow_56") [("x", .field), ("y", .field)]
      (qualifyExprF F (TypedLower.subBorrow56Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  providesFieldHelper fw bps (TypedLower.subBorrow56Fn _) ["x", "y"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesSubBorrowU8 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needSubBorrow56 = true) :
    WorldProvidesFnTyped world (qualified "sub_borrow_u8") [("x", .field), ("y", .field)]
      (qualifyExprF F (TypedLower.subBorrowU8Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  providesFieldHelper fw bps (TypedLower.subBorrowU8Fn _) ["x", "y"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesSubBorrowU16 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needSubBorrow56 = true) :
    WorldProvidesFnTyped world (qualified "sub_borrow_u16") [("x", .field), ("y", .field)]
      (qualifyExprF F (TypedLower.subBorrowU16Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  providesFieldHelper fw bps (TypedLower.subBorrowU16Fn _) ["x", "y"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesSubBorrowU32 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needSubBorrow56 = true) :
    WorldProvidesFnTyped world (qualified "sub_borrow_u32") [("x", .field), ("y", .field)]
      (qualifyExprF F (TypedLower.subBorrowU32Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  providesFieldHelper fw bps (TypedLower.subBorrowU32Fn _) ["x", "y"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesSplit32_24 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needMul56 = true) :
    WorldProvidesFnTyped world (qualified "split_32_24") [("x", .field)]
      (qualifyExprF F (TypedLower.split32_24Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  providesFieldHelper fw bps (TypedLower.split32_24Fn _) ["x"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesMul56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needMul56 = true) :
    WorldProvidesFnTyped world (qualified "mul_56") [("x", .field), ("y", .field)]
      (qualifyExprF F TypedLower.mul56Fn.body) :=
  providesFieldHelper fw bps TypedLower.mul56Fn ["x", "y"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesDivMod56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needDivMod56 = true) :
    WorldProvidesFnTyped world (qualified "divmod_56") [("x", .field), ("y", .field)]
      (qualifyExprF F TypedLower.divmod56Fn.body) :=
  providesFieldHelper fw bps TypedLower.divmod56Fn ["x", "y"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesDivModU8 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needDivMod56 = true) :
    WorldProvidesFnTyped world (qualified "divmod_u8") [("x", .field), ("y", .field)]
      (qualifyExprF F (TypedLower.divmodU8Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  providesFieldHelper fw bps (TypedLower.divmodU8Fn _) ["x", "y"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesDivMod256_56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needDivMod56 = true) :
    WorldProvidesFnTyped world (qualified "divmod_256_56") [("x", .field)]
      (qualifyExprF F (TypedLower.divmod256_56Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  providesFieldHelper fw bps (TypedLower.divmod256_56Fn _) ["x"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesDivModSmall56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needDivMod56 = true) :
    WorldProvidesFnTyped world (qualified "divmod_small_56") [("x", .field), ("y", .field)]
      (qualifyExprF F (TypedLower.divmodSmall56Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  providesFieldHelper fw bps (TypedLower.divmodSmall56Fn _) ["x", "y"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesPow56Loop {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needPow56 = true) :
    WorldProvidesFnTyped world (qualified "pow_56_loop") [("base", .field), ("exp", .field), ("acc", .field)]
      (qualifyExprF F TypedLower.pow56LoopFn.body) :=
  providesFieldHelper fw bps TypedLower.pow56LoopFn ["base", "exp", "acc"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesPow56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needPow56 = true) :
    WorldProvidesFnTyped world (qualified "pow_56") [("base", .field), ("exp", .field)]
      (qualifyExprF F TypedLower.pow56Fn.body) :=
  providesFieldHelper fw bps TypedLower.pow56Fn ["base", "exp"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesGcd56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needGcd56 = true) :
    WorldProvidesFnTyped world (qualified "gcd_56") [("a", .field), ("b", .field)]
      (qualifyExprF F TypedLower.gcd56Fn.body) :=
  providesFieldHelper fw bps TypedLower.gcd56Fn ["a", "b"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesShl56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needShl56 = true) :
    WorldProvidesFnTyped world (qualified "shl_56") [("x", .field), ("k", .field)]
      (qualifyExprF F TypedLower.shl56Fn.body) :=
  providesFieldHelper fw bps TypedLower.shl56Fn ["x", "k"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesShr56 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needShr56 = true) :
    WorldProvidesFnTyped world (qualified "shr_56") [("x", .field), ("k", .field)]
      (qualifyExprF F TypedLower.shr56Fn.body) :=
  providesFieldHelper fw bps TypedLower.shr56Fn ["x", "k"]
    (by unfold demandedHelpers; simp [h]) rfl


theorem BigFwdProgramState.providesObjNatBeq {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.needObjNatBeq = true) :
    WorldProvidesFnWellFormed enums world (qualified "obj_nat_beq")
      [("a", .enum objQName), ("b", .enum objQName)] (qualifyExprF F objNatBeqFn.body) := by
  have hmem : objNatBeqFn ∈ objUnboxHelpersOf bps.stFinal := by
    unfold objUnboxHelpersOf; simp only [h, ↓reduceIte, List.mem_append, List.mem_cons]; tauto
  simpa [objNatBeqFn, bigTyToCore_objTy] using bps.providesObjHelper fw objNatBeqFn hmem


theorem BigFwdProgramState.providesObjNatBle {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.needObjNatBle = true) :
    WorldProvidesFnWellFormed enums world (qualified "obj_nat_ble")
      [("a", .enum objQName), ("b", .enum objQName)] (qualifyExprF F objNatBleFn.body) := by
  have hmem : objNatBleFn ∈ objUnboxHelpersOf bps.stFinal := by
    unfold objUnboxHelpersOf; simp only [h, ↓reduceIte, List.mem_append, List.mem_cons]; tauto
  simpa [objNatBleFn, bigTyToCore_objTy] using bps.providesObjHelper fw objNatBleFn hmem


theorem BigFwdProgramState.providesObjNatBlt {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.needObjNatBlt = true) :
    WorldProvidesFnWellFormed enums world (qualified "obj_nat_blt")
      [("a", .enum objQName), ("b", .enum objQName)] (qualifyExprF F objNatBltFn.body) := by
  have hmem : objNatBltFn ∈ objUnboxHelpersOf bps.stFinal := by
    unfold objUnboxHelpersOf; simp only [h, ↓reduceIte, List.mem_append, List.mem_cons]; tauto
  simpa [objNatBltFn, bigTyToCore_objTy] using bps.providesObjHelper fw objNatBltFn hmem


theorem BigFwdProgramState.providesObjLowU8 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.needObjLowU8 = true) :
    WorldProvidesFnWellFormed enums world (qualified "obj_low_u8")
      [("a", .enum objQName)] (qualifyExprF F objLowU8Fn.body) := by
  have hmem : objLowU8Fn ∈ objUnboxHelpersOf bps.stFinal := by
    unfold objUnboxHelpersOf; simp only [h, ↓reduceIte, List.mem_append, List.mem_cons]; tauto
  simpa [objLowU8Fn, bigTyToCore_objTy] using bps.providesObjHelper fw objLowU8Fn hmem


omit [Field F] [DecidableEq F] in
theorem noObjBNVals_mem {ws : List (SourceValue F)} {w : SourceValue F}
    (h : noObjBNVals ws = true) (hm : w ∈ ws) : noObjBNVal w = true := by
  induction ws with
  | nil => cases hm
  | cons a tl ih =>
    simp only [noObjBNVals, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · exact h.1
    · exact ih h.2 htl


omit [Field F] [DecidableEq F] in
theorem noObjBNHeap_snoc {h : Heap F} {w : SourceValue F}
    (hh : noObjBNHeap h = true) (hw : noObjBNVal w = true) : noObjBNHeap (h ++ [w]) = true := by
  unfold noObjBNHeap at hh ⊢
  induction h with
  | nil => simp [noObjBNVals, hw]
  | cons a tl ih =>
    simp only [List.cons_append, noObjBNVals, Bool.and_eq_true] at hh ⊢
    exact ⟨hh.1, ih hh.2⟩


end

section
variable {F : Type} [Field F]

mutual

/-- Per-value zero-vacuity `Generic.wellFormed` for `BTVR`: works unconditionally when
`hasObjBN = true`, when `d.needObj = false`, OR when `noObjBNVal w = true`. -/
theorem BTVR.wellFormed_safe {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {d : Demand} {hasObjBN : Bool} {enums : String → Option Aiur.EnumDecl}
    (he : BigEnumsMatchLowered P cert plan fast d hasObjBN enums) :
    ∀ {h : Heap F} {r : BigRep} {v : Fir.Val} {w : SourceValue F},
      BTVR P cert plan fast h r v w →
      BigRepDemandOk P cert plan fast d r →
      (hasObjBN = true ∨ d.needObj = false ∨ noObjBNVal w = true) →
      Generic.wellFormed enums w = true
  | _, _, _, _, .bigNat hp, _, _ => repLimbs_wellFormed hp
  | _, _, _, _, .irr, _, _ => by simp [Generic.wellFormed]
  | _, _, _, _, .nat _, _, _ => by simp [Generic.wellFormed]
  | _, _, _, _, .w8 _, _, _ => by simp [Generic.wellFormed]
  | _, _, _, _, .w16 _, _, _ => by simp [Generic.wellFormed]
  | _, _, _, _, .w32 hw, _, _ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hw; simp [Generic.wellFormed]
  | _, _, _, _, .w64 hw, _, _ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hw; simp [Generic.wellFormed]
  | _, _, _, _, .enumVal henum hmem atIdx keyEq harity, _, _ => by
    obtain ⟨decl, ctor, hdecl, hctor, hfields⟩ := he.enumOk _ _ _ _ _ henum hmem atIdx keyEq harity
    simp [Generic.wellFormed, hdecl, hctor, hfields]
  | _, _, _, _, .dataPtrVal _ _ _ _ _ _ _ _ _, _, _ => by simp [Generic.wellFormed]
  | _, _, _, w, .obj hbvr, hok, hbn => by
    simp only [BigRepDemandOk] at hok
    have hbn' : hasObjBN = true ∨ noObjBNVal w = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · rw [hok] at h2; cases h2
      · exact Or.inr h3
    exact BVR.wellFormed he hok hbn' hbvr
  | _, _, _, _, .dataVal (d := did) (ci := ci) (D := D) (c := c) (fl := fl) (ws := ws)
      _ hdata hctor atIdx keyEq _ flLen flds, hok, hbn => by
    obtain ⟨decl, ctor, hdecl, hcf, hfields⟩ := he.dataOk did ci D c.key fl _ _ hdata hctor atIdx keyEq flLen
    have hts := BTVRDataFields.types_eq flds
    have hbnFields : hasObjBN = true ∨ d.needObj = false ∨ noObjBNVals ws = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · simp only [noObjBNVal, Bool.and_eq_true] at h3; exact Or.inr (Or.inr h3.2)
    have hwfF := BTVRDataFields.wellFormed_safe he hok hdata hctor (fi := 0) flds (by simp) hbnFields
    simp only [Generic.wellFormed, hdecl, bind, Option.bind, hcf, hfields, hts,
      decide_true, Bool.true_and, List.all_eq_true, List.mem_map]
    rintro _ ⟨w', hw', rfl⟩
    exact hwfF w' hw'

theorem BTVRDataFields.wellFormed_safe {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {d : Demand} {hasObjBN : Bool} {enums : String → Option Aiur.EnumDecl}
    (he : BigEnumsMatchLowered P cert plan fast d hasObjBN enums)
    (hdataObj : ∀ did D ci k fl fi sh, cert.data? did = some D → D.ctors[ci]? = some (k, fl) →
      fl[fi]? = some sh → bigDataFieldRep plan fast did ci fi sh = .base .obj →
      d.needObj = true)
    {h : Heap F} {owner ci : Nat} {D : DataDecl CtorKey} {k : CtorKey} {flAll : List Shape}
    (hD : cert.data? owner = some D) (hci : D.ctors[ci]? = some (k, flAll)) :
    ∀ {fi : Nat} {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)},
      BTVRDataFields P cert plan fast h owner ci fi fl vs ws →
      flAll.drop fi = fl →
      (hasObjBN = true ∨ d.needObj = false ∨ noObjBNVals ws = true) →
      ∀ w ∈ ws, Generic.wellFormed enums w = true
  | _, _, _, _, .nil, _, _, _, hw => by cases hw
  | fi, sh :: sht, _, w0 :: wst, .consInline _ hd tl, hdrop, hbn, w, hw => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
    have hbnHd : hasObjBN = true ∨ d.needObj = false ∨ noObjBNVal w0 = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · simp only [noObjBNVals, Bool.and_eq_true] at h3; exact Or.inr (Or.inr h3.1)
    have hbnTl : hasObjBN = true ∨ d.needObj = false ∨ noObjBNVals wst = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · simp only [noObjBNVals, Bool.and_eq_true] at h3; exact Or.inr (Or.inr h3.2)
    rcases List.mem_cons.mp hw with rfl | htl
    · have hok : BigRepDemandOk P cert plan fast d (bigDataFieldRep plan fast owner ci fi sh) := by
        cases hfr : bigDataFieldRep plan fast owner ci fi sh with
        | bigNat => trivial
        | base r =>
          cases r with
          | obj => exact hdataObj owner D ci k flAll fi sh hD hci hfi hfr
          | data _ => exact hdataObj
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ => trivial
      exact BTVR.wellFormed_safe he hd hok hbnHd
    · exact BTVRDataFields.wellFormed_safe he hdataObj hD hci tl hdrop' hbnTl w htl
  | fi, sh :: sht, _, _ :: wst, .consPtr _ _ _ tl, hdrop, hbn, w, hw => by
    have hdrop' : flAll.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
    have hbnTl : hasObjBN = true ∨ d.needObj = false ∨ noObjBNVals wst = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · simp only [noObjBNVals, Bool.and_eq_true] at h3; exact Or.inr (Or.inr h3.2)
    rcases List.mem_cons.mp hw with rfl | htl
    · simp [Generic.wellFormed]
    · exact BTVRDataFields.wellFormed_safe he hdataObj hD hci tl hdrop' hbnTl w htl

end


mutual

/-- Valid-data zero-vacuity `Generic.wellFormed` for `BTVR`, requiring `BigDataObjOk` only on
valid data types (`validDataArr.getD did false = true`, matching `BigNatLower`'s marking loop). -/
theorem BTVR.wellFormed_safe_valid {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {d : Demand} {hasObjBN : Bool} {enums : String → Option Aiur.EnumDecl}
    (he : BigEnumsMatchLowered P cert plan (bigFast P cert) d hasObjBN enums)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hdataObj : BigDataObjOk P cert plan d) :
    ∀ {h : Heap F} {r : BigRep} {v : Fir.Val} {w : SourceValue F},
      BTVR P cert plan (bigFast P cert) h r v w →
      (r = .base .obj → d.needObj = true) →
      (∀ did, r = .base (.data did) → (bigFast P cert).validDataArr.getD did false = true) →
      (hasObjBN = true ∨ d.needObj = false ∨ noObjBNVal w = true) →
      Generic.wellFormed enums w = true
  | _, _, _, _, .bigNat hp, _, _, _ => repLimbs_wellFormed hp
  | _, _, _, _, .irr, _, _, _ => by simp [Generic.wellFormed]
  | _, _, _, _, .nat _, _, _, _ => by simp [Generic.wellFormed]
  | _, _, _, _, .w8 _, _, _, _ => by simp [Generic.wellFormed]
  | _, _, _, _, .w16 _, _, _, _ => by simp [Generic.wellFormed]
  | _, _, _, _, .w32 hw, _, _, _ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hw; simp [Generic.wellFormed]
  | _, _, _, _, .w64 hw, _, _, _ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hw; simp [Generic.wellFormed]
  | _, _, _, _, .enumVal henum hmem atIdx keyEq harity, _, _, _ => by
    obtain ⟨decl, ctor, hdecl, hctor, hfields⟩ := he.enumOk _ _ _ _ _ henum hmem atIdx keyEq harity
    simp [Generic.wellFormed, hdecl, hctor, hfields]
  | _, _, _, _, .dataPtrVal _ _ _ _ _ _ _ _ _, _, _, _ => by simp [Generic.wellFormed]
  | _, _, _, w, .obj hbvr, hobj, _, hbn => by
    have hneed := hobj rfl
    have hbn' : hasObjBN = true ∨ noObjBNVal w = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · rw [hneed] at h2; cases h2
      · exact Or.inr h3
    exact BVR.wellFormed he hneed hbn' hbvr
  | _, _, _, _, .dataVal (d := did) (ci := ci) (D := D) (c := c) (fl := fl) (ws := ws)
      _ hdata hctor atIdx keyEq _ flLen flds, _, hvd, hbn => by
    obtain ⟨decl, ctor, hdecl, hcf, hfields⟩ := he.dataOk did ci D c.key fl _ _ hdata hctor atIdx keyEq flLen
    have hts := BTVRDataFields.types_eq flds
    have hbnFields : hasObjBN = true ∨ d.needObj = false ∨ noObjBNVals ws = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · simp only [noObjBNVal, Bool.and_eq_true] at h3; exact Or.inr (Or.inr h3.2)
    have hwfF := BTVRDataFields.wellFormed_safe_valid he hfok hdataObj hdata (hvd did rfl) hctor
      (fi := 0) flds (by simp) hbnFields
    simp only [Generic.wellFormed, hdecl, bind, Option.bind, hcf, hfields, hts,
      decide_true, Bool.true_and, List.all_eq_true, List.mem_map]
    rintro _ ⟨w', hw', rfl⟩
    exact hwfF w' hw'

theorem BTVRDataFields.wellFormed_safe_valid {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {d : Demand} {hasObjBN : Bool} {enums : String → Option Aiur.EnumDecl}
    (he : BigEnumsMatchLowered P cert plan (bigFast P cert) d hasObjBN enums)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hdataObj : BigDataObjOk P cert plan d)
    {h : Heap F} {owner ci : Nat} {D : DataDecl CtorKey} {k : CtorKey} {flAll : List Shape}
    (hD : cert.data? owner = some D)
    (hvdOwner : (bigFast P cert).validDataArr.getD owner false = true)
    (hci : D.ctors[ci]? = some (k, flAll)) :
    ∀ {fi : Nat} {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)},
      BTVRDataFields P cert plan (bigFast P cert) h owner ci fi fl vs ws →
      flAll.drop fi = fl →
      (hasObjBN = true ∨ d.needObj = false ∨ noObjBNVals ws = true) →
      ∀ w ∈ ws, Generic.wellFormed enums w = true
  | _, _, _, _, .nil, _, _, _, hw => by cases hw
  | fi, sh :: sht, _, w0 :: wst, .consInline _ hd tl, hdrop, hbn, w, hw => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
    have hbnHd : hasObjBN = true ∨ d.needObj = false ∨ noObjBNVal w0 = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · simp only [noObjBNVals, Bool.and_eq_true] at h3; exact Or.inr (Or.inr h3.1)
    have hbnTl : hasObjBN = true ∨ d.needObj = false ∨ noObjBNVals wst = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · simp only [noObjBNVals, Bool.and_eq_true] at h3; exact Or.inr (Or.inr h3.2)
    rcases List.mem_cons.mp hw with rfl | htl
    · refine BTVR.wellFormed_safe_valid he hfok hdataObj hd
        (fun hobj => hdataObj owner D ci k flAll fi sh hD hvdOwner hci hfi hobj)
        (fun did hEq => ?_) hbnHd
      have hrepSh := ((fastRepEnvOk_dataField hfok hD (List.mem_of_getElem? hci)).2 sh (List.mem_of_getElem? hfi)).1
      unfold bigDataFieldRep at hEq
      rw [hrepSh] at hEq
      have hrEq : repOf P cert (scanFeatures P) sh = .data did := by
        cases hr0 : repOf P cert (scanFeatures P) sh with
        | nat _ => rw [hr0] at hEq; by_cases hbp : plan.isBigDataField owner ci fi = true <;> simp [hbp] at hEq
        | data d0 => rw [hr0] at hEq; cases hEq; rfl
        | irr | w8 | w16 | w32 | w64 | «enum» _ | obj => rw [hr0] at hEq; cases hEq
      rw [fastRepEnvOk_validData hfok]
      cases hsh : sh with
      | data d0 =>
        rw [hsh] at hrEq; simp only [repOf] at hrEq
        split at hrEq
        · cases hrEq; assumption
        · cases hrEq
      | nat | natLt _ | irr | any | «fn» | inter _ _ | arr _ _ =>
        rw [hsh] at hrEq; simp only [repOf] at hrEq
        repeat (split at hrEq <;> try cases hrEq)
        try cases hrEq
      | word w0 => rw [hsh] at hrEq; cases w0 <;> simp [repOf] at hrEq
      | «enum» _ => rw [hsh] at hrEq; simp only [repOf] at hrEq; split at hrEq <;> cases hrEq
    · exact BTVRDataFields.wellFormed_safe_valid he hfok hdataObj hD hvdOwner hci tl hdrop' hbnTl w htl
  | fi, sh :: sht, _, _ :: wst, .consPtr _ _ _ tl, hdrop, hbn, w, hw => by
    have hdrop' : flAll.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
    have hbnTl : hasObjBN = true ∨ d.needObj = false ∨ noObjBNVals wst = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · simp only [noObjBNVals, Bool.and_eq_true] at h3; exact Or.inr (Or.inr h3.2)
    rcases List.mem_cons.mp hw with rfl | htl
    · simp [Generic.wellFormed]
    · exact BTVRDataFields.wellFormed_safe_valid he hfok hdataObj hD hvdOwner hci tl hdrop' hbnTl w htl

end


theorem BTVRs.wellFormed_safe_valid {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {d : Demand} {hasObjBN : Bool} {enums : String → Option Aiur.EnumDecl}
    (he : BigEnumsMatchLowered P cert plan (bigFast P cert) d hasObjBN enums)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hdataObj : BigDataObjOk P cert plan d) {h : Heap F} :
    ∀ {rs : List BigRep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      BTVRs P cert plan (bigFast P cert) h rs vs ws →
      (∀ r ∈ rs, r = .base .obj → d.needObj = true) →
      (∀ r ∈ rs, ∀ did, r = .base (.data did) → (bigFast P cert).validDataArr.getD did false = true) →
      (hasObjBN = true ∨ d.needObj = false ∨ noObjBNVals ws = true) →
      (ws.map (Generic.wellFormed enums)).all id = true
  | [], [], [], .nil, _, _, _ => rfl
  | r :: rt, _ :: _, w :: wt, .cons hd tl, hobj, hvd, hbn => by
    have hbnHd : hasObjBN = true ∨ d.needObj = false ∨ noObjBNVal w = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · simp only [noObjBNVals, Bool.and_eq_true] at h3; exact Or.inr (Or.inr h3.1)
    have hbnTl : hasObjBN = true ∨ d.needObj = false ∨ noObjBNVals wt = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · simp only [noObjBNVals, Bool.and_eq_true] at h3; exact Or.inr (Or.inr h3.2)
    simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true]
    exact ⟨BTVR.wellFormed_safe_valid he hfok hdataObj hd
        (hobj r List.mem_cons_self) (hvd r List.mem_cons_self) hbnHd,
      BTVRs.wellFormed_safe_valid he hfok hdataObj tl
        (fun r' hr' => hobj r' (List.mem_cons_of_mem _ hr'))
        (fun r' hr' => hvd r' (List.mem_cons_of_mem _ hr')) hbnTl⟩


theorem BTVRs.wellFormed_safe {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {d : Demand} {hasObjBN : Bool} {enums : String → Option Aiur.EnumDecl}
    (he : BigEnumsMatchLowered P cert plan fast d hasObjBN enums) {h : Heap F} :
    ∀ {rs : List BigRep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      (∀ r ∈ rs, BigRepDemandOk P cert plan fast d r) →
      (hasObjBN = true ∨ d.needObj = false ∨ noObjBNVals ws = true) →
      BTVRs P cert plan fast h rs vs ws →
      (ws.map (Generic.wellFormed enums)).all id = true
  | _, _, _, _, _, .nil => rfl
  | _, _, w0 :: wst, hok, hbn, .cons hd tl => by
    have hbnHd : hasObjBN = true ∨ d.needObj = false ∨ noObjBNVal w0 = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · simp only [noObjBNVals, Bool.and_eq_true] at h3; exact Or.inr (Or.inr h3.1)
    have hbnTl : hasObjBN = true ∨ d.needObj = false ∨ noObjBNVals wst = true := by
      rcases hbn with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · simp only [noObjBNVals, Bool.and_eq_true] at h3; exact Or.inr (Or.inr h3.2)
    simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true]
    exact ⟨BTVR.wellFormed_safe he hd (hok _ (.head _)) hbnHd,
      BTVRs.wellFormed_safe he (fun r hr => hok r (.tail _ hr)) hbnTl tl⟩


end

section
variable {F : Type}

/-- Every `noObjBNHeap` is preserved when appending a non-`Obj::BN` value (`Heap.store`). -/
private theorem noObjBNHeap_append {h1 h2 : Heap F}
    (h1Ok : noObjBNHeap h1 = true) (h2Ok : noObjBNVals h2 = true) :
    noObjBNHeap (h1 ++ h2) = true := by
  unfold noObjBNHeap at h1Ok ⊢
  induction h1 with
  | nil => exact h2Ok
  | cons a tl ih =>
    simp only [List.cons_append, noObjBNVals, Bool.and_eq_true] at h1Ok ⊢
    exact ⟨h1Ok.1, ih h1Ok.2⟩


namespace Internal

theorem noObjBNHeap_snoc' {h : Heap F} {w : SourceValue F}
    (hh : noObjBNHeap h = true) (hw : noObjBNVal w = true) :
    noObjBNHeap (h ++ [w]) = true :=
  noObjBNHeap_append hh (by simp [noObjBNVals, hw])


end Internal

namespace Internal

theorem noObjBNVal_getElem? {h : Heap F} {addr : Nat} {w : SourceValue F}
    (hh : noObjBNHeap h = true) (hat : h[addr]? = some w) : noObjBNVal w = true := by
  unfold noObjBNHeap at hh
  induction h generalizing addr with
  | nil => cases hat
  | cons hd tl ih =>
    simp only [noObjBNVals, Bool.and_eq_true] at hh
    cases addr with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hat; subst hat; exact hh.1
    | succ a' => simp only [List.getElem?_cons_succ] at hat; exact ih hh.2 hat


end Internal

namespace Internal

theorem noObjBNVal_of_nonObjCtor {e c : String} {ws : List (SourceValue F)}
    (hne : e ≠ objQName ∨ c ≠ "BN") (hws : noObjBNVals ws = true) :
    noObjBNVal (.construct e c ws) = true := by
  simp only [noObjBNVal, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  exact ⟨hne, hws⟩


end Internal

/-- Every local variable bound in `locals` has `noObjBNVal = true`, and the heap has `noObjBNHeap = true`. -/
def NoObjBNEnv (h : Heap F) (locals : Environment F Nat) : Prop :=
  noObjBNHeap h = true ∧ ∀ nm w, locals.find? (·.1 == nm) = some (nm, w) → noObjBNVal w = true


theorem NoObjBNEnv.extend_heap {h h' : Heap F} {locals : Environment F Nat}
    (hnb : NoObjBNEnv h locals) (hh' : noObjBNHeap h' = true) : NoObjBNEnv h' locals :=
  ⟨hh', hnb.2⟩


theorem NoObjBNEnv.cons_local {h : Heap F} {locals : Environment F Nat} {nm : String} {w : SourceValue F}
    (hnb : NoObjBNEnv h locals) (hw : noObjBNVal w = true) : NoObjBNEnv h ((nm, w) :: locals) :=
  ⟨hnb.1, fun nm' w' hf => by
    simp only [List.find?_cons] at hf
    by_cases heq : (nm == nm') = true
    · simp only [heq, Option.some.injEq, Prod.mk.injEq] at hf
      exact hf.2 ▸ hw
    · simp only [heq] at hf
      exact hnb.2 nm' w' hf⟩


theorem NoObjBNEnv.append_locals {h : Heap F} {xs locals : Environment F Nat}
    (hnb : NoObjBNEnv h locals) (hxs : ∀ p ∈ xs, noObjBNVal p.2 = true) :
    NoObjBNEnv h (xs ++ locals) := by
  induction xs with
  | nil => exact hnb
  | cons p tl ih =>
    exact (ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))).cons_local (hxs p List.mem_cons_self)


theorem NoObjBNEnv.of_pairs {h : Heap F} {nms : List String} {ws : List (SourceValue F)}
    (hh : noObjBNHeap h = true) (hws : noObjBNVals ws = true) :
    NoObjBNEnv h (nms.zip ws) := by
  have hmem : ∀ (xs : List String) (ys : List (SourceValue F)),
      noObjBNVals ys = true → ∀ p ∈ xs.zip ys, noObjBNVal p.2 = true := by
    intro xs
    induction xs with
    | nil => intro _ _ _ hp; simp at hp
    | cons x tl ih =>
      intro ys hys p hp
      cases ys with
      | nil => simp at hp
      | cons y ytl =>
        simp only [noObjBNVals, Bool.and_eq_true] at hys
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | htl
        · exact hys.1
        · exact ih ytl hys.2 p htl
  exact (NoObjBNEnv.append_locals (xs := nms.zip ws) (locals := []) ⟨hh, fun _ _ hf => by simp at hf⟩
    (hmem nms ws hws)) |> fun h0 => by simpa using h0


end

section
variable {F : Type} [Field F] [DecidableEq F]

namespace Internal

theorem bBind_ok_inv {α β : Type} {m : BLowerM α} {f : α → BLowerM β}
    {st st' : BState} {b : β} (h : (m >>= f) st = .ok (b, st')) :
    ∃ a st1, m st = .ok (a, st1) ∧ f a st1 = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases h1 : m st with
  | error _ => simp [h1] at h
  | ok r1 => rcases r1 with ⟨a, st1⟩; simp only [h1] at h; exact ⟨a, st1, rfl, h⟩


end Internal

namespace Internal

theorem bLift_err_elim {α : Type} {fL : {β : Type} → Except String β → BLowerM β}
    {msg : String} {st st' : BState} {r : α}
    (h : fL (throw msg) st = .ok (r, st'))
    (hd : ∀ {β} (x : Except String β) s, fL x s = match x with | .ok a => .ok (a, s) | .error e => .error e) :
    False := by
  rw [hd] at h; cases h


end Internal

namespace Internal

omit [DecidableEq F] in
theorem noObjBNVals_of_bvrs {P : Program} {h : Heap F} :
    ∀ {fs : List Fir.Val} {ps : List (SourceValue F)},
      BVRs P objQName bytesQName h fs ps → noObjBNVals ps = true
  | _, _, .nil => rfl
  | _, _, .cons _ _ tl => by simp [noObjBNVals, noObjBNVal, noObjBNVals_of_bvrs tl]


end Internal

namespace Internal

omit [DecidableEq F] in
theorem repLimbsC_toRepLimbs {h : Heap F} {n : Nat} {p : SourceValue F}
    (hc : RepLimbsC h n p) : RepLimbs h n p :=
  let ⟨ls, hr, hv, _⟩ := hc; ⟨ls, hr, hv⟩


end Internal

namespace Internal

omit [DecidableEq F] in
theorem repLimbs_extend {h h' : Heap F} (ext : Heap.Extends h h')
    {n : Nat} {p : SourceValue F} (hp : RepLimbs h n p) : RepLimbs h' n p := by
  have hb : BTVR default default {} default h' .bigNat (.lit (.nat n)) p :=
    BTVR.extend ext (.bigNat hp)
  cases hb with | bigNat hp' => exact hp'


end Internal

namespace Internal

theorem bLiftBase_ok_inv {α : Type} {fLB : ∀ {β : Type}, TLowerM β → BLowerM β}
    {m : TLowerM α} {st st' : BState} {a : α}
    (h : fLB m st = .ok (a, st'))
    (hd : ∀ {β} (x : TLowerM β) s, fLB x s = match x s.base with
      | .ok (r, sb) => .ok (r, { s with base := sb }) | .error e => .error e) :
    m st.base = .ok (a, st'.base) := by
  rw [hd] at h
  cases hm : m st.base with
  | error _ => rw [hm] at h; cases h
  | ok r =>
    rcases r with ⟨a1, sb1⟩; rw [hm] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl


end Internal

namespace Internal

theorem mkF_call' {world : World F} {d d' : Nat} {locals : Environment F Nat}
    {nm : String} {args : List (Aiur.Generic.Expr F)} {ws : List (SourceValue F)}
    {res : SourceValue F} {h h1 h2 : Heap F}
    (hfn : EvalFnN world d' nm ws h1 res h2)
    (hargs : EvalArgsN world d [] locals args h ws h1)
    (hlt : d' < d) :
    EvalExprN world d [] locals (.call nm (some []) args) h res h2 :=
  .call hlt hargs (by simpa [instanceName, Instance.symbol] using hfn)


end Internal

/-- Every entry in `vm` has `isBigCoreRep = true`. -/
def BVarMapBigCore (vm : BVarMap) : Prop :=
  ∀ x nx r, vm.lookup x = some (nx, r) → isBigCoreRep r = true


/-- Static agreement between the runtime `BVarMap` and `cx.varRep f` for every bound variable. -/
def BVarMapMatches (cx : BigCx) (f : FunId) (vm : BVarMap) : Prop :=
  ∀ x nx r, vm.lookup x = some (nx, r) → r = cx.varRep f x


namespace Internal

theorem prim_eval1_inv {P : Program} {ρ : Env} {op : Prim} {a : Arg} {v : Fir.Val}
    (hev : Fir.evalRhs P ρ (.prim op [a]) = .ok v) :
    ∃ va, a.eval ρ = some va ∧ Fir.primResult P op [va] = .ok v := by
  simp only [Fir.evalRhs, Fir.evalArgs] at hev
  cases ha : a.eval ρ with
  | none => simp [ha] at hev
  | some va => simp only [ha] at hev; exact ⟨va, rfl, hev⟩


end Internal

namespace Internal

theorem prim_eval2_inv {P : Program} {ρ : Env} {op : Prim} {a b : Arg} {v : Fir.Val}
    (hev : Fir.evalRhs P ρ (.prim op [a, b]) = .ok v) :
    ∃ va vb, a.eval ρ = some va ∧ b.eval ρ = some vb ∧ Fir.primResult P op [va, vb] = .ok v := by
  simp only [Fir.evalRhs, Fir.evalArgs] at hev
  cases ha : a.eval ρ with
  | none => simp [ha] at hev
  | some va =>
    cases hb : b.eval ρ with
    | none => simp [ha, hb] at hev
    | some vb => simp only [ha, hb] at hev; exact ⟨va, vb, rfl, rfl, hev⟩


end Internal

namespace Internal

theorem prim_natOp1_inv {P : Program} {op : Prim} {va v : Fir.Val}
    (hna : op.isArr = false) (hpr : Fir.primResult P op [va] = .ok v) :
    ∃ na, va = .lit (.nat na) ∧
      match op.sem [na] with
      | some (.nat n) => v = .lit (.nat n)
      | some (.bool b) => Fir.boolVal P b = some v
      | none => False := by
  obtain ⟨ns, hns, hsem⟩ := Fir.Proof.Shape.primResult_ok_inv hna hpr
  cases va with
  | lit la =>
    cases la with
    | nat na =>
      simp only [Fir.natArgs, Option.map_some, Option.some.injEq] at hns
      subst hns
      refine ⟨na, rfl, ?_⟩
      rcases hsem with ⟨n, hs, rfl⟩ | ⟨b, hs⟩
      · rw [hs]
      · rw [hs]
        simp only [Fir.primResult, Fir.natArgs, Option.map_some, hs] at hpr
        exact Fir.Proof.Shape.ofOption_ok hpr
    | str _ => simp [Fir.natArgs] at hns
  | ctor _ _ | erased => simp [Fir.natArgs] at hns


end Internal

namespace Internal

theorem prim_natOp2_inv {P : Program} {op : Prim} {va vb v : Fir.Val}
    (hna : op.isArr = false) (hpr : Fir.primResult P op [va, vb] = .ok v) :
    ∃ na nb, va = .lit (.nat na) ∧ vb = .lit (.nat nb) ∧
      match op.sem [na, nb] with
      | some (.nat n) => v = .lit (.nat n)
      | some (.bool b) => Fir.boolVal P b = some v
      | none => False := by
  obtain ⟨ns, hns, hsem⟩ := Fir.Proof.Shape.primResult_ok_inv hna hpr
  cases va with
  | lit la =>
    cases la with
    | nat na =>
      cases vb with
      | lit lb =>
        cases lb with
        | nat nb =>
          simp only [Fir.natArgs, Option.map_some, Option.some.injEq] at hns
          subst hns
          refine ⟨na, nb, rfl, rfl, ?_⟩
          rcases hsem with ⟨n, hs, rfl⟩ | ⟨b, hs⟩
          · rw [hs]
          · rw [hs]
            simp only [Fir.primResult, Fir.natArgs, Option.map_some, hs] at hpr
            exact Fir.Proof.Shape.ofOption_ok hpr
        | str _ => simp [Fir.natArgs] at hns
      | ctor _ _ | erased => simp [Fir.natArgs] at hns
    | str _ => simp [Fir.natArgs] at hns
  | ctor _ _ | erased => simp [Fir.natArgs] at hns


end Internal

/-- `vm` covers every variable present in runtime environment `ρ`. -/
def BVarMapDom (vm : BVarMap) (ρ : Env) : Prop :=
  ∀ x v, ρ.get? x = some v → (vm.lookup x).isSome = true


namespace Internal

theorem bMarkBigNat_ok_inv {fM : BLowerM Unit} {st st' : BState} {r : Unit}
    (h : fM st = .ok (r, st'))
    (hf : ∀ s, fM s = .ok ((), { s with needBigNat := true, base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) :
    st' = { st with needBigNat := true, base := { st.base with demand := { st.base.demand with needU64Bitwise := true } } } := by
  rw [hf] at h; exact (Prod.mk.inj (Except.ok.inj h)).2.symm


end Internal

namespace Internal

theorem bigArgSafe_of_static {cx : BigCx} {f : FunId} {vm : BVarMap} {a : Arg} {tgt : BigRep}
    (hvmMatch : BVarMapMatches cx f vm) (htCore : isBigCoreRep tgt = true)
    (hsafe : isSafeArgCoerceBigPub cx f a tgt = true) :
    BigArgSafe vm a tgt := by
  cases a with
  | var x =>
    intro nx rx hl
    rw [hvmMatch x nx rx hl]
    unfold isSafeArgCoerceBigPub at hsafe
    simpa [bigArgRepOfPub] using hsafe
  | lit l =>
    cases l with
    | nat n =>
      cases tgt with
      | bigNat => trivial
      | base r =>
        cases r with
        | w64 => simp [isBigCoreRep, isNatCoreRep] at htCore
        | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
          simpa [BigArgSafe, isSafeArgCoerceBigPub, bigArgRepOfPub] using hsafe
    | str _ => simpa [BigArgSafe, isSafeArgCoerceBigPub, bigArgRepOfPub] using hsafe
  | erased => simpa [BigArgSafe, isSafeArgCoerceBigPub, bigArgRepOfPub] using hsafe


end Internal

namespace Internal

theorem bFreshLocal_ok_inv {fF : BLowerM String} {st st' : BState} {nm : String}
    (h : fF st = .ok (nm, st'))
    (hf : ∀ s, fF s = .ok (localName s.base.nextLocal,
      { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })) :
    nm = localName st.base.nextLocal ∧
    st' = { st with base := { st.base with nextLocal := st.base.nextLocal + 1 } } := by
  rw [hf] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩


end Internal

/-- Adjust non-semantic state metadata (`nextLocal`, `nextJp`, `lifted`) on `bps.stFinal`
without altering `demand`, `needBigNat`, `stFuns`, or any `BigFwdProgramState` invariant. -/
def BigFwdProgramState.withFinalMeta {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (bps : BigFwdProgramState P cert sched lp plan)
    (nextLocal' nextJp' : Nat) (lifted' : List Lower.Fn) :
    BigFwdProgramState P cert sched lp plan :=
  { bps with
    stFinal := { bps.stFinal with base := { bps.stFinal.base with
      nextLocal := nextLocal', nextJp := nextJp', lifted := lifted' } } }


namespace Internal

theorem bStateLe_withFinalMeta {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (bps : BigFwdProgramState P cert sched lp plan) {st : BState}
    (hdem : DemandLe st.base.demand bps.stFinal.base.demand)
    (hfl : BFlagsLe st bps.stFinal) :
    BStateLe st (bps.withFinalMeta st.base.nextLocal st.base.nextJp st.base.lifted).stFinal :=
  ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hdem⟩, hfl.trans (BFlagsLe.withBase _ _)⟩

omit [Field F] in
/-- `matchPattern` succeeds on `.construct (.named e []) c (fvars.map .bind)` when
`fvars.length = ws.length`. -/
theorem matchPattern_ctor_binds {world : World F} {h : Heap F}
    {e c : String} :
    ∀ (fvars : List String) (ws : List (SourceValue F)),
      fvars.length = ws.length →
      world.matchPattern [] h (.construct (.named e []) c (fvars.map Aiur.Generic.Pattern.bind))
        (.construct e c ws) = .ok (some (fvars.zip ws)) := by
  have hml : ∀ (m : Aiur.Generic.Pattern F → SourceValue F → Except EvalError (Option (Environment F Nat))),
      (∀ (x : String) (v : SourceValue F), m (.bind x) v = .ok (some [(x, v)])) →
      ∀ (fvars : List String) (ws : List (SourceValue F)),
        fvars.length = ws.length →
        matchListWith (fun x v => m x.1 v) (fvars.map Aiur.Generic.Pattern.bind).attach ws =
          .ok (some (fvars.zip ws)) := by
    intro m hm fvars
    induction fvars with
    | nil =>
      intro ws hlen; cases ws with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons fv tl ih =>
      intro ws hlen; cases ws with
      | nil => simp at hlen
      | cons w wst =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hLiftAny : ∀ {α : Type} {f' : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
            (xs : List α) {ys : List α} (p : ∀ x ∈ xs, x ∈ ys) (vs : List (SourceValue F)),
            matchListWith (fun (x : { z // z ∈ ys }) v => f' x.1 v)
              (List.map (fun (x : { z // z ∈ xs }) => (⟨x.1, p x.1 x.2⟩ : { z // z ∈ ys })) xs.attach) vs =
            matchListWith (fun (x : { z // z ∈ xs }) v => f' x.1 v) xs.attach vs := by
          intro α f' xs
          induction xs with
          | nil => intro _ _ vs; cases vs <;> rfl
          | cons a as ihA =>
            intro ys p vs; cases vs with
            | nil => rfl
            | cons v vs' =>
              simp only [List.attach_cons, List.map_cons, matchListWith]
              congr 1; funext r0; cases r0 <;> try rfl
              simp only [bind, Except.bind, List.map_map]
              have hL := ihA (ys := ys) (fun z hz => p z (List.mem_cons_of_mem a hz)) vs'
              have hR := ihA (ys := a :: as) (fun z hz => List.mem_cons_of_mem a hz) vs'
              have hfn : ((fun (x : { z // z ∈ a :: as }) => (⟨x.1, p x.1 x.2⟩ : { z // z ∈ ys })) ∘
                  fun (x : { z // z ∈ as }) => (⟨x.1, List.mem_cons_of_mem a x.2⟩ : { z // z ∈ a :: as })) =
                  fun (x : { z // z ∈ as }) => (⟨x.1, p x.1 (List.mem_cons_of_mem a x.2)⟩ : { z // z ∈ ys }) := rfl
              rw [hfn, hL, hR]
        change matchListWith (fun x v => m x.1 v)
          (Aiur.Generic.Pattern.bind fv :: tl.map Aiur.Generic.Pattern.bind).attach (w :: wst) =
          .ok (some ((fv, w) :: tl.zip wst))
        simp only [List.attach_cons, matchListWith, hm fv w, bind, Except.bind]
        rw [hLiftAny _ (fun z hz => List.mem_cons_of_mem _ hz), ih wst hlen]
        rfl
  intro fvars ws hlen
  simp only [World.matchPattern]; rw [matchPatternWith]
  simp only [constructorName, Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore, List.map_nil,
    Instance.symbol, List.isEmpty_nil, ↓reduceIte, bne_self_eq_false, List.length_map, hlen,
    Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
  exact hml (fun p v => matchPatternWith world.constant world.constDepth [] h p v)
    (fun x v => by rw [matchPatternWith]; rfl) fvars ws hlen

omit [Field F] in
theorem matchPattern_objN_or_BN {world : World F} {h : Heap F} {nm : String} {w : SourceValue F} :
    world.matchPattern [] h (.construct (.named objQName []) "N" [.bind nm])
      (.construct objQName "N" [w]) = .ok (some [(nm, w)]) ∧
    world.matchPattern [] h (.construct (.named objQName []) "N" [.bind nm])
      (.construct objQName "BN" [w]) = .ok none ∧
    world.matchPattern [] h (.construct (.named objQName []) "BN" [.bind nm])
      (.construct objQName "BN" [w]) = .ok (some [(nm, w)]) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using matchPattern_ctor_binds (world := world) (h := h) (e := objQName) (c := "N") [nm] [w] rfl
  · simp only [World.matchPattern]; rw [matchPatternWith]; simp
  · simpa using matchPattern_ctor_binds (world := world) (h := h) (e := objQName) (c := "BN") [nm] [w] rfl


end Internal

end


end IxCC.AiurBackend.BigNatForward
