import IxCCAiur.BigNatForward.SimDomain

/-! # `BigNatForward` Forward Simulation Shard: `SimBasePrim` -/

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

/-- Forward simulation of `Prog::obj_nat_beq`. -/
theorem evalFnN_objNatBeq_fwd (fc : FieldCompatible64 F)
    {P : Program} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (kp : KernelPrimFwdContracts world)
    (hpO2K : WorldProvidesFnWellFormed enums world (qualified "obj_to_klimbs")
      [("x", .enum objQName)] (qualifyExprF F objToKlimbsFn.body))
    (hpBeq : WorldProvidesFnWellFormed enums world (qualified "obj_nat_beq")
      [("a", .enum objQName), ("b", .enum objQName)] (qualifyExprF F objNatBeqFn.body))
    {a b : Nat} {wa wb : SourceValue F} {h : Heap F}
    (hwfA : Generic.wellFormed enums wa = true) (hwfB : Generic.wellFormed enums wb = true)
    (hA : BVR P objQName bytesQName h (.lit (.nat a)) wa)
    (hB : BVR P objQName bytesQName h (.lit (.nat b)) wb) :
    ∃ d h', Heap.Extends h h' ∧
      EvalFnN world d (qualified "obj_nat_beq") [wa, wb] h (.field (if a = b then 1 else 0)) h' := by
  have hprep := hpBeq [wa, wb] (by simp [hA.type_eq, hB.type_eq]) (by simp [hwfA, hwfB])
  simp only [List.map, List.zip, List.zipWith] at hprep
  cases hA with
  | nat ha =>
    cases hB with
    | nat hb =>
      refine ⟨0, h, Heap.Extends.refl h, .intro hprep ?_⟩
      simp only [objNatBeqFn, matchE, pN, pC, vE, subE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var (by rfl))
        (by
          rw [TypedForward.map_qualifyArmsF_fwd]
          simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj,
            SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.1, pure, Except.pure]; rfl) ?_
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var (by rfl))
        (by
          rw [TypedForward.map_qualifyArmsF_fwd]
          simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, qualifyName_obj,
            SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.1, pure, Except.pure]; rfl) ?_
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      have evSub : EvalExprN world 0 []
          ([("y", .field (b : F))] ++ [("x", .field (a : F))] ++
            [("a", .construct objQName "N" [.field (a : F)]), ("b", .construct objQName "N" [.field (b : F)])])
          (.binary .sub (.var "x") (.var "y")) h (.field ((a : F) - (b : F))) h :=
        .binary (x := .field (a : F)) (y := .field (b : F)) (.var (by simp)) (.var (by simp)) rfl
      by_cases hab : a = b
      · subst hab
        refine .matchValue (bindings := []) (body := .literal 1) (by simpa [sub_self] using evSub)
          (by
            rw [TypedForward.map_qualifyArmsF_fwd]
            simp [List.map, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, SourceSemantics.selectArm,
              World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map])
          (by simp only [↓reduceIte]; exact .literal)
      · have hne : (a : F) - (b : F) ≠ 0 := fun h0 => hab (fc.natCast_inj56 ha hb (sub_eq_zero.mp h0))
        refine .matchValue (bindings := []) (body := .literal 0) evSub
          (by
            rw [TypedForward.map_qualifyArmsF_fwd]
            simp [List.map, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, SourceSemantics.selectArm,
              World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, Ne.symm hne, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map])
          (by simp only [hab, ↓reduceIte]; exact .literal)
    | natBig hpB =>
      rename_i pb
      obtain ⟨d1, pa, h1, ext1, hfn1, hlimA⟩ := kp.klimbs_of_field_mk a h ha
      obtain ⟨d2, h2, ext2, hfn2⟩ := kp.klimbs_beq_mk a b pa pb h1 (repLimbsC_toRepLimbs hlimA) (repLimbs_extend ext1 hpB)
      let D := max d1 d2 + 1
      refine ⟨D, h2, ext1.trans ext2, .intro hprep ?_⟩
      simp only [objNatBeqFn, matchE, pN, pC, vE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var (by rfl))
        (by
          rw [TypedForward.map_qualifyArmsF_fwd]
          simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj,
            SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.1, pure, Except.pure]; rfl) ?_
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var (by rfl))
        (by
          rw [TypedForward.map_qualifyArmsF_fwd]
          simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, qualifyName_obj,
            SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.2.1,
            matchPattern_objN_or_BN.2.2, pure, Except.pure]; rfl) ?_
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
      have hq1 : qualifyName "KernelPrim::klimbs_beq" = "KernelPrim::klimbs_beq" := rfl
      have hq2 : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
      rw [hq1, hq2]
      exact mkF_call' hfn2 (.cons (mkF_call' hfn1 (.cons (.var (by simp)) .nil) (by omega))
        (.cons (.var (by simp)) .nil)) (by omega)
  | natBig hpA =>
    rename_i pa
    obtain ⟨d1, pb, h1, ext1, hfn1, hlimB⟩ := evalFnN_objToKlimbs_fwd kp hpO2K hwfB hB
    obtain ⟨d2, h2, ext2, hfn2⟩ := kp.klimbs_beq_mk a b pa pb h1 (repLimbs_extend ext1 hpA) hlimB
    let D := max d1 d2 + 1
    refine ⟨D, h2, ext1.trans ext2, .intro hprep ?_⟩
    simp only [objNatBeqFn, matchE, pN, pC, vE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    refine .matchValue (.var (by rfl))
      (by
        rw [TypedForward.map_qualifyArmsF_fwd]
        simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj,
          SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.2.1,
          matchPattern_objN_or_BN.2.2, pure, Except.pure]; rfl) ?_
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
    have hq1 : qualifyName "KernelPrim::klimbs_beq" = "KernelPrim::klimbs_beq" := rfl
    have hq2 : qualifyName "obj_to_klimbs" = qualified "obj_to_klimbs" := rfl
    rw [hq1, hq2]
    exact mkF_call' hfn2 (.cons (.var (by simp))
      (.cons (mkF_call' hfn1 (.cons (.var (by simp)) .nil) (by omega)) .nil)) (by omega)


/-- Forward simulation of `Prog::obj_nat_ble`. -/
theorem evalFnN_objNatBle_fwd
    {P : Program} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (kp : KernelPrimFwdContracts world)
    (hSB : ∀ {x y : Nat}, x < natLimit → y < natLimit → ∀ (h0 : Heap F),
      EvalFnN world 2 (qualified "sub_borrow_56") [.field (x : F), .field (y : F)] h0
        (.tuple [.field ((x - y : Nat) : F), .field ((if y ≤ x then 1 else 0 : Nat) : F)]) h0)
    (hpO2K : WorldProvidesFnWellFormed enums world (qualified "obj_to_klimbs")
      [("x", .enum objQName)] (qualifyExprF F objToKlimbsFn.body))
    (hpBle : WorldProvidesFnWellFormed enums world (qualified "obj_nat_ble")
      [("a", .enum objQName), ("b", .enum objQName)] (qualifyExprF F objNatBleFn.body))
    {a b : Nat} {wa wb : SourceValue F} {h : Heap F}
    (hwfA : Generic.wellFormed enums wa = true) (hwfB : Generic.wellFormed enums wb = true)
    (hA : BVR P objQName bytesQName h (.lit (.nat a)) wa)
    (hB : BVR P objQName bytesQName h (.lit (.nat b)) wb) :
    ∃ d h', Heap.Extends h h' ∧
      EvalFnN world d (qualified "obj_nat_ble") [wa, wb] h (.field (if a ≤ b then 1 else 0)) h' := by
  have hprep := hpBle [wa, wb] (by simp [hA.type_eq, hB.type_eq]) (by simp [hwfA, hwfB])
  simp only [List.map, List.zip, List.zipWith] at hprep
  cases hA with
  | nat ha =>
    cases hB with
    | nat hb =>
      refine ⟨3, h, Heap.Extends.refl h, .intro hprep ?_⟩
      simp only [objNatBleFn, matchE, pN, pC, vE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var (by rfl))
        (by
          rw [TypedForward.map_qualifyArmsF_fwd]
          simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj,
            SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.1, pure, Except.pure]; rfl) ?_
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var (by rfl))
        (by
          rw [TypedForward.map_qualifyArmsF_fwd]
          simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, qualifyName_obj,
            SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.1, pure, Except.pure]; rfl) ?_
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
      have hq : qualifyName "sub_borrow_56" = qualified "sub_borrow_56" := rfl
      rw [hq]
      have hfn := hSB hb ha h
      have heq : ((if a ≤ b then 1 else 0 : Nat) : F) = (if a ≤ b then 1 else 0) := by split <;> simp
      rw [← heq]
      exact .project (mkF_call' hfn (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) (by omega))
        (by simp [projectValue])
    | natBig hpB =>
      rename_i pb
      obtain ⟨d1, pa, h1, ext1, hfn1, hlimA⟩ := kp.klimbs_of_field_mk a h ha
      obtain ⟨d2, h2, ext2, hfn2⟩ := kp.klimbs_le_mk a b pa pb h1 (repLimbsC_toRepLimbs hlimA) (repLimbs_extend ext1 hpB)
      let D := max d1 d2 + 1
      refine ⟨D, h2, ext1.trans ext2, .intro hprep ?_⟩
      simp only [objNatBleFn, matchE, pN, pC, vE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var (by rfl))
        (by
          rw [TypedForward.map_qualifyArmsF_fwd]
          simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj,
            SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.1, pure, Except.pure]; rfl) ?_
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var (by rfl))
        (by
          rw [TypedForward.map_qualifyArmsF_fwd]
          simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, qualifyName_obj,
            SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.2.1,
            matchPattern_objN_or_BN.2.2, pure, Except.pure]; rfl) ?_
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
      have hq1 : qualifyName "KernelPrim::klimbs_le" = "KernelPrim::klimbs_le" := rfl
      have hq2 : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
      rw [hq1, hq2]
      exact mkF_call' hfn2 (.cons (mkF_call' hfn1 (.cons (.var (by simp)) .nil) (by omega))
        (.cons (.var (by simp)) .nil)) (by omega)
  | natBig hpA =>
    rename_i pa
    obtain ⟨d1, pb, h1, ext1, hfn1, hlimB⟩ := evalFnN_objToKlimbs_fwd kp hpO2K hwfB hB
    obtain ⟨d2, h2, ext2, hfn2⟩ := kp.klimbs_le_mk a b pa pb h1 (repLimbs_extend ext1 hpA) hlimB
    let D := max d1 d2 + 1
    refine ⟨D, h2, ext1.trans ext2, .intro hprep ?_⟩
    simp only [objNatBleFn, matchE, pN, pC, vE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    refine .matchValue (.var (by rfl))
      (by
        rw [TypedForward.map_qualifyArmsF_fwd]
        simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj,
          SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.2.1,
          matchPattern_objN_or_BN.2.2, pure, Except.pure]; rfl) ?_
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
    have hq1 : qualifyName "KernelPrim::klimbs_le" = "KernelPrim::klimbs_le" := rfl
    have hq2 : qualifyName "obj_to_klimbs" = qualified "obj_to_klimbs" := rfl
    rw [hq1, hq2]
    exact mkF_call' hfn2 (.cons (.var (by simp))
      (.cons (mkF_call' hfn1 (.cons (.var (by simp)) .nil) (by omega)) .nil)) (by omega)


/-- Forward simulation of `Prog::obj_nat_blt`. -/
theorem evalFnN_objNatBlt_fwd
    {P : Program} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (kp : KernelPrimFwdContracts world)
    (hSB : ∀ {x y : Nat}, x < natLimit → y < natLimit → ∀ (h0 : Heap F),
      EvalFnN world 2 (qualified "sub_borrow_56") [.field (x : F), .field (y : F)] h0
        (.tuple [.field ((x - y : Nat) : F), .field ((if y ≤ x then 1 else 0 : Nat) : F)]) h0)
    (hpO2K : WorldProvidesFnWellFormed enums world (qualified "obj_to_klimbs")
      [("x", .enum objQName)] (qualifyExprF F objToKlimbsFn.body))
    (hpBlt : WorldProvidesFnWellFormed enums world (qualified "obj_nat_blt")
      [("a", .enum objQName), ("b", .enum objQName)] (qualifyExprF F objNatBltFn.body))
    {a b : Nat} {wa wb : SourceValue F} {h : Heap F}
    (hwfA : Generic.wellFormed enums wa = true) (hwfB : Generic.wellFormed enums wb = true)
    (hA : BVR P objQName bytesQName h (.lit (.nat a)) wa)
    (hB : BVR P objQName bytesQName h (.lit (.nat b)) wb) :
    ∃ d h', Heap.Extends h h' ∧
      EvalFnN world d (qualified "obj_nat_blt") [wa, wb] h (.field (if a < b then 1 else 0)) h' := by
  have hprep := hpBlt [wa, wb] (by simp [hA.type_eq, hB.type_eq]) (by simp [hwfA, hwfB])
  simp only [List.map, List.zip, List.zipWith] at hprep
  cases hA with
  | nat ha =>
    cases hB with
    | nat hb =>
      refine ⟨3, h, Heap.Extends.refl h, .intro hprep ?_⟩
      simp only [objNatBltFn, matchE, pN, pC, vE, subE, litE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var (by rfl))
        (by
          rw [TypedForward.map_qualifyArmsF_fwd]
          simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj,
            SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.1, pure, Except.pure]; rfl) ?_
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var (by rfl))
        (by
          rw [TypedForward.map_qualifyArmsF_fwd]
          simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, qualifyName_obj,
            SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.1, pure, Except.pure]; rfl) ?_
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
      have hq : qualifyName "sub_borrow_56" = qualified "sub_borrow_56" := rfl
      rw [hq]
      have hfn := hSB ha hb h
      refine .binary (x := .field (1 : F)) (y := .field ((if b ≤ a then 1 else 0 : Nat) : F))
        (by simpa [Nat.cast_one] using (EvalExprN.literal (world := world) (d := 3) (types := []) (locals := _) (x := (1 : F)) (heap := h)))
        (.project (mkF_call' hfn (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) (by omega))
          (by simp [projectValue])) ?_
      simp only [evalBinOp, Except.ok.injEq, Value.field.injEq]
      by_cases hlt : a < b
      · have hle : ¬ b ≤ a := by omega
        simp [hlt, hle]
      · have hle : b ≤ a := by omega
        simp [hlt, hle]
    | natBig hpB =>
      rename_i pb
      obtain ⟨d1, pa, h1, ext1, hfn1, hlimA⟩ := kp.klimbs_of_field_mk a h ha
      obtain ⟨d2, h2, ext2, hfn2⟩ := kp.klimbs_lt_mk a b pa pb h1 (repLimbsC_toRepLimbs hlimA) (repLimbs_extend ext1 hpB)
      let D := max d1 d2 + 1
      refine ⟨D, h2, ext1.trans ext2, .intro hprep ?_⟩
      simp only [objNatBltFn, matchE, pN, pC, vE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var (by rfl))
        (by
          rw [TypedForward.map_qualifyArmsF_fwd]
          simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj,
            SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.1, pure, Except.pure]; rfl) ?_
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .matchValue (.var (by rfl))
        (by
          rw [TypedForward.map_qualifyArmsF_fwd]
          simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, qualifyName_obj,
            SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.2.1,
            matchPattern_objN_or_BN.2.2, pure, Except.pure]; rfl) ?_
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
      have hq1 : qualifyName "KernelPrim::klimbs_lt" = "KernelPrim::klimbs_lt" := rfl
      have hq2 : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
      rw [hq1, hq2]
      exact mkF_call' hfn2 (.cons (mkF_call' hfn1 (.cons (.var (by simp)) .nil) (by omega))
        (.cons (.var (by simp)) .nil)) (by omega)
  | natBig hpA =>
    rename_i pa
    obtain ⟨d1, pb, h1, ext1, hfn1, hlimB⟩ := evalFnN_objToKlimbs_fwd kp hpO2K hwfB hB
    obtain ⟨d2, h2, ext2, hfn2⟩ := kp.klimbs_lt_mk a b pa pb h1 (repLimbs_extend ext1 hpA) hlimB
    let D := max d1 d2 + 1
    refine ⟨D, h2, ext1.trans ext2, .intro hprep ?_⟩
    simp only [objNatBltFn, matchE, pN, pC, vE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    refine .matchValue (.var (by rfl))
      (by
        rw [TypedForward.map_qualifyArmsF_fwd]
        simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj,
          SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.2.1,
          matchPattern_objN_or_BN.2.2, pure, Except.pure]; rfl) ?_
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
    have hq1 : qualifyName "KernelPrim::klimbs_lt" = "KernelPrim::klimbs_lt" := rfl
    have hq2 : qualifyName "obj_to_klimbs" = qualified "obj_to_klimbs" := rfl
    rw [hq1, hq2]
    exact mkF_call' hfn2 (.cons (.var (by simp))
      (.cons (mkF_call' hfn1 (.cons (.var (by simp)) .nil) (by omega)) .nil)) (by omega)


/-- Forward simulation of `Prog::obj_low_u8`. -/
theorem evalFnN_objLowU8_fwd
    {P : Program} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (kp : KernelPrimFwdContracts world) (u8u64 : U8U64FwdContracts world)
    (hpLow : WorldProvidesFnWellFormed enums world (qualified "obj_low_u8")
      [("a", .enum objQName)] (qualifyExprF F objLowU8Fn.body))
    {n : Nat} {wa : SourceValue F} {h : Heap F}
    (hwfA : Generic.wellFormed enums wa = true)
    (hA : BVR P objQName bytesQName h (.lit (.nat n)) wa) :
    ∃ d h', Heap.Extends h h' ∧
      EvalFnN world d (qualified "obj_low_u8") [wa] h (.field ((n % 256 : Nat) : F)) h' := by
  have hprep := hpLow [wa] (by simp [hA.type_eq]) (by simp [hwfA])
  simp only [List.map, List.zip, List.zipWith] at hprep
  cases hA with
  | nat hn =>
    refine ⟨3, h, Heap.Extends.refl h, .intro hprep ?_⟩
    simp only [objLowU8Fn, matchE, pN, pC, vE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    refine .matchValue (.var (by rfl))
      (by
        rw [TypedForward.map_qualifyArmsF_fwd]
        simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj,
          SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.1, pure, Except.pure]; rfl) ?_
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
    have hq1 : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
    have hq2 : qualifyName "UInt64::from_field" = "UInt64::from_field" := rfl
    rw [hq1, hq2]
    have hff := u8u64.u64_from_field_mk n h hn
    have htf := u8u64.u8_to_field_mk (n % 256) h
    exact mkF_call' htf (.cons (.index (mkF_call' hff (.cons (.var (by simp)) .nil) (by omega))
      (by simp [u64WordOfNat, projectValue, TypedForward.byteAt])) .nil) (by omega)
  | natBig hpA =>
    obtain ⟨d1, h1, ext1, hfn1⟩ := kp.klimbs_low_u8_mk n _ h hpA
    refine ⟨d1 + 1, h1, ext1, .intro hprep ?_⟩
    simp only [objLowU8Fn, matchE, pN, pC, vE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    refine .matchValue (.var (by rfl))
      (by
        rw [TypedForward.map_qualifyArmsF_fwd]
        simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj,
          SourceSemantics.selectArm, bind, Except.bind, matchPattern_objN_or_BN.2.1,
          matchPattern_objN_or_BN.2.2, pure, Except.pure]; rfl) ?_
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
    have hq : qualifyName "KernelPrim::klimbs_low_u8" = "KernelPrim::klimbs_low_u8" := rfl
    rw [hq]
    exact mkF_call' hfn1 (.cons (.var (by simp)) .nil) (by omega)


omit [DecidableEq F] in
/-- Every `TVR` value on a non-`.data` target has `noObjBNVal w = true` when converted to `BTVR`. -/
private theorem noObjBNVal_of_tvr_bool {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {target : Rep} {v : Fir.Val} {w : SourceValue F}
    (hnd : ∀ d, target ≠ .data d) (htvr : TVR P cert feat h target v w) :
    (∀ b, Fir.boolVal P b = some v → noObjBNVal w = true) := by
  intro b hbv
  have hvCtor : ∃ c, v = .ctor c [] := by
    unfold Fir.boolVal at hbv
    cases hk : (if b then P.known.boolTrue else P.known.boolFalse) with
    | none => simp [hk] at hbv
    | some k0 =>
      rw [hk] at hbv
      cases hci : P.ctorInfo? k0 with
      | none => simp [hci] at hbv
      | some c0 => simp only [hci, Option.map_some, Option.some.injEq] at hbv; exact ⟨c0, hbv.symm⟩
  obtain ⟨c, rfl⟩ := hvCtor
  cases htvr with
  | enumVal _ _ _ _ _ =>
    exact noObjBNVal_of_nonObjCtor (Or.inr (BigNatWholeProof.ctorNameOf_ne_BN _ _)) rfl
  | obj hvr =>
    cases hvr with
    | ctor _ _ _ hvrs =>
      cases hvrs
      exact noObjBNVal_of_nonObjCtor (Or.inr (BigNatWholeProof.ctorNameOf_ne_BN _ _)) rfl
  | dataVal => exact False.elim (hnd _ rfl)
  | dataPtrVal => exact False.elim (hnd _ rfl)


private theorem validEnum_of_boolEnum? {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {ind : Src.CId} {tt ff : String}
    (hbe : (TCx.mk P cert (scanFeatures P) sched).boolEnum? = some (ind, tt, ff)) :
    validEnum P cert ind = true := by
  unfold TCx.boolEnum? at hbe
  cases h1 : P.known.boolTrue with | none => simp [h1] at hbe | some k1 =>
  cases h2 : P.known.boolFalse with | none => simp [h1, h2] at hbe | some k2 =>
  cases h3 : (TCx.mk P cert (scanFeatures P) sched).ctorEntry? k1 with | none => simp [h1, h2, h3] at hbe | some p1 =>
  cases h4 : (TCx.mk P cert (scanFeatures P) sched).ctorEntry? k2 with | none => simp [h1, h2, h4] at hbe | some p2 =>
  simp only [h1, h2, h3, h4, bind, Option.bind] at hbe
  split at hbe
  · cases h5 : cert.enums.find? (fun e => validEnum P cert e.1 && e.2.contains k1 && e.2.contains k2) with
    | none => rw [h5] at hbe; simp at hbe
    | some e0 =>
      rw [h5] at hbe
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at hbe
      obtain ⟨rfl, _, _⟩ := hbe
      have hp := List.find?_some h5
      simp only [Bool.and_eq_true] at hp
      exact hp.1.1
  · simp at hbe


/-- Bridge `BFwdTargetOk` on boolean target (`enum`/`obj`) to `TypedForward.FwdTargetOk`. -/
private theorem bFwdTargetOk_bool_to_fwd {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {hasBN : Bool} {target : Rep} {v : Fir.Val}
    (hbt : isBoolTargetBigPub (.base target) = true)
    (hve : ∀ ind, target = .enum ind → validEnum P cert ind = true)
    (htok : BFwdTargetOk P cert plan (bigFast P cert) hasBN (.base target) v) :
    TypedForward.FwdTargetOk P cert (scanFeatures P) target v := by
  cases target with
  | «enum» ind =>
    cases v with
    | ctor c fs =>
      cases fs with
      | nil =>
        dsimp [BFwdTargetOk] at htok
        obtain ⟨ks, _, _, henum, hmem, _, _, _⟩ := htok
        exact Or.inr (Or.inr ⟨.enum ind, by simp [repOf, hve ind rfl], .enum henum hmem⟩)
      | cons _ _ => exact False.elim htok
    | _ => exact False.elim htok
  | obj => exact TypedForward.FwdTargetOk.obj
  | irr | nat _ | w8 | w16 | w32 | w64 | data _ => simp [isBoolTargetBigPub] at hbt


/-- Forward simulation of `TypedLower.boolPairExpr` into `BTVR` (reusing `TypedForward.eval_boolPairExpr_complete`). -/
private theorem eval_boolPairExpr_big_fwd
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {plan : BigNatPlan} {hasBN : Bool}
    {world : World F} {d : Nat} {locals : Environment F Nat} {h : Heap F}
    {target : Rep} {ttE ffE : Lower.Expr} {st0 st1 : TState} {b : Bool} {v : Fir.Val}
    (hbt : isBoolTargetBigPub (.base target) = true)
    (hbp : TypedLower.boolPairExpr { P, cert, feat := scanFeatures P, sched } target st0 = .ok ((ttE, ffE), st1))
    (hbv : Fir.boolVal P b = some v)
    (htok : BFwdTargetOk P cert plan (bigFast P cert) hasBN (.base target) v) :
    DemandLe st0.demand st1.demand ∧
    ∃ w, EvalExprN world d [] locals (qualifyExprF F (if b then ttE else ffE)) h w h ∧
      BTVR P cert plan (bigFast P cert) h (.base target) v w ∧ noObjBNVal w = true := by
  have hnd : ∀ did, target ≠ .data did := by intro did hEq; subst hEq; simp [isBoolTargetBigPub] at hbt
  have hve : ∀ ind, target = .enum ind → validEnum P cert ind = true := by
    intro ind hEq; subst hEq
    unfold TypedLower.boolPairExpr at hbp
    cases hbe : (TCx.mk P cert (scanFeatures P) sched).boolEnum? with
    | none =>
      simp only [hbe] at hbp
      exact False.elim (by
        have hd : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (s : TState) (msg : String),
            fL (throw msg) s = .ok ((ttE, ffE), st1) →
            (∀ {α} (r : Except String α) s0, fL r s0 = match r with | .ok a => .ok (a, s0) | .error e => .error e) →
            False := fun _ _ _ hm hdef => by rw [hdef] at hm; cases hm
        exact hd _ _ _ hbp (fun _ _ => rfl))
    | some triple =>
      rcases triple with ⟨bind_, tt, ff⟩
      simp only [hbe] at hbp
      by_cases hbi : (bind_ == ind) = true
      · have hbiEq : bind_ = ind := beq_iff_eq.mp hbi
        subst bind_
        exact validEnum_of_boolEnum? hbe
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hbp
        exact False.elim (by
          have hd : ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α) (s : TState) (msg : String),
              fL (throw msg) s = .ok ((ttE, ffE), st1) →
              (∀ {α} (r : Except String α) s0, fL r s0 = match r with | .ok a => .ok (a, s0) | .error e => .error e) →
              False := fun _ _ _ hm hdef => by rw [hdef] at hm; cases hm
          exact hd _ _ _ hbp (fun _ _ => rfl))
  obtain ⟨hle, w, ev, htvr⟩ :=
    TypedForward.eval_boolPairExpr_complete (F := F) (world := world) (d := d) (locals := locals) (h := h)
      hbp hbv (bFwdTargetOk_bool_to_fwd hbt hve htok)
  exact ⟨hle, w, ev, btvr_of_tvr_nonData hnd htvr, noObjBNVal_of_tvr_bool hnd htvr b hbv⟩


/-- Shared forward simulation for `matchE condExpr [(.literal 0, ffE), (.wildcard, ttE)]`
given a `TypedLower.boolPairExpr` lowering of `target` (covers both `BigNatLower.wrapBigBool` and
`TypedLower.wrapBool`). -/
private theorem eval_matchBoolPair_fwd
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {plan : BigNatPlan} {hasBN : Bool}
    {world : World F} {d : Nat} {locals : Environment F Nat} {h h1 : Heap F}
    {condExpr ttE ffE : Lower.Expr} {target : Rep} {st0 st1 : TState} {b : Bool} {v : Fir.Val}
    (hbt : isBoolTargetBigPub (.base target) = true)
    (hbp : TypedLower.boolPairExpr { P, cert, feat := scanFeatures P, sched } target st0 = .ok ((ttE, ffE), st1))
    (evCond : EvalExprN world d [] locals (qualifyExprF F condExpr) h
      (.field (if b then (1 : F) else 0)) h1)
    (hbv : Fir.boolVal P b = some v)
    (htok : BFwdTargetOk P cert plan (bigFast P cert) hasBN (.base target) v) :
    ∃ w, EvalExprN world d [] locals
        (qualifyExprF F (matchE condExpr [(.literal 0, ffE), (.wildcard, ttE)])) h w h1 ∧
      BTVR P cert plan (bigFast P cert) h1 (.base target) v w ∧ noObjBNVal w = true := by
  obtain ⟨_, w, evArm, hbtvr, hwnb⟩ := eval_boolPairExpr_big_fwd (world := world) (d := d)
    (locals := locals) (h := h1) (plan := plan) (hasBN := hasBN) hbt hbp hbv htok
  refine ⟨w, ?_, hbtvr, hwnb⟩
  simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
  cases b with
  | true =>
    simp only [↓reduceIte] at evCond evArm
    refine .matchValue (bindings := []) (body := qualifyExprF F ttE) (by simpa [qualifyExprF] using evCond)
      (by
        rw [TypedForward.map_qualifyArmsF_fwd]
        simp [List.map, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, SourceSemantics.selectArm,
          World.matchPattern, matchPatternWith, Aiur.Pattern.bindings])
      (by simpa [qualifyExprF] using evArm)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at evCond evArm
    refine .matchValue (bindings := []) (body := qualifyExprF F ffE) (by simpa [qualifyExprF] using evCond)
      (by
        rw [TypedForward.map_qualifyArmsF_fwd]
        simp [List.map, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, SourceSemantics.selectArm,
          World.matchPattern, matchPatternWith, Aiur.Pattern.bindings])
      (by simpa [qualifyExprF] using evArm)


namespace Internal

/-- Forward simulation of private `BigNatLower.wrapBigBool` (polymorphic in private helpers). -/
theorem eval_wrapBigBool_poly
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {plan : BigNatPlan} {hasBN : Bool}
    {world : World F} {d : Nat} {locals : Environment F Nat} {h h1 : Heap F}
    {condExpr e' : Lower.Expr} {target : BigRep} {st st' : BState} {b : Bool} {v : Fir.Val}
    (fL : ∀ {α : Type}, Except String α → BLowerM α) (fM : (Demand → Demand) → BLowerM Unit)
    (hfL : ∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e)
    (hfM : ∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } }))
    (hbt : isBoolTargetBigPub target = true)
    (hwb :
      (let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
       match target with
       | .base (.enum ind) =>
         match cx.base.boolEnum? with
         | some (bind_, tt, ff) =>
           if bind_ == ind then
             pure (matchE condExpr
               [(.literal 0, Aiur.Generic.Expr.construct (enumName ind) (some []) ff []),
                (.wildcard, Aiur.Generic.Expr.construct (enumName ind) (some []) tt [])])
           else fL (throw "wrapBigBool: enum mismatch")
         | none => fL (throw "wrapBigBool: Bool enum missing")
       | .base .obj => do
         fM fun d0 => { d0 with needObj := true }
         let some (tt, ff) := (Lower.Cx.mk cx.base.P).boolNames | fL (throw "wrapBigBool: Bool pins missing")
         pure (matchE condExpr [(.literal 0, mk ff []), (.wildcard, mk tt [])])
       | _ => fL (throw s!"wrapBigBool: unexpected target rep {reprStr target}")) st = .ok (e', st'))
    (evCond : EvalExprN world d [] locals (qualifyExprF F condExpr) h
      (.field (if b then (1 : F) else 0)) h1)
    (hbv : Fir.boolVal P b = some v)
    (htok : BFwdTargetOk P cert plan (bigFast P cert) hasBN target v) :
    ∃ w, EvalExprN world d [] locals (qualifyExprF F e') h w h1 ∧
      BTVR P cert plan (bigFast P cert) h1 target v w ∧ noObjBNVal w = true := by
  let cxB : TCx := { P, cert, feat := scanFeatures P, sched }
  cases target with
  | bigNat => simp [isBoolTargetBigPub] at hbt
  | base r =>
    cases r with
    | «enum» ind =>
      cases hbe : cxB.boolEnum? with
      | none => simp [cxB, hbe, hfL, throw, throwThe, MonadExceptOf.throw] at hwb
      | some triple =>
        rcases triple with ⟨bind_, tt, ff⟩
        simp only [cxB, hbe] at hwb
        by_cases hbi : (bind_ == ind) = true
        · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb
          obtain ⟨rfl, _⟩ := hwb
          have hbp : TypedLower.boolPairExpr cxB (.enum ind) st.base =
              .ok ((.construct (enumName ind) (some []) tt [], .construct (enumName ind) (some []) ff []), st.base) := by
            unfold TypedLower.boolPairExpr; simp [cxB, hbe, hbi, pure, StateT.pure, Except.pure]
          exact eval_matchBoolPair_fwd hbt hbp evCond hbv htok
        · simp [hbi, hfL, throw, throwThe, MonadExceptOf.throw] at hwb
    | obj =>
      obtain ⟨_, s1, hm, hwb⟩ := bBind_ok_inv hwb
      rw [hfM] at hm; cases hm
      cases hbn : (Lower.Cx.mk P).boolNames with
      | none => simp [hbn, hfL, throw, throwThe, MonadExceptOf.throw] at hwb
      | some pr =>
        rcases pr with ⟨tt, ff⟩
        simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb
        obtain ⟨rfl, _⟩ := hwb
        have hbp : TypedLower.boolPairExpr cxB .obj st.base =
            .ok ((mk tt [], mk ff []), { st.base with demand := { st.base.demand with needObj := true } }) := by
          unfold TypedLower.boolPairExpr; dsimp only
          have htM : ∀ (gM : (Demand → Demand) → TLowerM Unit) (u : Demand → Demand)
              (k : Unit → TLowerM (Lower.Expr × Lower.Expr)),
              (∀ u' s, gM u' s = .ok ((), { s with demand := u' s.demand })) →
              (gM u >>= k) st.base = k () { st.base with demand := u st.base.demand } := fun _ _ _ hd => by
            simp only [bind, StateT.bind, Except.bind, hd]
          rw [htM]
          · simp only [cxB, hbn, pure, StateT.pure, Except.pure]
          · intro _ _; rfl
        exact eval_matchBoolPair_fwd hbt hbp evCond hbv htok
    | irr | nat _ | w8 | w16 | w32 | w64 | data _ => simp [isBoolTargetBigPub] at hbt


end Internal

/-- Forward simulation of private `TypedLower.wrapBool` into `BTVR`. -/
private theorem eval_wrapBool_big_poly
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {plan : BigNatPlan} {hasBN : Bool}
    {world : World F} {d : Nat} {locals : Environment F Nat} {h h1 : Heap F}
    {condExpr e' : Lower.Expr} {target : Rep} {st st' : TState} {b : Bool} {v : Fir.Val}
    (fL : ∀ {α : Type}, Except String α → TLowerM α) (fM : (Demand → Demand) → TLowerM Unit)
    (hfL : ∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error e => .error e)
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand }))
    (hbt : isBoolTargetBigPub (.base target) = true)
    (hwb :
      (let cx : TCx := { P, cert, feat := scanFeatures P, sched }
       match target with
       | .enum ind =>
         match cx.boolEnum? with
         | some (bind_, tt, ff) =>
           if bind_ == ind then
             pure (matchE condExpr
               [(.literal 0, Aiur.Generic.Expr.construct (enumName ind) (some []) ff []),
                (.wildcard, Aiur.Generic.Expr.construct (enumName ind) (some []) tt [])])
           else fL (throw "wrapBool: enum mismatch")
         | none => fL (throw "wrapBool: Bool enum missing")
       | .obj => do
         fM fun d0 => { d0 with needObj := true }
         let some (tt, ff) := (Lower.Cx.mk cx.P).boolNames | fL (throw "wrapBool: Bool pins missing")
         pure (matchE condExpr [(.literal 0, mk ff []), (.wildcard, mk tt [])])
       | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr target}")) st = .ok (e', st'))
    (evCond : EvalExprN world d [] locals (qualifyExprF F condExpr) h
      (.field (if b then (1 : F) else 0)) h1)
    (hbv : Fir.boolVal P b = some v)
    (htok : BFwdTargetOk P cert plan (bigFast P cert) hasBN (.base target) v) :
    ∃ w, EvalExprN world d [] locals (qualifyExprF F e') h w h1 ∧
      BTVR P cert plan (bigFast P cert) h1 (.base target) v w ∧ noObjBNVal w = true := by
  let cxB : TCx := { P, cert, feat := scanFeatures P, sched }
  cases target with
  | «enum» ind =>
    cases hbe : cxB.boolEnum? with
    | none => simp [cxB, hbe, hfL, throw, throwThe, MonadExceptOf.throw] at hwb
    | some triple =>
      rcases triple with ⟨bind_, tt, ff⟩
      simp only [cxB, hbe] at hwb
      by_cases hbi : (bind_ == ind) = true
      · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb
        obtain ⟨rfl, _⟩ := hwb
        have hbp : TypedLower.boolPairExpr cxB (.enum ind) st =
            .ok ((.construct (enumName ind) (some []) tt [], .construct (enumName ind) (some []) ff []), st) := by
          unfold TypedLower.boolPairExpr; simp [cxB, hbe, hbi, pure, StateT.pure, Except.pure]
        exact eval_matchBoolPair_fwd hbt hbp evCond hbv htok
      · simp [hbi, hfL, throw, throwThe, MonadExceptOf.throw] at hwb
  | obj =>
    obtain ⟨_, s1, hm, hwb⟩ := TypedForward.tBind_ok_inv hwb
    rw [hfM] at hm; cases hm
    cases hbn : (Lower.Cx.mk P).boolNames with
    | none => simp [hbn, hfL, throw, throwThe, MonadExceptOf.throw] at hwb
    | some pr =>
      rcases pr with ⟨tt, ff⟩
      simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb
      obtain ⟨rfl, _⟩ := hwb
      have hbp : TypedLower.boolPairExpr cxB .obj st =
          .ok ((mk tt [], mk ff []), { st with demand := { st.demand with needObj := true } }) := by
        unfold TypedLower.boolPairExpr; dsimp only
        have htM : ∀ (gM : (Demand → Demand) → TLowerM Unit) (u : Demand → Demand)
            (k : Unit → TLowerM (Lower.Expr × Lower.Expr)),
            (∀ u' s, gM u' s = .ok ((), { s with demand := u' s.demand })) →
            (gM u >>= k) st = k () { st with demand := u st.demand } := fun _ _ _ hd => by
          simp only [bind, StateT.bind, Except.bind, hd]
        rw [htM]
        · simp only [cxB, hbn, pure, StateT.pure, Except.pure]
        · intro _ _; rfl
      exact eval_matchBoolPair_fwd hbt hbp evCond hbv htok
  | irr | nat _ | w8 | w16 | w32 | w64 | data _ => simp [isBoolTargetBigPub] at hbt


private theorem bvmToTvmPub_lookup :
    ∀ (vm : BVarMap) (x : Var),
      (bvmToTvmPub vm).lookup x = (vm.lookup x).map fun p => (p.1, p.2.toBaseRep)
  | [], _ => rfl
  | (v, nx, r) :: rest, x => by
    simp only [bvmToTvmPub, List.map_cons, List.lookup]
    by_cases h : (x == v) = true
    · simp [h]
    · simp only [h]; exact bvmToTvmPub_lookup rest x


private theorem argIsW64Var_bvmToTvm_false {vm : BVarMap}
    (hvmCore : BVarMapBigCore vm) (a : Arg) :
    TypedLower.argIsW64Var (bvmToTvmPub vm) a = false := by
  cases a with
  | var x =>
    simp only [TypedLower.argIsW64Var, bvmToTvmPub_lookup]
    cases hl : vm.lookup x with
    | none => rfl
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      have hc := hvmCore x nx rx hl
      cases rx with
      | bigNat => rfl
      | base r =>
        cases r with
        | w64 => simp [isBigCoreRep, isNatCoreRep] at hc
        | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj => rfl
  | lit _ | erased => rfl


private theorem tMark_ok_inv {fM : (Demand → Demand) → TLowerM Unit} {u : Demand → Demand}
    {st st' : TState} {r : Unit}
    (h : fM u st = .ok (r, st'))
    (hd : ∀ u' s, fM u' s = .ok ((), { s with demand := u' s.demand })) :
    st' = { st with demand := u st.demand } := by
  rw [hd] at h; exact (Prod.mk.inj (Except.ok.inj h)).2.symm


private theorem tFreshLocal_ok_inv {fF : TLowerM String} {st st' : TState} {nm : String}
    (h : fF st = .ok (nm, st'))
    (hd : ∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) :
    nm = localName st.nextLocal ∧ st' = { st with nextLocal := st.nextLocal + 1 } := by
  rw [hd] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩


private theorem tLift_err_elim {α : Type} {fL : {β : Type} → Except String β → TLowerM β}
    {msg : String} {st st' : TState} {r : α}
    (h : fL (throw msg) st = .ok (r, st'))
    (hd : ∀ {β} (x : Except String β) s, fL x s = match x with | .ok a => .ok (a, s) | .error e => .error e) :
    False := by
  rw [hd] at h; cases h


private theorem smallLitNat?_eval_inv {ρ : Env} {maxK k n : Nat} {a : Arg}
    (hs : TypedLower.smallLitNat? maxK a = some k) (hev : a.eval ρ = some (.lit (.nat n))) :
    n = k ∧ k ≤ maxK := by
  cases a with
  | lit l =>
    cases l with
    | nat m =>
      simp only [TypedLower.smallLitNat?] at hs
      split at hs
      · simp only [Option.some.injEq] at hs; subst hs
        simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at hev
        exact ⟨hev.symm, by assumption⟩
      · cases hs
    | str _ => simp [TypedLower.smallLitNat?] at hs
  | var _ | erased => simp [TypedLower.smallLitNat?] at hs


namespace Internal

theorem natShr_sem_eq_shiftRight (na nb : Nat) :
    (if na.log2 < nb then 0 else na / 2 ^ nb) = Nat.shiftRight na nb := by
  change (if na.log2 < nb then 0 else na / 2 ^ nb) = na >>> nb
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h : na.log2 < nb
  · simp only [h, ↓reduceIte]
    symm; apply Nat.div_eq_of_lt
    by_cases ha0 : na = 0
    · subst ha0; exact Nat.two_pow_pos nb
    · exact lt_of_lt_of_le (Nat.lt_log2_self) (Nat.pow_le_pow_right (by omega) (by omega))
  · simp only [h, ↓reduceIte]


end Internal

private theorem isLitNat_eval_eq {ρ : Env} {k n : Nat} {a : Arg}
    (hl : TypedLower.isLitNat k a = true) (he : a.eval ρ = some (.lit (.nat n))) : n = k := by
  cases a with
  | lit l =>
    cases l with
    | nat m =>
      simp only [TypedLower.isLitNat, beq_iff_eq] at hl; subst hl
      simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at he
      exact he.symm
    | str _ => simp [TypedLower.isLitNat] at hl
  | var _ | erased => simp [TypedLower.isLitNat] at hl


/-- Forward simulation of `TypedLower.tArgRaw` on a non-big, non-obj `Nat` operand under `BVarMapBigCore`. -/
private theorem eval_baseFieldNatRaw_fwd
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {plan : BigNatPlan}
    {world : World F} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {a : Arg} {n : Nat} {ea : Lower.Expr} {ra : Rep} {st0 st1 : TState}
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgCovered vm locals a)
    (hvmCore : BVarMapBigCore vm)
    (hnotBig : isBigArgPub vm a = false)
    (hnotObj : isObjArgPub vm a = false)
    (heval : a.eval ρ = some (.lit (.nat n)))
    (hraw : TypedLower.tArgRaw { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a st0 = .ok ((ea, ra), st1)) :
    st1 = st0 ∧ ra.isFieldNat = true ∧ n < min ra.fieldBound natLimit ∧ n < natLimit ∧
    EvalExprN world 0 [] locals (qualifyExprF F ea) h (.field (n : F)) h := by
  cases a with
  | var x =>
    unfold TypedLower.tArgRaw at hraw; dsimp only at hraw
    rw [bvmToTvmPub_lookup] at hraw
    cases hl : vm.lookup x with
    | none => simp only [hl, Option.map_none] at hraw; exact False.elim (tLift_err_elim hraw (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl, Option.map_some, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hraw
      have hcore := hvmCore x nx rx hl
      obtain ⟨w, hloc⟩ := hcov nx rx hl
      obtain ⟨v', hv', hbtvr⟩ := henv.rel x nx rx w hl hloc
      simp only [Arg.eval] at heval; rw [hv', Option.some.injEq] at heval; subst heval
      cases rx with
      | bigNat => simp [isBigArgPub, hl] at hnotBig
      | base r =>
        cases r with
        | obj => simp [isObjArgPub, hl] at hnotObj
        | w32 | w64 => simp [isBigCoreRep, isNatCoreRep] at hcore
        | irr | «enum» _ | data _ => cases hbtvr
        | nat b =>
          cases hbtvr with
          | nat hsm =>
            refine ⟨rfl, rfl, by simpa [BigRep.toBaseRep, Rep.fieldBound] using hsm,
              lt_of_lt_of_le hsm (Nat.min_le_right _ _), ?_⟩
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var hloc
        | w8 =>
          cases hbtvr with
          | w8 hsm =>
            refine ⟨rfl, rfl, Nat.lt_min.mpr ⟨hsm, lt_trans hsm (by unfold natLimit; omega)⟩,
              lt_trans hsm (by unfold natLimit; omega), ?_⟩
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var hloc
        | w16 =>
          cases hbtvr with
          | w16 hsm =>
            refine ⟨rfl, rfl, Nat.lt_min.mpr ⟨hsm, lt_trans hsm (by unfold natLimit; omega)⟩,
              lt_trans hsm (by unfold natLimit; omega), ?_⟩
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var hloc
  | lit l =>
    cases l with
    | nat m =>
      simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at heval; subst heval
      have hm : m < natLimit := by simp only [isBigArgPub, decide_eq_false_iff_not] at hnotBig; omega
      unfold TypedLower.tArgRaw at hraw
      simp only [hm, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hraw
      refine ⟨rfl, rfl, Nat.lt_min.mpr ⟨by simp [Rep.fieldBound]; omega, hm⟩, hm, ?_⟩
      simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .literal
    | str _ => simp [Arg.eval] at heval
  | erased => simp [Arg.eval] at heval


/-- Coercing any field-nat `ra` (`ra.isFieldNat = true`) to `.nat natLimit` via `TypedLower.coerceE`
is the identity (`xa = ea ∧ st1 = st0`). -/
private theorem coerceE_fieldNat_to56_eq {cx : TCx} {ra : Rep} {ea xa : Lower.Expr} {st0 st1 : TState}
    (hfn : ra.isFieldNat = true)
    (hco : TypedLower.coerceE cx ra (.nat natLimit) ea st0 = .ok (xa, st1)) :
    xa = ea ∧ st1 = st0 := by
  unfold TypedLower.coerceE at hco
  by_cases hEq : (ra == .nat natLimit) = true
  · simp only [hEq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
    exact ⟨hco.1.symm, hco.2.symm⟩
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hco
    cases ra with
    | nat b =>
      dsimp only at hco
      split at hco <;> (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco; exact ⟨hco.1.symm, hco.2.symm⟩)
    | w8 | w16 =>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      exact ⟨hco.1.symm, hco.2.symm⟩
    | irr | w32 | w64 | «enum» _ | data _ | obj => simp [Rep.isFieldNat] at hfn


/-- Combined forward simulation of `TypedLower.tArgE cxB (bvmToTvmPub vm) a (.nat natLimit)` on a
field-nat operand. -/
private theorem eval_baseFieldNatTArgE56_fwd
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {plan : BigNatPlan}
    {world : World F} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {a : Arg} {n : Nat} {xa : Lower.Expr} {st0 st1 : TState}
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgCovered vm locals a)
    (hvmCore : BVarMapBigCore vm)
    (hnotBig : isBigArgPub vm a = false)
    (hnotObj : isObjArgPub vm a = false)
    (heval : a.eval ρ = some (.lit (.nat n)))
    (harg : TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a (.nat natLimit) st0 = .ok (xa, st1)) :
    st1 = st0 ∧ n < natLimit ∧ EvalExprN world 0 [] locals (qualifyExprF F xa) h (.field (n : F)) h := by
  have hbind : (TypedLower.tArgRaw { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a >>=
      fun p => TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } p.2 (.nat natLimit) p.1) st0 = .ok (xa, st1) := by
    unfold TypedLower.tArgE at harg
    cases a with
    | lit l => cases l <;> exact harg
    | var _ | erased => exact harg
  obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := TypedForward.tBind_ok_inv hbind
  obtain ⟨rfl, hfn, _, hnLim, ev⟩ := eval_baseFieldNatRaw_fwd henv hcov hvmCore hnotBig hnotObj heval hraw
  obtain ⟨rfl, rfl⟩ := coerceE_fieldNat_to56_eq hfn hco
  exact ⟨rfl, hnLim, ev⟩


/-- Runtime value `n` fits inside a core `Rep` target (`nat`, `w8`, `w16`, or `obj`). -/
private def natFitsRep (target : Rep) (n : Nat) : Prop :=
  match target with
  | .nat b => n < min b natLimit
  | .w8 => n < 256
  | .w16 => n < 65536
  | .obj => n < natLimit
  | _ => False


/-- Forward simulation of `TypedLower.coerceE cxB (.nat outB) target e` for any `isNatCoreRep target = true`
whose bound contains the runtime value `n`. Handles `check_u8` and `check_u16` automatically when `outB`
exceeds `256`/`65536`. -/
private theorem eval_baseNatCoerceE_fwd
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    {outB n : Nat} {target : Rep} {e e' : Lower.Expr} {st0 st1 : TState}
    {d0 : Nat} {locals : Environment F Nat} {h h1 : Heap F}
    (hco : TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } (.nat outB) target e st0 = .ok (e', st1))
    (hdem : DemandLe st1.demand bps.stFinal.base.demand)
    (htCore : isNatCoreRep target = true)
    (hfit : natFitsRep target n)
    (evE : EvalExprN world d0 [] locals (qualifyExprF F e) h (.field (n : F)) h1) :
    DemandLe st0.demand st1.demand ∧
    ∃ d1 w', d0 ≤ d1 ∧
      EvalExprN world d1 [] locals (qualifyExprF F e') h w' h1 ∧
      BTVR P cert plan (bigFast P cert) h1 (.base target) (.lit (.nat n)) w' ∧
      noObjBNVal w' = true := by
  have hle := (TypedBackward.coerceE_spec hco).1.demand
  unfold TypedLower.coerceE at hco
  by_cases hEq : (Rep.nat outB == target) = true
  · simp only [hEq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl⟩ := hco
    have htEq : target = .nat outB := (beq_iff_eq.mp hEq).symm
    subst htEq
    exact ⟨hle, d0, .field (n : F), Nat.le_refl _, evE, .nat hfit, rfl⟩
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hco
    cases target with
    | nat b =>
      dsimp only at hco
      have heq : e' = e := by
        split at hco <;> (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco; exact hco.1.symm)
      subst heq
      exact ⟨hle, d0, .field (n : F), Nat.le_refl _, evE, .nat hfit, rfl⟩
    | w8 =>
      dsimp only at hco
      by_cases hb : outB ≤ 256
      · simp only [hb, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        exact ⟨hle, d0, .field (n : F), Nat.le_refl _, evE, .w8 hfit, rfl⟩
      · simp only [hb, ↓reduceIte] at hco
        obtain ⟨_, s1, hm1, hco⟩ := TypedForward.tBind_ok_inv hco
        have hs1 := tMark_ok_inv hm1 (fun _ _ => rfl); subst hs1
        obtain ⟨tmp, s2, hf2, hco⟩ := TypedForward.tBind_ok_inv hco
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hf2 (fun _ => rfl)
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        have hneed56 : bps.stFinal.base.demand.needCheckU56 = true := hdem.needCheckU56 rfl
        have hfn := evalFnN_check_u8_mk (fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hneed56])))
          (bps.providesCheckU8 fw hneed56) hfit h1
        refine ⟨hle, max d0 3, .field (n : F), Nat.le_max_left _ _, ?_, .w8 hfit, rfl⟩
        simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map, List.map]
        have hq : qualifyName "check_u8" = qualified "check_u8" := rfl
        rw [hq]
        refine .letValue (bindings := [(localName st0.nextLocal, .field (n : F))])
          (evE.mono (Nat.le_max_left _ _)) (by simp [World.matchPattern, matchPatternWith]) ?_
        refine .letValue (bindings := [])
          (mkF_call' hfn (.cons (.var (by simp)) .nil) (by omega))
          (by simp [World.matchPattern, matchPatternWith])
          (.var (by simp))
    | w16 =>
      dsimp only at hco
      by_cases hb : outB ≤ 65536
      · simp only [hb, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        exact ⟨hle, d0, .field (n : F), Nat.le_refl _, evE, .w16 hfit, rfl⟩
      · simp only [hb, ↓reduceIte] at hco
        obtain ⟨_, s1, hm1, hco⟩ := TypedForward.tBind_ok_inv hco
        have hs1 := tMark_ok_inv hm1 (fun _ _ => rfl); subst hs1
        obtain ⟨tmp, s2, hf2, hco⟩ := TypedForward.tBind_ok_inv hco
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hf2 (fun _ => rfl)
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
        obtain ⟨rfl, rfl⟩ := hco
        have hneed16 : bps.stFinal.base.demand.needCheckU16 = true := hdem.needCheckU16 rfl
        have hfn := evalFnN_check_u16_mk fw.hints
          (fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hneed16])))
          (bps.providesCheckU16 fw hneed16) hfit h1
        refine ⟨hle, max d0 3, .field (n : F), Nat.le_max_left _ _, ?_, .w16 hfit, rfl⟩
        simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map, List.map]
        have hq : qualifyName "check_u16" = qualified "check_u16" := rfl
        rw [hq]
        refine .letValue (bindings := [(localName st0.nextLocal, .field (n : F))])
          (evE.mono (Nat.le_max_left _ _)) (by simp [World.matchPattern, matchPatternWith]) ?_
        refine .letValue (bindings := [])
          (mkF_call' hfn (.cons (.var (by simp)) .nil) (by omega))
          (by simp [World.matchPattern, matchPatternWith])
          (.var (by simp))
    | obj =>
      dsimp only at hco
      obtain ⟨_, s1, _, hco⟩ := TypedForward.tBind_ok_inv hco
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, _⟩ := hco
      refine ⟨hle, d0, .construct objQName "N" [.field (n : F)], Nat.le_refl _, ?_, .obj (.nat hfit),
        noObjBNVal_of_nonObjCtor (Or.inr (by decide)) (by simp [noObjBNVals, noObjBNVal])⟩
      simp only [natE, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj]
      simpa [qualifyExprF, instanceName, Instance.symbol] using
        (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
          (name := objQName) (typeArgs := some []) (ctor := "N") (before := h) (.cons evE .nil))
    | w32 | w64 => simp [isNatCoreRep] at htCore
    | irr | «enum» _ | data _ => cases hfit


/-- Helper: `isSafeCoerceBig (.base (.nat outB)) (.base target) = true` implies `n < min outB natLimit`
fits `target`. -/
private theorem nat_fits_of_safeCoerceBig {outB n : Nat} {target : Rep}
    (htCore : isNatCoreRep target = true)
    (hsafe : isSafeCoerceBig (.base (.nat outB)) (.base target) = true)
    (hn : n < min outB natLimit) :
    natFitsRep target n := by
  cases target with
  | nat b =>
    unfold isSafeCoerceBig at hsafe
    by_cases hEq : (BigRep.base (.nat outB) == BigRep.base (.nat b)) = true
    · have hbe : outB = b := by simpa using hEq
      subst hbe; exact hn
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsafe
      exact lt_of_lt_of_le hn hsafe
  | w8 =>
    unfold isSafeCoerceBig at hsafe
    have hne : (BigRep.base (.nat outB) == BigRep.base .w8) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsafe
    exact lt_of_lt_of_le hn hsafe
  | w16 =>
    unfold isSafeCoerceBig at hsafe
    have hne : (BigRep.base (.nat outB) == BigRep.base .w16) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsafe
    exact lt_of_lt_of_le hn hsafe
  | obj => exact lt_of_lt_of_le hn (Nat.min_le_right _ _)
  | w32 | w64 => simp [isNatCoreRep] at htCore
  | irr | «enum» _ | data _ => simp [isSafeCoerceBig] at hsafe


/-- Forward simulation of `TypedLower.subBorrowFnName ra rb` on `BigNatForwardWorld`. -/
private theorem eval_subBorrowFnName_big_fwd
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hneed : bps.stFinal.base.demand.needSubBorrow56 = true)
    {ra rb : Rep} {x y : Nat} (h : Heap F)
    (hfnA : ra.isFieldNat = true) (hfnB : rb.isFieldNat = true)
    (hx : x < min ra.fieldBound natLimit) (hy : y < min rb.fieldBound natLimit) :
    qualifyName (TypedLower.subBorrowFnName ra rb) = qualified (TypedLower.subBorrowFnName ra rb) ∧
    EvalFnN world 2 (qualified (TypedLower.subBorrowFnName ra rb)) [.field (x : F), .field (y : F)] h
      (.tuple [.field ((x - y : Nat) : F), .field ((if y ≤ x then 1 else 0 : Nat) : F)]) h := by
  have hx56 : x < natLimit := lt_of_lt_of_le hx (Nat.min_le_right _ _)
  have hy56 : y < natLimit := lt_of_lt_of_le hy (Nat.min_le_right _ _)
  have hxB : x < ra.fieldBound := lt_of_lt_of_le hx (Nat.min_le_left _ _)
  have hyB : y < rb.fieldBound := lt_of_lt_of_le hy (Nat.min_le_left _ _)
  have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hneed]))
  unfold TypedLower.subBorrowFnName
  simp only [hfnA, hfnB, Bool.true_and]
  by_cases h8 : (decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256)) = true
  · simp only [h8, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h8
    exact ⟨rfl, evalFnN_sub_borrow_u8_mk fw.hints hbc (bps.providesSubBorrowU8 fw hneed)
      (lt_of_lt_of_le hxB h8.1) (lt_of_lt_of_le hyB h8.2) h⟩
  · simp only [h8, Bool.false_eq_true, ↓reduceIte]
    by_cases h16 : (decide (ra.fieldBound ≤ 65536) && decide (rb.fieldBound ≤ 65536)) = true
    · simp only [h16, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h16
      exact ⟨rfl, evalFnN_sub_borrow_u16_mk fw.hints hbc (bps.providesSubBorrowU16 fw hneed)
        (lt_of_lt_of_le hxB h16.1) (lt_of_lt_of_le hyB h16.2) h⟩
    · simp only [h16, Bool.false_eq_true, ↓reduceIte]
      by_cases h32 : (decide (ra.fieldBound ≤ 4294967296) && decide (rb.fieldBound ≤ 4294967296)) = true
      · simp only [h32, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h32
        exact ⟨rfl, evalFnN_sub_borrow_u32_mk fw.hints hbc (bps.providesSubBorrowU32 fw hneed)
          (lt_of_lt_of_le hxB h32.1) (lt_of_lt_of_le hyB h32.2) h⟩
      · simp only [h32, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, evalFnN_sub_borrow_56_mk fw.hints hbc (bps.providesSubBorrow56 fw hneed) hx56 hy56 h⟩


/-- Forward simulation of `TypedLower.constSubMatch (vE nm) (k + 1)` via `TypedForward.eval_constCmpExpr_fwd`. -/
private theorem eval_constSubMatch_var_succ (fc : FieldCompatible64 F) {world : World F} {d : Nat}
    {locals : Environment F Nat} {h : Heap F} {nm : String} {x k : Nat}
    (hloc : locals.find? (·.1 == nm) = some (nm, .field (x : F)))
    (hx : x < natLimit) (hk : k + 1 < natLimit) :
    EvalExprN world d [] locals
      (qualifyExprF F (matchE (vE nm)
        (((List.range (k + 1)).map fun i => (.literal i, litE 0)) ++
          [(.wildcard, subE (vE nm) (litE (k + 1)))])))
      h (.field ((x - (k + 1) : Nat) : F)) h := by
  have heq : matchE (vE nm)
        (((List.range (k + 1)).map fun i => (.literal i, litE 0)) ++
          [(.wildcard, subE (vE nm) (litE (k + 1)))]) =
      TypedLower.constCmpExpr (vE nm) (k + 1) (litE 0) (subE (vE nm) (litE (k + 1))) := rfl
  rw [heq]
  have evX : EvalExprN world d [] locals (qualifyExprF F (vE nm)) h (.field (x : F)) h := by
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var hloc
  have evC := TypedForward.eval_constCmpExpr_fwd fc (bound := k + 1)
    (hitE := litE 0) (missE := subE (vE nm) (litE (k + 1)))
    (wHit := .field ((x - (k + 1) : Nat) : F)) (wMiss := .field ((x - (k + 1) : Nat) : F))
    hx (Nat.le_of_lt hk) evX
    (fun hlt => by
      have hz : x - (k + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
      rw [hz]
      simpa [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using
        (EvalExprN.literal (world := world) (d := d) (types := []) (locals := locals) (x := (0 : F)) (heap := h)))
    (fun hnlt => by
      have hge : k + 1 ≤ x := Nat.le_of_not_lt hnlt
      simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine .binary (x := .field (x : F)) (y := .field ((k + 1 : Nat) : F)) (.var hloc) .literal ?_
      simp [evalBinOp, Nat.cast_sub hge])
  simpa using evC


/-- Forward simulation of `TypedLower.tDivModE` on `BigNatForwardWorld` + `BigFwdProgramState`. -/
private theorem eval_tDivModE_big_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    {isMod : Bool} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {a b : Arg} {na nb : Nat} {target : Rep} {e : Lower.Expr} {st st' : TState}
    (hfreshVm : TypedForward.NamesBelow (vm.map fun p => p.2.1) st.nextLocal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcovA : BArgCovered vm locals a) (hcovB : BArgCovered vm locals b)
    (hvmCore : BVarMapBigCore vm) (htCore : isNatCoreRep target = true)
    (hnbA : isBigArgPub vm a = false) (hnoA : isObjArgPub vm a = false)
    (hnbB : isBigArgPub vm b = false) (hnoB : isObjArgPub vm b = false)
    (heA : a.eval ρ = some (.lit (.nat na))) (heB : b.eval ρ = some (.lit (.nat nb)))
    (hdm : TypedLower.tDivModE isMod { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a b target st = .ok (e, st'))
    (hdem : DemandLe st'.demand bps.stFinal.base.demand)
    (hfit : natFitsRep target (if isMod then na % nb else na / nb)) :
    DemandLe st.demand st'.demand ∧
    ∃ d w, EvalExprN world d [] locals (qualifyExprF F e) h w h ∧
      BTVR P cert plan (bigFast P cert) h (.base target) (.lit (.nat (if isMod then na % nb else na / nb))) w ∧
      noObjBNVal w = true := by
  have hle := (TypedBackward.tDivModE_spec hdm).1.demand
  unfold TypedLower.tDivModE at hdm
  obtain ⟨⟨ea, ra⟩, s1, hrawA, hdm1⟩ := TypedForward.tBind_ok_inv hdm
  obtain ⟨xa, s2, hcoA, hdm2⟩ := TypedForward.tBind_ok_inv hdm1
  clear hdm hdm1
  have hdm := hdm2; clear hdm2
  obtain ⟨hs1, hfnA, hnaB, hna56, evA⟩ := eval_baseFieldNatRaw_fwd henv hcovA hvmCore hnbA hnoA heA hrawA
  subst s1
  obtain ⟨hxa, hs2⟩ := coerceE_fieldNat_to56_eq hfnA hcoA; subst xa; subst s2
  have hnaF : na < ra.fieldBound := lt_of_lt_of_le hnaB (Nat.min_le_left _ _)
  let resN := if isMod then na % nb else na / nb
  -- Helper: evaluate `eb` in `(localName st.nextLocal, w0) :: locals` using `hfreshVm`.
  have hEvB_cons : ∀ {eb : Lower.Expr} {rb : Rep} {s3 : TState} (w0 : SourceValue F),
      TypedLower.tArgRaw { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) b st = .ok ((eb, rb), s3) →
      s3 = st ∧ rb.isFieldNat = true ∧ nb < min rb.fieldBound natLimit ∧ nb < natLimit ∧
      EvalExprN world 0 [] ((localName st.nextLocal, w0) :: locals) (qualifyExprF F eb) h (.field (nb : F)) h := by
    intro eb rb s3 w0 hrawB
    obtain ⟨hs3, hfnB, hnbB, hnb56, evB0⟩ := eval_baseFieldNatRaw_fwd (world := world) henv hcovB hvmCore hnbB hnoB heB hrawB
    subst s3
    refine ⟨rfl, hfnB, hnbB, hnb56, ?_⟩
    cases b with
    | var y =>
      unfold TypedLower.tArgRaw at hrawB; dsimp only at hrawB
      rw [bvmToTvmPub_lookup] at hrawB
      cases hl : vm.lookup y with
      | none => simp only [hl, Option.map_none] at hrawB; exact False.elim (tLift_err_elim hrawB (fun _ _ => rfl))
      | some nr =>
        rcases nr with ⟨ny, ry⟩
        simp only [hl, Option.map_some, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrawB
        obtain ⟨⟨rfl, _⟩, _⟩ := hrawB
        have hmemY : ny ∈ vm.map (fun p => p.2.1) :=
          List.mem_map.mpr ⟨(y, ny, ry), TypedForward.mem_of_lookup_eq_some_fwd hl, rfl⟩
        have hneY : localName st.nextLocal ≠ ny := fun hEq => hfreshVm.not_mem (Nat.le_refl _) (hEq ▸ hmemY)
        have hneB : (localName st.nextLocal == ny) = false := beq_false_of_ne hneY
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evB0 ⊢
        cases evB0 with
        | var hlocY => exact .var (by simp [hneB, hlocY])
    | lit l =>
      cases l with
      | nat m =>
        unfold TypedLower.tArgRaw at hrawB; dsimp only at hrawB
        split at hrawB
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrawB
          obtain ⟨⟨rfl, _⟩, _⟩ := hrawB
          simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at heB; subst m
          simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .literal
        · exact False.elim (tLift_err_elim hrawB (fun _ _ => rfl))
      | str _ => simp [Arg.eval] at heB
    | erased => simp [Arg.eval] at heB
  -- Shared fallback for the dynamic-divisor `letE tx xa <| letE ty xb <| matchE (vE ty) [...]` path
  have hDynPath : ∀ (dmName : String) (outBound : Nat) (eb xb : Lower.Expr) (rb : Rep) (s3 s4 s5 s6 : TState),
      TypedLower.tArgRaw { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) b st = .ok ((eb, rb), s3) →
      TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } rb (.nat natLimit) eb s3 = .ok (xb, s4) →
      s5 = { s4 with demand := { s4.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                                                needCheckU24 := true, needSubBorrow56 := true } } →
      s6 = { s5 with nextLocal := s5.nextLocal + 2 } →
      TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } (.nat outBound) target
        (letE (localName s5.nextLocal) ea <| letE (localName (s5.nextLocal + 1)) xb <|
          matchE (vE (localName (s5.nextLocal + 1)))
            [(.literal 0, if isMod then vE (localName s5.nextLocal) else litE 0),
             (.wildcard, .project (callE dmName [vE (localName s5.nextLocal), vE (localName (s5.nextLocal + 1))]) (if isMod then 1 else 0))])
        s6 = .ok (e, st') →
      (nb > 0 →
        qualifyName dmName = qualified dmName ∧
        ∃ dDm, EvalFnN world dDm (qualified dmName) [.field (na : F), .field (nb : F)] h
          (.tuple [.field ((na / nb : Nat) : F), .field ((na % nb : Nat) : F)]) h) →
      ∃ d w, EvalExprN world d [] locals (qualifyExprF F e) h w h ∧
        BTVR P cert plan (bigFast P cert) h (.base target) (.lit (.nat resN)) w ∧
        noObjBNVal w = true := by
    intro dmName outBound eb xb rb s3 s4 s5 s6 hrawB hcoB hs5 hs6 hcoOut hDmFn
    obtain ⟨hs3, hfnB, _, hnb56, evB⟩ := hEvB_cons (.field (na : F)) hrawB; subst s3
    obtain ⟨hxb, hs4⟩ := coerceE_fieldNat_to56_eq hfnB hcoB; subst xb; subst s4
    subst hs5; subst hs6
    let tx := localName st.nextLocal
    let ty := localName (st.nextLocal + 1)
    have hneXY : ty ≠ tx := fun hEq => by
      simp only [tx, ty] at hEq
      have := Lower.localName_inj hEq; omega
    have hneYX : (ty == tx) = false := beq_false_of_ne hneXY
    have evInner : ∃ dI, EvalExprN world dI [] locals
        (qualifyExprF F (letE tx ea <| letE ty eb <|
          matchE (vE ty)
            [(.literal 0, if isMod then vE tx else litE 0),
             (.wildcard, .project (callE dmName [vE tx, vE ty]) (if isMod then 1 else 0))]))
        h (.field (resN : F)) h := by
      by_cases hnb0 : nb = 0
      · subst hnb0
        refine ⟨0, ?_⟩
        simp only [letE, matchE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map]
        refine .letValue (bindings := [(tx, .field (na : F))]) evA (by simp [World.matchPattern, matchPatternWith]) ?_
        refine .letValue (bindings := [(ty, .field (0 : F))])
          (by simpa [tx, qualifyExprF] using evB) (by simp [World.matchPattern, matchPatternWith]) ?_
        rw [TypedForward.map_qualifyArmsF_fwd]
        simp only [List.map, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, Nat.cast_zero]
        refine mkF_match_lit_hit (.var (value := .field (0 : F)) (by simp)) ?_
        cases isMod with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, resN, Nat.div_zero, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          exact .literal
        | true =>
          simp only [↓reduceIte, resN, Nat.mod_zero, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          exact .var (by simp [hneYX])
      · have hnbPos : nb > 0 := Nat.pos_of_ne_zero hnb0
        obtain ⟨hqDm, dDm, hfnDm⟩ := hDmFn hnbPos
        have hnbNe0 : (nb : F) ≠ 0 := fun h0 => hnb0 (fc.natCast_inj56 hnb56 (by unfold natLimit; omega) (by simpa using h0))
        refine ⟨dDm + 1, ?_⟩
        simp only [letE, matchE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map]
        refine .letValue (bindings := [(tx, .field (na : F))])
          (evA.mono (Nat.zero_le _)) (by simp [World.matchPattern, matchPatternWith]) ?_
        refine .letValue (bindings := [(ty, .field (nb : F))])
          (by simpa [tx, qualifyExprF] using evB.mono (Nat.zero_le _)) (by simp [World.matchPattern, matchPatternWith]) ?_
        rw [TypedForward.map_qualifyArmsF_fwd]
        simp only [List.map, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, Nat.cast_zero]
        refine mkF_match_lit_miss hnbNe0 (.var (value := .field (nb : F)) (by simp)) ?_
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqDm]
        refine .project (mkF_call' hfnDm
          (.cons (.var (by simp [hneYX])) (.cons (.var (by simp)) .nil))
          (Nat.lt_succ_self dDm)) ?_
        cases isMod <;> simp [resN, projectValue]
    obtain ⟨dI, evI⟩ := evInner
    obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ :=
      eval_baseNatCoerceE_fwd fw bps hcoOut hdem htCore hfit evI
    exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
  -- Helper: provide `divmod_56`, `divmod_u8`, `divmod_256_56`, `divmod_small_56` from `needDivMod56`
  have hMkDM : ∀ (sM : TState),
      DemandLe { sM.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                                needCheckU24 := true, needSubBorrow56 := true } bps.stFinal.base.demand →
      (bps.stFinal.base.demand.needDivMod56 = true ∧ bps.stFinal.base.demand.needMul56 = true ∧
       bps.stFinal.base.demand.needCheckU56 = true ∧ bps.stFinal.base.demand.needCheckU24 = true ∧
       bps.stFinal.base.demand.needSubBorrow56 = true) := fun _ hd =>
    ⟨hd.needDivMod56 rfl, hd.needMul56 rfl, hd.needCheckU56 rfl, hd.needCheckU24 rfl, hd.needSubBorrow56 rfl⟩
  refine ⟨hle, ?_⟩
  cases b with
  | lit l =>
    cases l with
    | str _ => simp [Arg.eval] at heB
    | nat k =>
      simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at heB; subst k
      dsimp only at hdm
      by_cases hk : (decide (1 ≤ nb) && decide (nb < natLimit)) = true
      · simp only [hk, ↓reduceIte] at hdm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        by_cases hk1 : (nb == 1) = true
        · simp only [hk1, ↓reduceIte] at hdm
          have hnb1 : nb = 1 := beq_iff_eq.mp hk1
          subst hnb1
          cases isMod with
          | true =>
            simp only [↓reduceIte] at hdm
            have ev0 : EvalExprN world 0 [] locals (qualifyExprF F (seqE ea (litE 0))) h (.field ((na % 1 : Nat) : F)) h := by
              simp only [seqE, litE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Nat.mod_one]
              exact .letValue (bindings := []) evA (by simp [World.matchPattern, matchPatternWith]) .literal
            obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hdm hdem htCore hfit ev0
            exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hdm
            have evD : EvalExprN world 0 [] locals (qualifyExprF F ea) h (.field ((na / 1 : Nat) : F)) h := by
              simpa [Nat.div_one] using evA
            obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hdm hdem htCore hfit evD
            exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
        · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hdm
          by_cases hu8 : (ra.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (nb ≤ 256)) = true
          · simp only [hu8, ↓reduceIte] at hdm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8
            obtain ⟨_, sM, hmM, hco⟩ := TypedForward.tBind_ok_inv hdm
            have hsM := tMark_ok_inv hmM (fun _ _ => rfl); subst hsM
            have hDems := hMkDM st ((TypedBackward.coerceE_spec hco).1.demand.trans hdem)
            have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hDems.1]))
            have hfn := evalFnN_divmod_u8_mk (a := na) (b := nb) fw.hints hbc
              (bps.providesDivModU8 fw hDems.1)
              (by have : na < 256 := lt_of_lt_of_le hnaF hu8.1.2; nlinarith) hk.1 hu8.2 h
            have evP : EvalExprN world 3 [] locals
                (qualifyExprF F (.project (callE "divmod_u8" [ea, litE nb]) (if isMod then 1 else 0)))
                h (.field (resN : F)) h := by
              simp only [callE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
              have hq : qualifyName "divmod_u8" = qualified "divmod_u8" := rfl
              rw [hq]
              refine .project (mkF_call' hfn (.cons (evA.mono (Nat.zero_le _)) (.cons .literal .nil)) (by omega)) ?_
              cases isMod <;> simp [resN, projectValue]
            obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hco hdem htCore hfit evP
            exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
          · simp only [hu8, Bool.false_eq_true, ↓reduceIte] at hdm
            by_cases h256 : (nb == 256) = true
            · simp only [h256, ↓reduceIte] at hdm
              have hnb256 : nb = 256 := beq_iff_eq.mp h256; subst hnb256
              obtain ⟨_, sM, hmM, hco⟩ := TypedForward.tBind_ok_inv hdm
              have hsM := tMark_ok_inv hmM (fun _ _ => rfl); subst hsM
              have hDems := hMkDM st ((TypedBackward.coerceE_spec hco).1.demand.trans hdem)
              have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hDems.1]))
              have hfn := evalFnN_divmod_256_56_mk fw.hints hbc
                (bps.providesDivMod256_56 fw hDems.1) hna56 h
              have evP : EvalExprN world 3 [] locals
                  (qualifyExprF F (.project (callE "divmod_256_56" [ea]) (if isMod then 1 else 0)))
                  h (.field (resN : F)) h := by
                simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                have hq : qualifyName "divmod_256_56" = qualified "divmod_256_56" := rfl
                rw [hq]
                refine .project (mkF_call' hfn (.cons (evA.mono (Nat.zero_le _)) .nil) (by omega)) ?_
                cases isMod <;> simp [resN, projectValue]
              obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hco hdem htCore hfit evP
              exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
            · simp only [h256, Bool.false_eq_true, ↓reduceIte] at hdm
              by_cases hsm : nb ≤ 255
              · simp only [hsm, ↓reduceIte] at hdm
                obtain ⟨_, sM, hmM, hco⟩ := TypedForward.tBind_ok_inv hdm
                have hsM := tMark_ok_inv hmM (fun _ _ => rfl); subst hsM
                have hDems := hMkDM st ((TypedBackward.coerceE_spec hco).1.demand.trans hdem)
                have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hDems.1]))
                have hfn := evalFnN_divmod_small_56_mk fw.hints hbc
                  (bps.providesCheckU56 fw (Or.inl hDems.2.2.1))
                  (bps.providesDivModSmall56 fw hDems.1) hna56 hk.1 hsm h
                have evP : EvalExprN world 4 [] locals
                    (qualifyExprF F (.project (callE "divmod_small_56" [ea, litE nb]) (if isMod then 1 else 0)))
                    h (.field (resN : F)) h := by
                  simp only [callE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                  have hq : qualifyName "divmod_small_56" = qualified "divmod_small_56" := rfl
                  rw [hq]
                  refine .project (mkF_call' hfn (.cons (evA.mono (Nat.zero_le _)) (.cons .literal .nil)) (by omega)) ?_
                  cases isMod <;> simp [resN, projectValue]
                obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hco hdem htCore hfit evP
                exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
              · simp only [hsm, ↓reduceIte] at hdm
                obtain ⟨_, sM, hmM, hco⟩ := TypedForward.tBind_ok_inv hdm
                have hsM := tMark_ok_inv hmM (fun _ _ => rfl); subst hsM
                have hDems := hMkDM st ((TypedBackward.coerceE_spec hco).1.demand.trans hdem)
                have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hDems.1]))
                have hfn := evalFnN_divmod_56_mk fw.hints hbc
                  (bps.providesSplit32_24 fw hDems.2.1)
                  (bps.providesCheckU24 fw (Or.inl hDems.2.2.2.1))
                  (bps.providesCheckU56 fw (Or.inl hDems.2.2.1))
                  (bps.providesSubBorrow56 fw hDems.2.2.2.2)
                  (bps.providesMul56 fw hDems.2.1)
                  (bps.providesDivMod56 fw hDems.1) hna56 hk.1 hk.2 h
                have evP : EvalExprN world 5 [] locals
                    (qualifyExprF F (.project (callE "divmod_56" [ea, litE nb]) (if isMod then 1 else 0)))
                    h (.field (resN : F)) h := by
                  simp only [callE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                  have hq : qualifyName "divmod_56" = qualified "divmod_56" := rfl
                  rw [hq]
                  refine .project (mkF_call' hfn (.cons (evA.mono (Nat.zero_le _)) (.cons .literal .nil)) (by omega)) ?_
                  cases isMod <;> simp [resN, projectValue]
                obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hco hdem htCore hfit evP
                exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hdm
        obtain ⟨⟨eb, rb⟩, s3, hrawB, hdm⟩ := TypedForward.tBind_ok_inv hdm
        obtain ⟨xb, s4, hcoB, hdm⟩ := TypedForward.tBind_ok_inv hdm
        obtain ⟨_, s5, hm5, hdm⟩ := TypedForward.tBind_ok_inv hdm
        have hs5 := tMark_ok_inv hm5 (fun _ _ => rfl)
        obtain ⟨tx, s6a, hf1, hdm⟩ := TypedForward.tBind_ok_inv hdm
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hf1 (fun _ => rfl)
        obtain ⟨ty, s6, hf2, hcoOut⟩ := TypedForward.tBind_ok_inv hdm
        obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hf2 (fun _ => rfl)
        apply hDynPath "divmod_56" natLimit eb xb rb s3 s4 s5 _ hrawB hcoB hs5 (by simp [Nat.add_assoc]) hcoOut
        intro hnbPos
        have hnb56 : nb < natLimit :=
          (eval_baseFieldNatRaw_fwd (world := world) henv hcovB hvmCore hnbB hnoB
            (rfl : Arg.eval ρ (.lit (.nat nb)) = some (.lit (.nat nb))) hrawB).2.2.2.1
        have hDems := hMkDM s4 (by
          have h1 := (TypedBackward.coerceE_spec hcoOut).1.demand.trans hdem
          simpa [hs5] using h1)
        have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hDems.1]))
        exact ⟨rfl, 4, evalFnN_divmod_56_mk fw.hints hbc
          (bps.providesSplit32_24 fw hDems.2.1)
          (bps.providesCheckU24 fw (Or.inl hDems.2.2.2.1))
          (bps.providesCheckU56 fw (Or.inl hDems.2.2.1))
          (bps.providesSubBorrow56 fw hDems.2.2.2.2)
          (bps.providesMul56 fw hDems.2.1)
          (bps.providesDivMod56 fw hDems.1) hna56 hnbPos hnb56 h⟩
  | var _ | erased =>
    dsimp only at hdm
    obtain ⟨⟨eb, rb⟩, s3, hrawB, hdm⟩ := TypedForward.tBind_ok_inv hdm
    obtain ⟨xb, s4, hcoB, hdm⟩ := TypedForward.tBind_ok_inv hdm
    obtain ⟨_, s5, hm5, hdm⟩ := TypedForward.tBind_ok_inv hdm
    have hs5 := tMark_ok_inv hm5 (fun _ _ => rfl)
    obtain ⟨tx, s6a, hf1, hdm⟩ := TypedForward.tBind_ok_inv hdm
    obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hf1 (fun _ => rfl)
    obtain ⟨ty, s6, hf2, hcoOut⟩ := TypedForward.tBind_ok_inv hdm
    obtain ⟨rfl, rfl⟩ := tFreshLocal_ok_inv hf2 (fun _ => rfl)
    have ⟨_, hfnB, hnbB, hnb56, _⟩ := eval_baseFieldNatRaw_fwd (world := world) henv hcovB hvmCore hnbB hnoB heB hrawB
    have hnbF : nb < rb.fieldBound := lt_of_lt_of_le hnbB (Nat.min_le_left _ _)
    have hDems := hMkDM s4 (by
      have h1 := (TypedBackward.coerceE_spec hcoOut).1.demand.trans hdem
      simpa [hs5] using h1)
    have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hDems.1]))
    apply hDynPath
      (if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then "divmod_u8"
       else if rb.isFieldNat && rb.fieldBound ≤ 256 then "divmod_small_56"
       else "divmod_56")
      (if ra.isFieldNat && ra.fieldBound ≤ 256 then 256 else natLimit)
      eb xb rb s3 s4 s5 _ hrawB hcoB hs5 (by simp [Nat.add_assoc]) hcoOut
    intro hnbPos
    by_cases hu8 : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256)) = true
    · simp only [hu8, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8
      have hna256 : na < 256 := lt_of_lt_of_le hnaF hu8.1.2
      have hnb256 : nb ≤ 256 := le_of_lt (lt_of_lt_of_le hnbF hu8.2)
      exact ⟨rfl, 2, evalFnN_divmod_u8_mk fw.hints hbc
        (bps.providesDivModU8 fw hDems.1) (by nlinarith) hnbPos hnb256 h⟩
    · simp only [hu8, Bool.false_eq_true, ↓reduceIte]
      by_cases hsm : (rb.isFieldNat && decide (rb.fieldBound ≤ 256)) = true
      · simp only [hsm, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsm
        have hnb255 : nb ≤ 255 := by have := lt_of_lt_of_le hnbF hsm.2; omega
        exact ⟨rfl, 3, evalFnN_divmod_small_56_mk fw.hints hbc
          (bps.providesCheckU56 fw (Or.inl hDems.2.2.1))
          (bps.providesDivModSmall56 fw hDems.1) hna56 hnbPos hnb255 h⟩
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, 4, evalFnN_divmod_56_mk fw.hints hbc
          (bps.providesSplit32_24 fw hDems.2.1)
          (bps.providesCheckU24 fw (Or.inl hDems.2.2.2.1))
          (bps.providesCheckU56 fw (Or.inl hDems.2.2.1))
          (bps.providesSubBorrow56 fw hDems.2.2.2.2)
          (bps.providesMul56 fw hDems.2.1)
          (bps.providesDivMod56 fw hDems.1) hna56 hnbPos hnb56 h⟩


omit [DecidableEq F] in
private theorem bigArgRepOfPub_of_tArgRaw {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {f : FunId} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {a : Arg} {n : Nat} {ea : Lower.Expr} {ra : Rep} {st s1 : TState}
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgCovered vm locals a) (hvmCore : BVarMapBigCore vm)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f vm)
    (hnb : isBigArgPub vm a = false) (hno : isObjArgPub vm a = false)
    (he : a.eval ρ = some (.lit (.nat n)))
    (hraw : TypedLower.tArgRaw { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a st = .ok ((ea, ra), s1)) :
    bigArgRepOfPub { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f a = .base ra ∧
    ra.isFieldNat = true := by
  have hfn : ra.isFieldNat = true := by
    cases a with
    | var x =>
      unfold TypedLower.tArgRaw at hraw; dsimp only at hraw; rw [bvmToTvmPub_lookup] at hraw
      cases hl : vm.lookup x with
      | none => simp only [hl, Option.map_none] at hraw; exact False.elim (tLift_err_elim hraw (fun _ _ => rfl))
      | some nr =>
        rcases nr with ⟨nx, rx⟩
        simp only [hl, Option.map_some, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
        obtain ⟨⟨_, rfl⟩, _⟩ := hraw
        have hcore := hvmCore x nx rx hl
        obtain ⟨w, hloc⟩ := hcov nx rx hl
        obtain ⟨v', hv', hbtvr⟩ := henv.rel x nx rx w hl hloc
        simp only [Arg.eval] at he; rw [hv', Option.some.injEq] at he; subst he
        cases rx with
        | bigNat => simp [isBigArgPub, hl] at hnb
        | base r =>
          cases r with
          | obj => simp [isObjArgPub, hl] at hno
          | w32 | w64 => simp [isBigCoreRep, isNatCoreRep] at hcore
          | irr | «enum» _ | data _ => cases hbtvr
          | nat _ | w8 | w16 => rfl
    | lit l =>
      cases l with
      | nat m =>
        have hm : m < natLimit := by simp only [isBigArgPub, decide_eq_false_iff_not] at hnb; omega
        unfold TypedLower.tArgRaw at hraw
        simp only [hm, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
        obtain ⟨⟨_, rfl⟩, _⟩ := hraw; rfl
      | str _ => simp [Arg.eval] at he
    | erased => simp [Arg.eval] at he
  refine ⟨?_, hfn⟩
  cases a with
  | var x =>
    unfold TypedLower.tArgRaw at hraw; dsimp only at hraw; rw [bvmToTvmPub_lookup] at hraw
    cases hl : vm.lookup x with
    | none => simp only [hl, Option.map_none] at hraw; exact False.elim (tLift_err_elim hraw (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl, Option.map_some, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨_, rfl⟩, _⟩ := hraw
      have hrx := hvmMatch x nx rx hl
      cases rx with
      | bigNat => simp [isBigArgPub, hl] at hnb
      | base r => simpa [bigArgRepOfPub, BigRep.toBaseRep] using hrx.symm
  | lit l =>
    cases l with
    | nat m =>
      have hm : m < natLimit := by simp only [isBigArgPub, decide_eq_false_iff_not] at hnb; omega
      unfold TypedLower.tArgRaw at hraw
      simp only [hm, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨_, rfl⟩, _⟩ := hraw
      simp [bigArgRepOfPub, hm]
    | str _ => simp [Arg.eval] at he
  | erased => simp [Arg.eval] at he


namespace Internal

theorem bigRep_isFieldNat_ne_bwo {r : BigRep} (h : r.isFieldNat = true) :
    (r == .bigNat) = false ∧ (r == .base .w64) = false ∧ (r == .base .obj) = false ∧
    (match r with | .bigNat | .base .w64 | .base .obj => true | _ => false) = false := by
  cases r with
  | bigNat => simp [BigRep.isFieldNat] at h
  | base rb => cases rb <;> simp [BigRep.isFieldNat, Rep.isFieldNat] at h ⊢


end Internal

namespace Internal

theorem bigOverflowFreePrim_natArith_args_fieldNat {cx : BigCx} {f : FunId} {op : Prim}
    {as : List Arg} {target : Rep}
    (hov : bigOverflowFreePrim cx f op as (.base target) = true) :
    match op, as with
    | .natPred, [a] => (bigArgRepOfPub cx f a).isFieldNat = true
    | .natAdd, [a, b] =>
      (bigArgRepOfPub cx f a).isFieldNat = true ∧ (bigArgRepOfPub cx f b).isFieldNat = true ∧
      ((bigArgRepOfPub cx f a).fieldBound + (bigArgRepOfPub cx f b).fieldBound ≤ natLimit ∨
       TypedLower.isLitNat 0 a = true ∨ TypedLower.isLitNat 0 b = true)
    | .natMul, [a, b] =>
      (bigArgRepOfPub cx f a).isFieldNat = true ∧ (bigArgRepOfPub cx f b).isFieldNat = true ∧
      ((bigArgRepOfPub cx f a).fieldBound * (bigArgRepOfPub cx f b).fieldBound ≤ natLimit ∨
       TypedLower.isLitNat 0 a = true ∨ TypedLower.isLitNat 0 b = true ∨
       TypedLower.isLitNat 1 a = true ∨ TypedLower.isLitNat 1 b = true)
    | .natPow, [a, b] =>
      (bigArgRepOfPub cx f a).isFieldNat = true ∧ (bigArgRepOfPub cx f b).isFieldNat = true ∧
      (TypedLower.isLitNat 0 b = true ∨ TypedLower.isLitNat 1 b = true ∨
       TypedLower.isLitNat 0 a = true ∨ TypedLower.isLitNat 1 a = true)
    | .natShl, [a, b] =>
      (bigArgRepOfPub cx f a).isFieldNat = true ∧ (bigArgRepOfPub cx f b).isFieldNat = true ∧
      (TypedLower.isLitNat 0 a = true ∨ TypedLower.isLitNat 0 b = true ∨
       match b with
       | .lit (.nat k) => k < 56 ∧ (bigArgRepOfPub cx f a).fieldBound * (2 ^ k) ≤ natLimit
       | _ => False)
    | .natSub, [a, b] | .natDiv, [a, b] | .natMod, [a, b] | .natGcd, [a, b]
    | .natLand, [a, b] | .natLor, [a, b] | .natXor, [a, b] | .natShr, [a, b] =>
      (bigArgRepOfPub cx f a).isFieldNat = true ∧ (bigArgRepOfPub cx f b).isFieldNat = true
    | _, _ => True := by
  have hnt : (BigRep.base target == .bigNat) = false := rfl
  unfold bigOverflowFreePrim bigOverflowFreePrimOf at hov; dsimp only at hov
  cases op with
  | natPred =>
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> try trivial
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hov
    exact hov.2
  | natAdd =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> try trivial
    simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hov
    split at hov
    · cases hov
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hov
      exact ⟨hov.1.1, hov.1.2, by tauto⟩
  | natMul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> try trivial
    simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hov
    split at hov
    · cases hov
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hov
      exact ⟨hov.1.1, hov.1.2, by tauto⟩
  | natPow =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> try trivial
    simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hov
    split at hov
    · cases hov
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hov
      exact ⟨hov.1.1, hov.1.2, by tauto⟩
  | natShl =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> try trivial
    simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hov
    split at hov
    · cases hov
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hov
      refine ⟨hov.1.1, hov.1.2, ?_⟩
      rcases hov.2 with (h0 | h1) | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · right; right
        cases b with
        | lit l => cases l with
          | nat k => simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2
          | str _ => cases h2
        | var _ | erased => cases h2
  | natSub | natDiv | natMod | natGcd | natLand | natLor | natXor | natShr =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> try trivial
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hov
    exact ⟨hov.1.2, hov.2⟩
  | natBeq | natBle | natBlt | word _ _ | arr _ => trivial


end Internal

private theorem bigNoNarrowPrim_natArith_safe {cx : BigCx} {f : FunId} {op : Prim}
    {as : List Arg} {target : Rep}
    (hnn : bigNoNarrowPrim cx f op as (.base target) = true)
    (hfn : ∀ a ∈ as, (bigArgRepOfPub cx f a).isFieldNat = true) :
    match op, as with
    | .natPred, [a] => isSafeCoerceBig (.base (.nat (bigArgRepOfPub cx f a).fieldBound)) (.base target) = true
    | .natSub, [a, _] | .natDiv, [a, _] | .natShr, [a, _] =>
      isSafeCoerceBig (.base (.nat (bigArgRepOfPub cx f a).fieldBound)) (.base target) = true
    | .natAdd, [a, b] =>
      let ba := (bigArgRepOfPub cx f a).fieldBound
      let bb := (bigArgRepOfPub cx f b).fieldBound
      isSafeCoerceBig (.base (.nat (if ba + bb ≤ natLimit then ba + bb else natLimit))) (.base target) = true
    | .natMul, [a, b] =>
      let ba := (bigArgRepOfPub cx f a).fieldBound
      let bb := (bigArgRepOfPub cx f b).fieldBound
      isSafeCoerceBig (.base (.nat (if ba * bb ≤ natLimit then ba * bb else natLimit))) (.base target) = true
    | .natLand, [a, b] | .natLor, [a, b] | .natXor, [a, b] =>
      isSafeCoerceBig (.base (.nat (if (bigArgRepOfPub cx f a).fieldBound ≤ 256 && (bigArgRepOfPub cx f b).fieldBound ≤ 256 then 256 else natLimit))) (.base target) = true
    | .natMod, [_, _] | .natPow, [_, _] | .natGcd, [_, _] | .natShl, [_, _] =>
      isSafeCoerceBig (.base (.nat natLimit)) (.base target) = true
    | _, _ => True := by
  have hNoB : as.any (fun a => bigArgRepOfPub cx f a == .bigNat) = false := by
    rw [List.any_eq_false]; intro a ha; simp [(bigRep_isFieldNat_ne_bwo (hfn a ha)).1]
  have hNoW : as.any (fun a => bigArgRepOfPub cx f a == .base .w64) = false := by
    rw [List.any_eq_false]; intro a ha; simp [(bigRep_isFieldNat_ne_bwo (hfn a ha)).2.1]
  have hNoO : as.any (fun a => bigArgRepOfPub cx f a == .base .obj) = false := by
    rw [List.any_eq_false]; intro a ha; simp [(bigRep_isFieldNat_ne_bwo (hfn a ha)).2.2.1]
  have hNoT : (BigRep.base target == .bigNat) = false := rfl
  unfold bigNoNarrowPrim bigNoNarrowPrimOf at hnn; dsimp only at hnn
  rw [hNoB, hNoW, hNoO, hNoT] at hnn
  cases op with
  | natPred =>
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> try trivial
    simp only [Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hnn
    exact hnn.2
  | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd | natLand | natLor | natXor | natShl | natShr =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> try trivial
    simp only [Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hnn
    exact (Bool.and_eq_true _ _ |>.mp hnn).2
  | natBeq | natBle | natBlt | word _ _ | arr _ => trivial


/-- Part 1 of base `tPrimE` forward simulation: `.natPred, .natAdd, .natSub, .natMul, .natDiv, .natMod`. -/
private theorem eval_baseNatPrimE_arith1_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    {f : FunId} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {op : Prim} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hfreshVm : TypedForward.NamesBelow (vm.map fun p => p.2.1) st.nextLocal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgsCovered vm locals as) (hvmCore : BVarMapBigCore vm)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f vm)
    (htCore : isNatCoreRep target = true)
    (hnoBigObj : ∀ a ∈ as, isBigArgPub vm a = false ∧ isObjArgPub vm a = false)
    (hprim : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) op as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand bps.stFinal.base.demand)
    (heval : Fir.evalRhs P ρ (.prim op as) = .ok v)
    (hov : bigOverflowFreePrim { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f op as (.base target) = true)
    (hnn : bigNoNarrowPrim { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f op as (.base target) = true)
    (hop : op = .natPred ∨ op = .natAdd ∨ op = .natSub ∨ op = .natMul ∨ op = .natDiv ∨ op = .natMod) :
    ∃ d w, EvalExprN world d [] locals (qualifyExprF F e) h w h ∧
      BTVR P cert plan (bigFast P cert) h (.base target) v w ∧ noObjBNVal w = true := by
  let cxB : TCx := { P, cert, feat := scanFeatures P, sched }
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `.natPred`
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, heA, hpr⟩ := prim_eval1_inv heval
      obtain ⟨na, rfl, hsem⟩ := prim_natOp1_inv rfl hpr
      simp only [Prim.sem, Src.PrimOp.eval2] at hsem; subst hsem
      unfold TypedLower.tPrimE at hprim; dsimp only at hprim
      obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨xf, s2, hcoA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨tmp, s3, hf3, hcoOut⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hs1, hfnA, hnaBnd, hna56, evA⟩ := eval_baseFieldNatRaw_fwd (st0 := st) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
      subst s1
      obtain ⟨hxf, hs2⟩ := coerceE_fieldNat_to56_eq hfnA hcoA; subst xf; subst s2
      obtain ⟨htmp, hs3⟩ := tFreshLocal_ok_inv hf3 (fun _ => rfl); subst tmp; subst s3
      obtain ⟨hrepA, _⟩ := bigArgRepOfPub_of_tArgRaw henv (hcov a List.mem_cons_self) hvmCore hvmMatch hnbA hnoA heA hrawA
      have hfnAll : ∀ x ∈ [a], (bigArgRepOfPub { base := cxB, bigPlan := plan, fast := bigFast P cert } f x).isFieldNat = true := by
        intro x hx; rcases List.mem_singleton.mp hx with rfl; exact bigOverflowFreePrim_natArith_args_fieldNat hov
      have hSafe := bigNoNarrowPrim_natArith_safe hnn hfnAll
      dsimp only at hSafe
      rw [hrepA, BigRep.fieldBound] at hSafe
      have hfit := nat_fits_of_safeCoerceBig htCore hSafe (lt_of_le_of_lt (Nat.sub_le na 1) hnaBnd)
      have evInner : EvalExprN world 0 [] locals
          (qualifyExprF F (letE (localName st.nextLocal) ea
            (matchE (vE (localName st.nextLocal)) [(.literal 0, litE 0), (.wildcard, subE (vE (localName st.nextLocal)) (litE 1))])))
          h (.field ((na - 1 : Nat) : F)) h := by
        simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
        refine .letValue (bindings := [(localName st.nextLocal, .field (na : F))])
          evA (by simp [World.matchPattern, matchPatternWith]) ?_
        exact eval_constSubMatch_var_succ fc (k := 0) (by simp) hna56 (by unfold natLimit; omega)
      obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hcoOut hdem htCore hfit evInner
      exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natAdd`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
      unfold TypedLower.tPrimE at hprim; dsimp only at hprim
      obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨xa, s3, hcoA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨xb, s4, hcoB, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hnbB, hnoB⟩ := hnoBigObj b (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨hs1, hfnA, hnaBnd, hna56, evA⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
      subst s1
      obtain ⟨hs2, hfnB, hnbBnd, hnb56, evB⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hnbB hnoB heB hrawB
      subst s2
      obtain ⟨hxa, hs3⟩ := coerceE_fieldNat_to56_eq hfnA hcoA; subst xa; subst s3
      obtain ⟨hxb, hs4⟩ := coerceE_fieldNat_to56_eq hfnB hcoB; subst xb; subst s4
      obtain ⟨hrepA, _⟩ := bigArgRepOfPub_of_tArgRaw henv (hcov a List.mem_cons_self) hvmCore hvmMatch hnbA hnoA heA hrawA
      obtain ⟨hrepB, _⟩ := bigArgRepOfPub_of_tArgRaw henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hvmMatch hnbB hnoB heB hrawB
      obtain ⟨hfa, hfb, hovDisj⟩ := bigOverflowFreePrim_natArith_args_fieldNat hov
      have hSafe := bigNoNarrowPrim_natArith_safe hnn (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hfa
        rcases List.mem_singleton.mp hx' with rfl; exact hfb)
      dsimp only at hSafe
      rw [hrepA, hrepB] at hovDisj hSafe
      simp only [BigRep.fieldBound] at hovDisj hSafe
      have evAdd : EvalExprN world 0 [] locals (qualifyExprF F (addE ea eb)) h (.field ((na + nb : Nat) : F)) h := by
        simp only [addE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        refine .binary (x := .field (na : F)) (y := .field (nb : F)) evA evB ?_
        simp [evalBinOp, Nat.cast_add]
      by_cases hsum : ra.fieldBound + rb.fieldBound ≤ natLimit
      · simp only [hfnA, hfnB, hsum, Bool.and_self, decide_true, ↓reduceIte] at hprim hSafe
        have hltSum : na + nb < ra.fieldBound + rb.fieldBound := by
          have := lt_of_lt_of_le hnaBnd (Nat.min_le_left _ _)
          have := lt_of_lt_of_le hnbBnd (Nat.min_le_left _ _)
          omega
        have hfit := nat_fits_of_safeCoerceBig htCore hSafe (Nat.lt_min.mpr ⟨hltSum, lt_of_lt_of_le hltSum hsum⟩)
        obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hprim hdem htCore hfit evAdd
        exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
      · have hzero : (TypedLower.isLitNat 0 a || TypedLower.isLitNat 0 b) = true := by
          rcases hovDisj with hS | h0a | h0b
          · exact absurd hS hsum
          · simp [h0a]
          · simp [h0b]
        simp only [hfnA, hfnB, hsum, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hzero] at hprim hSafe
        have hlt56 : na + nb < natLimit := by
          simp only [Bool.or_eq_true] at hzero
          rcases hzero with h0a | h0b
          · rw [isLitNat_eval_eq h0a heA]; simpa using hnb56
          · rw [isLitNat_eval_eq h0b heB]; simpa using hna56
        have hfit := nat_fits_of_safeCoerceBig htCore hSafe (Nat.lt_min.mpr ⟨hlt56, hlt56⟩)
        obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hprim hdem htCore hfit evAdd
        exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natSub`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
      unfold TypedLower.tPrimE at hprim; dsimp only at hprim
      obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨xa, s2, hcoA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hnbB, hnoB⟩ := hnoBigObj b (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨hs1, hfnA, hnaBnd, hna56, evA⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
      subst s1
      obtain ⟨hxa, hs2⟩ := coerceE_fieldNat_to56_eq hfnA hcoA; subst xa; subst s2
      obtain ⟨hrepA, _⟩ := bigArgRepOfPub_of_tArgRaw henv (hcov a List.mem_cons_self) hvmCore hvmMatch hnbA hnoA heA hrawA
      obtain ⟨hfa, hfb⟩ := bigOverflowFreePrim_natArith_args_fieldNat hov
      have hSafe := bigNoNarrowPrim_natArith_safe hnn (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hfa
        rcases List.mem_singleton.mp hx' with rfl; exact hfb)
      dsimp only at hSafe
      rw [hrepA, BigRep.fieldBound] at hSafe
      have hfit := nat_fits_of_safeCoerceBig htCore hSafe (lt_of_le_of_lt (Nat.sub_le na nb) hnaBnd)
      have hSubDyn :
          (do
            let (eb, rb) ← TypedLower.tArgRaw cxB (bvmToTvmPub vm) b
            let xb ← TypedLower.coerceE cxB rb (.nat natLimit) eb
            (fun s => .ok ((), { s with demand := { s.demand with needSubBorrow56 := true } }) : TLowerM Unit)
            TypedLower.coerceE cxB (.nat ra.fieldBound) target
              (.project (callE (TypedLower.subBorrowFnName ra rb) [ea, xb]) 0)) st = .ok (e, st') →
          ∃ d w, EvalExprN world d [] locals (qualifyExprF F e) h w h ∧
            BTVR P cert plan (bigFast P cert) h (.base target) (.lit (.nat (na - nb))) w ∧ noObjBNVal w = true := by
        intro hdyn
        obtain ⟨⟨eb, rb⟩, s3, hrawB, hdyn⟩ := TypedForward.tBind_ok_inv hdyn
        obtain ⟨xb, s4, hcoB, hdyn⟩ := TypedForward.tBind_ok_inv hdyn
        obtain ⟨_, s5, hm5, hcoOut⟩ := TypedForward.tBind_ok_inv hdyn
        obtain ⟨hs3, hfnB, hnbBnd, _, evB⟩ := eval_baseFieldNatRaw_fwd henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hnbB hnoB heB hrawB
        subst s3
        obtain ⟨hxb, hs4⟩ := coerceE_fieldNat_to56_eq hfnB hcoB; subst xb; subst s4
        obtain ⟨_, hs5⟩ := Prod.mk.inj (Except.ok.inj hm5); subst s5
        have hneedSB : bps.stFinal.base.demand.needSubBorrow56 = true :=
          ((TypedBackward.coerceE_spec hcoOut).1.demand.trans hdem).needSubBorrow56 rfl
        obtain ⟨hqSB, hfnSB⟩ := eval_subBorrowFnName_big_fwd fw bps hneedSB h hfnA hfnB hnaBnd hnbBnd
        have evP : EvalExprN world 3 [] locals
            (qualifyExprF F (.project (callE (TypedLower.subBorrowFnName ra rb) [ea, eb]) 0))
            h (.field ((na - nb : Nat) : F)) h := by
          simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqSB]
          exact .project (mkF_call' hfnSB (.cons (evA.mono (Nat.zero_le _)) (.cons (evB.mono (Nat.zero_le _)) .nil)) (by omega))
            (by simp [projectValue])
        obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hcoOut hdem htCore hfit evP
        exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
      cases b with
      | lit l =>
        cases l with
        | str _ => simp [Arg.eval] at heB
        | nat k =>
          simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at heB; subst k
          cases nb with
          | zero =>
            have ev0 : EvalExprN world 0 [] locals (qualifyExprF F ea) h (.field ((na - 0 : Nat) : F)) h := by
              simpa [Nat.sub_zero] using evA
            obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hprim hdem htCore hfit ev0
            exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
          | succ k' =>
            dsimp only at hprim
            by_cases hk4 : k' + 1 ≤ 4
            · simp only [hk4, ↓reduceIte] at hprim
              obtain ⟨tmp, s3, hf3, hcoOut⟩ := TypedForward.tBind_ok_inv hprim
              obtain ⟨htmp, hs3⟩ := tFreshLocal_ok_inv hf3 (fun _ => rfl); subst tmp; subst s3
              have evCS : EvalExprN world 0 [] locals
                  (qualifyExprF F (letE (localName st.nextLocal) ea
                    (matchE (vE (localName st.nextLocal))
                      (((List.range (k' + 1)).map fun i => (.literal i, litE 0)) ++
                        [(.wildcard, subE (vE (localName st.nextLocal)) (litE (k' + 1)))]))))
                  h (.field ((na - (k' + 1) : Nat) : F)) h := by
                simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
                refine .letValue (bindings := [(localName st.nextLocal, .field (na : F))])
                  evA (by simp [World.matchPattern, matchPatternWith]) ?_
                exact eval_constSubMatch_var_succ fc (by simp) hna56 (by unfold natLimit; omega)
              obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hcoOut hdem htCore hfit evCS
              exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
            · simp only [hk4, ↓reduceIte] at hprim
              exact hSubDyn hprim
      | var _ | erased => exact hSubDyn hprim
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natMul`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
      unfold TypedLower.tPrimE at hprim; dsimp only at hprim
      obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨xa, s3, hcoA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨xb, s4, hcoB, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hnbB, hnoB⟩ := hnoBigObj b (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨hs1, hfnA, hnaBnd, hna56, evA⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
      subst s1
      obtain ⟨hs2, hfnB, hnbBnd, hnb56, evB⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hnbB hnoB heB hrawB
      subst s2
      obtain ⟨hxa, hs3⟩ := coerceE_fieldNat_to56_eq hfnA hcoA; subst xa; subst s3
      obtain ⟨hxb, hs4⟩ := coerceE_fieldNat_to56_eq hfnB hcoB; subst xb; subst s4
      obtain ⟨hrepA, _⟩ := bigArgRepOfPub_of_tArgRaw henv (hcov a List.mem_cons_self) hvmCore hvmMatch hnbA hnoA heA hrawA
      obtain ⟨hrepB, _⟩ := bigArgRepOfPub_of_tArgRaw henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hvmMatch hnbB hnoB heB hrawB
      obtain ⟨hfa, hfb, hovDisj⟩ := bigOverflowFreePrim_natArith_args_fieldNat hov
      have hSafe := bigNoNarrowPrim_natArith_safe hnn (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hfa
        rcases List.mem_singleton.mp hx' with rfl; exact hfb)
      dsimp only at hSafe
      rw [hrepA, hrepB] at hovDisj hSafe
      simp only [BigRep.fieldBound] at hovDisj hSafe
      by_cases hprod : ra.fieldBound * rb.fieldBound ≤ natLimit
      · simp only [hfnA, hfnB, hprod, Bool.and_self, decide_true, ↓reduceIte] at hprim hSafe
        have hltProd : na * nb < ra.fieldBound * rb.fieldBound := by
          have haF := lt_of_lt_of_le hnaBnd (Nat.min_le_left _ _)
          have hbF := lt_of_lt_of_le hnbBnd (Nat.min_le_left _ _)
          calc na * nb < ra.fieldBound * nb + ra.fieldBound := by nlinarith
            _ = ra.fieldBound * (nb + 1) := by ring
            _ ≤ ra.fieldBound * rb.fieldBound := Nat.mul_le_mul_left _ hbF
        have hfit := nat_fits_of_safeCoerceBig htCore hSafe (Nat.lt_min.mpr ⟨hltProd, lt_of_lt_of_le hltProd hprod⟩)
        have evMul : EvalExprN world 0 [] locals (qualifyExprF F (.binary .mul ea eb)) h (.field ((na * nb : Nat) : F)) h := by
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          refine .binary (x := .field (na : F)) (y := .field (nb : F)) evA evB ?_
          simp [evalBinOp, Nat.cast_mul]
        obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hprim hdem htCore hfit evMul
        exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
      · simp only [hfnA, hfnB, hprod, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hprim hSafe
        obtain ⟨_, s5, hm5, hcoOut⟩ := TypedForward.tBind_ok_inv hprim
        have hs5 := tMark_ok_inv hm5 (fun _ _ => rfl); subst s5
        have hlt56 : na * nb < natLimit := by
          rcases hovDisj with hP | h0a | h0b | h1a | h1b
          · exact absurd hP hprod
          · rw [isLitNat_eval_eq h0a heA]; simp [natLimit]
          · rw [isLitNat_eval_eq h0b heB]; simp [natLimit]
          · rw [isLitNat_eval_eq h1a heA]; simpa using hnb56
          · rw [isLitNat_eval_eq h1b heB]; simpa using hna56
        have hfit := nat_fits_of_safeCoerceBig htCore hSafe (Nat.lt_min.mpr ⟨hlt56, hlt56⟩)
        have hd5 := (TypedBackward.coerceE_spec hcoOut).1.demand.trans hdem
        have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hd5.needMul56 rfl]))
        have hfn := evalFnN_mul_56_mk fw.hints hbc
          (bps.providesSplit32_24 fw (hd5.needMul56 rfl))
          (bps.providesCheckU24 fw (Or.inl (hd5.needCheckU24 rfl)))
          (bps.providesCheckU56 fw (Or.inl (hd5.needCheckU56 rfl)))
          (bps.providesMul56 fw (hd5.needMul56 rfl)) hna56 hnb56 hlt56 h
        have evMul : EvalExprN world 4 [] locals (qualifyExprF F (callE "mul_56" [ea, eb]))
            h (.field ((na * nb : Nat) : F)) h := by
          simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
          have hq : qualifyName "mul_56" = qualified "mul_56" := rfl
          rw [hq]
          exact mkF_call' hfn (.cons (evA.mono (Nat.zero_le _)) (.cons (evB.mono (Nat.zero_le _)) .nil)) (by omega)
        obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hcoOut hdem htCore hfit evMul
        exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natDiv`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      have hveq : v = .lit (.nat (na / nb)) := by
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
        by_cases h0 : nb = 0 <;> simp [h0] at hsem ⊢ <;> exact hsem
      subst hveq
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hnbB, hnoB⟩ := hnoBigObj b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hdm := hprim; unfold TypedLower.tPrimE at hdm; dsimp only at hdm
      have hdmCopy := hdm; unfold TypedLower.tDivModE at hdmCopy
      obtain ⟨⟨ea, ra⟩, s1, hrawA, _⟩ := TypedForward.tBind_ok_inv hdmCopy
      obtain ⟨_, _, hnaBnd, _, _⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
      obtain ⟨hrepA, _⟩ := bigArgRepOfPub_of_tArgRaw henv (hcov a List.mem_cons_self) hvmCore hvmMatch hnbA hnoA heA hrawA
      obtain ⟨hfa, hfb⟩ := bigOverflowFreePrim_natArith_args_fieldNat hov
      have hSafe := bigNoNarrowPrim_natArith_safe hnn (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hfa
        rcases List.mem_singleton.mp hx' with rfl; exact hfb)
      dsimp only at hSafe
      rw [hrepA, BigRep.fieldBound] at hSafe
      have hfit := nat_fits_of_safeCoerceBig htCore hSafe (lt_of_le_of_lt (Nat.div_le_self na nb) hnaBnd)
      exact (eval_tDivModE_big_fwd fc fw bps (isMod := false) hfreshVm henv (hcov a List.mem_cons_self)
        (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore htCore hnbA hnoA hnbB hnoB heA heB
        hdm hdem hfit).2
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natMod`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      have hveq : v = .lit (.nat (na % nb)) := by
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
        by_cases h0 : nb = 0 <;> simp [h0] at hsem ⊢ <;> exact hsem
      subst hveq
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hnbB, hnoB⟩ := hnoBigObj b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hdm := hprim; unfold TypedLower.tPrimE at hdm; dsimp only at hdm
      have hdmCopy := hdm; unfold TypedLower.tDivModE at hdmCopy
      obtain ⟨⟨ea, ra⟩, s1, hrawA, _⟩ := TypedForward.tBind_ok_inv hdmCopy
      obtain ⟨_, _, _, hna56, _⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
      obtain ⟨hfa, hfb⟩ := bigOverflowFreePrim_natArith_args_fieldNat hov
      have hSafe := bigNoNarrowPrim_natArith_safe hnn (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hfa
        rcases List.mem_singleton.mp hx' with rfl; exact hfb)
      have hmod56 : na % nb < natLimit := lt_of_le_of_lt (Nat.mod_le na nb) hna56
      have hfit := nat_fits_of_safeCoerceBig htCore hSafe (Nat.lt_min.mpr ⟨hmod56, hmod56⟩)
      exact (eval_tDivModE_big_fwd fc fw bps (isMod := true) hfreshVm henv (hcov a List.mem_cons_self)
        (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore htCore hnbA hnoA hnbB hnoB heA heB
        hdm hdem hfit).2
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))


/-- Part 2a of base `tPrimE` forward simulation: `.natLand, .natLor, .natXor`. -/
private theorem eval_baseNatPrimE_bitwise_fwd
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    {f : FunId} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {opB : Prim} {a b : Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgsCovered vm locals [a, b]) (hvmCore : BVarMapBigCore vm)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f vm)
    (htCore : isNatCoreRep target = true)
    (hnoBigObj : ∀ x ∈ [a, b], isBigArgPub vm x = false ∧ isObjArgPub vm x = false)
    (hprB : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) opB [a, b] target st = .ok (e, st'))
    (hdem : DemandLe st'.demand bps.stFinal.base.demand)
    (hevB : Fir.evalRhs P ρ (.prim opB [a, b]) = .ok v)
    (hovB : bigOverflowFreePrim { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f opB [a, b] (.base target) = true)
    (hnnB : bigNoNarrowPrim { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f opB [a, b] (.base target) = true)
    (hopB : opB = .natLand ∨ opB = .natLor ∨ opB = .natXor) :
    ∃ d w, EvalExprN world d [] locals (qualifyExprF F e) h w h ∧
      BTVR P cert plan (bigFast P cert) h (.base target) v w ∧ noObjBNVal w = true := by
  let cxB : TCx := { P, cert, feat := scanFeatures P, sched }
  obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv hevB
  have hnaB : opB.isArr = false := by rcases hopB with rfl | rfl | rfl <;> rfl
  obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv hnaB hpr
  let resN : Nat := match opB with | .natLand => Nat.land na nb | .natLor => Nat.lor na nb | _ => Nat.xor na nb
  let u8Op : String := match opB with | .natLand => "UInt8::raw_and" | .natLor => "UInt8::raw_or" | _ => "UInt8::raw_xor"
  let u64Op : String := match opB with | .natLand => "UInt64::and" | .natLor => "UInt64::or" | _ => "UInt64::xor"
  have hveq : v = .lit (.nat resN) := by
    rcases hopB with rfl | rfl | rfl <;>
      simpa [resN, Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] using hsem
  rw [hveq]
  have hbind : (do
      let (ea, ra) ← TypedLower.tArgRaw cxB (bvmToTvmPub vm) a
      let (eb, rb) ← TypedLower.tArgRaw cxB (bvmToTvmPub vm) b
      let xa ← TypedLower.coerceE cxB ra (.nat natLimit) ea
      let xb ← TypedLower.coerceE cxB rb (.nat natLimit) eb
      (fun s => .ok ((), { s with demand := { s.demand with needU64Bitwise := true } }) : TLowerM Unit)
      if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then
        TypedLower.coerceE cxB (.nat 256) target (callE "UInt8::to_field" [callE u8Op [xa, xb]])
      else
        TypedLower.coerceE cxB (.nat natLimit) target
          (callE "UInt64::to_field" [callE u64Op [wordE xa, wordE xb]])) st = .ok (e, st') := by
    rcases hopB with rfl | rfl | rfl <;> exact hprB
  obtain ⟨⟨ea, ra⟩, s1, hrawA, hbind⟩ := TypedForward.tBind_ok_inv hbind
  obtain ⟨⟨eb, rb⟩, s2, hrawB, hbind⟩ := TypedForward.tBind_ok_inv hbind
  obtain ⟨xa, s3, hcoA, hbind⟩ := TypedForward.tBind_ok_inv hbind
  obtain ⟨xb, s4, hcoB, hbind⟩ := TypedForward.tBind_ok_inv hbind
  obtain ⟨_, s5, hm5, hcoOut⟩ := TypedForward.tBind_ok_inv hbind
  obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
  obtain ⟨hnbB, hnoB⟩ := hnoBigObj b (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hs1, hfnA, hnaBnd, hna56, evA⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
  subst s1
  obtain ⟨hs2, hfnB, hnbBnd, hnb56, evB⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hnbB hnoB heB hrawB
  subst s2
  obtain ⟨hxa, hs3⟩ := coerceE_fieldNat_to56_eq hfnA hcoA; subst xa; subst s3
  obtain ⟨hxb, hs4⟩ := coerceE_fieldNat_to56_eq hfnB hcoB; subst xb; subst s4
  obtain ⟨_, hs5⟩ := Prod.mk.inj (Except.ok.inj hm5); subst s5
  obtain ⟨hrepA, _⟩ := bigArgRepOfPub_of_tArgRaw henv (hcov a List.mem_cons_self) hvmCore hvmMatch hnbA hnoA heA hrawA
  obtain ⟨hrepB, _⟩ := bigArgRepOfPub_of_tArgRaw henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hvmMatch hnbB hnoB heB hrawB
  have hSafeOut : isSafeCoerceBig (.base (.nat (if ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then 256 else natLimit))) (.base target) = true := by
    rcases hopB with rfl | rfl | rfl <;>
      (obtain ⟨hfa, hfb⟩ := bigOverflowFreePrim_natArith_args_fieldNat hovB
       have hS := bigNoNarrowPrim_natArith_safe hnnB (fun x hx => by
         rcases List.mem_cons.mp hx with rfl | hx'; exact hfa
         rcases List.mem_singleton.mp hx' with rfl; exact hfb)
       dsimp only at hS
       rw [hrepA, hrepB] at hS
       exact hS)
  by_cases hu8 : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256)) = true
  · simp only [hu8, ↓reduceIte] at hcoOut
    have hneedU64 : bps.stFinal.base.demand.needU64Bitwise = true :=
      ((TypedBackward.coerceE_spec hcoOut).1.demand.trans hdem).needU64Bitwise rfl
    have hu := fw.u8u64 (bps.tier_eq_u64_of_needU64 hneedU64)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8
    have hna256 : na < 256 := lt_of_lt_of_le (lt_of_lt_of_le hnaBnd (Nat.min_le_left _ _)) hu8.1.2
    have hnb256 : nb < 256 := lt_of_lt_of_le (lt_of_lt_of_le hnbBnd (Nat.min_le_left _ _)) hu8.2
    have hSafe256 : isSafeCoerceBig (.base (.nat 256)) (.base target) = true := by simpa [hu8.1.2, hu8.2] using hSafeOut
    have hres256 : resN < 256 := by
      rcases hopB with rfl | rfl | rfl
      · exact Nat.and_lt_two_pow na (n := 8) hnb256
      · exact Nat.or_lt_two_pow (n := 8) hna256 hnb256
      · exact Nat.xor_lt_two_pow (n := 8) hna256 hnb256
    have hfit := nat_fits_of_safeCoerceBig htCore hSafe256 (Nat.lt_min.mpr ⟨hres256, lt_trans hres256 (by unfold natLimit; omega)⟩)
    have evOp : EvalExprN world 3 [] locals
        (qualifyExprF F (callE "UInt8::to_field" [callE u8Op [ea, eb]]))
        h (.field (resN : F)) h := by
      rcases hopB with rfl | rfl | rfl
      · simp only [u8Op, resN, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
        have hq1 : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
        have hq2 : qualifyName "UInt8::raw_and" = "UInt8::raw_and" := rfl
        rw [hq1, hq2]
        exact mkF_call' (hu.u8_to_field_mk (Nat.land na nb) h)
          (.cons (mkF_call' (hu.u8_raw_and_mk na nb h hna256 hnb256)
            (.cons (evA.mono (Nat.zero_le _)) (.cons (evB.mono (Nat.zero_le _)) .nil)) (by omega)) .nil) (by omega)
      · simp only [u8Op, resN, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
        have hq1 : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
        have hq2 : qualifyName "UInt8::raw_or" = "UInt8::raw_or" := rfl
        rw [hq1, hq2]
        exact mkF_call' (hu.u8_to_field_mk (Nat.lor na nb) h)
          (.cons (mkF_call' (hu.u8_raw_or_mk na nb h hna256 hnb256)
            (.cons (evA.mono (Nat.zero_le _)) (.cons (evB.mono (Nat.zero_le _)) .nil)) (by omega)) .nil) (by omega)
      · simp only [u8Op, resN, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
        have hq1 : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
        have hq2 : qualifyName "UInt8::raw_xor" = "UInt8::raw_xor" := rfl
        rw [hq1, hq2]
        exact mkF_call' (hu.u8_to_field_mk (Nat.xor na nb) h)
          (.cons (mkF_call' (hu.u8_raw_xor_mk na nb h hna256 hnb256)
            (.cons (evA.mono (Nat.zero_le _)) (.cons (evB.mono (Nat.zero_le _)) .nil)) (by omega)) .nil) (by omega)
    obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hcoOut hdem htCore hfit evOp
    exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
  · simp only [hu8, Bool.false_eq_true, ↓reduceIte] at hcoOut
    have hneedU64 : bps.stFinal.base.demand.needU64Bitwise = true :=
      ((TypedBackward.coerceE_spec hcoOut).1.demand.trans hdem).needU64Bitwise rfl
    have hu := fw.u8u64 (bps.tier_eq_u64_of_needU64 hneedU64)
    have hNot256 : (decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256)) = false := by
      cases h1 : decide (ra.fieldBound ≤ 256) <;> cases h2 : decide (rb.fieldBound ≤ 256) <;> simp_all
    have hSafe56 : isSafeCoerceBig (.base (.nat natLimit)) (.base target) = true := by simpa [hNot256] using hSafeOut
    have hres56 : resN < natLimit := by
      rcases hopB with rfl | rfl | rfl
      · exact Nat.and_lt_two_pow na (n := 56) hnb56
      · exact Nat.or_lt_two_pow (n := 56) hna56 hnb56
      · exact Nat.xor_lt_two_pow (n := 56) hna56 hnb56
    have hfit := nat_fits_of_safeCoerceBig htCore hSafe56 (Nat.lt_min.mpr ⟨hres56, hres56⟩)
    have hisA := isU64Val_u64WordOfNat (F := F) (lt_trans hna56 (by unfold natLimit U64.base; omega))
    have hisB := isU64Val_u64WordOfNat (F := F) (lt_trans hnb56 (by unfold natLimit U64.base; omega))
    have hisR := isU64Val_u64WordOfNat (F := F) (lt_trans hres56 (by unfold natLimit U64.base; omega))
    have evWA : EvalExprN world 3 [] locals (qualifyExprF F (wordE ea)) h (u64WordOfNat F na) h := by
      simp only [wordE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, qualifyName_u64_from_field]
      exact mkF_call' (hu.u64_from_field_mk na h hna56) (.cons (evA.mono (Nat.zero_le _)) .nil) (by omega)
    have evWB : EvalExprN world 3 [] locals (qualifyExprF F (wordE eb)) h (u64WordOfNat F nb) h := by
      simp only [wordE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, qualifyName_u64_from_field]
      exact mkF_call' (hu.u64_from_field_mk nb h hnb56) (.cons (evB.mono (Nat.zero_le _)) .nil) (by omega)
    have evOp : EvalExprN world 5 [] locals
        (qualifyExprF F (callE "UInt64::to_field" [callE u64Op [wordE ea, wordE eb]]))
        h (.field (resN : F)) h := by
      rcases hopB with rfl | rfl | rfl
      · simp only [u64Op, resN, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, qualifyName_u64_to_field, qualifyName_u64_and]
        exact mkF_call' (hu.u64_to_field_mk (Nat.land na nb) _ h hisR hres56)
          (.cons (mkF_call' (hu.u64_and_mk na nb _ _ h hisA hisB)
            (.cons (evWA.mono (by omega)) (.cons (evWB.mono (by omega)) .nil)) (by omega)) .nil) (by omega)
      · simp only [u64Op, resN, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, qualifyName_u64_to_field, qualifyName_u64_or]
        exact mkF_call' (hu.u64_to_field_mk (Nat.lor na nb) _ h hisR hres56)
          (.cons (mkF_call' (hu.u64_or_mk na nb _ _ h hisA hisB)
            (.cons (evWA.mono (by omega)) (.cons (evWB.mono (by omega)) .nil)) (by omega)) .nil) (by omega)
      · simp only [u64Op, resN, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, qualifyName_u64_to_field, qualifyName_u64_xor]
        exact mkF_call' (hu.u64_to_field_mk (Nat.xor na nb) _ h hisR hres56)
          (.cons (mkF_call' (hu.u64_xor_mk na nb _ _ h hisA hisB)
            (.cons (evWA.mono (by omega)) (.cons (evWB.mono (by omega)) .nil)) (by omega)) .nil) (by omega)
    obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hcoOut hdem htCore hfit evOp
    exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩


/-- Part 2 of base `tPrimE` forward simulation: `.natPow, .natGcd, .natShl, .natShr, .natLand, .natLor, .natXor`. -/
private theorem eval_baseNatPrimE_arith2_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    {f : FunId} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {op : Prim} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgsCovered vm locals as) (hvmCore : BVarMapBigCore vm)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f vm)
    (htCore : isNatCoreRep target = true)
    (hnoBigObj : ∀ a ∈ as, isBigArgPub vm a = false ∧ isObjArgPub vm a = false)
    (hprim : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) op as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand bps.stFinal.base.demand)
    (heval : Fir.evalRhs P ρ (.prim op as) = .ok v)
    (hov : bigOverflowFreePrim { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f op as (.base target) = true)
    (hnn : bigNoNarrowPrim { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f op as (.base target) = true)
    (hop : op = .natPow ∨ op = .natGcd ∨ op = .natShl ∨ op = .natShr ∨ op = .natLand ∨ op = .natLor ∨ op = .natXor) :
    ∃ d w, EvalExprN world d [] locals (qualifyExprF F e) h w h ∧
      BTVR P cert plan (bigFast P cert) h (.base target) v w ∧ noObjBNVal w = true := by
  let cxB : TCx := { P, cert, feat := scanFeatures P, sched }
  -- Helper: extract `tArgRaw` from `tArgE ... (.nat natLimit)`
  have hRawOfArg56 : ∀ {a : Arg} {xa : Lower.Expr},
      TypedLower.tArgE cxB (bvmToTvmPub vm) a (.nat natLimit) st = .ok (xa, st) →
      ∃ ea ra s', TypedLower.tArgRaw cxB (bvmToTvmPub vm) a st = .ok ((ea, ra), s') := by
    intro a xa harg
    have hbind : (TypedLower.tArgRaw cxB (bvmToTvmPub vm) a >>= fun p => TypedLower.coerceE cxB p.2 (.nat natLimit) p.1) st = .ok (xa, st) := by
      unfold TypedLower.tArgE at harg; cases a with | lit l => cases l <;> exact harg | var _ | erased => exact harg
    obtain ⟨⟨ea, ra⟩, s', hr, _⟩ := TypedForward.tBind_ok_inv hbind; exact ⟨ea, ra, s', hr⟩
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `.natPow`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
      unfold TypedLower.tPrimE at hprim; dsimp only at hprim
      obtain ⟨xa, s1, hargA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨xb, s2, hargB, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨_, s3, hm3, hcoOut⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hnbB, hnoB⟩ := hnoBigObj b (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨hs1, hna56, evA⟩ := eval_baseFieldNatTArgE56_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hargA
      subst s1
      obtain ⟨hs2, hnb56, evB⟩ := eval_baseFieldNatTArgE56_fwd (world := world) henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hnbB hnoB heB hargB
      subst s2
      have hs3 := tMark_ok_inv hm3 (fun _ _ => rfl); subst s3
      obtain ⟨hfa, hfb, hovDisj⟩ := bigOverflowFreePrim_natArith_args_fieldNat hov
      have hSafe := bigNoNarrowPrim_natArith_safe hnn (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hfa
        rcases List.mem_singleton.mp hx' with rfl; exact hfb)
      have hpow56 : na ^ nb < natLimit := by
        rcases hovDisj with h0b | h1b | h0a | h1a
        · rw [isLitNat_eval_eq h0b heB]; simp [natLimit]
        · rw [isLitNat_eval_eq h1b heB]; simpa using hna56
        · rw [isLitNat_eval_eq h0a heA]; cases nb <;> simp [natLimit]
        · rw [isLitNat_eval_eq h1a heA]; simp [natLimit]
      have hfit := nat_fits_of_safeCoerceBig htCore hSafe (Nat.lt_min.mpr ⟨hpow56, hpow56⟩)
      have hd3 := (TypedBackward.coerceE_spec hcoOut).1.demand.trans hdem
      have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hd3.needMul56 rfl]))
      have hfn := evalFnN_pow_56_mk fc fw.hints hbc
        (bps.providesSplit32_24 fw (hd3.needMul56 rfl))
        (bps.providesCheckU24 fw (Or.inl (hd3.needCheckU24 rfl)))
        (bps.providesCheckU56 fw (Or.inl (hd3.needCheckU56 rfl)))
        (bps.providesSubBorrow56 fw (hd3.needSubBorrow56 rfl))
        (bps.providesMul56 fw (hd3.needMul56 rfl))
        (bps.providesDivMod56 fw (hd3.needDivMod56 rfl))
        (bps.providesPow56Loop fw (hd3.needPow56 rfl))
        (bps.providesPow56 fw (hd3.needPow56 rfl)) hna56 hnb56 hpow56 h
      have evP : EvalExprN world 63 [] locals (qualifyExprF F (callE "pow_56" [xa, xb]))
          h (.field ((na ^ nb : Nat) : F)) h := by
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
        have hq : qualifyName "pow_56" = qualified "pow_56" := rfl
        rw [hq]
        exact mkF_call' hfn (.cons (evA.mono (Nat.zero_le _)) (.cons (evB.mono (Nat.zero_le _)) .nil)) (by omega)
      obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hcoOut hdem htCore hfit evP
      exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natGcd`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
      unfold TypedLower.tPrimE at hprim; dsimp only at hprim
      obtain ⟨xa, s1, hargA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨xb, s2, hargB, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨_, s3, hm3, hcoOut⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hnbB, hnoB⟩ := hnoBigObj b (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨hs1, hna56, evA⟩ := eval_baseFieldNatTArgE56_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hargA
      subst s1
      obtain ⟨hs2, hnb56, evB⟩ := eval_baseFieldNatTArgE56_fwd (world := world) henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hnbB hnoB heB hargB
      subst s2
      have hs3 := tMark_ok_inv hm3 (fun _ _ => rfl); subst s3
      obtain ⟨hfa, hfb⟩ := bigOverflowFreePrim_natArith_args_fieldNat hov
      have hSafe := bigNoNarrowPrim_natArith_safe hnn (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hfa
        rcases List.mem_singleton.mp hx' with rfl; exact hfb)
      have hgcd56 : Nat.gcd na nb < natLimit := by
        by_cases ha0 : na = 0
        · subst ha0; simpa using hnb56
        · exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Nat.gcd_dvd_left na nb)) hna56
      have hfit := nat_fits_of_safeCoerceBig htCore hSafe (Nat.lt_min.mpr ⟨hgcd56, hgcd56⟩)
      have hd3 := (TypedBackward.coerceE_spec hcoOut).1.demand.trans hdem
      have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hd3.needMul56 rfl]))
      have hfn := evalFnN_gcd_56_mk fc fw.hints hbc
        (bps.providesSplit32_24 fw (hd3.needMul56 rfl))
        (bps.providesCheckU24 fw (Or.inl (hd3.needCheckU24 rfl)))
        (bps.providesCheckU56 fw (Or.inl (hd3.needCheckU56 rfl)))
        (bps.providesSubBorrow56 fw (hd3.needSubBorrow56 rfl))
        (bps.providesMul56 fw (hd3.needMul56 rfl))
        (bps.providesDivMod56 fw (hd3.needDivMod56 rfl))
        (bps.providesGcd56 fw (hd3.needGcd56 rfl)) nb na h hna56 hnb56
      have evG : EvalExprN world (6 + nb) [] locals (qualifyExprF F (callE "gcd_56" [xa, xb]))
          h (.field ((Nat.gcd na nb : Nat) : F)) h := by
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
        have hq : qualifyName "gcd_56" = qualified "gcd_56" := rfl
        rw [hq]
        exact mkF_call' hfn (.cons (evA.mono (Nat.zero_le _)) (.cons (evB.mono (Nat.zero_le _)) .nil)) (by omega)
      obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hcoOut hdem htCore hfit evG
      exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natShl`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem; subst hsem
      unfold TypedLower.tPrimE at hprim; dsimp only at hprim
      obtain ⟨xa, s1, hargA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨xb, s2, hargB, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨_, s3, hm3, hcoOut⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hnbB, hnoB⟩ := hnoBigObj b (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨hs1, hna56, evA⟩ := eval_baseFieldNatTArgE56_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hargA
      subst s1
      obtain ⟨hs2, hnb56, evB⟩ := eval_baseFieldNatTArgE56_fwd (world := world) henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hnbB hnoB heB hargB
      subst s2
      have hs3 := tMark_ok_inv hm3 (fun _ _ => rfl); subst s3
      obtain ⟨ea, ra, _, hrawA⟩ := hRawOfArg56 hargA
      obtain ⟨_, _, hnaBnd, _, _⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
      obtain ⟨hrepA, _⟩ := bigArgRepOfPub_of_tArgRaw henv (hcov a List.mem_cons_self) hvmCore hvmMatch hnbA hnoA heA hrawA
      obtain ⟨hfa, hfb, hovDisj⟩ := bigOverflowFreePrim_natArith_args_fieldNat hov
      have hSafe := bigNoNarrowPrim_natArith_safe hnn (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hfa
        rcases List.mem_singleton.mp hx' with rfl; exact hfb)
      have hshl56 : Nat.shiftLeft na nb < natLimit := by
        change na <<< nb < natLimit; rw [Nat.shiftLeft_eq]
        rcases hovDisj with h0a | h0b | hlit
        · rw [isLitNat_eval_eq h0a heA]; simp [natLimit]
        · rw [isLitNat_eval_eq h0b heB]; simpa using hna56
        · cases b with
          | lit l => cases l with
            | nat k =>
              simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at heB; subst k
              rw [hrepA, BigRep.fieldBound] at hlit
              have haF := lt_of_lt_of_le hnaBnd (Nat.min_le_left _ _)
              calc na * 2 ^ nb < ra.fieldBound * 2 ^ nb := Nat.mul_lt_mul_of_pos_right haF (Nat.two_pow_pos nb)
                _ ≤ natLimit := hlit.2
            | str _ => simp [Arg.eval] at heB
          | var _ | erased => exact False.elim hlit
      have hfit := nat_fits_of_safeCoerceBig htCore hSafe (Nat.lt_min.mpr ⟨hshl56, hshl56⟩)
      have hd3 := (TypedBackward.coerceE_spec hcoOut).1.demand.trans hdem
      have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hd3.needMul56 rfl]))
      have hfn := evalFnN_shl_56_mk fc fw.hints hbc
        (bps.providesSplit32_24 fw (hd3.needMul56 rfl))
        (bps.providesCheckU24 fw (Or.inl (hd3.needCheckU24 rfl)))
        (bps.providesCheckU56 fw (Or.inl (hd3.needCheckU56 rfl)))
        (bps.providesSubBorrow56 fw (hd3.needSubBorrow56 rfl))
        (bps.providesMul56 fw (hd3.needMul56 rfl))
        (bps.providesDivMod56 fw (hd3.needDivMod56 rfl))
        (bps.providesPow56Loop fw (hd3.needPow56 rfl))
        (bps.providesPow56 fw (hd3.needPow56 rfl))
        (bps.providesShl56 fw (hd3.needShl56 rfl)) hna56 hnb56 hshl56 h
      have evS : EvalExprN world 64 [] locals (qualifyExprF F (callE "shl_56" [xa, xb]))
          h (.field ((Nat.shiftLeft na nb : Nat) : F)) h := by
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
        have hq : qualifyName "shl_56" = qualified "shl_56" := rfl
        rw [hq]
        exact mkF_call' hfn (.cons (evA.mono (Nat.zero_le _)) (.cons (evB.mono (Nat.zero_le _)) .nil)) (by omega)
      obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hcoOut hdem htCore hfit evS
      exact ⟨d1, w', ev1, by simpa [Nat.shiftLeft_eq] using hbtvr1, hwnb1⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natShr`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      have hveq : v = .lit (.nat (Nat.shiftRight na nb)) := by
        simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
        rw [natShr_sem_eq_shiftRight] at hsem; exact hsem
      subst hveq
      unfold TypedLower.tPrimE at hprim; dsimp only at hprim
      obtain ⟨xa, s1, hargA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨xb, s2, hargB, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨_, s3, hm3, hcoOut⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hnbB, hnoB⟩ := hnoBigObj b (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨hs1, hna56, evA⟩ := eval_baseFieldNatTArgE56_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hargA
      subst s1
      obtain ⟨hs2, hnb56, evB⟩ := eval_baseFieldNatTArgE56_fwd (world := world) henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hnbB hnoB heB hargB
      subst s2
      have hs3 := tMark_ok_inv hm3 (fun _ _ => rfl); subst s3
      obtain ⟨ea, ra, _, hrawA⟩ := hRawOfArg56 hargA
      obtain ⟨_, _, hnaBnd, _, _⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
      obtain ⟨hrepA, _⟩ := bigArgRepOfPub_of_tArgRaw henv (hcov a List.mem_cons_self) hvmCore hvmMatch hnbA hnoA heA hrawA
      obtain ⟨hfa, hfb⟩ := bigOverflowFreePrim_natArith_args_fieldNat hov
      have hSafe := bigNoNarrowPrim_natArith_safe hnn (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hfa
        rcases List.mem_singleton.mp hx' with rfl; exact hfb)
      dsimp only at hSafe
      rw [hrepA, BigRep.fieldBound] at hSafe
      have hshrLe : Nat.shiftRight na nb ≤ na := by change na >>> nb ≤ na; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      have hfit := nat_fits_of_safeCoerceBig htCore hSafe (lt_of_le_of_lt hshrLe hnaBnd)
      have hd3 := (TypedBackward.coerceE_spec hcoOut).1.demand.trans hdem
      have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hd3.needMul56 rfl]))
      have hfn := evalFnN_shr_56_mk fc fw.hints hbc
        (bps.providesSplit32_24 fw (hd3.needMul56 rfl))
        (bps.providesCheckU24 fw (Or.inl (hd3.needCheckU24 rfl)))
        (bps.providesCheckU56 fw (Or.inl (hd3.needCheckU56 rfl)))
        (bps.providesSubBorrow56 fw (hd3.needSubBorrow56 rfl))
        (bps.providesMul56 fw (hd3.needMul56 rfl))
        (bps.providesDivMod56 fw (hd3.needDivMod56 rfl))
        (bps.providesPow56Loop fw (hd3.needPow56 rfl))
        (bps.providesPow56 fw (hd3.needPow56 rfl))
        (bps.providesShr56 fw (hd3.needShr56 rfl)) hna56 hnb56 h
      have evS : EvalExprN world 65 [] locals (qualifyExprF F (callE "shr_56" [xa, xb]))
          h (.field ((Nat.shiftRight na nb : Nat) : F)) h := by
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
        have hq : qualifyName "shr_56" = qualified "shr_56" := rfl
        rw [hq]
        exact mkF_call' hfn (.cons (evA.mono (Nat.zero_le _)) (.cons (evB.mono (Nat.zero_le _)) .nil)) (by omega)
      obtain ⟨_, d1, w', _, ev1, hbtvr1, hwnb1⟩ := eval_baseNatCoerceE_fwd fw bps hcoOut hdem htCore hfit evS
      exact ⟨d1, w', ev1, hbtvr1, hwnb1⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natLand`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · exact eval_baseNatPrimE_bitwise_fwd fw bps henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov hnn (Or.inl rfl)
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natLor`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · exact eval_baseNatPrimE_bitwise_fwd fw bps henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov hnn (Or.inr (Or.inl rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natXor`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · exact eval_baseNatPrimE_bitwise_fwd fw bps henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov hnn (Or.inr (Or.inr rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))


/-- Part 3 of base `tPrimE` forward simulation: `.natBeq, .natBle, .natBlt`. -/
private theorem eval_baseNatPrimE_cmp_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    {f : FunId} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {op : Prim} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgsCovered vm locals as) (hvmCore : BVarMapBigCore vm)
    (hnoBigObj : ∀ a ∈ as, isBigArgPub vm a = false ∧ isObjArgPub vm a = false)
    (hprim : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) op as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand bps.stFinal.base.demand)
    (heval : Fir.evalRhs P ρ (.prim op as) = .ok v)
    (hov : bigOverflowFreePrim { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f op as (.base target) = true)
    (htok : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat (.base target) v)
    (hop : op = .natBeq ∨ op = .natBle ∨ op = .natBlt) :
    ∃ d w, EvalExprN world d [] locals (qualifyExprF F e) h w h ∧
      BTVR P cert plan (bigFast P cert) h (.base target) v w ∧ noObjBNVal w = true := by
  let cxB : TCx := { P, cert, feat := scanFeatures P, sched }
  -- Helper: `wrapBool` preserves `needSubBorrow56 = true` from input state to output state.
  have hWrapPresSB : ∀ (condE : Lower.Expr) (s5 : TState),
      s5.demand.needSubBorrow56 = true →
      isBoolTargetBigPub (.base target) = true →
      ((match target with
        | .enum ind =>
          match cxB.boolEnum? with
          | some (bind_, tt, ff) =>
            if bind_ == ind then
              pure (matchE condE [(.literal 0, .construct (enumName ind) (some []) ff []),
                                  (.wildcard, .construct (enumName ind) (some []) tt [])])
            else fun _ => .error "wrapBool: enum mismatch"
          | none => fun _ => .error "wrapBool: Bool enum missing"
        | .obj => do
          (fun s => .ok ((), { s with demand := { s.demand with needObj := true } }) : TLowerM Unit)
          let some (tt, ff) := (Lower.Cx.mk cxB.P).boolNames | fun _ => .error "wrapBool: Bool pins missing"
          pure (matchE condE [(.literal 0, mk ff []), (.wildcard, mk tt [])])
        | _ => fun _ => .error "wrapBool: unexpected") : TLowerM Lower.Expr) s5 = .ok (e, st') →
      bps.stFinal.base.demand.needSubBorrow56 = true := by
    intro condE s5 hsb hbt hwb
    apply hdem.needSubBorrow56
    cases target with
    | «enum» ind =>
      cases hbe : cxB.boolEnum? with
      | none => simp [hbe] at hwb
      | some triple =>
        rcases triple with ⟨bind_, tt, ff⟩; simp only [hbe] at hwb
        by_cases hbi : (bind_ == ind) = true
        · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb
          obtain ⟨_, rfl⟩ := hwb; exact hsb
        · simp [hbi] at hwb
    | obj =>
      obtain ⟨_, s6, hm6, hwb⟩ := TypedForward.tBind_ok_inv hwb
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm6)
      cases hbn : (Lower.Cx.mk cxB.P).boolNames with
      | none => simp [hbn] at hwb
      | some pr =>
        simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwb
        obtain ⟨_, rfl⟩ := hwb; exact hsb
    | irr | nat _ | w8 | w16 | w32 | w64 | data _ => simp [isBoolTargetBigPub] at hbt
  rcases hop with rfl | rfl | rfl
  · -- `.natBeq`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
      have hbt : isBoolTargetBigPub (.base target) = true := by
        unfold bigOverflowFreePrim bigOverflowFreePrimOf at hov; exact hov
      unfold TypedLower.tPrimE at hprim; dsimp only at hprim
      rw [argIsW64Var_bvmToTvm_false hvmCore a, argIsW64Var_bvmToTvm_false hvmCore b] at hprim
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hprim
      obtain ⟨xa, s1, hargA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨xb, s2, hargB, hwb⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hnbB, hnoB⟩ := hnoBigObj b (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨hs1, hna56, evA⟩ := eval_baseFieldNatTArgE56_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hargA
      subst s1
      obtain ⟨hs2, hnb56, evB⟩ := eval_baseFieldNatTArgE56_fwd (world := world) henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hnbB hnoB heB hargB
      subst s2
      have evCond : EvalExprN world 0 [] locals
          (qualifyExprF F (matchE (subE xa xb) [(.literal 0, litE 1), (.wildcard, litE 0)]))
          h (.field (if (na == nb) then (1 : F) else 0)) h := by
        have evSub : EvalExprN world 0 [] locals (qualifyExprF F (subE xa xb)) h (.field ((na : F) - (nb : F))) h := by
          simp only [subE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          exact .binary (x := .field (na : F)) (y := .field (nb : F)) evA evB rfl
        simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        by_cases heq : na = nb
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, sub_self] at evSub ⊢
          refine .matchValue (bindings := []) (body := .literal 1) (by simpa [qualifyExprF] using evSub)
            (by rw [TypedForward.map_qualifyArmsF_fwd]
                simp [List.map, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, SourceSemantics.selectArm,
                  World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, litE, qualifyExprF, qualifyExpr,
                  Aiur.Generic.Expr.map]) .literal
        · have hne : (na : F) - (nb : F) ≠ 0 := fun h0 => heq (fc.natCast_inj56 hna56 hnb56 (sub_eq_zero.mp h0))
          have hbf : (na == nb) = false := beq_false_of_ne heq
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          refine .matchValue (bindings := []) (body := .literal 0) (by simpa [qualifyExprF] using evSub)
            (by rw [TypedForward.map_qualifyArmsF_fwd]
                simp [List.map, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, SourceSemantics.selectArm,
                  World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, litE, qualifyExprF, qualifyExpr,
                  Aiur.Generic.Expr.map, Ne.symm hne]) .literal
      obtain ⟨w, evW, hbtvrW, hwnbW⟩ := eval_wrapBool_big_poly _ _ (fun _ _ => rfl) (fun _ _ => rfl) hbt hwb evCond hsem htok
      exact ⟨0, w, evW, hbtvrW, hwnbW⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natBle`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
      have hbt : isBoolTargetBigPub (.base target) = true := by
        unfold bigOverflowFreePrim bigOverflowFreePrimOf at hov; exact hov
      unfold TypedLower.tPrimE at hprim; dsimp only at hprim
      rw [argIsW64Var_bvmToTvm_false hvmCore a, argIsW64Var_bvmToTvm_false hvmCore b] at hprim
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hprim
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hnbB, hnoB⟩ := hnoBigObj b (List.mem_cons_of_mem _ List.mem_cons_self)
      cases hsb : TypedLower.smallLitNat? 3 b with
      | some k =>
        simp only [hsb] at hprim
        obtain ⟨rfl, hk3⟩ := smallLitNat?_eval_inv hsb heB
        obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := TypedForward.tBind_ok_inv hprim
        obtain ⟨xa, s2, hcoA, hprim⟩ := TypedForward.tBind_ok_inv hprim
        obtain ⟨⟨ttE, ffE⟩, s3, hbp, hret⟩ := TypedForward.tBind_ok_inv hprim
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
        obtain ⟨rfl, rfl⟩ := hret
        obtain ⟨hs1, hfnA, _, hna56, evA⟩ := eval_baseFieldNatRaw_fwd henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
        subst s1
        obtain ⟨hxa, hs2⟩ := coerceE_fieldNat_to56_eq hfnA hcoA; subst xa; subst s2
        obtain ⟨_, w, evArm, hbtvrW, hwnbW⟩ := eval_boolPairExpr_big_fwd (world := world) (d := 0) (locals := locals)
          (h := h) (plan := plan) (hasBN := bps.stFinal.needBigNat) hbt hbp hsem htok
        have evC := TypedForward.eval_constCmpExpr_fwd fc (bound := nb + 1) (hitE := ttE) (missE := ffE)
          (wHit := w) (wMiss := w) hna56 (by unfold natLimit; omega) evA
          (fun hlt => by have hb : decide (na ≤ nb) = true := decide_eq_true (by omega); simpa [hb] using evArm)
          (fun hnlt => by have hb : decide (na ≤ nb) = false := decide_eq_false (by omega); simpa [hb] using evArm)
        exact ⟨0, w, by simpa using evC, hbtvrW, hwnbW⟩
      | none =>
        simp only [hsb] at hprim
        cases hsa : TypedLower.smallLitNat? 3 a with
        | some k =>
          simp only [hsa] at hprim
          obtain ⟨rfl, hk3⟩ := smallLitNat?_eval_inv hsa heA
          obtain ⟨⟨eb, rb⟩, s1, hrawB, hprim⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨xb, s2, hcoB, hprim⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨⟨ttE, ffE⟩, s3, hbp, hret⟩ := TypedForward.tBind_ok_inv hprim
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
          obtain ⟨rfl, rfl⟩ := hret
          obtain ⟨hs1, hfnB, _, hnb56, evB⟩ := eval_baseFieldNatRaw_fwd henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hnbB hnoB heB hrawB
          subst s1
          obtain ⟨hxb, hs2⟩ := coerceE_fieldNat_to56_eq hfnB hcoB; subst xb; subst s2
          obtain ⟨_, w, evArm, hbtvrW, hwnbW⟩ := eval_boolPairExpr_big_fwd (world := world) (d := 0) (locals := locals)
            (h := h) (plan := plan) (hasBN := bps.stFinal.needBigNat) hbt hbp hsem htok
          have evC := TypedForward.eval_constCmpExpr_fwd fc (bound := na) (hitE := ffE) (missE := ttE)
            (wHit := w) (wMiss := w) hnb56 (by unfold natLimit; omega) evB
            (fun hlt => by have hb : decide (na ≤ nb) = false := decide_eq_false (by omega); simpa [hb] using evArm)
            (fun hnlt => by have hb : decide (na ≤ nb) = true := decide_eq_true (by omega); simpa [hb] using evArm)
          exact ⟨0, w, by simpa using evC, hbtvrW, hwnbW⟩
        | none =>
          simp only [hsa] at hprim
          obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨xa, s3, hcoA, hprim⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨xb, s4, hcoB, hprim⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨_, s5, hm5, hwb⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨hs1, hfnA, hnaBnd, _, evA⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
          subst s1
          obtain ⟨hs2, hfnB, hnbBnd, _, evB⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hnbB hnoB heB hrawB
          subst s2
          obtain ⟨hxa, hs3⟩ := coerceE_fieldNat_to56_eq hfnA hcoA; subst xa; subst s3
          obtain ⟨hxb, hs4⟩ := coerceE_fieldNat_to56_eq hfnB hcoB; subst xb; subst s4
          have hs5 := tMark_ok_inv hm5 (fun _ _ => rfl); subst s5
          have hneedSB : bps.stFinal.base.demand.needSubBorrow56 = true :=
            hWrapPresSB (.project (callE (TypedLower.subBorrowFnName ra rb) [eb, ea]) 1) _ rfl hbt (by
              cases target with
              | «enum» _ | obj => exact hwb
              | irr | nat _ | w8 | w16 | w32 | w64 | data _ => simp [isBoolTargetBigPub] at hbt)
          have hsym : TypedLower.subBorrowFnName ra rb = TypedLower.subBorrowFnName rb ra := by
            unfold TypedLower.subBorrowFnName; simp only [hfnA, hfnB, Bool.true_and, Bool.and_comm]
          obtain ⟨hqSB, hfnSB⟩ := eval_subBorrowFnName_big_fwd fw bps hneedSB h hfnB hfnA hnbBnd hnaBnd
          have evGe : EvalExprN world 3 [] locals
              (qualifyExprF F (.project (callE (TypedLower.subBorrowFnName ra rb) [eb, ea]) 1))
              h (.field (if decide (na ≤ nb) then (1 : F) else 0)) h := by
            rw [hsym]
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqSB]
            refine .project (mkF_call' hfnSB (.cons (evB.mono (Nat.zero_le _)) (.cons (evA.mono (Nat.zero_le _)) .nil)) (by omega)) ?_
            by_cases hle : na ≤ nb <;> simp [hle, projectValue]
          obtain ⟨w, evW, hbtvrW, hwnbW⟩ := eval_wrapBool_big_poly _ _ (fun _ _ => rfl) (fun _ _ => rfl) hbt hwb evGe hsem htok
          exact ⟨3, w, evW, hbtvrW, hwnbW⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  · -- `.natBlt`
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      simp only [Prim.sem] at hsem
      have hbt : isBoolTargetBigPub (.base target) = true := by
        unfold bigOverflowFreePrim bigOverflowFreePrimOf at hov; exact hov
      unfold TypedLower.tPrimE at hprim; dsimp only at hprim
      rw [argIsW64Var_bvmToTvm_false hvmCore a, argIsW64Var_bvmToTvm_false hvmCore b] at hprim
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hprim
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hnbB, hnoB⟩ := hnoBigObj b (List.mem_cons_of_mem _ List.mem_cons_self)
      cases hsb : TypedLower.smallLitNat? 4 b with
      | some k =>
        simp only [hsb] at hprim
        obtain ⟨rfl, hk4⟩ := smallLitNat?_eval_inv hsb heB
        obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := TypedForward.tBind_ok_inv hprim
        obtain ⟨xa, s2, hcoA, hprim⟩ := TypedForward.tBind_ok_inv hprim
        obtain ⟨⟨ttE, ffE⟩, s3, hbp, hret⟩ := TypedForward.tBind_ok_inv hprim
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
        obtain ⟨rfl, rfl⟩ := hret
        obtain ⟨hs1, hfnA, _, hna56, evA⟩ := eval_baseFieldNatRaw_fwd henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
        subst s1
        obtain ⟨hxa, hs2⟩ := coerceE_fieldNat_to56_eq hfnA hcoA; subst xa; subst s2
        obtain ⟨_, w, evArm, hbtvrW, hwnbW⟩ := eval_boolPairExpr_big_fwd (world := world) (d := 0) (locals := locals)
          (h := h) (plan := plan) (hasBN := bps.stFinal.needBigNat) hbt hbp hsem htok
        have evC := TypedForward.eval_constCmpExpr_fwd fc (bound := nb) (hitE := ttE) (missE := ffE)
          (wHit := w) (wMiss := w) hna56 (by unfold natLimit; omega) evA
          (fun hlt => by have hb : decide (na < nb) = true := decide_eq_true hlt; simpa [hb] using evArm)
          (fun hnlt => by have hb : decide (na < nb) = false := decide_eq_false hnlt; simpa [hb] using evArm)
        exact ⟨0, w, by simpa using evC, hbtvrW, hwnbW⟩
      | none =>
        simp only [hsb] at hprim
        cases hsa : TypedLower.smallLitNat? 3 a with
        | some k =>
          simp only [hsa] at hprim
          obtain ⟨rfl, hk3⟩ := smallLitNat?_eval_inv hsa heA
          obtain ⟨⟨eb, rb⟩, s1, hrawB, hprim⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨xb, s2, hcoB, hprim⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨⟨ttE, ffE⟩, s3, hbp, hret⟩ := TypedForward.tBind_ok_inv hprim
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
          obtain ⟨rfl, rfl⟩ := hret
          obtain ⟨hs1, hfnB, _, hnb56, evB⟩ := eval_baseFieldNatRaw_fwd henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hnbB hnoB heB hrawB
          subst s1
          obtain ⟨hxb, hs2⟩ := coerceE_fieldNat_to56_eq hfnB hcoB; subst xb; subst s2
          obtain ⟨_, w, evArm, hbtvrW, hwnbW⟩ := eval_boolPairExpr_big_fwd (world := world) (d := 0) (locals := locals)
            (h := h) (plan := plan) (hasBN := bps.stFinal.needBigNat) hbt hbp hsem htok
          have evC := TypedForward.eval_constCmpExpr_fwd fc (bound := na + 1) (hitE := ffE) (missE := ttE)
            (wHit := w) (wMiss := w) hnb56 (by unfold natLimit; omega) evB
            (fun hlt => by have hb : decide (na < nb) = false := decide_eq_false (by omega); simpa [hb] using evArm)
            (fun hnlt => by have hb : decide (na < nb) = true := decide_eq_true (by omega); simpa [hb] using evArm)
          exact ⟨0, w, by simpa using evC, hbtvrW, hwnbW⟩
        | none =>
          simp only [hsa] at hprim
          obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨xa, s3, hcoA, hprim⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨xb, s4, hcoB, hprim⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨_, s5, hm5, hwb⟩ := TypedForward.tBind_ok_inv hprim
          obtain ⟨hs1, hfnA, hnaBnd, _, evA⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
          subst s1
          obtain ⟨hs2, hfnB, hnbBnd, _, evB⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov b (List.mem_cons_of_mem _ List.mem_cons_self)) hvmCore hnbB hnoB heB hrawB
          subst s2
          obtain ⟨hxa, hs3⟩ := coerceE_fieldNat_to56_eq hfnA hcoA; subst xa; subst s3
          obtain ⟨hxb, hs4⟩ := coerceE_fieldNat_to56_eq hfnB hcoB; subst xb; subst s4
          have hs5 := tMark_ok_inv hm5 (fun _ _ => rfl); subst s5
          have hneedSB : bps.stFinal.base.demand.needSubBorrow56 = true :=
            hWrapPresSB (subE (litE 1) (.project (callE (TypedLower.subBorrowFnName ra rb) [ea, eb]) 1)) _ rfl hbt (by
              cases target with
              | «enum» _ | obj => exact hwb
              | irr | nat _ | w8 | w16 | w32 | w64 | data _ => simp [isBoolTargetBigPub] at hbt)
          obtain ⟨hqSB, hfnSB⟩ := eval_subBorrowFnName_big_fwd fw bps hneedSB h hfnA hfnB hnaBnd hnbBnd
          have evLt : EvalExprN world 3 [] locals
              (qualifyExprF F (subE (litE 1) (.project (callE (TypedLower.subBorrowFnName ra rb) [ea, eb]) 1)))
              h (.field (if decide (na < nb) then (1 : F) else 0)) h := by
            simp only [subE, litE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqSB]
            have evGe : EvalExprN world 3 [] locals
                (.project (.call (qualified (TypedLower.subBorrowFnName ra rb)) (some []) [qualifyExprF F ea, qualifyExprF F eb]) 1)
                h (.field (if nb ≤ na then (1 : F) else 0)) h := by
              refine .project (mkF_call' hfnSB (.cons (evA.mono (Nat.zero_le _)) (.cons (evB.mono (Nat.zero_le _)) .nil)) (by omega)) ?_
              by_cases hle : nb ≤ na <;> simp [hle, projectValue]
            have hSubVal : (1 : F) - (if nb ≤ na then (1 : F) else 0) = (if decide (na < nb) then (1 : F) else 0) := by
              by_cases hlt : na < nb
              · have hnle : ¬ nb ≤ na := by omega
                simp [hlt, hnle]
              · have hle : nb ≤ na := by omega
                simp [hlt, hle]
            rw [← hSubVal, Nat.cast_one]
            exact .binary (x := .field (1 : F)) (y := .field (if nb ≤ na then (1 : F) else 0)) .literal evGe rfl
          obtain ⟨w, evW, hbtvrW, hwnbW⟩ := eval_wrapBool_big_poly _ _ (fun _ _ => rfl) (fun _ _ => rfl) hbt hwb evLt hsem htok
          exact ⟨3, w, evW, hbtvrW, hwnbW⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))


namespace Internal

/-- Named domain predicate for base `UInt8` primitives (avoids dependent `match` generalization). -/
def baseW8PrimDom (cx : BigCx) (f : FunId) (wop : IxCC.Src.WordOp) (as : List Arg) : Prop :=
  match wop with
  | .ofNat => match as with | [.lit (.nat _)] => False | [_] => True | _ => False
  | .land | .lor | .xor => as.all (isSafeArgCoerceBigPub cx f · (.base .w8)) = true
  | _ => False


end Internal

namespace Internal

/-- Named domain predicate for `eval_baseNatPrimE_complete`. -/
def baseNatPrimDom (cx : BigCx) (f : FunId) (op : Prim) (as : List Arg) (target : Rep) : Prop :=
  match op with
  | .word .w8 .ofNat => target = .w8 ∧ baseW8PrimDom cx f .ofNat as
  | .word .w8 .land => target = .w8 ∧ baseW8PrimDom cx f .land as
  | .word .w8 .lor => target = .w8 ∧ baseW8PrimDom cx f .lor as
  | .word .w8 .xor => target = .w8 ∧ baseW8PrimDom cx f .xor as
  | .word .w8 .toNat => False
  | _ => bigOverflowFreePrim cx f op as (.base target) = true ∧ bigNoNarrowPrim cx f op as (.base target) = true


end Internal

/-- Part 4 of base `tPrimE` forward simulation: `.word .w8 {.ofNat, .land, .lor, .xor}`. -/
private theorem eval_baseNatPrimE_w8_fwd
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    {f : FunId} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {wop : IxCC.Src.WordOp} {as : List Arg} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgsCovered vm locals as) (hvmCore : BVarMapBigCore vm)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f vm)
    (hnoBigObj : ∀ a ∈ as, isBigArgPub vm a = false ∧ isObjArgPub vm a = false)
    (hprim : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) (.word .w8 wop) as .w8 st = .ok (e, st'))
    (hdem : DemandLe st'.demand bps.stFinal.base.demand)
    (heval : Fir.evalRhs P ρ (.prim (.word .w8 wop) as) = .ok v)
    (hov : baseW8PrimDom { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f wop as) :
    ∃ d w, EvalExprN world d [] locals (qualifyExprF F e) h w h ∧
      BTVR P cert plan (bigFast P cert) h (.base .w8) v w ∧ noObjBNVal w = true := by
  let cxB : TCx := { P, cert, feat := scanFeatures P, sched }
  have hTArgEW8 : ∀ {a : Arg} {n : Nat} {xa : Lower.Expr} {s0 s1 : TState},
      a ∈ as →
      isSafeArgCoerceBigPub { base := cxB, bigPlan := plan, fast := bigFast P cert } f a (.base .w8) = true →
      a.eval ρ = some (.lit (.nat n)) →
      TypedLower.tArgE cxB (bvmToTvmPub vm) a .w8 s0 = .ok (xa, s1) →
      s1 = s0 ∧ n < 256 ∧ EvalExprN world 0 [] locals (qualifyExprF F xa) h (.field (n : F)) h := by
    intro a n xa s0 s1 ha hsafe he harg
    have hbind : (TypedLower.tArgRaw cxB (bvmToTvmPub vm) a >>= fun p => TypedLower.coerceE cxB p.2 .w8 p.1) s0 = .ok (xa, s1) := by
      unfold TypedLower.tArgE at harg; cases a with | lit l => cases l <;> exact harg | var _ | erased => exact harg
    obtain ⟨⟨ea, ra⟩, sa, hraw, hco⟩ := TypedForward.tBind_ok_inv hbind
    obtain ⟨hnb, hno⟩ := hnoBigObj a ha
    have ⟨hsa, hfn, hnB, _, evA⟩ := eval_baseFieldNatRaw_fwd (world := world) henv (hcov a ha) hvmCore hnb hno he hraw
    subst sa
    obtain ⟨hrep, _⟩ := bigArgRepOfPub_of_tArgRaw henv (hcov a ha) hvmCore hvmMatch hnb hno he hraw
    have hsafeR : isSafeCoerceBig (.base ra) (.base .w8) = true := by
      unfold isSafeArgCoerceBigPub at hsafe
      dsimp only [cxB] at hsafe
      cases a with | lit l => cases l <;> simpa [hrep] using hsafe | var _ | erased => simpa [hrep] using hsafe
    have hraW8 : ra = .w8 ∨ (∃ b, ra = .nat b ∧ b ≤ 256) := by
      cases ra with
      | w8 => exact Or.inl rfl
      | nat b =>
        unfold isSafeCoerceBig at hsafeR
        have hne : (BigRep.base (.nat b) == BigRep.base .w8) = false := rfl
        simp only [hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsafeR
        exact Or.inr ⟨b, rfl, by
          by_cases hbl : b ≤ natLimit
          · simpa [Nat.min_eq_left hbl] using hsafeR
          · exfalso; rw [Nat.min_eq_right (Nat.le_of_not_le hbl)] at hsafeR; unfold natLimit at hsafeR; omega⟩
      | w16 => simp [isSafeCoerceBig] at hsafeR
      | irr | w32 | w64 | «enum» _ | data _ | obj => simp [Rep.isFieldNat] at hfn
    rcases hraW8 with rfl | ⟨b, rfl, hb⟩
    · unfold TypedLower.coerceE at hco
      simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact ⟨rfl, lt_of_lt_of_le hnB (Nat.min_le_left _ _), evA⟩
    · unfold TypedLower.coerceE at hco
      have hne : (Rep.nat b == Rep.w8) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hb, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      exact ⟨rfl, lt_of_lt_of_le (lt_of_lt_of_le hnB (Nat.min_le_left _ _)) (Nat.le_trans (Nat.min_le_left b natLimit) hb), evA⟩
  cases wop with
  | ofNat =>
    unfold baseW8PrimDom at hov; dsimp only at hov
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
    · exact False.elim hov
    · obtain ⟨va, heA, hpr⟩ := prim_eval1_inv heval
      obtain ⟨na, rfl, hsem⟩ := prim_natOp1_inv rfl hpr
      have hveq : v = .lit (.nat (na % 256)) := by
        simpa [Prim.sem, Lam.wordSem, Src.WordOp.arity, Src.WordOp.isDecision, Src.WordOp.eval,
          Src.Width.size, Src.Width.bits, Src.WordResult.val] using hsem
      subst hveq
      have hNotLitNat : ∀ n, a ≠ .lit (.nat n) := fun n hEq => by subst hEq; exact hov
      unfold TypedLower.tPrimE at hprim; dsimp only at hprim
      have hbind : (do
          let (ea, ra) ← TypedLower.tArgRaw cxB (bvmToTvmPub vm) a
          let xa ← TypedLower.coerceE cxB ra (.nat natLimit) ea
          if ra.isFieldNat && ra.fieldBound ≤ 256 then
            TypedLower.coerceE cxB .w8 .w8 xa
          else do
            (fun s => .ok ((), { s with demand := { s.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } }) : TLowerM Unit)
            TypedLower.coerceE cxB .w8 .w8 (.project (callE "divmod_256_56" [xa]) 1)) st = .ok (e, st') := by
        cases a with
        | lit l => cases l with | nat n => exact False.elim (hNotLitNat n rfl) | str _ => exact hprim
        | var _ | erased => exact hprim
      obtain ⟨⟨ea, ra⟩, s1, hrawA, hbind⟩ := TypedForward.tBind_ok_inv hbind
      obtain ⟨xa, s2, hcoA, hbind⟩ := TypedForward.tBind_ok_inv hbind
      obtain ⟨hnbA, hnoA⟩ := hnoBigObj a List.mem_cons_self
      obtain ⟨hs1, hfnA, hnaBnd, hna56, evA⟩ := eval_baseFieldNatRaw_fwd (st0 := st) henv (hcov a List.mem_cons_self) hvmCore hnbA hnoA heA hrawA
      subst s1
      obtain ⟨hxa, hs2⟩ := coerceE_fieldNat_to56_eq hfnA hcoA; subst xa; subst s2
      by_cases hu8 : (ra.isFieldNat && decide (ra.fieldBound ≤ 256)) = true
      · simp only [hu8, ↓reduceIte] at hbind
        unfold TypedLower.coerceE at hbind
        simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hbind
        obtain ⟨rfl, rfl⟩ := hbind
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8
        have hna256 : na < 256 := lt_of_lt_of_le (lt_of_lt_of_le hnaBnd (Nat.min_le_left _ _)) hu8.2
        exact ⟨0, .field ((na % 256 : Nat) : F), by simpa [Nat.mod_eq_of_lt hna256] using evA,
          .w8 (Nat.mod_lt na (by omega)), rfl⟩
      · simp only [hu8, Bool.false_eq_true, ↓reduceIte] at hbind
        obtain ⟨_, s3, hm3, hcoOut⟩ := TypedForward.tBind_ok_inv hbind
        obtain ⟨_, hs3⟩ := Prod.mk.inj (Except.ok.inj hm3); subst s3
        unfold TypedLower.coerceE at hcoOut
        simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcoOut
        obtain ⟨rfl, rfl⟩ := hcoOut
        have hneedDM : bps.stFinal.base.demand.needDivMod56 = true := hdem.needDivMod56 rfl
        have hbc := fw.byteCheck (bps.tier_ne_none_of_usesRangeCheck (by simp [hneedDM]))
        have hfn := evalFnN_divmod_256_56_mk fw.hints hbc (bps.providesDivMod256_56 fw hneedDM) hna56 h
        refine ⟨3, .field ((na % 256 : Nat) : F), ?_, .w8 (Nat.mod_lt na (by omega)), rfl⟩
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
        have hq : qualifyName "divmod_256_56" = qualified "divmod_256_56" := rfl
        rw [hq]
        exact .project (mkF_call' hfn (.cons (evA.mono (Nat.zero_le _)) .nil) (by omega)) (by simp [projectValue])
    · cases a with
      | lit l => cases l <;> exact False.elim hov
      | var _ | erased => exact False.elim hov
  | land | lor | xor =>
    unfold baseW8PrimDom at hov; dsimp only at hov
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
    · obtain ⟨va, vb, heA, heB, hpr⟩ := prim_eval2_inv heval
      obtain ⟨na, nb, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl hpr
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hov
      unfold TypedLower.tPrimE at hprim; dsimp only at hprim
      obtain ⟨xa, s1, hargA, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨xb, s2, hargB, hprim⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨_, s3, hm3, hcoOut⟩ := TypedForward.tBind_ok_inv hprim
      obtain ⟨hs1, hna256, evA⟩ := hTArgEW8 List.mem_cons_self hov.1 heA hargA
      subst s1
      obtain ⟨hs2, hnb256, evB⟩ := hTArgEW8 (List.mem_cons_of_mem _ List.mem_cons_self) hov.2 heB hargB
      subst s2
      have hs3 := tMark_ok_inv hm3 (fun _ _ => rfl); subst s3
      unfold TypedLower.coerceE at hcoOut
      simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcoOut
      obtain ⟨rfl, rfl⟩ := hcoOut
      have hneedU64 : bps.stFinal.base.demand.needU64Bitwise = true := hdem.needU64Bitwise rfl
      have hu := fw.u8u64 (bps.tier_eq_u64_of_needU64 hneedU64)
      simp only [Prim.sem, Lam.wordSem, Src.WordOp.arity, Src.WordOp.isDecision, Src.WordOp.eval,
        Src.Width.size, Src.Width.bits, Src.WordResult.val,
        show (2 != 2 || false) = false by decide, Bool.false_eq_true, ↓reduceIte,
        show (2 ^ 8 : Nat) = 256 from rfl,
        decide_eq_true hna256, decide_eq_true hnb256, Bool.and_self] at hsem
      first
      | (have hres : na &&& nb < 256 := Nat.and_lt_two_pow na (n := 8) hnb256
         have hveq : v = .lit (.nat (Nat.land na nb)) := by simpa [Nat.mod_eq_of_lt hres] using hsem
         subst hveq
         refine ⟨3, .field ((Nat.land na nb : Nat) : F), ?_, .w8 hres, rfl⟩
         simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
         have hq1 : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
         have hq2 : qualifyName "UInt8::raw_and" = "UInt8::raw_and" := rfl
         rw [hq1, hq2]
         exact mkF_call' (hu.u8_to_field_mk (Nat.land na nb) h)
           (.cons (mkF_call' (hu.u8_raw_and_mk na nb h hna256 hnb256)
             (.cons (evA.mono (Nat.zero_le _)) (.cons (evB.mono (Nat.zero_le _)) .nil)) (by omega)) .nil) (by omega))
      | (have hres : na ||| nb < 256 := Nat.or_lt_two_pow (n := 8) hna256 hnb256
         have hveq : v = .lit (.nat (Nat.lor na nb)) := by simpa [Nat.mod_eq_of_lt hres] using hsem
         subst hveq
         refine ⟨3, .field ((Nat.lor na nb : Nat) : F), ?_, .w8 hres, rfl⟩
         simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
         have hq1 : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
         have hq2 : qualifyName "UInt8::raw_or" = "UInt8::raw_or" := rfl
         rw [hq1, hq2]
         exact mkF_call' (hu.u8_to_field_mk (Nat.lor na nb) h)
           (.cons (mkF_call' (hu.u8_raw_or_mk na nb h hna256 hnb256)
             (.cons (evA.mono (Nat.zero_le _)) (.cons (evB.mono (Nat.zero_le _)) .nil)) (by omega)) .nil) (by omega))
      | (have hres : na ^^^ nb < 256 := Nat.xor_lt_two_pow (n := 8) hna256 hnb256
         have hveq : v = .lit (.nat (Nat.xor na nb)) := by simpa [Nat.mod_eq_of_lt hres] using hsem
         subst hveq
         refine ⟨3, .field ((Nat.xor na nb : Nat) : F), ?_, .w8 hres, rfl⟩
         simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
         have hq1 : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
         have hq2 : qualifyName "UInt8::raw_xor" = "UInt8::raw_xor" := rfl
         rw [hq1, hq2]
         exact mkF_call' (hu.u8_to_field_mk (Nat.xor na nb) h)
           (.cons (mkF_call' (hu.u8_raw_xor_mk na nb h hna256 hnb256)
             (.cons (evA.mono (Nat.zero_le _)) (.cons (evB.mono (Nat.zero_le _)) .nil)) (by omega)) .nil) (by omega))
    · unfold TypedLower.tPrimE at hprim; dsimp only at hprim; exact False.elim (tLift_err_elim hprim (fun _ _ => rfl))
  | add | sub | mul | div | mod | shiftLeft | shiftRight | complement | neg
  | decEq | decLt | decLe | toNat | convert _ | clz64 | mulWideLo | mulWideHi
  | divWideQ | divWideR | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    exact False.elim hov


namespace Internal

/-- **Forward Simulation of Base `TypedLower.tPrimE` inside `BigNatForwardWorld`**:
clean dispatcher combining arithmetic, comparison, and `UInt8` base primitives. -/
theorem eval_baseNatPrimE_complete (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    {f : FunId} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {op : Prim} {as : List Arg} {target : Rep} {v : Fir.Val}
    {e : Lower.Expr} {st st' : TState}
    (hfreshVm : TypedForward.NamesBelow (vm.map fun p => p.2.1) st.nextLocal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgsCovered vm locals as)
    (hvmCore : BVarMapBigCore vm)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f vm)
    (htCore : isNatCoreRep target = true)
    (hallow : bigAllowedPrim op = true)
    (hnoBigObj : ∀ a ∈ as, isBigArgPub vm a = false ∧ isObjArgPub vm a = false)
    (hprim : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) op as target st = .ok (e, st'))
    (hdem : DemandLe st'.demand bps.stFinal.base.demand)
    (heval : Fir.evalRhs P ρ (.prim op as) = .ok v)
    (hov : baseNatPrimDom { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f op as target)
    (htok : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat (.base target) v) :
    DemandLe st.demand st'.demand ∧
    ∃ d w, EvalExprN world d [] locals (qualifyExprF F e) h w h ∧
      BTVR P cert plan (bigFast P cert) h (.base target) v w ∧
      noObjBNVal w = true := by
  refine ⟨(TypedBackward.tPrimE_spec hprim).1.demand, ?_⟩
  cases op with
  | natPred => exact eval_baseNatPrimE_arith1_fwd fc fw bps hfreshVm henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov.1 hov.2 (Or.inl rfl)
  | natAdd => exact eval_baseNatPrimE_arith1_fwd fc fw bps hfreshVm henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov.1 hov.2 (Or.inr (Or.inl rfl))
  | natSub => exact eval_baseNatPrimE_arith1_fwd fc fw bps hfreshVm henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov.1 hov.2 (Or.inr (Or.inr (Or.inl rfl)))
  | natMul => exact eval_baseNatPrimE_arith1_fwd fc fw bps hfreshVm henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov.1 hov.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | natDiv => exact eval_baseNatPrimE_arith1_fwd fc fw bps hfreshVm henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov.1 hov.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | natMod => exact eval_baseNatPrimE_arith1_fwd fc fw bps hfreshVm henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov.1 hov.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  | natPow => exact eval_baseNatPrimE_arith2_fwd fc fw bps henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov.1 hov.2 (Or.inl rfl)
  | natGcd => exact eval_baseNatPrimE_arith2_fwd fc fw bps henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov.1 hov.2 (Or.inr (Or.inl rfl))
  | natShl => exact eval_baseNatPrimE_arith2_fwd fc fw bps henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov.1 hov.2 (Or.inr (Or.inr (Or.inl rfl)))
  | natShr => exact eval_baseNatPrimE_arith2_fwd fc fw bps henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov.1 hov.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | natLand => exact eval_baseNatPrimE_arith2_fwd fc fw bps henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov.1 hov.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | natLor => exact eval_baseNatPrimE_arith2_fwd fc fw bps henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov.1 hov.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | natXor => exact eval_baseNatPrimE_arith2_fwd fc fw bps henv hcov hvmCore hvmMatch htCore hnoBigObj hprim hdem heval hov.1 hov.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  | natBeq => exact eval_baseNatPrimE_cmp_fwd fc fw bps henv hcov hvmCore hnoBigObj hprim hdem heval hov.1 htok (Or.inl rfl)
  | natBle => exact eval_baseNatPrimE_cmp_fwd fc fw bps henv hcov hvmCore hnoBigObj hprim hdem heval hov.1 htok (Or.inr (Or.inl rfl))
  | natBlt => exact eval_baseNatPrimE_cmp_fwd fc fw bps henv hcov hvmCore hnoBigObj hprim hdem heval hov.1 htok (Or.inr (Or.inr rfl))
  | word w wop =>
    cases w with
    | w16 | w32 | w64 => simp [bigAllowedPrim] at hallow
    | w8 =>
      cases wop with
      | ofNat =>
        obtain ⟨rfl, hAs⟩ := hov
        exact eval_baseNatPrimE_w8_fwd fw bps henv hcov hvmCore hvmMatch hnoBigObj hprim hdem heval hAs
      | land | lor | xor =>
        obtain ⟨rfl, hSafe⟩ := hov
        exact eval_baseNatPrimE_w8_fwd fw bps henv hcov hvmCore hvmMatch hnoBigObj hprim hdem heval hSafe
      | toNat => exact False.elim hov
      | add | sub | mul | div | mod | shiftLeft | shiftRight | complement | neg
      | decEq | decLt | decLe | convert _ | clz64 | mulWideLo | mulWideHi
      | divWideQ | divWideR | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
        simp [bigAllowedPrim] at hallow
  | arr _ => simp [bigAllowedPrim] at hallow


end Internal

end


end IxCC.AiurBackend.BigNatForward
