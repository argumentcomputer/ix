import IxCCAiur.BigNatWholeState
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false
set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatWholeProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId Var JoinId Arg Rhs Code Alt CtorInfo Env
  evalRhs evalArgs primResult natArgs)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes Checked ValOk ValsOk EnvOk)
open IxCC.AiurBackend.Lower
  (natLimit objName objQName bytesName bytesQName objTy
   funName entryName jpFunName localName entryParamName ctorNameOf natDigits
   allDistinct objCtorNames qualified qualifyName qualifyPat qualifyPatF
   qualifyExpr qualifyExprF qualifyTy isPlainExpr isPlainList isPlainArms
   mk natE erasedE strE wordE pN pC callE vE litE letE seqE matchE addE subE
   ctorEntry? ctorEntry?_sound allDistinct_iff_nodup AllLocalLt
   localName_inj entryParamName_inj firstPerKey)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets (FieldCompatible isU64Val U64Contracts WorldHasFn)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
  (TCx Demand TState TLowerM TVarMap OffMap LoadedMap LoweredProgram
   lookupLoaded codeProjectsVar mulE
   dataToObjFnName objToDataFnName skipObjNatArm demandedHelpers
   checkU8Fn checkU16Fn checkU24Fn checkU56Fn
   subBorrow56Fn subBorrowU8Fn subBorrowU16Fn subBorrowU32Fn subBorrowFnName
   split32_24Fn mul56Fn divmod56Fn divmodU8Fn divmod256_56Fn divmodSmall56Fn
   pow56LoopFn pow56Fn gcd56Fn shl56Fn shr56Fn ptrEqWrapperBody)
open IxCC.AiurBackend.TypedWorld (U32LibraryContracts isU32Word checkTypedWorld)
open IxCC.AiurBackend.TypedGadgets
  (FieldCompatible64 fieldBound64 fieldCompatible64_goldilocks ByteCheckSpec isU32Val
   eval_check_u8 eval_check_u16 eval_check_u56 eval_sub_borrow_56
   eval_sub_borrow_u8 eval_sub_borrow_u16 eval_sub_borrow_u32 eval_split_32_24 eval_mul_56
   eval_divmod_56 eval_divmod_u8 eval_divmod_256_56 eval_divmod_small_56
   eval_pow_56 eval_gcd_56 eval_shl_56 eval_shr_56)
open IxCC.AiurBackend.Backward
  (BytesRep VR VRs EvalExprN EvalArgsN EvalFnN
   evalFnN_plain_inv evalExprN_literal_inv evalExprN_var_inv
   evalExprN_let_bind_inv evalExprN_let_wildcard_inv evalExprN_call_inv
   evalExprN_construct_inv evalExprN_store_inv evalExprN_load_inv
   evalExprN_ptrEq_inv evalExprN_binary_inv evalArgsN_append_inv
   eval_bytesE firstPerKey_nil_find?)
open IxCC.AiurBackend.TypedBackward
  (TVR TVRDataFields TVRs DemandLe TStateLe TCodeStateLe
   TypedLoweredWorld typedLoweredWorld_of_check_all
   qualifyName_enumName qualifyName_dataName qualifyName_slowFunName
   isPeepholeU32Name isSimplePat isSimplePatList isCleanNoU32 isCleanNoU32List isCleanNoU32Arms
   isSimplePatList_iff isCleanNoU32List_iff isCleanNoU32Arms_iff isCleanNoU32List_map_vE
   isCleanNoU32_ptrEqWrapperBody isPeepholeU32Name_subBorrowFnName
   isPlainExpr_of_isCleanNoU32  
   evalExprN_of_rewriteExpr_clean evalExprN_localsAgree evalArgsN_localsAgree
   evalExprN_assert01_elim evalExprN_tuple0_inv evalExprN_project_inv
   evalExprN_call1_inv evalExprN_call2_inv evalExprN_match_inv
   evalExprN_match_lit_wild_inv evalExprN_constSubMatch evalExprN_constCmpExpr 
   isTrapExpr evalExprN_of_isTrapExpr
   heapValueEq_field_inv heapValueEq_tuple_inv heapValueEq_construct_inv heapValueEq_ptr_inv
   isU32Val_heapValueEq_unique isU64Val_heapValueEq_unique
   dummyEnc isNatCoreRep exportParamsOk paramsNodup natPinsDistinct noWordPrims
   datasNatCoreReps natCoreRepsOk coreProgram natCoreProgram natCoreProgram_coreProgram
   funList_mem_of_fun? ClockBound
   valOk_nat_bound valOk_w8_bound valOk_w16_bound valOk_irr_inv
   valOk_enum_inv valOk_data_inv valOk_fieldNat_bound
   NzRel OffsRel CapAgree evalCapArgs_of_capAgree
      lookupLoaded_eq_some
   CoerceTargetOk coerceE_spec tArgRaw_spec tArgE_spec tPrimE_spec
    )
open IxCC.AiurBackend.KernelPrimSpec
  (LRep RepLimbs RepLimbsC limbsVal limbsVal_nil limbsVal_cons
   repLimbs_mono repLimbsC_mono repU64_iff_isU64Val
   KernelPrimContracts checkKernelPrimWorld)
open IxCC.AiurBackend.KernelPrimLink
  (usesKernelPrimLibrary checkKernelPrimLinkedWorld checkKernelPrimLinkedWorld_sound)
open IxCC.AiurBackend.BigNatLower
open IxCC.AiurBackend.BigNatProof
  (RepLimbs_heapValueEq_inj RepLimbsC_heapValueEq_inj
   evalExprN_bigNatLit_sound preloadBigProj?_some)
open IxCC.AiurBackend.PtrEqReflect (PtrEqCand PtrEqWrapSpec slowFunName)

open private objCtorNames_idx_inj from IxCCAiur.BigNatWholeCore

/-! ## Section 4: Operational Soundness of `Obj ↔ BigNat/Scalar` Helpers & `bigDataCoerce` -/

section BigHelpers

/-! ### Plainness & `EvalExpr` Inversion Helpers for `Obj` and Tuple-3 Matching -/

private theorem isPlainExpr_klimbsSingleToObj : isPlainExpr klimbsSingleToObjFn.body = true := rfl
private theorem isPlainExpr_klimbsToObj : isPlainExpr klimbsToObjFn.body = true := rfl
private theorem isPlainExpr_objToKlimbs : isPlainExpr objToKlimbsFn.body = true := rfl
private theorem isPlainExpr_objToField : isPlainExpr objToFieldFn.body = true := rfl
private theorem isPlainExpr_objNatBeq : isPlainExpr objNatBeqFn.body = true := rfl
private theorem isPlainExpr_objNatBle : isPlainExpr objNatBleFn.body = true := rfl
private theorem isPlainExpr_objNatBlt : isPlainExpr objNatBltFn.body = true := rfl
private theorem isPlainExpr_objNatPred : isPlainExpr objNatPredFn.body = true := rfl
private theorem isPlainExpr_objAddNN : isPlainExpr objAddNNFn.body = true := by decide
private theorem isPlainExpr_objNatAdd : isPlainExpr objNatAddFn.body = true := rfl
private theorem isPlainExpr_objNatSub : isPlainExpr objNatSubFn.body = true := rfl
private theorem isPlainExpr_objMulU32 : isPlainExpr objMulU32Fn.body = true := by decide
private theorem isPlainExpr_objMulNN : isPlainExpr objMulNNFn.body = true := rfl
private theorem isPlainExpr_objNatMul : isPlainExpr objNatMulFn.body = true := rfl
private theorem isPlainExpr_objDivNN : isPlainExpr objDivNNFn.body = true := rfl
private theorem isPlainExpr_objNatDiv : isPlainExpr objNatDivFn.body = true := rfl
private theorem isPlainExpr_objModNN : isPlainExpr objModNNFn.body = true := rfl
private theorem isPlainExpr_objNatMod : isPlainExpr objNatModFn.body = true := rfl
private theorem isPlainExpr_objNatGcd : isPlainExpr objNatGcdFn.body = true := rfl
private theorem isPlainExpr_objNatBit (nm u64Op kpOp : String) :
    isPlainExpr (objNatBitFn nm u64Op kpOp).body = true := rfl
private theorem isPlainExpr_objNatShr : isPlainExpr objNatShrFn.body = true := rfl
private theorem isPlainExpr_objLowU8 : isPlainExpr objLowU8Fn.body = true := rfl
private theorem isPlainExpr_objLowU16 : isPlainExpr objLowU16Fn.body = true := rfl

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalExpr_var_eq_b {world : World F} {types : Types} {locals : Environment F Nat}
    {name : String} {v r : SourceValue F} {h h' : Heap F}
    (hl : locals.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world types locals (.var name) h r h') : r = v ∧ h' = h := by
  obtain ⟨hl', rfl⟩ := Gadgets.evalExpr_var_inv ev
  rw [hl, Option.some.injEq, Prod.mk.injEq] at hl'
  exact ⟨hl'.2.symm, rfl⟩

private theorem evalExpr_qVar_eq_b {world : World F} {types : Types} {locals : Environment F Nat}
    {name : String} {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr world types locals (qualifyExprF F (vE name)) h r h')
    (hl : locals.find? (·.1 == name) = some (name, v)) : r = v ∧ h' = h := by
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
  exact evalExpr_var_eq_b hl ev

private theorem evalExpr_project_inv_b {world : World F} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {i : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.project e i) h r h') :
    ∃ vs, EvalExpr world types locals e h (.tuple vs) h' ∧ vs[i]? = some r := by
  cases ev with
  | project he hget =>
    rename_i v
    cases v with
    | tuple vs =>
      simp only [projectValue] at hget
      cases hg : vs[i]? with
      | none => simp [hg] at hget
      | some x =>
        rw [hg] at hget; simp only [pure, Except.pure, Except.ok.injEq] at hget
        subst hget; exact ⟨vs, he, hg⟩
    | field _ | construct _ _ _ | ptr _ _ => simp [projectValue] at hget

private theorem evalExpr_match_inv_b {world : World F} {locals : Environment F Nat}
    {scrut : Aiur.Generic.Expr F} {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.matchValue scrut arms) h r h') :
    ∃ v hm bs body,
      EvalExpr world [] locals scrut h v hm ∧
      SourceSemantics.selectArm world [] hm v arms = .ok (some (bs, body)) ∧
      EvalExpr world [] (bs ++ locals) body hm r h' := by
  cases ev with | matchValue evS hsel evB => exact ⟨_, _, _, _, evS, hsel, evB⟩

private theorem evalExpr_let_tuple3_inv_b {world : World F} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.letValue (.tuple [.bind x0, .bind x1, .bind x2]) e b) h r h') :
    ∃ v0 v1 v2 hm,
      EvalExpr world types locals e h (.tuple [v0, v1, v2]) hm ∧
      EvalExpr world types ([(x0, v0), (x1, v1), (x2, v2)] ++ locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm; exact ⟨v0, v1, v2, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExpr_let_tuple3_bw_inv_b {world : World F} {types : Types}
    {locals : Environment F Nat} {x0 : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.letValue (.tuple [.bind x0, .wildcard, .wildcard]) e b) h r h') :
    ∃ v0 v1 v2 hm,
      EvalExpr world types locals e h (.tuple [v0, v1, v2]) hm ∧
      EvalExpr world types ((x0, v0) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm; exact ⟨v0, v1, v2, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

omit [Field F] [DecidableEq F] in
private theorem constructorName_objQName :
    constructorName [] (.named objQName []) = objQName := by
  simp [constructorName, Ty.toCore, Instance.symbol]

omit [Field F] in
private theorem matchPattern_obj_bind1 {world : World F} {h : Heap F}
    {c1 c2 x : String} {w : SourceValue F} :
    world.matchPattern [] h (.construct (.named objQName []) c1 [.bind x]) (.construct objQName c2 [w]) =
      .ok (if c2 = c1 then some [(x, w)] else none) := by
  have hcn := constructorName_objQName
  by_cases heq : c2 = c1
  · subst heq
    simp [World.matchPattern, matchPatternWith, matchListWith, hcn]
  · have hne : (c2 != c1) = true := bne_iff_ne.mpr heq
    simp [World.matchPattern, matchPatternWith, hcn, hne, heq]

omit [Field F] in
private theorem matchPattern_obj_nil {world : World F} {h : Heap F}
    {c1 c2 : String} :
    world.matchPattern [] h (.construct (.named objQName []) c1 []) (.construct objQName c2 []) =
      .ok (if c2 = c1 then some [] else none) := by
  have hcn := constructorName_objQName
  by_cases heq : c2 = c1
  · subst heq
    simp [World.matchPattern, matchPatternWith, matchListWith, hcn]
  · have hne : (c2 != c1) = true := bne_iff_ne.mpr heq
    simp [World.matchPattern, matchPatternWith, hcn, hne, heq]

omit [Field F] in
private theorem selectArm_obj_bind1_ne {world : World F} {h : Heap F}
    {c1 c2 x : String} {w : SourceValue F} {b : Aiur.Generic.Expr F}
    {rest : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)} (hne : c2 ≠ c1) :
    SourceSemantics.selectArm world [] h (.construct objQName c2 [w])
      ((.construct (.named objQName []) c1 [.bind x], b) :: rest) =
    SourceSemantics.selectArm world [] h (.construct objQName c2 [w]) rest := by
  simp only [SourceSemantics.selectArm, matchPattern_obj_bind1, hne, ↓reduceIte, bind, Except.bind]

omit [Field F] in
private theorem selectArm_nil_ne_some {world : World F} {h : Heap F} {w : SourceValue F}
    {res : Environment F Nat × Aiur.Generic.Expr F}
    (hs : SourceSemantics.selectArm world [] h w [] = .ok (some res)) : False := by
  simp [SourceSemantics.selectArm, pure, Except.pure] at hs

/-- Invert `match scrut { Obj::N(x) => eN | Obj::BN(p) => eBN }` on a `BVR`-related value. -/
private theorem evalExpr_match_N_BN_inv {P : Program} {world : World F}
    {locals : Environment F Nat} {scrut eN eBN : Lower.Expr} {xN xBN : String}
    {v : Fir.Val} {w r : SourceValue F} {h h' : Heap F}
    (hbvr : BVR P objQName bytesQName h v w)
    (ev : EvalExpr world [] locals
      (qualifyExprF F (matchE scrut [(pN (.bind xN), eN), (pC "BN" [.bind xBN], eBN)])) h r h')
    (hS : ∀ w0 hm, EvalExpr world [] locals (qualifyExprF F scrut) h w0 hm → w0 = w ∧ hm = h) :
    (∃ n : Nat, n < natLimit ∧ v = .lit (.nat n) ∧ w = .construct objQName "N" [.field (n : F)] ∧
      EvalExpr world [] ((xN, .field (n : F)) :: locals) (qualifyExprF F eN) h r h') ∨
    (∃ n : Nat, ∃ p : SourceValue F, v = .lit (.nat n) ∧ RepLimbs h n p ∧
      w = .construct objQName "BN" [p] ∧
      EvalExpr world [] ((xBN, p) :: locals) (qualifyExprF F eBN) h r h') := by
  simp only [matchE, pN, pC, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  obtain ⟨w0, hm, bs, body, evS, hsel, evB⟩ := evalExpr_match_inv_b ev
  obtain ⟨rfl, rfl⟩ := hS w0 hm evS
  have hqObj : qualifyName objName = objQName := rfl
  have hcn := constructorName_objQName
  cases hbvr with
  | @nat n hn =>
    simp [hqObj, SourceSemantics.selectArm, matchPattern_obj_bind1] at hsel
    obtain ⟨rfl, rfl⟩ := hsel
    exact Or.inl ⟨n, hn, rfl, rfl, evB⟩
  | @natBig n p hp =>
    simp [hqObj, SourceSemantics.selectArm, matchPattern_obj_bind1] at hsel
    obtain ⟨rfl, rfl⟩ := hsel
    exact Or.inr ⟨n, p, rfl, hp, rfl, evB⟩
  | erased =>
    simp [hqObj, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
  | str _ =>
    rw [hqObj, selectArm_obj_bind1_ne (by decide), selectArm_obj_bind1_ne (by decide)] at hsel
    exact False.elim (selectArm_nil_ne_some hsel)
  | @ctor c idx entry fs ps _ _ _ _ =>
    have h1 : (ctorNameOf idx c.key != "N") = true := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx c.key)
    have h2 : (ctorNameOf idx c.key != "BN") = true := bne_iff_ne.mpr (ctorNameOf_ne_BN idx c.key)
    simp [hqObj, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn, h1, h2] at hsel

/-- Invert `match scrut { Obj::BN(p) => eBN | Obj::N(x) => eN }` on a `BVR`-related value. -/
private theorem evalExpr_match_BN_N_inv {P : Program} {world : World F}
    {locals : Environment F Nat} {scrut eBN eN : Lower.Expr} {xBN xN : String}
    {v : Fir.Val} {w r : SourceValue F} {h h' : Heap F}
    (hbvr : BVR P objQName bytesQName h v w)
    (ev : EvalExpr world [] locals
      (qualifyExprF F (matchE scrut [(pC "BN" [.bind xBN], eBN), (pN (.bind xN), eN)])) h r h')
    (hS : ∀ w0 hm, EvalExpr world [] locals (qualifyExprF F scrut) h w0 hm → w0 = w ∧ hm = h) :
    (∃ n : Nat, ∃ p : SourceValue F, v = .lit (.nat n) ∧ RepLimbs h n p ∧
      w = .construct objQName "BN" [p] ∧
      EvalExpr world [] ((xBN, p) :: locals) (qualifyExprF F eBN) h r h') ∨
    (∃ n : Nat, n < natLimit ∧ v = .lit (.nat n) ∧ w = .construct objQName "N" [.field (n : F)] ∧
      EvalExpr world [] ((xN, .field (n : F)) :: locals) (qualifyExprF F eN) h r h') := by
  simp only [matchE, pN, pC, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  obtain ⟨w0, hm, bs, body, evS, hsel, evB⟩ := evalExpr_match_inv_b ev
  obtain ⟨rfl, rfl⟩ := hS w0 hm evS
  have hqObj : qualifyName objName = objQName := rfl
  have hcn := constructorName_objQName
  cases hbvr with
  | @natBig n p hp =>
    simp [hqObj, SourceSemantics.selectArm, matchPattern_obj_bind1] at hsel
    obtain ⟨rfl, rfl⟩ := hsel
    exact Or.inl ⟨n, p, rfl, hp, rfl, evB⟩
  | @nat n hn =>
    simp [hqObj, SourceSemantics.selectArm, matchPattern_obj_bind1] at hsel
    obtain ⟨rfl, rfl⟩ := hsel
    exact Or.inr ⟨n, hn, rfl, rfl, evB⟩
  | erased =>
    simp [hqObj, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
  | str _ =>
    rw [hqObj, selectArm_obj_bind1_ne (by decide), selectArm_obj_bind1_ne (by decide)] at hsel
    exact False.elim (selectArm_nil_ne_some hsel)
  | @ctor c idx entry fs ps _ _ _ _ =>
    have h1 : (ctorNameOf idx c.key != "BN") = true := bne_iff_ne.mpr (ctorNameOf_ne_BN idx c.key)
    have h2 : (ctorNameOf idx c.key != "N") = true := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx c.key)
    simp [hqObj, SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn, h1, h2] at hsel

/-! ### `qualifyExprF`-preserving Inversion Helpers -/

private theorem evalExpr_qMatch_lit_wild_inv {world : World F} {locals : Environment F Nat}
    {scrut e0 e1 : Lower.Expr} {c : Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (matchE scrut [(.literal c, e0), (.wildcard, e1)])) h r h') :
    ∃ v hm,
      EvalExpr world [] locals (qualifyExprF F scrut) h v hm ∧
      ((v = .field (c : F) ∧ EvalExpr world [] locals (qualifyExprF F e0) hm r h') ∨
       (v ≠ .field (c : F) ∧ EvalExpr world [] locals (qualifyExprF F e1) hm r h')) := by
  simp only [matchE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  exact TypedGadgets.evalExpr_match_lit_wild_inv ev

private theorem evalExpr_qMatch_lit2_wild_inv {world : World F} {locals : Environment F Nat}
    {scrut e0 e1 e2 : Lower.Expr} {c0 c1 : Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (matchE scrut [(.literal c0, e0), (.literal c1, e1), (.wildcard, e2)])) h r h') :
    ∃ v hm,
      EvalExpr world [] locals (qualifyExprF F scrut) h v hm ∧
      ((v = .field (c0 : F) ∧ EvalExpr world [] locals (qualifyExprF F e0) hm r h') ∨
       (v ≠ .field (c0 : F) ∧ v = .field (c1 : F) ∧ EvalExpr world [] locals (qualifyExprF F e1) hm r h') ∨
       (v ≠ .field (c0 : F) ∧ v ≠ .field (c1 : F) ∧ EvalExpr world [] locals (qualifyExprF F e2) hm r h')) := by
  simp only [matchE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  cases ev with
  | matchValue evs hsel hbr =>
    rename_i v hm bindings body
    cases v with
    | field x =>
      by_cases hx0 : x = (c0 : F)
      · subst hx0
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
          Aiur.Pattern.bindings] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨.field (c0 : F), hm, evs, Or.inl ⟨rfl, hbr⟩⟩
      · have h0x : (c0 : F) ≠ x := Ne.symm hx0
        by_cases hx1 : x = (c1 : F)
        · subst hx1
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            Aiur.Pattern.bindings, h0x] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          exact ⟨.field (c1 : F), hm, evs, Or.inr (Or.inl ⟨fun h => hx0 (Value.field.inj h), rfl, hbr⟩)⟩
        · have h1x : (c1 : F) ≠ x := Ne.symm hx1
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            Aiur.Pattern.bindings, h0x, h1x] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          exact ⟨.field x, hm, evs,
            Or.inr (Or.inr ⟨fun h => hx0 (Value.field.inj h), fun h => hx1 (Value.field.inj h), hbr⟩)⟩
    | tuple _ | ptr _ _ | construct _ _ _ =>
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
        Aiur.Pattern.bindings] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact ⟨_, hm, evs, Or.inr (Or.inr ⟨by simp, by simp, hbr⟩)⟩

private theorem evalExpr_qLet_bind_inv {world : World F} {locals : Environment F Nat}
    {x : String} {e b : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (letE x e b)) h r h') :
    ∃ v hm,
      EvalExpr world [] locals (qualifyExprF F e) h v hm ∧
      EvalExpr world [] ((x, v) :: locals) (qualifyExprF F b) hm r h' := by
  simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map] at ev
  exact Gadgets.evalExpr_let_bind_inv ev

private theorem evalExpr_qLet_wildcard_inv {world : World F} {locals : Environment F Nat}
    {e b : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (seqE e b)) h r h') :
    ∃ v hm,
      EvalExpr world [] locals (qualifyExprF F e) h v hm ∧
      EvalExpr world [] locals (qualifyExprF F b) hm r h' := by
  simp only [seqE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map] at ev
  exact Gadgets.evalExpr_let_wildcard_inv ev

private theorem evalExpr_qLet_tuple2_inv {world : World F} {locals : Environment F Nat}
    {x y : String} {e b : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (.letValue (.tuple [.bind x, .bind y]) e b)) h r h') :
    ∃ vx vy hm,
      EvalExpr world [] locals (qualifyExprF F e) h (.tuple [vx, vy]) hm ∧
      EvalExpr world [] ((x, vx) :: (y, vy) :: locals) (qualifyExprF F b) hm r h' := by
  simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  exact Gadgets.evalExpr_let_tuple2_inv ev

private theorem evalExpr_qLet_tuple3_inv {world : World F} {locals : Environment F Nat}
    {x0 x1 x2 : String} {e b : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (.letValue (.tuple [.bind x0, .bind x1, .bind x2]) e b)) h r h') :
    ∃ v0 v1 v2 hm,
      EvalExpr world [] locals (qualifyExprF F e) h (.tuple [v0, v1, v2]) hm ∧
      EvalExpr world [] ([(x0, v0), (x1, v1), (x2, v2)] ++ locals) (qualifyExprF F b) hm r h' := by
  simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  exact evalExpr_let_tuple3_inv_b ev

private theorem evalExpr_qLet_tuple3_bw_inv {world : World F} {locals : Environment F Nat}
    {x0 : String} {e b : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (.letValue (.tuple [.bind x0, .wildcard, .wildcard]) e b)) h r h') :
    ∃ v0 v1 v2 hm,
      EvalExpr world [] locals (qualifyExprF F e) h (.tuple [v0, v1, v2]) hm ∧
      EvalExpr world [] ((x0, v0) :: locals) (qualifyExprF F b) hm r h' := by
  simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  exact evalExpr_let_tuple3_bw_inv_b ev

private theorem evalExpr_qLet_array8_inv {world : World F} {locals : Environment F Nat}
    {h0 h1 h2 h3 h4 h5 h6 h7 : String} {e b : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (.letValue (.array [.bind h0, .bind h1, .bind h2, .bind h3,
                                          .bind h4, .bind h5, .bind h6, .bind h7]) e b)) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 hm,
      EvalExpr world [] locals (qualifyExprF F e) h (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) hm ∧
      EvalExpr world []
        ([(h0, v0), (h1, v1), (h2, v2), (h3, v3), (h4, v4), (h5, v5), (h6, v6), (h7, v7)] ++ locals)
        (qualifyExprF F b) hm r h' := by
  simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  exact Gadgets.evalExpr_let_array8_inv ev

private theorem evalExpr_qCall1_array8_vars_inv {world : World F} {locals : Environment F Nat}
    {fnName h0 h1 h2 h3 h4 h5 h6 h7 : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE fnName [.array [vE h0, vE h1, vE h2, vE h3, vE h4, vE h5, vE h6, vE h7]])) h r h') :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8,
      EvalExpr world [] locals (.var h0) h w0 hm1 ∧
      EvalExpr world [] locals (.var h1) hm1 w1 hm2 ∧
      EvalExpr world [] locals (.var h2) hm2 w2 hm3 ∧
      EvalExpr world [] locals (.var h3) hm3 w3 hm4 ∧
      EvalExpr world [] locals (.var h4) hm4 w4 hm5 ∧
      EvalExpr world [] locals (.var h5) hm5 w5 hm6 ∧
      EvalExpr world [] locals (.var h6) hm6 w6 hm7 ∧
      EvalExpr world [] locals (.var h7) hm7 w7 hm8 ∧
      EvalFn world (qualifyName fnName) [.tuple [w0, w1, w2, w3, w4, w5, w6, w7]] hm8 r h' := by
  simp only [callE, vE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨va8, hm8, evA8, cal⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hm1, hm2, hm3, hm4, hm5, hm6, hm7,
    ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, rfl⟩ := Gadgets.evalExpr_array8_inv evA8
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8,
    ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, cal⟩

private theorem s_h_eq :
    (fun i : Nat => s!"h{i}") 0 = "h0" ∧ (fun i : Nat => s!"h{i}") 1 = "h1" ∧
    (fun i : Nat => s!"h{i}") 2 = "h2" ∧ (fun i : Nat => s!"h{i}") 3 = "h3" ∧
    (fun i : Nat => s!"h{i}") 4 = "h4" ∧ (fun i : Nat => s!"h{i}") 5 = "h5" ∧
    (fun i : Nat => s!"h{i}") 6 = "h6" ∧ (fun i : Nat => s!"h{i}") 7 = "h7" := by decide

private theorem evalExpr_qAssertEq_inv {world : World F} {locals : Environment F Nat}
    {a : Aiur.Assertion} {lhs rhs : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (.builtin (.assertEq a) [lhs, rhs])) h r h') :
    ∃ vl vr hm,
      EvalExpr world [] locals (qualifyExprF F lhs) h vl hm ∧
      EvalExpr world [] locals (qualifyExprF F rhs) hm vr h' ∧
      vl = vr ∧ r = .tuple [] := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
  exact Gadgets.evalExpr_assertEq_inv ev

/-! ### `klimbs_single_to_obj`, `klimbs_to_obj`, `obj_to_klimbs`, and `obj_to_field` -/

theorem eval_klimbsSingleToObj {P : Program} {world : World F}
    (kp : KernelPrimContracts world)
    (hfn : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    {n : Nat} {wlo p r : SourceValue F} {h h' : Heap F}
    (hlo : isU64Val n wlo) (hp : RepLimbs h n p)
    (ev : EvalFn world (qualified "klimbs_single_to_obj") [wlo, p] h r h') :
    h' = h ∧ BVR P objQName bytesQName h' (.lit (.nat n)) r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_klimbsSingleToObj) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  dsimp only [klimbsSingleToObjFn] at body
  obtain ⟨v, hm, evS, hbr⟩ := evalExpr_qMatch_lit_wild_inv body
  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evS
  have hqU8 : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
  rw [hqU8] at evS
  obtain ⟨vi, _, evI, calU8⟩ := Gadgets.evalExpr_call1_inv evS
  obtain ⟨vlo, evLo, hproj⟩ := Gadgets.evalExpr_index_inv evI
  obtain ⟨hvlo, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evLo
  subst vlo
  obtain ⟨rfl, rfl⟩ := kp.u8_to_field _ _ _ _ calU8
  rcases hbr with ⟨_, evN⟩ | ⟨_, evBN⟩
  · simp only [natE, mk, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evN
    have hqObj : qualifyName objName = objQName := rfl
    have hqU64 : qualifyName "UInt64::to_field" = "UInt64::to_field" := rfl
    rw [hqObj, hqU64] at evN
    obtain ⟨vn, evC, rfl⟩ := Gadgets.evalExpr_construct1_inv evN
    obtain ⟨vlo', _, evLo', calTF⟩ := Gadgets.evalExpr_call1_inv evC
    obtain ⟨hvlo', rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evLo'
    subst vlo'
    obtain ⟨hnLt, rfl, rfl⟩ := kp.u64.to_field n wlo _ _ _ hlo calTF
    exact ⟨rfl, .nat hnLt⟩
  · simp only [mk, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evBN
    have hqObj : qualifyName objName = objQName := rfl
    rw [hqObj] at evBN
    obtain ⟨vp, evP, rfl⟩ := Gadgets.evalExpr_construct1_inv evBN
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evP
    exact ⟨rfl, .natBig hp⟩

theorem eval_klimbsToObj {P : Program} {world : World F}
    (kp : KernelPrimContracts world)
    (hsingle : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hfn : WorldHasFn world (qualified "klimbs_to_obj") ["p"]
      (qualifyExprF F klimbsToObjFn.body))
    {n : Nat} {p r : SourceValue F} {h h' : Heap F}
    (hp : RepLimbs h n p)
    (ev : EvalFn world (qualified "klimbs_to_obj") [p] h r h') :
    h' = h ∧ BVR P objQName bytesQName h' (.lit (.nat n)) r := by
  obtain ⟨ls, hls, hval⟩ := hp
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_klimbsToObj) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  dsimp only [klimbsToObjFn] at body
  obtain ⟨vt0, vlo, vrest, hm0, evStep0, evM0⟩ := evalExpr_qLet_tuple3_inv body
  have hqStep : qualifyName "KernelPrim::klimbs_step" = "KernelPrim::klimbs_step" := rfl
  simp only [callE, vE, qualifyExprF, qualifyExpr, hqStep, Option.map_some, Aiur.Generic.Expr.map, List.map] at evStep0
  obtain ⟨vp0, _, evP0, calStep0⟩ := Gadgets.evalExpr_call1_inv evStep0
  obtain ⟨hvp0, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evP0
  subst vp0
  obtain ⟨rfl, hst0⟩ := kp.klimbs_step ls p _ _ _ hls calStep0
  obtain ⟨v0, hm1, evT0, hbr0⟩ := evalExpr_qMatch_lit_wild_inv evM0
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evT0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evT0
  rcases hst0 with ⟨rfl, wz, _, hEq0⟩ | ⟨l, rest, vl, vr, rfl, hU64l, hRest, hEq0⟩
  · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hEq0
    obtain ⟨rfl, rfl, rfl⟩ := hEq0
    rcases hbr0 with ⟨_, evZ⟩ | ⟨hne, _⟩
    · simp only [natE, mk, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evZ
      have hqObj : qualifyName objName = objQName := rfl
      rw [hqObj] at evZ
      obtain ⟨vz, evLit, rfl⟩ := Gadgets.evalExpr_construct1_inv evZ
      obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv evLit
      rw [← hval, limbsVal_nil]
      exact ⟨rfl, .nat (by decide)⟩
    · exact False.elim (hne (by simp))
  · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hEq0
    obtain ⟨rfl, hvlo, hvr⟩ := hEq0
    subst vlo; subst vrest
    rcases hbr0 with ⟨h10, _⟩ | ⟨_, evNz⟩
    · exact False.elim (one_ne_zero (α := F) (by simpa using Value.field.inj h10))
    · obtain ⟨vt1, _, _, hm2, evStep1, evM1⟩ := evalExpr_qLet_tuple3_bw_inv evNz
      simp only [callE, vE, qualifyExprF, qualifyExpr, hqStep, Option.map_some, Aiur.Generic.Expr.map, List.map] at evStep1
      obtain ⟨vr', _, evR', calStep1⟩ := Gadgets.evalExpr_call1_inv evStep1
      obtain ⟨hvr', rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evR'
      subst vr'
      obtain ⟨rfl, hst1⟩ := kp.klimbs_step rest vr _ _ _ hRest calStep1
      obtain ⟨v1, hm3, evT1, hbr1⟩ := evalExpr_qMatch_lit_wild_inv evM1
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evT1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evT1
      rcases hst1 with ⟨rfl, wz1, _, hEq1⟩ | ⟨l2, rest2, _, _, rfl, _, _, hEq1⟩
      · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hEq1
        obtain ⟨rfl, _, _⟩ := hEq1
        rcases hbr1 with ⟨_, evSing⟩ | ⟨hne, _⟩
        · simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evSing
          have hqSing : qualifyName "klimbs_single_to_obj" = qualified "klimbs_single_to_obj" := rfl
          rw [hqSing] at evSing
          obtain ⟨va, vb, _, _, eva, evb, calSing⟩ := Gadgets.evalExpr_call2_inv evSing
          obtain ⟨hva, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) eva
          subst va
          obtain ⟨hvb, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evb
          subst vb
          have hnEq : n = l.toNat := by rw [← hval, limbsVal_cons, limbsVal_nil]; omega
          have hlo : isU64Val n vl := hnEq ▸ (repU64_iff_isU64Val _ l vl).mp hU64l
          exact eval_klimbsSingleToObj kp hsingle hlo ⟨[l], hls, hval⟩ calSing
        · exact False.elim (hne (by simp))
      · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hEq1
        obtain ⟨rfl, _, _⟩ := hEq1
        rcases hbr1 with ⟨h10, _⟩ | ⟨_, evBN⟩
        · exact False.elim (one_ne_zero (α := F) (by simpa using Value.field.inj h10))
        · simp only [mk, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evBN
          have hqObj : qualifyName objName = objQName := rfl
          rw [hqObj] at evBN
          obtain ⟨vp', evP', rfl⟩ := Gadgets.evalExpr_construct1_inv evBN
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evP'
          exact ⟨rfl, .natBig ⟨l :: l2 :: rest2, hls, hval⟩⟩

theorem eval_objToKlimbs {P : Program} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    (hfn : WorldHasFn world (qualified "obj_to_klimbs") ["x"]
      (qualifyExprF F objToKlimbsFn.body))
    {v : Fir.Val} {w r : SourceValue F} {h h' : Heap F}
    (hbvr : BVR P objQName bytesQName h v w)
    (ev : EvalFn world (qualified "obj_to_klimbs") [w] h r h') :
    ∃ n : Nat, v = .lit (.nat n) ∧ Heap.Extends h h' ∧ RepLimbs h' n r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_objToKlimbs) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  dsimp only [objToKlimbsFn] at body
  rcases evalExpr_match_BN_N_inv hbvr body (fun _ _ e => evalExpr_qVar_eq_b e (by simp only [List.find?_cons, beq_self_eq_true])) with
    ⟨n, p, rfl, hp, rfl, evBN⟩ | ⟨n, hn, rfl, rfl, evN⟩
  · simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evBN
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evBN
    exact ⟨n, rfl, Heap.Extends.refl _, hp⟩
  · simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evN
    have hqOf : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
    rw [hqOf] at evN
    obtain ⟨vx, _, evX, calOf⟩ := Gadgets.evalExpr_call1_inv evN
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
    obtain ⟨ext, n', hn', hfeq, hrc⟩ := kp.klimbs_of_field _ _ _ _ calOf
    have hnEq : n = n' := fc.natCast_inj56 hn hn' (Value.field.inj hfeq)
    subst hnEq
    exact ⟨n, rfl, ext, hrc.toRepLimbs⟩

theorem eval_objToField {P : Program} {world : World F}
    (kp : KernelPrimContracts world)
    (hfn : WorldHasFn world (qualified "obj_to_field") ["x"]
      (qualifyExprF F objToFieldFn.body))
    {v : Fir.Val} {w r : SourceValue F} {h h' : Heap F}
    (hbvr : BVR P objQName bytesQName h v w)
    (ev : EvalFn world (qualified "obj_to_field") [w] h r h') :
    ∃ n : Nat, v = .lit (.nat n) ∧ n < natLimit ∧ r = .field (n : F) ∧ Heap.Extends h h' := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_objToField) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  dsimp only [objToFieldFn] at body
  rcases evalExpr_match_N_BN_inv hbvr body (fun _ _ e => evalExpr_qVar_eq_b e (by simp only [List.find?_cons, beq_self_eq_true])) with
    ⟨n, hn, rfl, rfl, evN⟩ | ⟨n, p, rfl, hp, rfl, evBN⟩
  · simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evN
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evN
    exact ⟨n, rfl, hn, rfl, Heap.Extends.refl _⟩
  · simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evBN
    have hqTf : qualifyName "KernelPrim::klimbs_to_field" = "KernelPrim::klimbs_to_field" := rfl
    rw [hqTf] at evBN
    obtain ⟨vp, _, evP, calTf⟩ := Gadgets.evalExpr_call1_inv evBN
    obtain ⟨hvp, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evP
    subst vp
    obtain ⟨ext, hnLt, rfl⟩ := kp.klimbs_to_field n p _ _ _ hp calTf
    exact ⟨n, rfl, hnLt, rfl, ext⟩

/-! ### Generic Binary `Obj` Arithmetic & Comparison Frameworks -/

private theorem eval_objNatCmpOp {P : Program} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    {fnName kpOp : String} {nnBody : Lower.Expr} {pred : Nat → Nat → Prop} [∀ x y, Decidable (pred x y)]
    (hkpQ : qualifyName kpOp = kpOp)
    (hplain : isPlainExpr nnBody = true)
    (ho2k : WorldHasFn world (qualified "obj_to_klimbs") ["x"] (qualifyExprF F objToKlimbsFn.body))
    (hfn : WorldHasFn world (qualified fnName) ["a", "b"]
      (qualifyExprF F (matchE (vE "a")
        [(pN (.bind "x"), matchE (vE "b")
            [(pN (.bind "y"), nnBody),
             (pC "BN" [.bind "py"], callE kpOp [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"])]),
         (pC "BN" [.bind "px"], callE kpOp [vE "px", callE "obj_to_klimbs" [vE "b"]])])))
    (hNN : ∀ (x y : Nat) (h : Heap F) (r : SourceValue F) (h' : Heap F) (wa wb : SourceValue F),
      x < natLimit → y < natLimit →
      EvalExpr world [] [("y", .field (y : F)), ("x", .field (x : F)), ("a", wa), ("b", wb)]
        (qualifyExprF F nnBody) h r h' →
      Heap.Extends h h' ∧ r = .field (if pred x y then 1 else 0))
    (hKP : ∀ (x y : Nat) (px py : SourceValue F) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      RepLimbs h x px → RepLimbs h y py →
      EvalFn world kpOp [px, py] h r h' →
      Heap.Extends h h' ∧ r = .field (if pred x y then 1 else 0))
    {va vb : Fir.Val} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa) (hb : BVR P objQName bytesQName h vb wb)
    (ev : EvalFn world (qualified fnName) [wa, wb] h r h') :
    ∃ x y : Nat, va = .lit (.nat x) ∧ vb = .lit (.nat y) ∧
      Heap.Extends h h' ∧ r = .field (if pred x y then 1 else 0) := by
  have hpl : isPlainExpr (matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "b")
          [(pN (.bind "y"), nnBody),
           (pC "BN" [.bind "py"], callE kpOp [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"])]),
       (pC "BN" [.bind "px"], callE kpOp [vE "px", callE "obj_to_klimbs" [vE "b"]])]) = true := by
    simp [matchE, pN, pC, callE, vE, isPlainExpr, isPlainList, isPlainArms, hplain]
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn (by rw [Lower.isPlainExpr_qualifyExprF]; exact hpl) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  rcases evalExpr_match_N_BN_inv ha body (fun _ _ e => evalExpr_qVar_eq_b e (by simp only [List.find?_cons, beq_self_eq_true])) with
    ⟨x, hx, rfl, rfl, evA⟩ | ⟨x, px, rfl, hpx, rfl, evA⟩
  · rcases evalExpr_match_N_BN_inv hb evA (fun _ _ e => evalExpr_qVar_eq_b e (by
      dsimp only [List.find?]
      rw [show ("x" == "b") = false by decide, show ("a" == "b") = false by decide, show ("b" == "b") = true by decide])) with
      ⟨y, hy, rfl, rfl, evNN⟩ | ⟨y, py, rfl, hpy, rfl, evBN⟩
    · obtain ⟨ext, rfl⟩ := hNN x y h r h' _ _ hx hy evNN
      exact ⟨x, y, rfl, rfl, ext, rfl⟩
    · simp only [callE, vE, qualifyExprF, qualifyExpr, hkpQ, Aiur.Generic.Expr.map, List.map] at evBN
      have hqOf : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
      rw [hqOf] at evBN
      obtain ⟨vpx, vpy, h1, h2, ev1, ev2, calKp⟩ := Gadgets.evalExpr_call2_inv evBN
      obtain ⟨vx', _, evX', calOf⟩ := Gadgets.evalExpr_call1_inv ev1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX'
      obtain ⟨ext1, x', hx', hfeq, hrc⟩ := kp.klimbs_of_field _ _ _ _ calOf
      have hxEq : x = x' := fc.natCast_inj56 hx hx' (Value.field.inj hfeq)
      subst hxEq
      obtain ⟨hvpy, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) ev2
      subst vpy
      obtain ⟨ext2, rfl⟩ := hKP x y vpx py _ r h' hrc.toRepLimbs (repLimbs_mono ext1 hpy) calKp
      exact ⟨x, y, rfl, rfl, ext1.trans ext2, rfl⟩
  · simp only [callE, vE, qualifyExprF, qualifyExpr, hkpQ, Aiur.Generic.Expr.map, List.map] at evA
    have hqO2K : qualifyName "obj_to_klimbs" = qualified "obj_to_klimbs" := rfl
    rw [hqO2K] at evA
    obtain ⟨vpx, vpy, h1, h2, ev1, ev2, calKp⟩ := Gadgets.evalExpr_call2_inv evA
    obtain ⟨hvpx, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) ev1
    subst vpx
    obtain ⟨vb', _, evB', calO2K⟩ := Gadgets.evalExpr_call1_inv ev2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evB'
    obtain ⟨y, rfl, ext1, hpy⟩ := eval_objToKlimbs fc kp ho2k hb calO2K
    obtain ⟨ext2, rfl⟩ := hKP x y px vpy h2 r h' (repLimbs_mono ext1 hpx) hpy calKp
    exact ⟨x, y, rfl, rfl, ext1.trans ext2, rfl⟩

private theorem eval_objNatBinOp {P : Program} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    {fnName kpOp : String} {nnBody : Lower.Expr} {op : Nat → Nat → Nat}
    (hkpQ : qualifyName kpOp = kpOp)
    (hplain : isPlainExpr nnBody = true)
    (hsingle : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hk2o : WorldHasFn world (qualified "klimbs_to_obj") ["p"] (qualifyExprF F klimbsToObjFn.body))
    (ho2k : WorldHasFn world (qualified "obj_to_klimbs") ["x"] (qualifyExprF F objToKlimbsFn.body))
    (hfn : WorldHasFn world (qualified fnName) ["a", "b"]
      (qualifyExprF F (matchE (vE "a")
        [(pN (.bind "x"), matchE (vE "b")
            [(pN (.bind "y"), nnBody),
             (pC "BN" [.bind "py"], callE "klimbs_to_obj"
               [callE kpOp [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"]])]),
         (pC "BN" [.bind "px"], callE "klimbs_to_obj"
            [callE kpOp [vE "px", callE "obj_to_klimbs" [vE "b"]]])])))
    (hNN : ∀ (x y : Nat) (h : Heap F) (r : SourceValue F) (h' : Heap F) (wa wb : SourceValue F),
      x < natLimit → y < natLimit →
      EvalExpr world [] [("y", .field (y : F)), ("x", .field (x : F)), ("a", wa), ("b", wb)]
        (qualifyExprF F nnBody) h r h' →
      Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (op x y))) r)
    (hKP : ∀ (x y : Nat) (px py : SourceValue F) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      RepLimbs h x px → RepLimbs h y py →
      EvalFn world kpOp [px, py] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (op x y) r)
    {va vb : Fir.Val} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa) (hb : BVR P objQName bytesQName h vb wb)
    (ev : EvalFn world (qualified fnName) [wa, wb] h r h') :
    ∃ x y : Nat, va = .lit (.nat x) ∧ vb = .lit (.nat y) ∧
      Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (op x y))) r := by
  have hpl : isPlainExpr (matchE (vE "a")
      [(pN (.bind "x"), matchE (vE "b")
          [(pN (.bind "y"), nnBody),
           (pC "BN" [.bind "py"], callE "klimbs_to_obj"
             [callE kpOp [callE "KernelPrim::klimbs_of_field" [vE "x"], vE "py"]])]),
       (pC "BN" [.bind "px"], callE "klimbs_to_obj"
          [callE kpOp [vE "px", callE "obj_to_klimbs" [vE "b"]]])]) = true := by
    simp [matchE, pN, pC, callE, vE, isPlainExpr, isPlainList, isPlainArms, hplain]
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn (by rw [Lower.isPlainExpr_qualifyExprF]; exact hpl) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  rcases evalExpr_match_N_BN_inv ha body (fun _ _ e => evalExpr_qVar_eq_b e (by simp only [List.find?_cons, beq_self_eq_true])) with
    ⟨x, hx, rfl, rfl, evA⟩ | ⟨x, px, rfl, hpx, rfl, evA⟩
  · rcases evalExpr_match_N_BN_inv hb evA (fun _ _ e => evalExpr_qVar_eq_b e (by
      dsimp only [List.find?]
      rw [show ("x" == "b") = false by decide, show ("a" == "b") = false by decide, show ("b" == "b") = true by decide])) with
      ⟨y, hy, rfl, rfl, evNN⟩ | ⟨y, py, rfl, hpy, rfl, evBN⟩
    · obtain ⟨ext, hbvr⟩ := hNN x y h r h' _ _ hx hy evNN
      exact ⟨x, y, rfl, rfl, ext, hbvr⟩
    · simp only [callE, vE, qualifyExprF, qualifyExpr, hkpQ, Aiur.Generic.Expr.map, List.map] at evBN
      have hqK2O : qualifyName "klimbs_to_obj" = qualified "klimbs_to_obj" := rfl
      have hqOf : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
      rw [hqK2O, hqOf] at evBN
      obtain ⟨vpRes, hmRes, evKp, calK2O⟩ := Gadgets.evalExpr_call1_inv evBN
      obtain ⟨vpx, vpy, h1, h2, ev1, ev2, calKp⟩ := Gadgets.evalExpr_call2_inv evKp
      obtain ⟨vx', _, evX', calOf⟩ := Gadgets.evalExpr_call1_inv ev1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX'
      obtain ⟨ext1, x', hx', hfeq, hrc⟩ := kp.klimbs_of_field _ _ _ _ calOf
      have hxEq : x = x' := fc.natCast_inj56 hx hx' (Value.field.inj hfeq)
      subst hxEq
      obtain ⟨hvpy, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) ev2
      subst vpy
      obtain ⟨ext2, hres⟩ := hKP x y vpx py _ vpRes hmRes hrc.toRepLimbs (repLimbs_mono ext1 hpy) calKp
      obtain ⟨rfl, hbvr⟩ := eval_klimbsToObj kp hsingle hk2o hres calK2O
      exact ⟨x, y, rfl, rfl, ext1.trans ext2, hbvr⟩
  · simp only [callE, vE, qualifyExprF, qualifyExpr, hkpQ, Aiur.Generic.Expr.map, List.map] at evA
    have hqK2O : qualifyName "klimbs_to_obj" = qualified "klimbs_to_obj" := rfl
    have hqO2K : qualifyName "obj_to_klimbs" = qualified "obj_to_klimbs" := rfl
    rw [hqK2O, hqO2K] at evA
    obtain ⟨vpRes, hmRes, evKp, calK2O⟩ := Gadgets.evalExpr_call1_inv evA
    obtain ⟨vpx, vpy, h1, h2, ev1, ev2, calKp⟩ := Gadgets.evalExpr_call2_inv evKp
    obtain ⟨hvpx, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) ev1
    subst vpx
    obtain ⟨vb', _, evB', calO2K⟩ := Gadgets.evalExpr_call1_inv ev2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evB'
    obtain ⟨y, rfl, ext1, hpy⟩ := eval_objToKlimbs fc kp ho2k hb calO2K
    obtain ⟨ext2, hres⟩ := hKP x y px vpy h2 vpRes hmRes (repLimbs_mono ext1 hpx) hpy calKp
    obtain ⟨rfl, hbvr⟩ := eval_klimbsToObj kp hsingle hk2o hres calK2O
    exact ⟨x, y, rfl, rfl, ext1.trans ext2, hbvr⟩

/-! ### `obj_nat_{beq,ble,blt,pred,add_nn,add,sub,mul_u32,mul_nn,mul,div_nn,div,mod_nn,mod,gcd,land,lor,xor,shr}` and `obj_low_u{8,16}` -/

theorem eval_objNatBeq {P : Program} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    (ho2k : WorldHasFn world (qualified "obj_to_klimbs") ["x"] (qualifyExprF F objToKlimbsFn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_beq") ["a", "b"] (qualifyExprF F objNatBeqFn.body))
    {va vb : Fir.Val} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa) (hb : BVR P objQName bytesQName h vb wb)
    (ev : EvalFn world (qualified "obj_nat_beq") [wa, wb] h r h') :
    ∃ x y : Nat, va = .lit (.nat x) ∧ vb = .lit (.nat y) ∧
      Heap.Extends h h' ∧ r = .field (if x = y then 1 else 0) :=
  eval_objNatCmpOp (pred := fun x y => x = y) fc kp rfl rfl ho2k hfn
    (fun x y h0 r0 h1 _ _ hx hy evNN => by
      obtain ⟨v, hm, evSub, hbr⟩ := evalExpr_qMatch_lit_wild_inv evNN
      simp only [subE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
      obtain ⟨vx, vy, _, evX, evY, hsub⟩ := Gadgets.evalExpr_binary_inv evSub
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
      simp only [evalBinOp, Except.ok.injEq] at hsub
      subst hsub
      rcases hbr with ⟨h0Eq, ev1⟩ | ⟨hne, ev0⟩
      · have hxy : x = y := fc.natCast_inj56 hx hy (sub_eq_zero.mp (by simpa using Value.field.inj h0Eq))
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev1
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev1
        exact ⟨Heap.Extends.refl _, by simp [hxy]⟩
      · have hxy : x ≠ y := fun hxy => hne (by simp [hxy])
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev0
        exact ⟨Heap.Extends.refl _, by simp [hxy]⟩)
    (fun x y px py h0 r0 h1 hpx hpy cal => kp.nat_beq x y px py h0 r0 h1 hpx hpy cal)
    ha hb ev

theorem eval_objNatBle {P : Program} {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hbc : ByteCheckSpec world usePair) (kp : KernelPrimContracts world)
    (hsb : WorldHasFn world (qualified "sub_borrow_56") ["x", "y"]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (ho2k : WorldHasFn world (qualified "obj_to_klimbs") ["x"] (qualifyExprF F objToKlimbsFn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_ble") ["a", "b"] (qualifyExprF F objNatBleFn.body))
    {va vb : Fir.Val} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa) (hb : BVR P objQName bytesQName h vb wb)
    (ev : EvalFn world (qualified "obj_nat_ble") [wa, wb] h r h') :
    ∃ x y : Nat, va = .lit (.nat x) ∧ vb = .lit (.nat y) ∧
      Heap.Extends h h' ∧ r = .field (if x ≤ y then 1 else 0) :=
  eval_objNatCmpOp (pred := fun x y => x ≤ y) fc kp rfl rfl ho2k hfn
    (fun x y h0 r0 h1 _ _ hx hy evNN => by
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evNN
      have hqSb : qualifyName "sub_borrow_56" = qualified "sub_borrow_56" := rfl
      rw [hqSb] at evNN
      obtain ⟨vs, evC, hget⟩ := evalExpr_project_inv_b evNN
      obtain ⟨vy, vx, _, _, evY, evX, cal⟩ := Gadgets.evalExpr_call2_inv evC
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
      obtain ⟨rfl, hres⟩ := eval_sub_borrow_56 fc hbc hsb hy hx cal
      simp only [Value.tuple.injEq] at hres; subst hres
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact ⟨Heap.Extends.refl _, rfl⟩)
    (fun x y px py h0 r0 h1 hpx hpy cal => kp.nat_ble x y px py h0 r0 h1 hpx hpy cal)
    ha hb ev

theorem eval_objNatBlt {P : Program} {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hbc : ByteCheckSpec world usePair) (kp : KernelPrimContracts world)
    (hsb : WorldHasFn world (qualified "sub_borrow_56") ["x", "y"]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (ho2k : WorldHasFn world (qualified "obj_to_klimbs") ["x"] (qualifyExprF F objToKlimbsFn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_blt") ["a", "b"] (qualifyExprF F objNatBltFn.body))
    {va vb : Fir.Val} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa) (hb : BVR P objQName bytesQName h vb wb)
    (ev : EvalFn world (qualified "obj_nat_blt") [wa, wb] h r h') :
    ∃ x y : Nat, va = .lit (.nat x) ∧ vb = .lit (.nat y) ∧
      Heap.Extends h h' ∧ r = .field (if x < y then 1 else 0) :=
  eval_objNatCmpOp (pred := fun x y => x < y) fc kp rfl rfl ho2k hfn
    (fun x y h0 r0 h1 _ _ hx hy evNN => by
      simp only [subE, litE, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evNN
      have hqSb : qualifyName "sub_borrow_56" = qualified "sub_borrow_56" := rfl
      rw [hqSb] at evNN
      obtain ⟨v1, vg, _, ev1, evP, hsub⟩ := Gadgets.evalExpr_binary_inv evNN
      obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev1
      obtain ⟨vs, evC, hget⟩ := evalExpr_project_inv_b evP
      obtain ⟨vx, vy, _, _, evX, evY, cal⟩ := Gadgets.evalExpr_call2_inv evC
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
      obtain ⟨rfl, hres⟩ := eval_sub_borrow_56 fc hbc hsb hx hy cal
      simp only [Value.tuple.injEq] at hres; subst hres
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [evalBinOp, Except.ok.injEq] at hsub
      subst hsub
      refine ⟨Heap.Extends.refl _, ?_⟩
      by_cases hlt : x < y
      · have hnot : ¬ y ≤ x := by omega
        simp [hlt, hnot]
      · have hle : y ≤ x := by omega
        simp [hlt, hle])
    (fun x y px py h0 r0 h1 hpx hpy cal => kp.nat_blt x y px py h0 r0 h1 hpx hpy cal)
    ha hb ev

theorem eval_objNatPred {P : Program} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    (hsingle : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hk2o : WorldHasFn world (qualified "klimbs_to_obj") ["p"] (qualifyExprF F klimbsToObjFn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_pred") ["a"] (qualifyExprF F objNatPredFn.body))
    {va : Fir.Val} {wa r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa)
    (ev : EvalFn world (qualified "obj_nat_pred") [wa] h r h') :
    ∃ x : Nat, va = .lit (.nat x) ∧ Heap.Extends h h' ∧
      BVR P objQName bytesQName h' (.lit (.nat (x - 1))) r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_objNatPred) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  dsimp only [objNatPredFn] at body
  rcases evalExpr_match_N_BN_inv ha body (fun _ _ e => evalExpr_qVar_eq_b e (by simp only [List.find?_cons, beq_self_eq_true])) with
    ⟨x, hx, rfl, rfl, evN⟩ | ⟨x, px, rfl, hpx, rfl, evBN⟩
  · obtain ⟨vx, _, evX, hbr⟩ := evalExpr_qMatch_lit_wild_inv evN
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evX
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
    rcases hbr with ⟨hx0, ev0⟩ | ⟨hxne, evSub⟩
    · have hxeq : x = 0 := fc.natCast_inj56 hx (by decide) (by simpa using Value.field.inj hx0)
      subst hxeq
      simp only [natE, mk, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev0
      have hqObj : qualifyName objName = objQName := rfl
      rw [hqObj] at ev0
      obtain ⟨vz, evL, rfl⟩ := Gadgets.evalExpr_construct1_inv ev0
      obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv evL
      exact ⟨0, rfl, Heap.Extends.refl _, .nat (by decide)⟩
    · have hxpos : 0 < x := Nat.pos_of_ne_zero fun h0 => hxne (by simp [h0])
      simp only [natE, mk, subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evSub
      have hqObj : qualifyName objName = objQName := rfl
      rw [hqObj] at evSub
      obtain ⟨vs, evB, rfl⟩ := Gadgets.evalExpr_construct1_inv evSub
      obtain ⟨vl, vr, _, evL, evR, hsub⟩ := Gadgets.evalExpr_binary_inv evB
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evL
      obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv evR
      simp only [evalBinOp, Except.ok.injEq] at hsub
      subst hsub
      have hcast : (x : F) - (1 : F) = ((x - 1 : Nat) : F) := by
        have hx1 : x = (x - 1) + 1 := by omega
        conv_lhs => rw [hx1]
        push_cast; ring
      rw [show ((1 : Nat) : F) = (1 : F) by simp, hcast]
      exact ⟨x, rfl, Heap.Extends.refl _, .nat (lt_of_le_of_lt (Nat.sub_le x 1) hx)⟩
  · simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evBN
    have hqK2O : qualifyName "klimbs_to_obj" = qualified "klimbs_to_obj" := rfl
    have hqDec : qualifyName "KernelPrim::klimbs_dec" = "KernelPrim::klimbs_dec" := rfl
    rw [hqK2O, hqDec] at evBN
    obtain ⟨vp, hm, evDec, calK2O⟩ := Gadgets.evalExpr_call1_inv evBN
    obtain ⟨vpx, _, evPx, calDec⟩ := Gadgets.evalExpr_call1_inv evDec
    obtain ⟨hvpx, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evPx
    subst vpx
    obtain ⟨ext1, hrc⟩ := kp.nat_pred x px _ _ _ hpx calDec
    obtain ⟨rfl, hbvr⟩ := eval_klimbsToObj kp hsingle hk2o hrc.toRepLimbs calK2O
    exact ⟨x, rfl, ext1, hbvr⟩

/-- Evaluate `byteRecompose8` in an environment binding `"h0".."h7"` to byte fields `b0..b7`. -/
private theorem evalExpr_byteRecompose8 {world : World F} {locals : Environment F Nat}
    {b0 b1 b2 b3 b4 b5 b6 b7 : Nat} {h h' : Heap F} {r : SourceValue F}
    (h0 : locals.find? (·.1 == "h0") = some ("h0", .field (b0 : F)))
    (h1 : locals.find? (·.1 == "h1") = some ("h1", .field (b1 : F)))
    (h2 : locals.find? (·.1 == "h2") = some ("h2", .field (b2 : F)))
    (h3 : locals.find? (·.1 == "h3") = some ("h3", .field (b3 : F)))
    (h4 : locals.find? (·.1 == "h4") = some ("h4", .field (b4 : F)))
    (h5 : locals.find? (·.1 == "h5") = some ("h5", .field (b5 : F)))
    (h6 : locals.find? (·.1 == "h6") = some ("h6", .field (b6 : F)))
    (h7 : locals.find? (·.1 == "h7") = some ("h7", .field (b7 : F)))
    (ev : EvalExpr world [] locals (qualifyExprF F
      (addE (vE "h0")
        (addE (mulE (litE 256) (vE "h1"))
          (addE (mulE (litE 65536) (vE "h2"))
            (addE (mulE (litE 16777216) (vE "h3"))
              (addE (mulE (litE 4294967296) (vE "h4"))
                (addE (mulE (litE 1099511627776) (vE "h5"))
                  (addE (mulE (litE 281474976710656) (vE "h6"))
                    (mulE (litE 72057594037927936) (vE "h7")))))))))) h r h') :
    r = .field ((U64.pack b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : F) ∧ h' = h := by
  simp only [addE, mulE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
  have hmul : ∀ (c : Nat) (nm : String) (b : Nat) (hA hB : Heap F) (rv : SourceValue F),
      locals.find? (·.1 == nm) = some (nm, .field (b : F)) →
      EvalExpr world [] locals (.binary .mul (.literal (c : F)) (.var nm)) hA rv hB →
      rv = .field (((c * b : Nat) : F)) ∧ hB = hA := by
    intro c nm b hA hB rv hl e
    obtain ⟨v1, v2, _, e1, e2, hb⟩ := Gadgets.evalExpr_binary_inv e
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b hl e2
    simp only [evalBinOp, Except.ok.injEq] at hb
    subst hb; exact ⟨by push_cast; rfl, rfl⟩
  obtain ⟨v0, r1, _, e0, ev1, ha0⟩ := Gadgets.evalExpr_binary_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b h0 e0
  obtain ⟨v1, r2, _, e1, ev2, ha1⟩ := Gadgets.evalExpr_binary_inv ev1
  obtain ⟨rfl, rfl⟩ := hmul _ _ _ _ _ _ h1 e1
  obtain ⟨v2, r3, _, e2, ev3, ha2⟩ := Gadgets.evalExpr_binary_inv ev2
  obtain ⟨rfl, rfl⟩ := hmul _ _ _ _ _ _ h2 e2
  obtain ⟨v3, r4, _, e3, ev4, ha3⟩ := Gadgets.evalExpr_binary_inv ev3
  obtain ⟨rfl, rfl⟩ := hmul _ _ _ _ _ _ h3 e3
  obtain ⟨v4, r5, _, e4, ev5, ha4⟩ := Gadgets.evalExpr_binary_inv ev4
  obtain ⟨rfl, rfl⟩ := hmul _ _ _ _ _ _ h4 e4
  obtain ⟨v5, r6, _, e5, ev6, ha5⟩ := Gadgets.evalExpr_binary_inv ev5
  obtain ⟨rfl, rfl⟩ := hmul _ _ _ _ _ _ h5 e5
  obtain ⟨v6, v7, _, e6, e7, ha6⟩ := Gadgets.evalExpr_binary_inv ev6
  obtain ⟨rfl, rfl⟩ := hmul _ _ _ _ _ _ h6 e6
  obtain ⟨rfl, rfl⟩ := hmul _ _ _ _ _ _ h7 e7
  simp only [evalBinOp, Except.ok.injEq] at ha6; subst ha6
  simp only [evalBinOp, Except.ok.injEq] at ha5; subst ha5
  simp only [evalBinOp, Except.ok.injEq] at ha4; subst ha4
  simp only [evalBinOp, Except.ok.injEq] at ha3; subst ha3
  simp only [evalBinOp, Except.ok.injEq] at ha2; subst ha2
  simp only [evalBinOp, Except.ok.injEq] at ha1; subst ha1
  simp only [evalBinOp, Except.ok.injEq] at ha0; subst ha0
  refine ⟨?_, rfl⟩
  congr 1
  unfold U64.pack
  push_cast
  ring

theorem eval_objAddNN {P : Program} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    (hfn : WorldHasFn world (qualified "obj_nat_add_nn") ["x", "y"] (qualifyExprF F objAddNNFn.body))
    {x y : Nat} {r : SourceValue F} {h h' : Heap F}
    (hx : x < natLimit) (hy : y < natLimit)
    (ev : EvalFn world (qualified "obj_nat_add_nn") [.field (x : F), .field (y : F)] h r h') :
    Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (x + y))) r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_objAddNN) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  dsimp only [objAddNNFn] at body
  obtain ⟨vs, _, evS, k1⟩ := evalExpr_qLet_bind_inv body
  simp only [addE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evS
  obtain ⟨vx, vy, _, evX, evY, hadd⟩ := Gadgets.evalExpr_binary_inv evS
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
  simp only [evalBinOp, Except.ok.injEq] at hadd
  subst hadd
  have hsCast : (x : F) + (y : F) = ((x + y : Nat) : F) := by push_cast; rfl
  rw [hsCast] at k1
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, evH, k2⟩ := evalExpr_qLet_array8_inv k1
  simp only [s_h_eq.1, s_h_eq.2.1, s_h_eq.2.2.1, s_h_eq.2.2.2.1,
    s_h_eq.2.2.2.2.1, s_h_eq.2.2.2.2.2.1, s_h_eq.2.2.2.2.2.2.1, s_h_eq.2.2.2.2.2.2.2] at k2
  simp only [vE, qualifyExprF, qualifyExpr, qualifyTy, Aiur.Generic.Expr.map] at evH
  obtain ⟨_, evHs⟩ := Gadgets.evalExpr_hint_inv evH
  obtain ⟨_, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evHs
  obtain ⟨vu, _, evU, k3⟩ := evalExpr_qLet_bind_inv k2
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, _, _, _, _, _, _, _, _, e0, e1, e2, e3, e4, e5, e6, e7, calFF⟩ :=
    evalExpr_qCall1_array8_vars_inv evU
  simp only [s_h_eq.1] at e0; simp only [s_h_eq.2.1] at e1; simp only [s_h_eq.2.2.1] at e2
  simp only [s_h_eq.2.2.2.1] at e3; simp only [s_h_eq.2.2.2.2.1] at e4
  simp only [s_h_eq.2.2.2.2.2.1] at e5; simp only [s_h_eq.2.2.2.2.2.2.1] at e6
  simp only [s_h_eq.2.2.2.2.2.2.2] at e7
  have hqFF : qualifyName "UInt64::from_fields" = "UInt64::from_fields" := rfl
  rw [hqFF] at calFF
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e7
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hu64, rfl⟩ :=
    kp.u64_from_fields _ _ _ _ _ _ _ _ _ _ _ calFF
  obtain ⟨_, _, evEq1, k4⟩ := evalExpr_qLet_wildcard_inv k3
  obtain ⟨vl1, vr1, _, evL1, evR1, heq1, _⟩ := evalExpr_qAssertEq_inv evEq1
  simp only [mulE, subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evL1
  obtain ⟨vm1, vm2, _, evM1, evM2, hmul1⟩ := Gadgets.evalExpr_binary_inv evL1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evM1
  obtain ⟨vs1, vs2, _, evS1, evS2, hsub1⟩ := Gadgets.evalExpr_binary_inv evM2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evS1
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv evS2
  simp only [evalBinOp, Except.ok.injEq] at hsub1; subst hsub1
  simp only [evalBinOp, Except.ok.injEq] at hmul1; subst hmul1
  simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evR1
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv evR1
  have hb7Bool : b7 = 0 ∨ b7 = 1 := by
    have hprod : (b7 : F) * ((b7 : F) - 1) = 0 := by simpa using Value.field.inj heq1
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact Or.inl (fc.natCast_inj (lt_trans hb7 (by decide)) (by decide) (by simpa using h0))
    · exact Or.inr (fc.natCast_inj (lt_trans hb7 (by decide)) (by decide) (by simpa using sub_eq_zero.mp h1))
  obtain ⟨_, _, evEq2, k5⟩ := evalExpr_qLet_wildcard_inv k4
  obtain ⟨vl2, vr2, _, evL2, evR2, heq2, _⟩ := evalExpr_qAssertEq_inv evEq2
  obtain ⟨rfl, rfl⟩ := evalExpr_byteRecompose8
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) evL2
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evR2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evR2
  have hpackLt : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 < fieldBound64 := by
    unfold U64.pack fieldBound64; rcases hb7Bool with rfl | rfl <;> omega
  have hsumLt : x + y < fieldBound64 := by unfold natLimit fieldBound64 at *; omega
  have hpackEq : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 = x + y :=
    fc.natCast_inj hpackLt hsumLt ((Value.field.inj heq2).trans hsCast)
  obtain ⟨vh7, _, evH7, hbr⟩ := evalExpr_qMatch_lit_wild_inv k5
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evH7
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evH7
  rcases hbr with ⟨hb7z, evSmall⟩ | ⟨_, evBig⟩
  · have hb7_0 : b7 = 0 := fc.natCast_inj (lt_trans hb7 (by decide)) (by decide) (by simpa using Value.field.inj hb7z)
    have hxyLt : x + y < natLimit := by rw [← hpackEq, hb7_0]; unfold U64.pack natLimit; omega
    simp only [natE, mk, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evSmall
    have hqObj : qualifyName objName = objQName := rfl
    rw [hqObj] at evSmall
    obtain ⟨vs', evS', rfl⟩ := Gadgets.evalExpr_construct1_inv evSmall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evS'
    rw [hsCast]
    exact ⟨Heap.Extends.refl _, .nat hxyLt⟩
  · simp only [mk, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evBig
    have hqObj : qualifyName objName = objQName := rfl
    have hqOfU : qualifyName "KernelPrim::klimbs_of_u64" = "KernelPrim::klimbs_of_u64" := rfl
    rw [hqObj, hqOfU] at evBig
    obtain ⟨vp, evC, rfl⟩ := Gadgets.evalExpr_construct1_inv evBig
    obtain ⟨vu', _, evU', calOfU⟩ := Gadgets.evalExpr_call1_inv evC
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evU'
    obtain ⟨ext, hrc⟩ := kp.klimbs_of_u64 (x + y) _ _ _ _ (hpackEq ▸ hu64) calOfU
    exact ⟨ext, .natBig hrc.toRepLimbs⟩

theorem eval_objNatAdd {P : Program} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    (hsingle : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hk2o : WorldHasFn world (qualified "klimbs_to_obj") ["p"] (qualifyExprF F klimbsToObjFn.body))
    (ho2k : WorldHasFn world (qualified "obj_to_klimbs") ["x"] (qualifyExprF F objToKlimbsFn.body))
    (hann : WorldHasFn world (qualified "obj_nat_add_nn") ["x", "y"] (qualifyExprF F objAddNNFn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_add") ["a", "b"] (qualifyExprF F objNatAddFn.body))
    {va vb : Fir.Val} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa) (hb : BVR P objQName bytesQName h vb wb)
    (ev : EvalFn world (qualified "obj_nat_add") [wa, wb] h r h') :
    ∃ x y : Nat, va = .lit (.nat x) ∧ vb = .lit (.nat y) ∧
      Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (x + y))) r :=
  eval_objNatBinOp (op := Nat.add) fc kp rfl rfl hsingle hk2o ho2k hfn
    (fun x y h0 r0 h1 _ _ hx hy evNN => by
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evNN
      have hq : qualifyName "obj_nat_add_nn" = qualified "obj_nat_add_nn" := rfl
      rw [hq] at evNN
      obtain ⟨vx, vy, _, _, evX, evY, cal⟩ := Gadgets.evalExpr_call2_inv evNN
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
      exact eval_objAddNN fc kp hann hx hy cal)
    (fun x y px py h0 r0 h1 hpx hpy cal => kp.nat_add x y px py h0 r0 h1 hpx hpy cal)
    ha hb ev

theorem eval_objNatSub {P : Program} {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hbc : ByteCheckSpec world usePair) (kp : KernelPrimContracts world)
    (hsb : WorldHasFn world (qualified "sub_borrow_56") ["x", "y"]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (hsingle : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hk2o : WorldHasFn world (qualified "klimbs_to_obj") ["p"] (qualifyExprF F klimbsToObjFn.body))
    (ho2k : WorldHasFn world (qualified "obj_to_klimbs") ["x"] (qualifyExprF F objToKlimbsFn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_sub") ["a", "b"] (qualifyExprF F objNatSubFn.body))
    {va vb : Fir.Val} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa) (hb : BVR P objQName bytesQName h vb wb)
    (ev : EvalFn world (qualified "obj_nat_sub") [wa, wb] h r h') :
    ∃ x y : Nat, va = .lit (.nat x) ∧ vb = .lit (.nat y) ∧
      Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (x - y))) r :=
  eval_objNatBinOp (op := Nat.sub) fc kp rfl rfl hsingle hk2o ho2k hfn
    (fun x y h0 r0 h1 _ _ hx hy evNN => by
      simp only [natE, mk, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evNN
      have hqObj : qualifyName objName = objQName := rfl
      have hqSb : qualifyName "sub_borrow_56" = qualified "sub_borrow_56" := rfl
      rw [hqObj, hqSb] at evNN
      obtain ⟨vd, evP, rfl⟩ := Gadgets.evalExpr_construct1_inv evNN
      obtain ⟨vs, evC, hget⟩ := evalExpr_project_inv_b evP
      obtain ⟨vx, vy, _, _, evX, evY, cal⟩ := Gadgets.evalExpr_call2_inv evC
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
      obtain ⟨rfl, hres⟩ := eval_sub_borrow_56 fc hbc hsb hx hy cal
      simp only [Value.tuple.injEq] at hres; subst hres
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      exact ⟨Heap.Extends.refl _, .nat (lt_of_le_of_lt (Nat.sub_le x y) hx)⟩)
    (fun x y px py h0 r0 h1 hpx hpy cal =>
      let ⟨ext, hrc⟩ := kp.nat_sub x y px py h0 r0 h1 hpx hpy cal
      ⟨ext, hrc.toRepLimbs⟩)
    ha hb ev

theorem eval_objMulU32 {P : Program} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    (hsingle : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hk2o : WorldHasFn world (qualified "klimbs_to_obj") ["p"] (qualifyExprF F klimbsToObjFn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_mul_u32") ["xlo", "ylo"]
      (qualifyExprF F objMulU32Fn.body))
    {x y : Nat} {r : SourceValue F} {h h' : Heap F}
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (ev : EvalFn world (qualified "obj_nat_mul_u32") [.field (x : F), .field (y : F)] h r h') :
    Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (x * y))) r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_objMulU32) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  dsimp only [objMulU32Fn] at body
  obtain ⟨vp, _, evP, k1⟩ := evalExpr_qLet_bind_inv body
  simp only [mulE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evP
  obtain ⟨vx, vy, _, evX, evY, hmul⟩ := Gadgets.evalExpr_binary_inv evP
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
  simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
  have hpCast : (x : F) * (y : F) = ((x * y : Nat) : F) := by push_cast; rfl
  rw [hpCast] at k1
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, evH, k2⟩ := evalExpr_qLet_array8_inv k1
  simp only [s_h_eq.1, s_h_eq.2.1, s_h_eq.2.2.1, s_h_eq.2.2.2.1,
    s_h_eq.2.2.2.2.1, s_h_eq.2.2.2.2.2.1, s_h_eq.2.2.2.2.2.2.1, s_h_eq.2.2.2.2.2.2.2] at k2
  simp only [vE, qualifyExprF, qualifyExpr, qualifyTy, Aiur.Generic.Expr.map] at evH
  obtain ⟨_, evHp⟩ := Gadgets.evalExpr_hint_inv evH
  obtain ⟨_, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evHp
  obtain ⟨vu, _, evU, k3⟩ := evalExpr_qLet_bind_inv k2
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, _, _, _, _, _, _, _, _, e0, e1, e2, e3, e4, e5, e6, e7, calFF⟩ :=
    evalExpr_qCall1_array8_vars_inv evU
  simp only [s_h_eq.1] at e0; simp only [s_h_eq.2.1] at e1; simp only [s_h_eq.2.2.1] at e2
  simp only [s_h_eq.2.2.2.1] at e3; simp only [s_h_eq.2.2.2.2.1] at e4
  simp only [s_h_eq.2.2.2.2.2.1] at e5; simp only [s_h_eq.2.2.2.2.2.2.1] at e6
  simp only [s_h_eq.2.2.2.2.2.2.2] at e7
  have hqFF : qualifyName "UInt64::from_fields" = "UInt64::from_fields" := rfl
  rw [hqFF] at calFF
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) e7
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hu64, rfl⟩ :=
    kp.u64_from_fields _ _ _ _ _ _ _ _ _ _ _ calFF
  have hprodLt : x * y < fieldBound64 := by
    have h1 : x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 ^ 32 - 1) * (2 ^ 32 - 1) < fieldBound64 := by decide
    exact lt_of_le_of_lt h1 h2
  obtain ⟨vh7, _, evH7, hbr⟩ := evalExpr_qMatch_lit2_wild_inv k3
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evH7
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evH7
  rcases hbr with ⟨hb7z, evArm⟩ | ⟨_, _, evArm⟩ | ⟨_, hne255, evArm⟩
  · have hb0Eq : b7 = 0 := fc.natCast_inj (lt_trans hb7 (by decide)) (by decide) (Value.field.inj hb7z)
    subst hb0Eq
    obtain ⟨_, _, evEq, evNat⟩ := evalExpr_qLet_wildcard_inv evArm
    obtain ⟨vl, vr, _, evL, evR, heq, _⟩ := evalExpr_qAssertEq_inv evEq
    obtain ⟨rfl, rfl⟩ := evalExpr_byteRecompose8 (b7 := 0)
      (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
      (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp) evL
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evR
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evR
    have hpackLt : U64.pack b0 b1 b2 b3 b4 b5 b6 0 < natLimit := by unfold U64.pack natLimit; omega
    have hpackEq : U64.pack b0 b1 b2 b3 b4 b5 b6 0 = x * y :=
      fc.natCast_inj (lt_trans hpackLt (by decide)) hprodLt ((Value.field.inj heq).trans hpCast)
    simp only [natE, mk, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evNat
    have hqObj : qualifyName objName = objQName := rfl
    rw [hqObj] at evNat
    obtain ⟨vp', evP', rfl⟩ := Gadgets.evalExpr_construct1_inv evNat
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evP'
    rw [hpCast]
    exact ⟨Heap.Extends.refl _, .nat (hpackEq ▸ hpackLt)⟩
  · simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evArm
    have hqK2O : qualifyName "klimbs_to_obj" = qualified "klimbs_to_obj" := rfl
    have hqMul : qualifyName "KernelPrim::klimbs_mul" = "KernelPrim::klimbs_mul" := rfl
    have hqOf : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
    rw [hqK2O, hqMul, hqOf] at evArm
    obtain ⟨vpRes, hmRes, evMul, calK2O⟩ := Gadgets.evalExpr_call1_inv evArm
    obtain ⟨vpx, vpy, h1, h2, ev1, ev2, calMul⟩ := Gadgets.evalExpr_call2_inv evMul
    obtain ⟨vx', _, evX', calOfX⟩ := Gadgets.evalExpr_call1_inv ev1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX'
    obtain ⟨ext1, x', hx', hfx, hrcX⟩ := kp.klimbs_of_field _ _ _ _ calOfX
    have hxEq : x = x' := fc.natCast_inj56 (lt_trans hx (by decide)) hx' (Value.field.inj hfx)
    subst hxEq
    obtain ⟨vy', _, evY', calOfY⟩ := Gadgets.evalExpr_call1_inv ev2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY'
    obtain ⟨ext2, y', hy', hfy, hrcY⟩ := kp.klimbs_of_field _ _ _ _ calOfY
    have hyEq : y = y' := fc.natCast_inj56 (lt_trans hy (by decide)) hy' (Value.field.inj hfy)
    subst hyEq
    obtain ⟨ext3, hmulR⟩ := kp.nat_mul x y vpx vpy h2 vpRes hmRes
      (repLimbs_mono ext2 hrcX.toRepLimbs) hrcY.toRepLimbs calMul
    obtain ⟨rfl, hbvr⟩ := eval_klimbsToObj kp hsingle hk2o hmulR calK2O
    exact ⟨(ext1.trans ext2).trans ext3, hbvr⟩
  · have hb255 : b7 ≠ 255 := fun h => hne255 (by simp [h])
    obtain ⟨_, _, evEq, evBN⟩ := evalExpr_qLet_wildcard_inv evArm
    obtain ⟨vl, vr, _, evL, evR, heq, _⟩ := evalExpr_qAssertEq_inv evEq
    obtain ⟨rfl, rfl⟩ := evalExpr_byteRecompose8
      (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
      (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) evL
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evR
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evR
    have hpackLt : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 < fieldBound64 := by
      unfold U64.pack fieldBound64; omega
    have hpackEq : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 = x * y :=
      fc.natCast_inj hpackLt hprodLt ((Value.field.inj heq).trans hpCast)
    simp only [mk, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evBN
    have hqObj : qualifyName objName = objQName := rfl
    have hqOfU : qualifyName "KernelPrim::klimbs_of_u64" = "KernelPrim::klimbs_of_u64" := rfl
    rw [hqObj, hqOfU] at evBN
    obtain ⟨vp', evC, rfl⟩ := Gadgets.evalExpr_construct1_inv evBN
    obtain ⟨vu', _, evU', calOfU⟩ := Gadgets.evalExpr_call1_inv evC
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evU'
    obtain ⟨ext, hrc⟩ := kp.klimbs_of_u64 (x * y) _ _ _ _ (hpackEq ▸ hu64) calOfU
    exact ⟨ext, .natBig hrc.toRepLimbs⟩

theorem eval_objMulNN {P : Program} {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hbc : ByteCheckSpec world usePair) (kp : KernelPrimContracts world)
    (hsplit : WorldHasFn world (qualified "split_32_24") ["x"]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hsingle : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hk2o : WorldHasFn world (qualified "klimbs_to_obj") ["p"] (qualifyExprF F klimbsToObjFn.body))
    (hmul32 : WorldHasFn world (qualified "obj_nat_mul_u32") ["xlo", "ylo"]
      (qualifyExprF F objMulU32Fn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_mul_nn") ["x", "y"] (qualifyExprF F objMulNNFn.body))
    {x y : Nat} {r : SourceValue F} {h h' : Heap F}
    (hx : x < natLimit) (hy : y < natLimit)
    (ev : EvalFn world (qualified "obj_nat_mul_nn") [.field (x : F), .field (y : F)] h r h') :
    Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (x * y))) r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_objMulNN) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  dsimp only [objMulNNFn] at body
  have hqSp : qualifyName "split_32_24" = qualified "split_32_24" := rfl
  obtain ⟨vxlo, vxhi, _, evSX, k1⟩ := evalExpr_qLet_tuple2_inv body
  simp only [callE, vE, qualifyExprF, qualifyExpr, hqSp, Option.map_some, Aiur.Generic.Expr.map, List.map] at evSX
  obtain ⟨vx', _, evX', calSX⟩ := Gadgets.evalExpr_call1_inv evSX
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX'
  obtain ⟨rfl, xlo, xhi, hxlo, hxhi, hxEq, htx⟩ := eval_split_32_24 fc hbc hsplit hx calSX
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htx
  obtain ⟨rfl, rfl⟩ := htx
  obtain ⟨vylo, vyhi, _, evSY, k2⟩ := evalExpr_qLet_tuple2_inv k1
  simp only [callE, vE, qualifyExprF, qualifyExpr, hqSp, Option.map_some, Aiur.Generic.Expr.map, List.map] at evSY
  obtain ⟨vy', _, evY', calSY⟩ := Gadgets.evalExpr_call1_inv evSY
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY'
  obtain ⟨rfl, ylo, yhi, hylo, hyhi, hyEq, hty⟩ := eval_split_32_24 fc hbc hsplit hy calSY
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hty
  obtain ⟨rfl, rfl⟩ := hty
  obtain ⟨vsum, _, evSum, hbr⟩ := evalExpr_qMatch_lit_wild_inv k2
  simp only [addE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSum
  obtain ⟨va, vb, _, evA, evB, hadd⟩ := Gadgets.evalExpr_binary_inv evSum
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evA
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evB
  simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
  rcases hbr with ⟨hzero, evFast⟩ | ⟨_, evSlow⟩
  · have hsum0 : xhi + yhi = 0 :=
      fc.natCast_inj56 (by unfold natLimit; omega) (by decide)
        (by simpa [Nat.cast_add] using Value.field.inj hzero)
    have hxh0 : xhi = 0 := by omega
    have hyh0 : yhi = 0 := by omega
    have hxx : x = xlo := by omega
    have hyy : y = ylo := by omega
    simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evFast
    have hq32 : qualifyName "obj_nat_mul_u32" = qualified "obj_nat_mul_u32" := rfl
    rw [hq32] at evFast
    obtain ⟨v1, v2, _, _, ev1, ev2, cal32⟩ := Gadgets.evalExpr_call2_inv evFast
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) ev1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) ev2
    rw [hxx, hyy]
    exact eval_objMulU32 fc kp hsingle hk2o hmul32 hxlo hylo cal32
  · simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evSlow
    have hqK2O : qualifyName "klimbs_to_obj" = qualified "klimbs_to_obj" := rfl
    have hqMul : qualifyName "KernelPrim::klimbs_mul" = "KernelPrim::klimbs_mul" := rfl
    have hqOf : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
    rw [hqK2O, hqMul, hqOf] at evSlow
    obtain ⟨vpRes, hmRes, evMul, calK2O⟩ := Gadgets.evalExpr_call1_inv evSlow
    obtain ⟨vpx, vpy, h1, h2, ev1, ev2, calMul⟩ := Gadgets.evalExpr_call2_inv evMul
    obtain ⟨vx'', _, evX'', calOfX⟩ := Gadgets.evalExpr_call1_inv ev1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX''
    obtain ⟨ext1, x', hx', hfx, hrcX⟩ := kp.klimbs_of_field _ _ _ _ calOfX
    have hxEq' : x = x' := fc.natCast_inj56 hx hx' (Value.field.inj hfx)
    subst hxEq'
    obtain ⟨vy'', _, evY'', calOfY⟩ := Gadgets.evalExpr_call1_inv ev2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY''
    obtain ⟨ext2, y', hy', hfy, hrcY⟩ := kp.klimbs_of_field _ _ _ _ calOfY
    have hyEq' : y = y' := fc.natCast_inj56 hy hy' (Value.field.inj hfy)
    subst hyEq'
    obtain ⟨ext3, hmulR⟩ := kp.nat_mul x y vpx vpy h2 vpRes hmRes
      (repLimbs_mono ext2 hrcX.toRepLimbs) hrcY.toRepLimbs calMul
    obtain ⟨rfl, hbvr⟩ := eval_klimbsToObj kp hsingle hk2o hmulR calK2O
    exact ⟨(ext1.trans ext2).trans ext3, hbvr⟩

theorem eval_objNatMul {P : Program} {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hbc : ByteCheckSpec world usePair) (kp : KernelPrimContracts world)
    (hsplit : WorldHasFn world (qualified "split_32_24") ["x"]
      (qualifyExprF F (split32_24Fn usePair).body))
    (hsingle : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hk2o : WorldHasFn world (qualified "klimbs_to_obj") ["p"] (qualifyExprF F klimbsToObjFn.body))
    (ho2k : WorldHasFn world (qualified "obj_to_klimbs") ["x"] (qualifyExprF F objToKlimbsFn.body))
    (hmul32 : WorldHasFn world (qualified "obj_nat_mul_u32") ["xlo", "ylo"]
      (qualifyExprF F objMulU32Fn.body))
    (hmulnn : WorldHasFn world (qualified "obj_nat_mul_nn") ["x", "y"]
      (qualifyExprF F objMulNNFn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_mul") ["a", "b"] (qualifyExprF F objNatMulFn.body))
    {va vb : Fir.Val} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa) (hb : BVR P objQName bytesQName h vb wb)
    (ev : EvalFn world (qualified "obj_nat_mul") [wa, wb] h r h') :
    ∃ x y : Nat, va = .lit (.nat x) ∧ vb = .lit (.nat y) ∧
      Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (x * y))) r :=
  eval_objNatBinOp (op := Nat.mul) fc kp rfl rfl hsingle hk2o ho2k hfn
    (fun x y h0 r0 h1 _ _ hx hy evNN => by
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evNN
      have hq : qualifyName "obj_nat_mul_nn" = qualified "obj_nat_mul_nn" := rfl
      rw [hq] at evNN
      obtain ⟨vx, vy, _, _, evX, evY, cal⟩ := Gadgets.evalExpr_call2_inv evNN
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
      exact eval_objMulNN fc hbc kp hsplit hsingle hk2o hmul32 hmulnn hx hy cal)
    (fun x y px py h0 r0 h1 hpx hpy cal => kp.nat_mul x y px py h0 r0 h1 hpx hpy cal)
    ha hb ev

theorem eval_objDivNN {P : Program} {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hbc : ByteCheckSpec world usePair)
    (hsplit : WorldHasFn world (qualified "split_32_24") ["x"] (qualifyExprF F (split32_24Fn usePair).body))
    (hu24 : WorldHasFn world (qualified "check_u24") ["x"] (qualifyExprF F (checkU24Fn usePair).body))
    (hu56 : WorldHasFn world (qualified "check_u56") ["x"] (qualifyExprF F (checkU56Fn usePair).body))
    (hsb : WorldHasFn world (qualified "sub_borrow_56") ["x", "y"] (qualifyExprF F (subBorrow56Fn usePair).body))
    (hmul : WorldHasFn world (qualified "mul_56") ["x", "y"] (qualifyExprF F mul56Fn.body))
    (hdm : WorldHasFn world (qualified "divmod_56") ["x", "y"] (qualifyExprF F divmod56Fn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_div_nn") ["x", "y"] (qualifyExprF F objDivNNFn.body))
    {x y : Nat} {r : SourceValue F} {h h' : Heap F}
    (hx : x < natLimit) (hy : y < natLimit)
    (ev : EvalFn world (qualified "obj_nat_div_nn") [.field (x : F), .field (y : F)] h r h') :
    Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (x / y))) r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_objDivNN) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  dsimp only [objDivNNFn] at body
  obtain ⟨vy, _, evY, hbr⟩ := evalExpr_qMatch_lit_wild_inv body
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evY
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
  rcases hbr with ⟨hy0, evZ⟩ | ⟨_, evNz⟩
  · have hyeq : y = 0 := fc.natCast_inj56 hy (by decide) (by simpa using Value.field.inj hy0)
    subst hyeq
    simp only [natE, mk, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evZ
    have hqObj : qualifyName objName = objQName := rfl
    rw [hqObj] at evZ
    obtain ⟨vz, evL, rfl⟩ := Gadgets.evalExpr_construct1_inv evZ
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv evL
    exact ⟨Heap.Extends.refl _, by simpa using BVR.nat (P := P) (e := objQName) (be := bytesQName) (n := 0) (by decide)⟩
  · simp only [natE, mk, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evNz
    have hqObj : qualifyName objName = objQName := rfl
    have hqDm : qualifyName "divmod_56" = qualified "divmod_56" := rfl
    rw [hqObj, hqDm] at evNz
    obtain ⟨vq, evP, rfl⟩ := Gadgets.evalExpr_construct1_inv evNz
    obtain ⟨vs, evC, hget⟩ := evalExpr_project_inv_b evP
    obtain ⟨vx', vy', _, _, evX', evY', cal⟩ := Gadgets.evalExpr_call2_inv evC
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX'
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY'
    obtain ⟨rfl, _, hres⟩ := eval_divmod_56 fc hbc hsplit hu24 hu56 hsb hmul hdm hx hy cal
    simp only [Value.tuple.injEq] at hres; subst hres
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
    exact ⟨Heap.Extends.refl _, .nat (lt_of_le_of_lt (Nat.div_le_self x y) hx)⟩

theorem eval_objNatDiv {P : Program} {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hbc : ByteCheckSpec world usePair) (kp : KernelPrimContracts world)
    (hsplit : WorldHasFn world (qualified "split_32_24") ["x"] (qualifyExprF F (split32_24Fn usePair).body))
    (hu24 : WorldHasFn world (qualified "check_u24") ["x"] (qualifyExprF F (checkU24Fn usePair).body))
    (hu56 : WorldHasFn world (qualified "check_u56") ["x"] (qualifyExprF F (checkU56Fn usePair).body))
    (hsb : WorldHasFn world (qualified "sub_borrow_56") ["x", "y"] (qualifyExprF F (subBorrow56Fn usePair).body))
    (hmul : WorldHasFn world (qualified "mul_56") ["x", "y"] (qualifyExprF F mul56Fn.body))
    (hdm : WorldHasFn world (qualified "divmod_56") ["x", "y"] (qualifyExprF F divmod56Fn.body))
    (hsingle : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hk2o : WorldHasFn world (qualified "klimbs_to_obj") ["p"] (qualifyExprF F klimbsToObjFn.body))
    (ho2k : WorldHasFn world (qualified "obj_to_klimbs") ["x"] (qualifyExprF F objToKlimbsFn.body))
    (hdnn : WorldHasFn world (qualified "obj_nat_div_nn") ["x", "y"] (qualifyExprF F objDivNNFn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_div") ["a", "b"] (qualifyExprF F objNatDivFn.body))
    {va vb : Fir.Val} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa) (hb : BVR P objQName bytesQName h vb wb)
    (ev : EvalFn world (qualified "obj_nat_div") [wa, wb] h r h') :
    ∃ x y : Nat, va = .lit (.nat x) ∧ vb = .lit (.nat y) ∧
      Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (x / y))) r :=
  eval_objNatBinOp (op := Nat.div) fc kp rfl rfl hsingle hk2o ho2k hfn
    (fun x y h0 r0 h1 _ _ hx hy evNN => by
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evNN
      have hq : qualifyName "obj_nat_div_nn" = qualified "obj_nat_div_nn" := rfl
      rw [hq] at evNN
      obtain ⟨vx, vy, _, _, evX, evY, cal⟩ := Gadgets.evalExpr_call2_inv evNN
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
      exact eval_objDivNN fc hbc hsplit hu24 hu56 hsb hmul hdm hdnn hx hy cal)
    (fun x y px py h0 r0 h1 hpx hpy cal =>
      let ⟨ext, hrc⟩ := kp.nat_div x y px py h0 r0 h1 hpx hpy cal
      ⟨ext, hrc.toRepLimbs⟩)
    ha hb ev

theorem eval_objModNN {P : Program} {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hbc : ByteCheckSpec world usePair)
    (hsplit : WorldHasFn world (qualified "split_32_24") ["x"] (qualifyExprF F (split32_24Fn usePair).body))
    (hu24 : WorldHasFn world (qualified "check_u24") ["x"] (qualifyExprF F (checkU24Fn usePair).body))
    (hu56 : WorldHasFn world (qualified "check_u56") ["x"] (qualifyExprF F (checkU56Fn usePair).body))
    (hsb : WorldHasFn world (qualified "sub_borrow_56") ["x", "y"] (qualifyExprF F (subBorrow56Fn usePair).body))
    (hmul : WorldHasFn world (qualified "mul_56") ["x", "y"] (qualifyExprF F mul56Fn.body))
    (hdm : WorldHasFn world (qualified "divmod_56") ["x", "y"] (qualifyExprF F divmod56Fn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_mod_nn") ["x", "y"] (qualifyExprF F objModNNFn.body))
    {x y : Nat} {r : SourceValue F} {h h' : Heap F}
    (hx : x < natLimit) (hy : y < natLimit)
    (ev : EvalFn world (qualified "obj_nat_mod_nn") [.field (x : F), .field (y : F)] h r h') :
    Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (x % y))) r := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_objModNN) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  dsimp only [objModNNFn] at body
  obtain ⟨vy, _, evY, hbr⟩ := evalExpr_qMatch_lit_wild_inv body
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evY
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
  rcases hbr with ⟨hy0, evZ⟩ | ⟨_, evNz⟩
  · have hyeq : y = 0 := fc.natCast_inj56 hy (by decide) (by simpa using Value.field.inj hy0)
    subst hyeq
    simp only [natE, mk, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evZ
    have hqObj : qualifyName objName = objQName := rfl
    rw [hqObj] at evZ
    obtain ⟨vx', evX', rfl⟩ := Gadgets.evalExpr_construct1_inv evZ
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX'
    exact ⟨Heap.Extends.refl _, by simpa using BVR.nat (P := P) (e := objQName) (be := bytesQName) hx⟩
  · simp only [natE, mk, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evNz
    have hqObj : qualifyName objName = objQName := rfl
    have hqDm : qualifyName "divmod_56" = qualified "divmod_56" := rfl
    rw [hqObj, hqDm] at evNz
    obtain ⟨vr, evP, rfl⟩ := Gadgets.evalExpr_construct1_inv evNz
    obtain ⟨vs, evC, hget⟩ := evalExpr_project_inv_b evP
    obtain ⟨vx', vy', _, _, evX', evY', cal⟩ := Gadgets.evalExpr_call2_inv evC
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX'
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY'
    obtain ⟨rfl, _, hres⟩ := eval_divmod_56 fc hbc hsplit hu24 hu56 hsb hmul hdm hx hy cal
    simp only [Value.tuple.injEq] at hres; subst hres
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
    exact ⟨Heap.Extends.refl _, .nat (lt_of_le_of_lt (Nat.mod_le x y) hx)⟩

theorem eval_objNatMod {P : Program} {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hbc : ByteCheckSpec world usePair) (kp : KernelPrimContracts world)
    (hsplit : WorldHasFn world (qualified "split_32_24") ["x"] (qualifyExprF F (split32_24Fn usePair).body))
    (hu24 : WorldHasFn world (qualified "check_u24") ["x"] (qualifyExprF F (checkU24Fn usePair).body))
    (hu56 : WorldHasFn world (qualified "check_u56") ["x"] (qualifyExprF F (checkU56Fn usePair).body))
    (hsb : WorldHasFn world (qualified "sub_borrow_56") ["x", "y"] (qualifyExprF F (subBorrow56Fn usePair).body))
    (hmul : WorldHasFn world (qualified "mul_56") ["x", "y"] (qualifyExprF F mul56Fn.body))
    (hdm : WorldHasFn world (qualified "divmod_56") ["x", "y"] (qualifyExprF F divmod56Fn.body))
    (hsingle : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hk2o : WorldHasFn world (qualified "klimbs_to_obj") ["p"] (qualifyExprF F klimbsToObjFn.body))
    (ho2k : WorldHasFn world (qualified "obj_to_klimbs") ["x"] (qualifyExprF F objToKlimbsFn.body))
    (hmnn : WorldHasFn world (qualified "obj_nat_mod_nn") ["x", "y"] (qualifyExprF F objModNNFn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_mod") ["a", "b"] (qualifyExprF F objNatModFn.body))
    {va vb : Fir.Val} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa) (hb : BVR P objQName bytesQName h vb wb)
    (ev : EvalFn world (qualified "obj_nat_mod") [wa, wb] h r h') :
    ∃ x y : Nat, va = .lit (.nat x) ∧ vb = .lit (.nat y) ∧
      Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (x % y))) r :=
  eval_objNatBinOp (op := Nat.mod) fc kp rfl rfl hsingle hk2o ho2k hfn
    (fun x y h0 r0 h1 _ _ hx hy evNN => by
      simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evNN
      have hq : qualifyName "obj_nat_mod_nn" = qualified "obj_nat_mod_nn" := rfl
      rw [hq] at evNN
      obtain ⟨vx, vy, _, _, evX, evY, cal⟩ := Gadgets.evalExpr_call2_inv evNN
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
      exact eval_objModNN fc hbc hsplit hu24 hu56 hsb hmul hdm hmnn hx hy cal)
    (fun x y px py h0 r0 h1 hpx hpy cal =>
      let ⟨ext, hrc⟩ := kp.nat_mod x y px py h0 r0 h1 hpx hpy cal
      ⟨ext, hrc.toRepLimbs⟩)
    ha hb ev

theorem eval_objNatGcd {P : Program} {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hbc : ByteCheckSpec world usePair) (kp : KernelPrimContracts world)
    (hsplit : WorldHasFn world (qualified "split_32_24") ["x"] (qualifyExprF F (split32_24Fn usePair).body))
    (hu24 : WorldHasFn world (qualified "check_u24") ["x"] (qualifyExprF F (checkU24Fn usePair).body))
    (hu56 : WorldHasFn world (qualified "check_u56") ["x"] (qualifyExprF F (checkU56Fn usePair).body))
    (hsb : WorldHasFn world (qualified "sub_borrow_56") ["x", "y"] (qualifyExprF F (subBorrow56Fn usePair).body))
    (hmul : WorldHasFn world (qualified "mul_56") ["x", "y"] (qualifyExprF F mul56Fn.body))
    (hdm : WorldHasFn world (qualified "divmod_56") ["x", "y"] (qualifyExprF F divmod56Fn.body))
    (hgcd : WorldHasFn world (qualified "gcd_56") ["a", "b"] (qualifyExprF F gcd56Fn.body))
    (hsingle : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hk2o : WorldHasFn world (qualified "klimbs_to_obj") ["p"] (qualifyExprF F klimbsToObjFn.body))
    (ho2k : WorldHasFn world (qualified "obj_to_klimbs") ["x"] (qualifyExprF F objToKlimbsFn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_gcd") ["a", "b"] (qualifyExprF F objNatGcdFn.body))
    {va vb : Fir.Val} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa) (hb : BVR P objQName bytesQName h vb wb)
    (ev : EvalFn world (qualified "obj_nat_gcd") [wa, wb] h r h') :
    ∃ x y : Nat, va = .lit (.nat x) ∧ vb = .lit (.nat y) ∧
      Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (Nat.gcd x y))) r :=
  eval_objNatBinOp (op := Nat.gcd) fc kp rfl rfl hsingle hk2o ho2k hfn
    (fun x y h0 r0 h1 _ _ hx hy evNN => by
      simp only [natE, mk, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evNN
      have hqObj : qualifyName objName = objQName := rfl
      have hqGcd : qualifyName "gcd_56" = qualified "gcd_56" := rfl
      rw [hqObj, hqGcd] at evNN
      obtain ⟨vg, evC, rfl⟩ := Gadgets.evalExpr_construct1_inv evNN
      obtain ⟨vx, vy, _, _, evX, evY, cal⟩ := Gadgets.evalExpr_call2_inv evC
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
      obtain ⟨rfl, hgcdLt, rfl⟩ := eval_gcd_56 fc hbc hsplit hu24 hu56 hsb hmul hdm hgcd hx hy cal
      exact ⟨Heap.Extends.refl _, .nat hgcdLt⟩)
    (fun x y px py h0 r0 h1 hpx hpy cal => kp.nat_gcd x y px py h0 r0 h1 hpx hpy cal)
    ha hb ev

theorem eval_objNatBit {P : Program} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    {fnName u64Op kpOp : String} {op : Nat → Nat → Nat}
    (hu64Q : qualifyName u64Op = u64Op) (hkpQ : qualifyName kpOp = kpOp)
    (hU64 : ∀ a b wa wb h r h', isU64Val a wa → isU64Val b wb →
      EvalFn world u64Op [wa, wb] h r h' → isU64Val (op a b) r ∧ h' = h)
    (hKP : ∀ a b pa pb h r h', RepLimbs h a pa → RepLimbs h b pb →
      EvalFn world kpOp [pa, pb] h r h' → Heap.Extends h h' ∧ RepLimbs h' (op a b) r)
    (hsingle : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hk2o : WorldHasFn world (qualified "klimbs_to_obj") ["p"] (qualifyExprF F klimbsToObjFn.body))
    (ho2k : WorldHasFn world (qualified "obj_to_klimbs") ["x"] (qualifyExprF F objToKlimbsFn.body))
    (hfn : WorldHasFn world (qualified fnName) ["a", "b"]
      (qualifyExprF F (objNatBitFn fnName u64Op kpOp).body))
    {va vb : Fir.Val} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa) (hb : BVR P objQName bytesQName h vb wb)
    (ev : EvalFn world (qualified fnName) [wa, wb] h r h') :
    ∃ x y : Nat, va = .lit (.nat x) ∧ vb = .lit (.nat y) ∧
      Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (op x y))) r :=
  eval_objNatBinOp (op := op) fc kp hkpQ rfl hsingle hk2o ho2k hfn
    (fun x y h0 r0 h1 _ _ hx hy evNN => by
      simp only [natE, mk, callE, vE, qualifyExprF, qualifyExpr, hu64Q, Aiur.Generic.Expr.map, List.map] at evNN
      have hqObj : qualifyName objName = objQName := rfl
      have hqTf : qualifyName "UInt64::to_field" = "UInt64::to_field" := rfl
      have hqFf : qualifyName "UInt64::from_field" = "UInt64::from_field" := rfl
      rw [hqObj, hqTf, hqFf] at evNN
      obtain ⟨vf, evTf, rfl⟩ := Gadgets.evalExpr_construct1_inv evNN
      obtain ⟨vw, _, evOp, calTf⟩ := Gadgets.evalExpr_call1_inv evTf
      obtain ⟨vwx, vwy, _, _, evX, evY, calOp⟩ := Gadgets.evalExpr_call2_inv evOp
      obtain ⟨vx', _, evX', calFfX⟩ := Gadgets.evalExpr_call1_inv evX
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX'
      obtain ⟨x', hx', hfx, hwx, rfl⟩ := kp.u64.from_field _ _ _ _ calFfX
      have hxEq : x = x' := fc.natCast_inj56 hx hx' (Value.field.inj hfx)
      subst hxEq
      obtain ⟨vy', _, evY', calFfY⟩ := Gadgets.evalExpr_call1_inv evY
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY'
      obtain ⟨y', hy', hfy, hwy, rfl⟩ := kp.u64.from_field _ _ _ _ calFfY
      have hyEq : y = y' := fc.natCast_inj56 hy hy' (Value.field.inj hfy)
      subst hyEq
      obtain ⟨hwr, rfl⟩ := hU64 x y vwx vwy _ _ _ hwx hwy calOp
      obtain ⟨hopLt, rfl, rfl⟩ := kp.u64.to_field (op x y) vw _ _ _ hwr calTf
      exact ⟨Heap.Extends.refl _, .nat hopLt⟩)
    hKP ha hb ev

theorem eval_objNatShr {P : Program} {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hbc : ByteCheckSpec world usePair) (kp : KernelPrimContracts world)
    (hsplit : WorldHasFn world (qualified "split_32_24") ["x"] (qualifyExprF F (split32_24Fn usePair).body))
    (hu24 : WorldHasFn world (qualified "check_u24") ["x"] (qualifyExprF F (checkU24Fn usePair).body))
    (hu56 : WorldHasFn world (qualified "check_u56") ["x"] (qualifyExprF F (checkU56Fn usePair).body))
    (hsb : WorldHasFn world (qualified "sub_borrow_56") ["x", "y"] (qualifyExprF F (subBorrow56Fn usePair).body))
    (hmul : WorldHasFn world (qualified "mul_56") ["x", "y"] (qualifyExprF F mul56Fn.body))
    (hdm : WorldHasFn world (qualified "divmod_56") ["x", "y"] (qualifyExprF F divmod56Fn.body))
    (hpl : WorldHasFn world (qualified "pow_56_loop") ["base", "exp", "acc"] (qualifyExprF F pow56LoopFn.body))
    (hpow : WorldHasFn world (qualified "pow_56") ["base", "exp"] (qualifyExprF F pow56Fn.body))
    (hshr : WorldHasFn world (qualified "shr_56") ["x", "k"] (qualifyExprF F shr56Fn.body))
    (hsingle : WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hk2o : WorldHasFn world (qualified "klimbs_to_obj") ["p"] (qualifyExprF F klimbsToObjFn.body))
    (ho2k : WorldHasFn world (qualified "obj_to_klimbs") ["x"] (qualifyExprF F objToKlimbsFn.body))
    (hfn : WorldHasFn world (qualified "obj_nat_shr") ["a", "b"] (qualifyExprF F objNatShrFn.body))
    {va vb : Fir.Val} {wa wb r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa) (hb : BVR P objQName bytesQName h vb wb)
    (ev : EvalFn world (qualified "obj_nat_shr") [wa, wb] h r h') :
    ∃ x y : Nat, va = .lit (.nat x) ∧ vb = .lit (.nat y) ∧
      Heap.Extends h h' ∧ BVR P objQName bytesQName h' (.lit (.nat (Nat.shiftRight x y))) r :=
  eval_objNatBinOp (op := Nat.shiftRight) fc kp rfl rfl hsingle hk2o ho2k hfn
    (fun x y h0 r0 h1 _ _ hx hy evNN => by
      simp only [natE, mk, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evNN
      have hqObj : qualifyName objName = objQName := rfl
      have hqShr : qualifyName "shr_56" = qualified "shr_56" := rfl
      rw [hqObj, hqShr] at evNN
      obtain ⟨vs, evC, rfl⟩ := Gadgets.evalExpr_construct1_inv evNN
      obtain ⟨vx, vy, _, _, evX, evY, cal⟩ := Gadgets.evalExpr_call2_inv evC
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evY
      obtain ⟨rfl, hlt, rfl⟩ := eval_shr_56 fc hbc hsplit hu24 hu56 hsb hmul hdm hpl hpow hshr hx hy cal
      exact ⟨Heap.Extends.refl _, .nat hlt⟩)
    (fun x y px py h0 r0 h1 hpx hpy cal =>
      let ⟨ext, hrc⟩ := kp.nat_shr x y px py h0 r0 h1 hpx hpy cal
      ⟨ext, hrc.toRepLimbs⟩)
    ha hb ev

theorem eval_objLowU8 {P : Program} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    (hfn : WorldHasFn world (qualified "obj_low_u8") ["a"] (qualifyExprF F objLowU8Fn.body))
    {va : Fir.Val} {wa r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa)
    (ev : EvalFn world (qualified "obj_low_u8") [wa] h r h') :
    ∃ n : Nat, va = .lit (.nat n) ∧ h' = h ∧ r = .field ((n % 256 : Nat) : F) := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_objLowU8) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  dsimp only [objLowU8Fn] at body
  rcases evalExpr_match_N_BN_inv ha body (fun _ _ e => evalExpr_qVar_eq_b e (by simp only [List.find?_cons, beq_self_eq_true])) with
    ⟨n, hn, rfl, rfl, evN⟩ | ⟨n, p, rfl, hp, rfl, evBN⟩
  · simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evN
    have hqU8 : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
    have hqFf : qualifyName "UInt64::from_field" = "UInt64::from_field" := rfl
    rw [hqU8, hqFf] at evN
    obtain ⟨vi, _, evI, calU8⟩ := Gadgets.evalExpr_call1_inv evN
    obtain ⟨vw, evW, hproj⟩ := Gadgets.evalExpr_index_inv evI
    obtain ⟨vx', _, evX', calFf⟩ := Gadgets.evalExpr_call1_inv evW
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX'
    obtain ⟨n', hn', hfeq, hu64, rfl⟩ := kp.u64.from_field _ _ _ _ calFf
    have hnEq : n = n' := fc.natCast_inj56 hn hn' (Value.field.inj hfeq)
    subst hnEq
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, _, _, _, _, _, _, _, rfl, rfl⟩ := hu64
    simp only [projectValue, List.getElem?_cons_zero, pure, Except.pure, Except.ok.injEq] at hproj
    subst hproj
    obtain ⟨rfl, rfl⟩ := kp.u8_to_field _ _ _ _ calU8
    have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 256 = b0 := by unfold U64.pack; omega
    exact ⟨_, rfl, rfl, by rw [hmod]⟩
  · simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evBN
    have hqLow : qualifyName "KernelPrim::klimbs_low_u8" = "KernelPrim::klimbs_low_u8" := rfl
    rw [hqLow] at evBN
    obtain ⟨vp', _, evP', cal⟩ := Gadgets.evalExpr_call1_inv evBN
    obtain ⟨hvp', rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evP'
    subst vp'
    obtain ⟨rfl, rfl⟩ := kp.klimbs_low_u8 n p _ _ _ hp cal
    exact ⟨n, rfl, rfl, rfl⟩

theorem eval_objLowU16 {P : Program} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    (hfn : WorldHasFn world (qualified "obj_low_u16") ["a"] (qualifyExprF F objLowU16Fn.body))
    {va : Fir.Val} {wa r : SourceValue F} {h h' : Heap F}
    (ha : BVR P objQName bytesQName h va wa)
    (ev : EvalFn world (qualified "obj_low_u16") [wa] h r h') :
    ∃ n : Nat, va = .lit (.nat n) ∧ h' = h ∧ r = .field ((n % 65536 : Nat) : F) := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv hfn
    (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_objLowU16) ev
  simp only [List.zip_cons_cons, List.zip_nil_right] at body
  dsimp only [objLowU16Fn] at body
  rcases evalExpr_match_N_BN_inv ha body (fun _ _ e => evalExpr_qVar_eq_b e (by simp only [List.find?_cons, beq_self_eq_true])) with
    ⟨n, hn, rfl, rfl, evN⟩ | ⟨n, p, rfl, hp, rfl, evBN⟩
  · obtain ⟨vw, _, evW, k1⟩ := evalExpr_qLet_bind_inv evN
    simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evW
    have hqFf : qualifyName "UInt64::from_field" = "UInt64::from_field" := rfl
    rw [hqFf] at evW
    obtain ⟨vx', _, evX', calFf⟩ := Gadgets.evalExpr_call1_inv evW
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evX'
    obtain ⟨n', hn', hfeq, hu64, rfl⟩ := kp.u64.from_field _ _ _ _ calFf
    have hnEq : n = n' := fc.natCast_inj56 hn hn' (Value.field.inj hfeq)
    subst hnEq
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, _, _, _, _, _, _, rfl, rfl⟩ := hu64
    simp only [addE, mulE, litE, callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at k1
    have hqU8 : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
    rw [hqU8] at k1
    obtain ⟨vl, vr, _, evL, evR, hadd⟩ := Gadgets.evalExpr_binary_inv k1
    obtain ⟨vi0, _, evI0, cal0⟩ := Gadgets.evalExpr_call1_inv evL
    obtain ⟨vu0, evU0, hp0⟩ := Gadgets.evalExpr_index_inv evI0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evU0
    simp only [projectValue, List.getElem?_cons_zero, pure, Except.pure, Except.ok.injEq] at hp0; subst hp0
    obtain ⟨rfl, rfl⟩ := kp.u8_to_field _ _ _ _ cal0
    obtain ⟨v256, vb1, _, ev256, evB1, hmul⟩ := Gadgets.evalExpr_binary_inv evR
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ev256
    obtain ⟨vi1, _, evI1, cal1⟩ := Gadgets.evalExpr_call1_inv evB1
    obtain ⟨vu1, evU1, hp1⟩ := Gadgets.evalExpr_index_inv evI1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evU1
    simp only [projectValue, List.getElem?_cons_succ, List.getElem?_cons_zero, pure, Except.pure, Except.ok.injEq] at hp1
    subst hp1
    obtain ⟨rfl, rfl⟩ := kp.u8_to_field _ _ _ _ cal1
    simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
    simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
    have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 65536 = b0 + 256 * b1 := by unfold U64.pack; omega
    exact ⟨_, rfl, rfl, by rw [hmod]; push_cast; rfl⟩
  · simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evBN
    have hqLow : qualifyName "KernelPrim::klimbs_low_u16" = "KernelPrim::klimbs_low_u16" := rfl
    rw [hqLow] at evBN
    obtain ⟨vp', _, evP', cal⟩ := Gadgets.evalExpr_call1_inv evBN
    obtain ⟨hvp', rfl⟩ := evalExpr_var_eq_b (by simp; rfl) evP'
    subst vp'
    obtain ⟨rfl, rfl⟩ := kp.klimbs_low_u16 n p _ _ _ hp cal
    exact ⟨n, rfl, rfl, rfl⟩

/-! ### Plainness & Mutual-Recursion Soundness of `bigDataToObjFn` and `bigObjToDataFn` -/

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_bigDataToObjFieldExpr (cx : BigCx) (hasBN : Bool) (fr : BigRep)
    (raw : Lower.Expr) (hraw : isPlainExpr raw = true) :
    isPlainExpr (bigDataToObjFieldExpr cx hasBN fr raw) = true := by
  unfold bigDataToObjFieldExpr
  cases fr with
  | bigNat => simp [callE, isPlainExpr, isPlainList, hraw]
  | base r =>
    cases r with
    | w64 =>
      cases hasBN
      · exact TypedGadgets.isPlainExpr_dataToObjFieldExpr cx.base .w64 raw hraw
      · simp [callE, isPlainExpr, isPlainList, hraw]
    | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
      exact TypedGadgets.isPlainExpr_dataToObjFieldExpr cx.base _ raw hraw

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_bigObjToDataFieldExpr (cx : BigCx) (hasBN : Bool) (fr : BigRep)
    (raw : Lower.Expr) (hraw : isPlainExpr raw = true) :
    isPlainExpr (bigObjToDataFieldExpr cx hasBN fr raw) = true := by
  unfold bigObjToDataFieldExpr
  cases fr with
  | bigNat => simp [callE, isPlainExpr, isPlainList, hraw]
  | base r =>
    cases r with
    | nat _ | w8 | w16 =>
      cases hasBN
      · simp only [Bool.false_eq_true, ↓reduceIte, BigRep.toBaseRep]
        exact TypedGadgets.isPlainExpr_objToDataFieldExpr cx.base _ raw hraw
      · simp [callE, isPlainExpr, isPlainList, hraw]
    | w32 | w64 =>
      cases hasBN
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact TypedGadgets.isPlainExpr_objToDataFieldExpr cx.base _ raw hraw
      · simp [callE, isPlainExpr, isPlainList, hraw]
    | irr | «enum» _ | data _ | obj =>
      exact TypedGadgets.isPlainExpr_objToDataFieldExpr cx.base _ raw hraw

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_bigDataToObjFn (cx : BigCx) (hasBN : Bool) (d : Nat) (D : DataDecl CtorKey) :
    isPlainExpr (bigDataToObjFn cx hasBN d D).body = true := by
  unfold bigDataToObjFn
  dsimp only [matchE, isPlainExpr]
  have hscr : isPlainExpr (if cx.isPtrData d then .load (vE "x") else vE "x") = true := by
    split <;> rfl
  rw [hscr, Bool.true_and, Lower.isPlainArms_iff]
  intro arm harm
  obtain ⟨⟨⟨k, fl⟩, ci⟩, _, hmap⟩ := List.mem_filterMap.mp harm
  cases hc : cx.fast.ctorEntry? cx.base.P k with
  | none => simp [hc] at hmap
  | some ie =>
    rcases ie with ⟨idx, entry⟩
    simp only [hc, Option.map_some, Option.some.injEq] at hmap
    subst hmap
    simp only [mk, isPlainExpr, Lower.isPlainList_iff, List.mem_map]
    rintro _ ⟨⟨⟨sh, fv⟩, fi⟩, _, rfl⟩
    apply isPlainExpr_bigDataToObjFieldExpr
    split <;> rfl

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_bigObjToDataFn (cx : BigCx) (hasBN : Bool) (d : Nat) (D : DataDecl CtorKey) :
    isPlainExpr (bigObjToDataFn cx hasBN d D).body = true := by
  unfold bigObjToDataFn
  dsimp only [matchE, vE, isPlainExpr]
  rw [Bool.true_and, Lower.isPlainArms_iff]
  intro arm harm
  obtain ⟨⟨⟨k, fl⟩, ci⟩, _, hmap⟩ := List.mem_filterMap.mp harm
  cases hc : cx.fast.ctorEntry? cx.base.P k with
  | none => simp [hc] at hmap
  | some ie =>
    rcases ie with ⟨idx, entry⟩
    simp only [hc, Option.map_some, Option.some.injEq] at hmap
    subst hmap
    have hfl : isPlainList (((fl.zip ((List.range fl.length).map localName)).zipIdx).map fun ((sh, fv), fi) =>
        let fr := cx.dataFieldRep d ci fi sh
        let typed := bigObjToDataFieldExpr cx hasBN fr (.load (vE fv))
        if cx.dataFieldNeedsPtr d fr then .store typed else typed) = true := by
      rw [Lower.isPlainList_iff]
      intro e he
      obtain ⟨⟨⟨sh, fv⟩, fi⟩, _, rfl⟩ := List.mem_map.mp he
      have ht := isPlainExpr_bigObjToDataFieldExpr cx hasBN (cx.dataFieldRep d ci fi sh) (.load (vE fv)) rfl
      dsimp only
      split <;> simp [isPlainExpr, ht]
    cases cx.isPtrData d with
    | true => simp only [↓reduceIte]; exact hfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hfl

omit [Field F] in
private theorem matchListWith_binds_b {world : World F} {h : Heap F} :
    ∀ (xs : List String) (vs : List (SourceValue F)),
      xs.length = vs.length →
      matchListWith (fun p v => world.matchPattern [] h p v)
        (xs.map (Aiur.Generic.Pattern.bind : String → Aiur.Generic.Pattern F)) vs =
        .ok (some (xs.zip vs))
  | [], [], _ => rfl
  | x :: xs, v :: vs, hlen => by
    have h1 : world.matchPattern [] h (.bind x) v = .ok (some [(x, v)]) := by
      simp [World.matchPattern, matchPatternWith]
    simp only [List.map_cons, matchListWith, h1, bind, Except.bind]
    rw [matchListWith_binds_b xs vs (Nat.succ.inj hlen)]
    rfl
  | [], _ :: _, hlen | _ :: _, [], hlen => by simp at hlen

omit [Field F] in
private theorem matchListWith_attach_eq_b {world : World F} {h : Heap F}
    {ps : List (Aiur.Generic.Pattern F)} {vs : List (SourceValue F)} :
    matchListWith (fun (p : {x // x ∈ ps}) v => matchPatternWith world.constant world.constDepth [] h p.1 v) ps.attach vs =
      matchListWith (fun p v => world.matchPattern [] h p v) ps vs := by
  induction ps generalizing vs with
  | nil => cases vs <;> rfl
  | cons p pt ih =>
    cases vs with
    | nil => rfl
    | cons v vt =>
      simp only [List.attach_cons, matchListWith, bind, Except.bind]
      dsimp only [World.matchPattern]
      cases matchPatternWith world.constant world.constDepth [] h p v with
      | error _ => rfl
      | ok o => cases o with
        | none => rfl
        | some b =>
          have hmap : matchListWith (fun (x : {x // x ∈ p :: pt}) v0 => matchPatternWith world.constant world.constDepth [] h x.1 v0)
              (List.map (fun x => ⟨x.1, List.mem_cons_of_mem p x.2⟩) pt.attach) vt =
              matchListWith (fun (x : {x // x ∈ pt}) v0 => matchPatternWith world.constant world.constDepth [] h x.1 v0) pt.attach vt := by
            clear ih
            generalize pt.attach = l
            induction l generalizing vt with
            | nil => cases vt <;> rfl
            | cons x xt ihl =>
              cases vt with
              | nil => rfl
              | cons v1 vt1 =>
                simp only [List.map_cons, matchListWith, bind, Except.bind]
                cases matchPatternWith world.constant world.constDepth [] h x.1 v1 with
                | error _ => rfl
                | ok o1 => cases o1 with
                  | none => rfl
                  | some _ => simp only [ihl]
          dsimp only [World.matchPattern] at ih
          rw [hmap, ih]

omit [Field F] [DecidableEq F] in
private theorem repOf_eq_data_valid_b {P : Program} {cert : ShapeCert} {feat : Features}
    {s : Shape} {d : Nat} (h : repOf P cert feat s = .data d) :
    validData P cert d = true := by
  cases s with
  | data d' =>
    simp only [repOf] at h
    by_cases hv : validData P cert d' = true
    · simp only [hv, ↓reduceIte, Rep.data.injEq] at h
      exact h ▸ hv
    · simp [hv] at h
  | natLt b =>
    simp only [repOf] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  | «enum» _ =>
    simp only [repOf] at h
    split at h <;> cases h
  | word w => cases w <;> cases h
  | _ => cases h

omit [Field F] [DecidableEq F] in
private theorem zipIdx_start_shift {α : Type} :
    ∀ (xs : List α) (n : Nat),
      xs.zipIdx n = (xs.zipIdx 0).map fun (a, i) => (a, n + i)
  | [], _ => rfl
  | x :: xs, n => by
    simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero]
    congr 1
    rw [zipIdx_start_shift xs (n + 1), zipIdx_start_shift xs 1, List.map_map]
    apply List.map_congr_left
    intro p _
    simp [Nat.add_assoc, Nat.add_comm 1 p.2]

/-- Mutually recursive backward simulation of `bigDataToObjFn` (`coerce_d<d>_to_obj`) and
`bigObjToDataFn` (`coerce_obj_to_d<d>`) for all valid data types `d`, by strong induction
on `EvalFnN` call depth `dDepth`. -/
theorem eval_bigDataCoerce_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true)
    (hwf : cert.WF)
    (hdemDC : lp.demand.needDataCoerce = true) :
    ∀ dDepth : Nat,
      (∀ d w r h h' v,
        (bigFast P cert).validDataArr.getD d false = true →
        BTVR P cert plan (bigFast P cert) h (.base (.data d)) v w →
        EvalFnN world dDepth (qualified (dataToObjFnName d)) [w] h r h' →
        BTVR P cert plan (bigFast P cert) h' (.base .obj) v r ∧ Heap.Extends h h') ∧
      (∀ d w r h h' v,
        (bigFast P cert).validDataArr.getD d false = true →
        BTVR P cert plan (bigFast P cert) h (.base .obj) v w →
        CoerceTargetOk P cert (scanFeatures P) (.data d) v →
        EvalFnN world dDepth (qualified (objToDataFnName d)) [w] h r h' →
        BTVR P cert plan (bigFast P cert) h' (.base (.data d)) v r ∧ Heap.Extends h h') := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  have hfok : fastRepEnvOk P cert feat fast = true := bigCoreProgram_fastOk hbc
  have hnd := ps.namesNd
  have hdn := fastRepEnvOk_dataCtorsNodup hfok
  have kp : KernelPrimContracts world := lw.kprim ps.planNe
  have hzipMem : ∀ {α : Type} (l : List α) (n : Nat) (x : α × Nat),
      x ∈ l.zipIdx n → n ≤ x.2 ∧ l[x.2 - n]? = some x.1 := by
    intro α l; induction l with
    | nil => intro _ _ hx; cases hx
    | cons a tl ihl =>
      intro n x hx
      simp only [List.zipIdx_cons, List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact ⟨Nat.le_refl _, by simp⟩
      · obtain ⟨hle, hget⟩ := ihl (n + 1) x htl
        have hpos : x.2 - n = (x.2 - (n + 1)) + 1 := by omega
        rw [hpos, List.getElem?_cons_succ]
        exact ⟨by omega, hget⟩
  intro dDepth
  induction dDepth using Nat.strongRecOn with
  | ind dDepth ih =>
    -- Field-level `bigDataToObjFieldExpr` backward simulation using `ih` for nested `.data`
    have hFieldToObj : ∀ (fr : BigRep) (raw : Lower.Expr) (loc : Environment F Nat)
        (h0 h1 : Heap F) (wObj : SourceValue F) (v : Fir.Val),
        isBigCoreRep fr = true →
        (fr = .bigNat → ps.stFinal.needBigNat = true) →
        (∀ d', fr = .base (.data d') → fast.validDataArr.getD d' false = true) →
        EvalExprN world dDepth [] loc (qualifyExprF F (bigDataToObjFieldExpr cx ps.stFinal.needBigNat fr raw)) h0 wObj h1 →
        (∀ w0 hm, EvalExprN world dDepth [] loc (qualifyExprF F raw) h0 w0 hm →
          BTVR P cert plan fast hm fr v w0 ∧ Heap.Extends h0 hm) →
        BTVR P cert plan fast h1 (.base .obj) v wObj ∧ Heap.Extends h0 h1 := by
      intro fr raw loc h0 h1 wObj v hcore hbnOf hvData ev hraw
      cases fr with
      | bigNat =>
        simp only [bigDataToObjFieldExpr, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
        have hqK2O : qualifyName "klimbs_to_obj" = qualified "klimbs_to_obj" := rfl
        rw [hqK2O] at ev
        obtain ⟨_, vp, hm, _, evRaw, cal⟩ := evalExprN_call1_inv ev
        obtain ⟨hb, ext1⟩ := hraw vp hm evRaw
        obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hb
        have hbig : ps.stFinal.needBigNat = true := hbnOf rfl
        obtain ⟨rfl, hbvr⟩ := eval_klimbsToObj kp
          (ps.hasKlimbsSingleToObj lw (Or.inr ⟨hdemDC, hbig⟩))
          (ps.hasKlimbsToObj lw (Or.inr ⟨hdemDC, hbig⟩)) hp cal.toEvalFn
        exact ⟨.obj hbvr, ext1⟩
      | base r =>
        cases r with
        | w32 | w64 => simp [isBigCoreRep, isNatCoreRep] at hcore
        | irr =>
          simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, seqE, erasedE, mk,
            qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, evRaw, evEr⟩ := evalExprN_let_wildcard_inv ev
          obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
          obtain ⟨rfl, _⟩ := BTVR_irr_inv hb
          have hqObj : qualifyName objName = objQName := rfl
          rw [hqObj] at evEr
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evEr
          cases hargs
          exact ⟨.obj .erased, ext1⟩
        | nat _ | w8 | w16 =>
          simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, natE, mk,
            qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
          have hqObj : qualifyName objName = objQName := rfl
          rw [hqObj] at ev
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
          cases hargs with | cons evRaw htl =>
          cases htl
          obtain ⟨hb, ext1⟩ := hraw _ _ evRaw
          obtain ⟨n, _, hn, rfl, rfl⟩ := hb.fieldNat_inv rfl
          exact ⟨.obj (.nat hn), ext1⟩
        | «enum» ind =>
          simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, matchE,
            qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
          obtain ⟨ks, c, idx, entry, hE, hmem, hget, hkey, har, rfl, rfl⟩ := BTVR_enum_inv hb
          have hselArm : ∀ (l : List CtorKey) (bs0 : Environment F Nat) (b0 : Aiur.Generic.Expr F),
              (∀ k ∈ l, k ∈ ks) →
              SourceSemantics.selectArm world [] hm (.construct (enumQName ind) (ctorNameOf idx c.key) [])
                (((l.filterMap fun k =>
                    (cx.base.ctorEntry? k).map fun (idx', entry') =>
                      (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx' entry'.key) [],
                        mk (ctorNameOf idx' entry'.key) [])).map
                  fun a => (qualifyPat a.1, qualifyExpr a.2)).map
                  fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) =
                .ok (some (bs0, b0)) →
              ∃ idx' entry', P.ctors[idx']? = some entry' ∧ entry'.key = c.key ∧
                ctorNameOf idx' entry'.key = ctorNameOf idx c.key ∧
                b0 = qualifyExprF F (mk (ctorNameOf idx' entry'.key) []) := by
            intro l; induction l with
            | nil => intro _ _ _ hs; cases hs
            | cons k kt ihl =>
              intro bs0 b0 hsub hs
              simp only [List.filterMap_cons] at hs
              cases hce : cx.base.ctorEntry? k with
              | none =>
                simp only [hce, Option.map_none] at hs
                exact ihl bs0 b0 (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
              | some ie =>
                rcases ie with ⟨idx', entry'⟩
                simp only [hce, Option.map_some, List.map_cons] at hs
                have hqE : qualifyName (enumName ind) = enumQName ind := qualifyName_enumName ind
                simp only [SourceSemantics.selectArm, qualifyPat, qualifyTy, hqE,
                  Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName,
                  Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte,
                  List.length_nil, bne_self_eq_false, Bool.false_or, Bool.or_false,
                  bind, Except.bind, pure, Except.pure] at hs
                by_cases hcn : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = true
                · simp only [hcn, ↓reduceIte] at hs
                  exact ihl bs0 b0 (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
                · have hcnf : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = false :=
                    Bool.eq_false_iff.mpr hcn
                  rw [hcnf] at hs
                  simp [matchListWith] at hs
                  obtain ⟨_, rfl⟩ := hs
                  have hnmEq : ctorNameOf idx c.key = ctorNameOf idx' entry'.key := bne_eq_false_iff_eq.mp hcnf
                  obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
                  obtain ⟨_, hkeq⟩ := objCtorNames_idx_inj hnd hget hget' hkey rfl hnmEq
                  exact ⟨idx', entry', hget', hkeq.symm, hnmEq.symm, rfl⟩
          have hgetD : (cx.base.cert.enum? ind).getD [] = ks := by simp [cx, hE]
          rw [hgetD] at hsel
          obtain ⟨idx', entry', hget', hkey', hnmEq, rfl⟩ := hselArm ks bs body (fun _ hx => hx) hsel
          simp only [mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evB
          have hqObj : qualifyName objName = objQName := rfl
          rw [hqObj] at evB
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
          cases hargs
          rw [hnmEq]
          exact ⟨.obj (.ctor hget hkey (by simp [har]) .nil), ext1⟩
        | data d' =>
          simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, callE,
            qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
          have hqD : qualifyName (dataToObjFnName d') = qualified (dataToObjFnName d') := TypedGadgets.qualifyName_dataToObjFnName d'
          rw [hqD] at ev
          obtain ⟨dSub, w0, hm, hdSub, evRaw, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
          obtain ⟨hbObj, ext2⟩ := (ih dSub hdSub).1 d' w0 wObj hm h1 v (hvData d' rfl) hb cal
          exact ⟨hbObj, ext1.trans ext2⟩
        | obj =>
          simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr] at ev
          exact hraw wObj h1 ev
    -- Field-level `bigObjToDataFieldExpr` backward simulation using `ih` for nested `.data`
    have hFieldToData : ∀ (fr : BigRep) (raw : Lower.Expr) (loc : Environment F Nat)
        (h0 h1 : Heap F) (wOut : SourceValue F) (v : Fir.Val),
        isBigCoreRep fr = true →
        (fr = .bigNat → ps.stFinal.needBigNat = true) →
        (∀ d', fr = .base (.data d') → fast.validDataArr.getD d' false = true) →
        (∀ r, fr = .base r → CoerceTargetOk P cert feat r v) →
        EvalExprN world dDepth [] loc (qualifyExprF F (bigObjToDataFieldExpr cx ps.stFinal.needBigNat fr raw)) h0 wOut h1 →
        (∀ w0 hm, EvalExprN world dDepth [] loc (qualifyExprF F raw) h0 w0 hm →
          BTVR P cert plan fast hm (.base .obj) v w0 ∧ Heap.Extends h0 hm) →
        BTVR P cert plan fast h1 fr v wOut ∧ Heap.Extends h0 h1 := by
      intro fr raw loc h0 h1 wOut v hcore hbnOf hvData htok ev hraw
      cases fr with
      | bigNat =>
        simp only [bigObjToDataFieldExpr, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
        have hqO2K : qualifyName "obj_to_klimbs" = qualified "obj_to_klimbs" := rfl
        rw [hqO2K] at ev
        obtain ⟨_, w0, hm, _, evRaw, cal⟩ := evalExprN_call1_inv ev
        obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
        have hbig : ps.stFinal.needBigNat = true := hbnOf rfl
        obtain ⟨n, rfl, ext2, hlimbs⟩ := eval_objToKlimbs fc kp
          (ps.hasObjToKlimbs lw (Or.inr ⟨hdemDC, hbig⟩)) (BTVR_obj_inv hb) cal.toEvalFn
        exact ⟨.bigNat hlimbs, ext1.trans ext2⟩
      | base r =>
        have htokR : CoerceTargetOk P cert feat r v := htok r rfl
        cases r with
        | w32 | w64 => simp [isBigCoreRep, isNatCoreRep] at hcore
        | irr =>
          simp only [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr, matchE, pC,
            qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
            Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
          have hvr := BTVR_obj_inv hb
          have hqObj : qualifyName objName = objQName := rfl
          have hcn := constructorName_objQName
          rw [hqObj] at hsel
          cases hvr with
          | erased =>
            simp [SourceSemantics.selectArm, matchPattern_obj_nil] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv evB
            exact ⟨.irr, ext1⟩
          | nat _ | natBig _ | str _ =>
            simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
          | @ctor c idx _ _ _ _ _ _ _ =>
            have hne := bne_iff_ne.mpr (Lower.ctorNameOf_ne_E idx c.key)
            simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn, hne] at hsel
        | nat b =>
          cases hbn : ps.stFinal.needBigNat with
          | true =>
            simp only [bigObjToDataFieldExpr, hbn, ↓reduceIte, callE, qualifyExprF, qualifyExpr,
              Aiur.Generic.Expr.map, List.map] at ev
            have hqO2F : qualifyName "obj_to_field" = qualified "obj_to_field" := rfl
            rw [hqO2F] at ev
            obtain ⟨_, w0, hm, _, evRaw, cal⟩ := evalExprN_call1_inv ev
            obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
            obtain ⟨n, rfl, hn, rfl, ext2⟩ := eval_objToField kp
              (ps.hasObjToField lw (Or.inr ⟨hdemDC, hbn⟩)) (BTVR_obj_inv hb) cal.toEvalFn
            exact ⟨.nat (htokR.nat_bound hn), ext1.trans ext2⟩
          | false =>
            simp only [bigObjToDataFieldExpr, BigRep.toBaseRep, hbn, Bool.false_eq_true, ↓reduceIte,
              TypedLower.objToDataFieldExpr, matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyTy, objTy, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
            obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
            have hvr := BTVR_obj_inv hb
            have hqObj : qualifyName objName = objQName := rfl
            have hcn := constructorName_objQName
            rw [hqObj] at hsel
            cases hvr with
            | @nat n hn =>
              simp [SourceSemantics.selectArm, matchPattern_obj_bind1] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
              simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨_, rfl⟩ := hl
              exact ⟨.nat (htokR.nat_bound hn), ext1⟩
            | erased =>
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
            | natBig _ =>
              rw [selectArm_obj_bind1_ne (by decide)] at hsel
              exact False.elim (selectArm_nil_ne_some hsel)
            | str _ =>
              rw [selectArm_obj_bind1_ne (by decide)] at hsel
              exact False.elim (selectArm_nil_ne_some hsel)
            | @ctor c idx _ _ _ _ _ _ _ =>
              have hne := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx c.key)
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn, hne] at hsel
        | w8 =>
          cases hbn : ps.stFinal.needBigNat with
          | true =>
            simp only [bigObjToDataFieldExpr, hbn, ↓reduceIte, callE, qualifyExprF, qualifyExpr,
              Aiur.Generic.Expr.map, List.map] at ev
            have hqO2F : qualifyName "obj_to_field" = qualified "obj_to_field" := rfl
            rw [hqO2F] at ev
            obtain ⟨_, w0, hm, _, evRaw, cal⟩ := evalExprN_call1_inv ev
            obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
            obtain ⟨n, rfl, _, rfl, ext2⟩ := eval_objToField kp
              (ps.hasObjToField lw (Or.inr ⟨hdemDC, hbn⟩)) (BTVR_obj_inv hb) cal.toEvalFn
            exact ⟨.w8 htokR.w8_bound, ext1.trans ext2⟩
          | false =>
            simp only [bigObjToDataFieldExpr, BigRep.toBaseRep, hbn, Bool.false_eq_true, ↓reduceIte,
              TypedLower.objToDataFieldExpr, matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyTy, objTy, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
            obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
            have hvr := BTVR_obj_inv hb
            have hqObj : qualifyName objName = objQName := rfl
            have hcn := constructorName_objQName
            rw [hqObj] at hsel
            cases hvr with
            | @nat n _ =>
              simp [SourceSemantics.selectArm, matchPattern_obj_bind1] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
              simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨_, rfl⟩ := hl
              exact ⟨.w8 htokR.w8_bound, ext1⟩
            | erased =>
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
            | natBig _ =>
              rw [selectArm_obj_bind1_ne (by decide)] at hsel
              exact False.elim (selectArm_nil_ne_some hsel)
            | str _ =>
              rw [selectArm_obj_bind1_ne (by decide)] at hsel
              exact False.elim (selectArm_nil_ne_some hsel)
            | @ctor c idx _ _ _ _ _ _ _ =>
              have hne := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx c.key)
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn, hne] at hsel
        | w16 =>
          cases hbn : ps.stFinal.needBigNat with
          | true =>
            simp only [bigObjToDataFieldExpr, hbn, ↓reduceIte, callE, qualifyExprF, qualifyExpr,
              Aiur.Generic.Expr.map, List.map] at ev
            have hqO2F : qualifyName "obj_to_field" = qualified "obj_to_field" := rfl
            rw [hqO2F] at ev
            obtain ⟨_, w0, hm, _, evRaw, cal⟩ := evalExprN_call1_inv ev
            obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
            obtain ⟨n, rfl, _, rfl, ext2⟩ := eval_objToField kp
              (ps.hasObjToField lw (Or.inr ⟨hdemDC, hbn⟩)) (BTVR_obj_inv hb) cal.toEvalFn
            exact ⟨.w16 htokR.w16_bound, ext1.trans ext2⟩
          | false =>
            simp only [bigObjToDataFieldExpr, BigRep.toBaseRep, hbn, Bool.false_eq_true, ↓reduceIte,
              TypedLower.objToDataFieldExpr, matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyTy, objTy, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
            obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
            have hvr := BTVR_obj_inv hb
            have hqObj : qualifyName objName = objQName := rfl
            have hcn := constructorName_objQName
            rw [hqObj] at hsel
            cases hvr with
            | @nat n _ =>
              simp [SourceSemantics.selectArm, matchPattern_obj_bind1] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
              simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨_, rfl⟩ := hl
              exact ⟨.w16 htokR.w16_bound, ext1⟩
            | erased =>
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
            | natBig _ =>
              rw [selectArm_obj_bind1_ne (by decide)] at hsel
              exact False.elim (selectArm_nil_ne_some hsel)
            | str _ =>
              rw [selectArm_obj_bind1_ne (by decide)] at hsel
              exact False.elim (selectArm_nil_ne_some hsel)
            | @ctor c idx _ _ _ _ _ _ _ =>
              have hne := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx c.key)
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn, hne] at hsel
        | «enum» ind =>
          simp only [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr, matchE,
            qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
          have hvr := BTVR_obj_inv hb
          obtain ⟨ks, c0, hE, hmem0, rfl⟩ := htokR.enum_inv
          have hselArm : ∀ (l : List CtorKey) (bs0 : Environment F Nat) (b0 : Aiur.Generic.Expr F),
              (∀ k ∈ l, k ∈ ks) →
              SourceSemantics.selectArm world [] hm w0
                (((l.filterMap fun k =>
                    (cx.base.ctorEntry? k).map fun (idx', entry') =>
                      (pC (ctorNameOf idx' entry'.key) [],
                        Aiur.Generic.Expr.construct (enumName ind) (some []) (ctorNameOf idx' entry'.key) [])).map
                  fun a => (qualifyPat a.1, qualifyExpr a.2)).map
                  fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) =
                .ok (some (bs0, b0)) →
              ∃ k idx' entry', k ∈ ks ∧ P.ctors[idx']? = some entry' ∧ entry'.key = k ∧
                w0 = .construct objQName (ctorNameOf idx' entry'.key) [] ∧
                b0 = qualifyExprF F (.construct (enumName ind) (some []) (ctorNameOf idx' entry'.key) []) := by
            intro l; induction l with
            | nil => intro _ _ _ hs; cases hs
            | cons k kt ihl =>
              intro bs0 b0 hsub hs
              simp only [List.filterMap_cons] at hs
              cases hce : cx.base.ctorEntry? k with
              | none =>
                simp only [hce, Option.map_none] at hs
                exact ihl bs0 b0 (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
              | some ie =>
                rcases ie with ⟨idx', entry'⟩
                simp only [hce, Option.map_some, List.map_cons] at hs
                have hqObj : qualifyName objName = objQName := rfl
                cases w0 with
                | field _ | tuple _ | ptr _ _ =>
                  simp only [SourceSemantics.selectArm, pC, qualifyPat, qualifyTy, objTy, hqObj,
                    Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
                    bind, Except.bind, pure, Except.pure] at hs
                  exact ihl bs0 b0 (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
                | construct en cn ps0 =>
                  simp only [SourceSemantics.selectArm, pC, qualifyPat, qualifyTy, objTy, hqObj,
                    Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName,
                    Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte,
                    List.length_nil, bind, Except.bind, pure, Except.pure] at hs
                  by_cases hcond : (en != objQName || cn != ctorNameOf idx' entry'.key || (0 != ps0.length)) = true
                  · simp only [hcond, ↓reduceIte] at hs
                    exact ihl bs0 b0 (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
                  · have hcf0 : (en != objQName || cn != ctorNameOf idx' entry'.key || (0 != ps0.length)) = false :=
                      Bool.eq_false_iff.mpr hcond
                    rw [hcf0] at hs
                    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
                    obtain ⟨⟨rfl, rfl⟩, hlen0⟩ := hcf0
                    have hpsNil : ps0 = [] := List.eq_nil_of_length_eq_zero hlen0.symm
                    subst hpsNil
                    simp [matchListWith] at hs
                    obtain ⟨_, rfl⟩ := hs
                    obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
                    exact ⟨k, idx', entry', hsub k List.mem_cons_self, hget', hkey', rfl, rfl⟩
          have hgetD : (cx.base.cert.enum? ind).getD [] = ks := by simp [cx, hE]
          rw [hgetD] at hsel
          obtain ⟨k, idx', entry', hkMem, hget', hkey', rfl, rfl⟩ := hselArm ks bs body (fun _ hx => hx) hsel
          obtain ⟨c1, fs1, hvEq, hc1Key, hflen1, hvrs1⟩ := BVR_ctor_inv hnd hget' hvr
          obtain ⟨rfl, rfl⟩ := Fir.Val.ctor.inj hvEq
          have har0 : entry'.arity = 0 := by simpa using hflen1.symm
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evB
          have hqE : qualifyName (enumName ind) = enumQName ind := qualifyName_enumName ind
          rw [hqE] at evB
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
          cases hargs
          rw [← hc1Key]
          exact ⟨.enumVal hE (hc1Key.symm ▸ hkey'.symm ▸ hkMem) hget' hc1Key.symm har0, ext1⟩
        | data d' =>
          simp only [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr, callE,
            qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
          have hqD : qualifyName (objToDataFnName d') = qualified (objToDataFnName d') := TypedGadgets.qualifyName_objToDataFnName d'
          rw [hqD] at ev
          obtain ⟨dSub, w0, hm, hdSub, evRaw, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
          obtain ⟨hbData, ext2⟩ := (ih dSub hdSub).2 d' w0 wOut hm h1 v (hvData d' rfl) hb htokR cal
          exact ⟨hbData, ext1.trans ext2⟩
        | obj =>
          simp only [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr] at ev
          exact hraw wOut h1 ev
    -- Helper: properties of `cx.dataFieldRep d ci fi sh` for any valid data field
    have hFieldProps : ∀ {d ci fi : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape},
        cert.data? d = some D → fast.validDataArr.getD d false = true →
        D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
        isBigCoreRep (cx.dataFieldRep d ci fi sh) = true ∧
        (cx.dataFieldRep d ci fi sh = .bigNat → ps.stFinal.needBigNat = true) ∧
        (∀ d', cx.dataFieldRep d ci fi sh = .base (.data d') → fast.validDataArr.getD d' false = true) ∧
        (∀ r, cx.dataFieldRep d ci fi sh = .base r → r = repOf P cert feat sh) := by
      intro d ci fi D k fl sh hD hv hc hsh
      have hctMem : (k, fl) ∈ D.ctors := List.mem_of_getElem? hc
      have hshMem : sh ∈ fl := List.mem_of_getElem? hsh
      obtain ⟨hrepEq, hcoreRep⟩ := (fastRepEnvOk_dataField hfok hD hctMem).2 sh hshMem
      have hfrCore : isBigCoreRep (cx.dataFieldRep d ci fi sh) = true := by
        unfold BigCx.dataFieldRep
        rw [hrepEq]
        cases hrr : repOf P cert feat sh with
        | nat _ =>
          by_cases hbf : plan.isBigDataField d ci fi = true <;>
            simp [cx, hbf, isBigCoreRep, isNatCoreRep]
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
          rw [hrr] at hcoreRep; exact hcoreRep
      have hfrBase : ∀ r, cx.dataFieldRep d ci fi sh = .base r → r = repOf P cert feat sh := by
        intro r hr
        unfold BigCx.dataFieldRep at hr
        rw [hrepEq] at hr
        cases hrr : repOf P cert feat sh with
        | nat b =>
          rw [hrr] at hr
          by_cases hbf : plan.isBigDataField d ci fi = true
          · simp [cx, hbf] at hr
          · simp [cx, hbf] at hr; exact hr.symm
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
          rw [hrr] at hr; simp only [BigRep.base.injEq] at hr; exact hr.symm
      refine ⟨hfrCore, fun hbig => ps.needBigNat_of_bigDataField hbc hD hv hc hsh hbig, ?_, hfrBase⟩
      intro d' hd'
      have hrepD := hfrBase (.data d') hd'
      rw [fastRepEnvOk_validData hfok d']
      exact repOf_eq_data_valid_b hrepD.symm
    constructor
    · -- Part 1: `coerce_d<d>_to_obj` (`bigDataToObjFn`)
      intro d w r h h' v hv hbtvr evFn
      obtain ⟨D, ci, c, fl, fs, idx, entry, ws, hD, hciGet, hget, hkey, hflen, hflLen, hfields, hnode, rfl⟩ :
          ∃ D ci c fl fs idx entry ws,
            cert.data? d = some D ∧ D.ctors[ci]? = some (c.key, fl) ∧ P.ctors[idx]? = some entry ∧
            entry.key = c.key ∧ fs.length = entry.arity ∧ fl.length = entry.arity ∧
            BTVRDataFields P cert plan fast h d ci 0 fl fs ws ∧
            ((fast.isPtrData d = false ∧ w = .construct (dataQName d) (ctorNameOf idx c.key) ws) ∨
             (fast.isPtrData d = true ∧ ∃ addr,
               w = .ptr (.enum (dataQName d)) addr ∧
               h[addr]? = some (.construct (dataQName d) (ctorNameOf idx c.key) ws))) ∧
            v = .ctor c fs := by
        rcases BTVR_data_unbox hbtvr with
          ⟨hnp, ci, D, c, fl, idx, entry, fs, ws, hD, hciGet, hget, hkey, hflen, hflLen, hfields, hv, hw⟩ |
          ⟨hp, addr, wNode, hw, hat, ci, D, c, fl, idx, entry, fs, ws, hD, hciGet, hget, hkey, hflen, hflLen, hfields, hv, hwNode⟩
        · exact ⟨D, ci, c, fl, fs, idx, entry, ws, hD, hciGet, hget, hkey, hflen, hflLen, hfields,
            Or.inl ⟨hnp, hw⟩, hv⟩
        · exact ⟨D, ci, c, fl, fs, idx, entry, ws, hD, hciGet, hget, hkey, hflen, hflLen, hfields,
            Or.inr ⟨hp, addr, hw, hwNode ▸ hat⟩, hv⟩
      obtain ⟨_, evBody⟩ := evalFnN_plain_inv (ps.hasBigDataToObj lw hdemDC hD hv)
        (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_bigDataToObjFn cx ps.stFinal.needBigNat d D) evFn
      simp only [List.zip_cons_cons, List.zip_nil_right] at evBody
      have hscrutEq : ∀ w0 hm,
          EvalExprN world dDepth [] [("x", w)]
            (qualifyExprF F (if cx.isPtrData d then .load (vE "x") else vE "x")) h w0 hm →
          w0 = .construct (dataQName d) (ctorNameOf idx c.key) ws ∧ hm = h := by
        intro w0 hm evS
        rcases hnode with ⟨hnp, rfl⟩ | ⟨hp, addr, rfl, hat⟩
        · have hnp' : cx.isPtrData d = false := hnp
          simp only [hnp', Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF, qualifyExpr,
            Aiur.Generic.Expr.map] at evS
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evS
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
          exact ⟨hl.2.symm, rfl⟩
        · have hp' : cx.isPtrData d = true := hp
          simp only [hp', ↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evS
          obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv evS
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨_, rfl⟩ := hl
          simp [loadValue, hat] at hload
          exact ⟨hload.symm, rfl⟩
      simp only [bigDataToObjFn, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evBody
      obtain ⟨w0, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv evBody
      obtain ⟨hw0, hhm⟩ := hscrutEq w0 hm evX
      subst w0; subst hm
      -- Invert `selectArm` over `D.ctors.zipIdx.filterMap`
      have harmsInv : ∀ (cs : List ((CtorKey × List Shape) × Nat)) (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
          (∀ x ∈ cs, D.ctors[x.2]? = some x.1) →
          SourceSemantics.selectArm world [] h (.construct (dataQName d) (ctorNameOf idx c.key) ws)
            ((cs.filterMap fun ((k, fl'), ci') =>
              (cx.fast.ctorEntry? P k).map fun (idx', entry') =>
                let nm := ctorNameOf idx' entry'.key
                let fvars := (List.range fl'.length).map localName
                let fieldExprs := (fl'.zip fvars).zipIdx.map fun ((sh, fv), fi) =>
                  let fr := cx.dataFieldRep d ci' fi sh
                  let raw : Lower.Expr :=
                    if cx.dataFieldNeedsPtr d fr then .load (vE fv) else vE fv
                  Aiur.Generic.Expr.store (bigDataToObjFieldExpr cx ps.stFinal.needBigNat fr raw)
                (Aiur.Generic.Pattern.construct (.named (dataName d) []) nm (fvars.map .bind),
                  mk nm fieldExprs)).map
              fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
          let fvars := (List.range fl.length).map localName
          let fes := (fl.zip fvars).zipIdx.map fun ((sh, fv), fi) =>
            let fr := cx.dataFieldRep d ci fi sh
            let raw : Lower.Expr :=
              if cx.dataFieldNeedsPtr d fr then .load (vE fv) else vE fv
            Aiur.Generic.Expr.store (bigDataToObjFieldExpr cx ps.stFinal.needBigNat fr raw)
          bs = fvars.zip ws ∧ body = qualifyExprF F (mk (ctorNameOf idx c.key) fes) := by
        intro cs; induction cs with
        | nil => intro _ _ _ hs; cases hs
        | cons cf ct ihc =>
          intro bs body hsub hs
          rcases cf with ⟨⟨k, fl'⟩, ci'⟩
          simp only [List.filterMap_cons] at hs
          cases hce : cx.fast.ctorEntry? P k with
          | none =>
            simp only [hce, Option.map_none] at hs
            exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
          | some ie =>
            rcases ie with ⟨idx', entry'⟩
            simp only [hce, Option.map_some, List.map_cons] at hs
            set fvs := (List.range fl'.length).map localName
            have hpatMap :
                List.map (Aiur.Generic.Pattern.map Nat.cast)
                  (List.map qualifyPat (fvs.map Aiur.Generic.Pattern.bind)) =
                fvs.map (Aiur.Generic.Pattern.bind : String → Aiur.Generic.Pattern F) := by
              induction fvs with
              | nil => rfl
              | cons _ _ _ => simp [qualifyPat, Aiur.Generic.Pattern.map]
            have hqD : qualifyName (dataName d) = dataQName d := qualifyName_dataName d
            simp only [SourceSemantics.selectArm, qualifyPatF, qualifyPat, qualifyTy,
              hqD, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
              List.map_nil, List.isEmpty_nil, ↓reduceIte, bne_self_eq_false, Bool.false_or,
              hpatMap, List.length_map, bind, Except.bind, pure, Except.pure] at hs
            by_cases hcond : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key || fvs.length != ws.length) = true
            · simp only [hcond, ↓reduceIte] at hs
              exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
            · have hcf0 : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key || fvs.length != ws.length) = false :=
                Bool.eq_false_iff.mpr hcond
              rw [hcf0] at hs
              simp only [Bool.false_eq_true, ↓reduceIte] at hs
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
              obtain ⟨hnmEq, hlenEq⟩ := hcf0
              rw [matchListWith_attach_eq_b, matchListWith_binds_b fvs ws hlenEq] at hs
              simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              have hci'Get : D.ctors[ci']? = some (k, fl') := hsub ((k, fl'), ci') List.mem_cons_self
              have hceStd : ctorEntry? P k = some (idx', entry') := by
                rw [← (fastRepEnvOk_dataField hfok hD (List.mem_of_getElem? hci'Get)).1]; exact hce
              obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hceStd
              obtain ⟨rfl, hcEqKey⟩ := objCtorNames_idx_inj hnd hget hget' hkey rfl hnmEq
              have hkEq : k = c.key := hkey'.symm.trans hcEqKey.symm
              subst hkEq
              obtain ⟨hciEq, hflEq⟩ := dataCtorsNodup_idx_eq hdn hD hciGet hci'Get
              subst hciEq; subst hflEq
              exact ⟨rfl, by rw [← hcEqKey]⟩
      have hmap' : ∀ (l : List (Lower.Pat × Lower.Expr)),
          List.map
            ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
              fun a => (qualifyPat a.1, qualifyExpr a.2)) l =
          List.map (fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) l := fun _ => rfl
      rw [List.map_map, hmap'] at hsel
      obtain ⟨rfl, rfl⟩ := harmsInv D.ctors.zipIdx _ _
        (fun x hx => by simpa using (hzipMem D.ctors 0 x hx).2) hsel
      have hqObj : qualifyName objName = objQName := rfl
      simp only [mk, qualifyExprF, qualifyExpr, hqObj, Option.map_some,
        Aiur.Generic.Expr.map, List.map_map] at evB
      obtain ⟨psOut, hargsEv, rfl⟩ := evalExprN_construct_inv evB
      set fvars := (List.range fl.length).map localName
      have hwsLen : ws.length = fl.length := by
        have ⟨h1, h2⟩ := hfields.length_eq; omega
      have hfvNd : fvars.Nodup :=
        List.Nodup.map (fun _ _ heq => localName_inj heq) List.nodup_range
      have hcapWs : Backward.EvalCapArgs (fvars.zip ws ++ [("x", w)]) fvars ws :=
        Backward.EvalCapArgs.of_zip_nodup hfvNd (by simp [fvars, hwsLen])
      -- Evaluate field list back to `BVRs`
      have hfieldEv :
          ∀ (fl' : List Shape) (fi : Nat) (fvs' : List String) (fs' : List Fir.Val) (ws' : List (SourceValue F))
            (loc' : Environment F Nat) (hA hB : Heap F) (ps' : List (SourceValue F)),
            fl.drop fi = fl' →
            BTVRDataFields P cert plan fast hA d ci fi fl' fs' ws' →
            Backward.EvalCapArgs loc' fvs' ws' →
            EvalArgsN world dDepth [] loc'
              ((((fl'.zip fvs').zipIdx fi).map fun ((sh, fv), fi') =>
                let fr := cx.dataFieldRep d ci fi' sh
                let raw : Lower.Expr :=
                  if cx.dataFieldNeedsPtr d fr then .load (vE fv) else vE fv
                .store (bigDataToObjFieldExpr cx ps.stFinal.needBigNat fr raw)).map (qualifyExprF F)) hA ps' hB →
            BVRs P objQName bytesQName hB fs' ps' ∧ Heap.Extends hA hB := by
        intro fl'; induction fl' with
        | nil =>
          intro fi fvs' fs' ws' loc' hA hB ps' _ hdf hcap hargs
          cases hdf
          cases fvs' with
          | nil => cases hargs; exact ⟨.nil, Heap.Extends.refl _⟩
          | cons _ _ => exact False.elim hcap
        | cons sh sht ihf =>
          intro fi fvs' fs' ws' loc' hA hB ps' hdrop hdf hcap hargs
          have hfiGet : fl[fi]? = some sh := by
            have h0 : (fl.drop fi)[0]? = some sh := by rw [hdrop]; rfl
            simpa [List.getElem?_drop] using h0
          have hdrop' : fl.drop (fi + 1) = sht := by
            rw [← List.tail_drop, hdrop]; rfl
          obtain ⟨hcoreSh, hbnSh, hvDataSh, _⟩ := hFieldProps hD hv hciGet hfiGet
          cases fvs' with
          | nil => cases hdf <;> exact False.elim hcap
          | cons fv fvt =>
            cases hcap_eq : ws' with
            | nil => rw [hcap_eq] at hdf; cases hdf
            | cons wRaw wRest =>
              rw [hcap_eq] at hdf hcap
              obtain ⟨hlocFv, hcapRest⟩ := hcap
              simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons] at hargs
              cases hargs with
              | cons evSt evRest =>
                rename_i p1 hMid psRest
                simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSt
                obtain ⟨wObj, hPre, evObj, rfl, rfl⟩ := evalExprN_store_inv evSt
                cases hdf with
                | consInline hnp hbtvr1 hdfRest =>
                  rename_i v1 vsRest
                  obtain ⟨hbtvrObj, extObj⟩ :=
                    hFieldToObj (cx.dataFieldRep d ci fi sh) _ loc' hA hPre wObj v1 hcoreSh hbnSh hvDataSh evObj
                      (fun w1 hm1 evRaw => by
                        have hnp' : cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci fi sh) = false := hnp
                        simp only [hnp', Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF,
                          qualifyExpr, Aiur.Generic.Expr.map] at evRaw
                        obtain ⟨hl', rfl⟩ := evalExprN_var_inv evRaw
                        rw [hlocFv, Option.some.injEq, Prod.mk.injEq] at hl'
                        obtain ⟨_, rfl⟩ := hl'
                        exact ⟨hbtvr1, Heap.Extends.refl _⟩)
                  have hvr1 := BTVR_obj_inv hbtvrObj
                  have extSt : Heap.Extends hA (hPre ++ [wObj]) :=
                    extObj.trans (Heap.Extends.append_right hPre [wObj])
                  obtain ⟨hvrsRest, extRest⟩ :=
                    ihf (fi + 1) fvt vsRest wRest loc' (hPre ++ [wObj]) hB psRest
                      hdrop' (hdfRest.extend extSt) hcapRest evRest
                  have htype : wObj.type = .enum objQName := hvr1.type_eq
                  have hatAddr : hB[hPre.length]? = some wObj := extRest.getElem?_eq (by simp)
                  rw [htype]
                  exact ⟨.cons hatAddr (hvr1.extend ((Heap.Extends.append_right hPre [wObj]).trans extRest)) hvrsRest,
                    extSt.trans extRest⟩
                | consPtr hp hatA hbtvr1 hdfRest =>
                  rename_i v1 vsRest addr1 wDeref
                  obtain ⟨hbtvrObj, extObj⟩ :=
                    hFieldToObj (cx.dataFieldRep d ci fi sh) _ loc' hA hPre wObj v1 hcoreSh hbnSh hvDataSh evObj
                      (fun w1 hm1 evRaw => by
                        have hp' : cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci fi sh) = true := hp
                        simp only [hp', ↓reduceIte, vE, qualifyExprF, qualifyExpr,
                          Aiur.Generic.Expr.map] at evRaw
                        obtain ⟨vp, evVar, hload⟩ := evalExprN_load_inv evRaw
                        obtain ⟨hl', rfl⟩ := evalExprN_var_inv evVar
                        rw [hlocFv, Option.some.injEq, Prod.mk.injEq] at hl'
                        obtain ⟨_, rfl⟩ := hl'
                        simp [loadValue, hatA] at hload
                        subst hload
                        exact ⟨hbtvr1, Heap.Extends.refl _⟩)
                  have hvr1 := BTVR_obj_inv hbtvrObj
                  have extSt : Heap.Extends hA (hPre ++ [wObj]) :=
                    extObj.trans (Heap.Extends.append_right hPre [wObj])
                  obtain ⟨hvrsRest, extRest⟩ :=
                    ihf (fi + 1) fvt vsRest wRest loc' (hPre ++ [wObj]) hB psRest
                      hdrop' (hdfRest.extend extSt) hcapRest evRest
                  have htype : wObj.type = .enum objQName := hvr1.type_eq
                  have hatAddr : hB[hPre.length]? = some wObj := extRest.getElem?_eq (by simp)
                  rw [htype]
                  exact ⟨.cons hatAddr (hvr1.extend ((Heap.Extends.append_right hPre [wObj]).trans extRest)) hvrsRest,
                    extSt.trans extRest⟩
      have hargsEv' : EvalArgsN world dDepth []
          (fvars.zip ws ++ [("x", w)])
          ((((fl.zip fvars).zipIdx 0).map fun ((sh, fv), fi') =>
            let fr := cx.dataFieldRep d ci fi' sh
            let raw : Lower.Expr :=
              if cx.dataFieldNeedsPtr d fr then .load (vE fv) else vE fv
            .store (bigDataToObjFieldExpr cx ps.stFinal.needBigNat fr raw)).map (qualifyExprF F)) h psOut h' := by
        simpa only [List.map_map, qualifyExprF, Function.comp_def] using hargsEv
      obtain ⟨hvrs, ext2⟩ :=
        hfieldEv fl 0 fvars fs ws _ h h' psOut (by simp) hfields hcapWs hargsEv'
      exact ⟨.obj (.ctor hget hkey hflen hvrs), ext2⟩
    · -- Part 2: `coerce_obj_to_d<d>` (`bigObjToDataFn`)
      intro d w r h h' v hv hbtvr htok evFn
      have hvr := BTVR_obj_inv hbtvr
      obtain ⟨D, c', fl', fs', hD, hmemD', hvalsOk', hvEq⟩ := htok.data_inv
      obtain ⟨_, evBody⟩ := evalFnN_plain_inv (ps.hasBigObjToData lw hdemDC hD hv)
        (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_bigObjToDataFn cx ps.stFinal.needBigNat d D) evFn
      simp only [List.zip_cons_cons, List.zip_nil_right] at evBody
      simp only [bigObjToDataFn, matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evBody
      obtain ⟨w0, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv evBody
      obtain ⟨hlx, hhm⟩ := evalExprN_var_inv evX
      subst hm
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
      obtain ⟨_, hw0⟩ := hlx
      subst w0
      -- Invert `selectArm` over `D.ctors.zipIdx.filterMap`
      have harmsInv : ∀ (cs : List ((CtorKey × List Shape) × Nat)) (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
          (∀ x ∈ cs, D.ctors[x.2]? = some x.1) →
          SourceSemantics.selectArm world [] h w
            ((cs.filterMap fun ((k, fl0), ci0) =>
              (cx.fast.ctorEntry? P k).map fun (idx', entry') =>
                let nm := ctorNameOf idx' entry'.key
                let fvars := (List.range fl0.length).map localName
                let fieldExprs := (fl0.zip fvars).zipIdx.map fun ((sh, fv), fi) =>
                  let fr := cx.dataFieldRep d ci0 fi sh
                  let typed : Lower.Expr := bigObjToDataFieldExpr cx ps.stFinal.needBigNat fr (.load (vE fv))
                  if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store typed else typed
                let node : Lower.Expr := .construct (dataName d) (some []) nm fieldExprs
                (pC nm (fvars.map .bind),
                  if cx.isPtrData d then Aiur.Generic.Expr.store node else node)).map
              fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
          ∃ (k : CtorKey) (fl0 : List Shape) (ci0 idx' : Nat) (entry' : Lam.CtorInfo) (psIn : List (SourceValue F)),
            D.ctors[ci0]? = some (k, fl0) ∧ P.ctors[idx']? = some entry' ∧ entry'.key = k ∧
            w = .construct objQName (ctorNameOf idx' entry'.key) psIn ∧
            psIn.length = fl0.length ∧
            bs = ((List.range fl0.length).map localName).zip psIn ∧
            body = qualifyExprF F (
              let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx' entry'.key)
                (((fl0.zip ((List.range fl0.length).map localName)).zipIdx).map fun ((sh, fv), fi) =>
                  let fr := cx.dataFieldRep d ci0 fi sh
                  let typed : Lower.Expr := bigObjToDataFieldExpr cx ps.stFinal.needBigNat fr (.load (vE fv))
                  if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store typed else typed)
              if cx.isPtrData d then Aiur.Generic.Expr.store node else node) := by
        intro cs; induction cs with
        | nil => intro _ _ _ hs; cases hs
        | cons cf ct ihc =>
          intro bs body hsub hs
          rcases cf with ⟨⟨k, fl0⟩, ci0⟩
          simp only [List.filterMap_cons] at hs
          cases hce : cx.fast.ctorEntry? P k with
          | none =>
            simp only [hce, Option.map_none] at hs
            exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
          | some ie =>
            rcases ie with ⟨idx', entry'⟩
            simp only [hce, Option.map_some, List.map_cons] at hs
            set fvs := (List.range fl0.length).map localName
            have hpatMap :
                List.map (Aiur.Generic.Pattern.map Nat.cast)
                  (List.map qualifyPat (fvs.map Aiur.Generic.Pattern.bind)) =
                fvs.map (Aiur.Generic.Pattern.bind : String → Aiur.Generic.Pattern F) := by
              induction fvs with
              | nil => rfl
              | cons _ _ _ => simp [qualifyPat, Aiur.Generic.Pattern.map]
            have hqObj : qualifyName objName = objQName := rfl
            cases w with
            | field _ | tuple _ | ptr _ _ =>
              simp only [SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
                hqObj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
                bind, Except.bind, pure, Except.pure] at hs
              exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
            | construct en cn psIn =>
              simp only [SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
                hqObj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
                constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
                List.isEmpty_nil, ↓reduceIte, hpatMap, List.length_map,
                bind, Except.bind, pure, Except.pure] at hs
              by_cases hcond : (en != objQName || cn != ctorNameOf idx' entry'.key || fvs.length != psIn.length) = true
              · simp only [hcond, ↓reduceIte] at hs
                exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
              · have hcf0 : (en != objQName || cn != ctorNameOf idx' entry'.key || fvs.length != psIn.length) = false :=
                  Bool.eq_false_iff.mpr hcond
                rw [hcf0] at hs
                simp only [Bool.false_eq_true, ↓reduceIte] at hs
                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
                obtain ⟨⟨rfl, rfl⟩, hlenEq⟩ := hcf0
                rw [matchListWith_attach_eq_b, matchListWith_binds_b fvs psIn hlenEq] at hs
                simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                have hci0Get : D.ctors[ci0]? = some (k, fl0) := hsub ((k, fl0), ci0) List.mem_cons_self
                have hceStd : ctorEntry? P k = some (idx', entry') := by
                  rw [← (fastRepEnvOk_dataField hfok hD (List.mem_of_getElem? hci0Get)).1]; exact hce
                obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hceStd
                exact ⟨k, fl0, ci0, idx', entry', psIn, hci0Get, hget', hkey',
                  rfl, by simpa [fvs] using hlenEq.symm, rfl, rfl⟩
      have hmap' : ∀ (l : List (Lower.Pat × Lower.Expr)),
          List.map
            ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
              fun a => (qualifyPat a.1, qualifyExpr a.2)) l =
          List.map (fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) l := fun _ => rfl
      rw [List.map_map, hmap'] at hsel
      obtain ⟨k, fl, ci, idx, entry, psIn, hciGet, hget, hkey, hwEq, hpsLen, rfl, rfl⟩ :=
        harmsInv D.ctors.zipIdx _ _ (fun x hx => by simpa using (hzipMem D.ctors 0 x hx).2) hsel
      subst hwEq
      obtain ⟨c, fs, hvEq2, hckey, hflen, hvrs⟩ := BVR_ctor_inv hnd hget hvr
      subst hvEq2
      obtain ⟨hcEq, hfsEq⟩ := Fir.Val.ctor.inj hvEq
      subst c'; subst fs'
      have hck : c.key = k := hckey.trans hkey
      have hmemD : (k, fl) ∈ D.ctors := List.mem_of_getElem? hciGet
      have hflEq : fl' = fl := hwf d D hD c.key fl' fl hmemD' (hck ▸ hmemD)
      subst fl'
      set fvars := (List.range fl.length).map localName
      have hqD : qualifyName (dataName d) = dataQName d := qualifyName_dataName d
      have ⟨hPre, wsOut, hargsEv', hwrap⟩ : ∃ hPre wsOut,
          EvalArgsN world dDepth []
            (fvars.zip psIn ++ [("x", .construct objQName (ctorNameOf idx entry.key) psIn)])
            ((((fl.zip fvars).zipIdx 0).map fun ((sh, fv), fi) =>
              let fr := cx.dataFieldRep d ci fi sh
              let typed : Lower.Expr := bigObjToDataFieldExpr cx ps.stFinal.needBigNat fr (.load (vE fv))
              if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store typed else typed).map (qualifyExprF F))
            h wsOut hPre ∧
          ((fast.isPtrData d = false ∧ h' = hPre ∧
              r = .construct (dataQName d) (ctorNameOf idx entry.key) wsOut) ∨
           (fast.isPtrData d = true ∧
              h' = hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) wsOut] ∧
              r = .ptr (.enum (dataQName d)) hPre.length)) := by
        cases hptr : fast.isPtrData d with
        | false =>
          have hptr' : cx.isPtrData d = false := hptr
          simp only [hptr', Bool.false_eq_true, ↓reduceIte, qualifyExprF, qualifyExpr,
            hqD, Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evB
          obtain ⟨wsOut, hargsEv, rfl⟩ := evalExprN_construct_inv evB
          exact ⟨h', wsOut, by simpa only [fvars, List.map_map, qualifyExprF, Function.comp_def] using hargsEv,
            Or.inl ⟨rfl, rfl, rfl⟩⟩
        | true =>
          have hptr' : cx.isPtrData d = true := hptr
          simp only [hptr', ↓reduceIte, qualifyExprF, qualifyExpr, hqD,
            Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evB
          obtain ⟨wNode, hPre, evNode, rfl, rfl⟩ := evalExprN_store_inv evB
          obtain ⟨wsOut, hargsEv, rfl⟩ := evalExprN_construct_inv evNode
          exact ⟨hPre, wsOut, by simpa only [fvars, List.map_map, qualifyExprF, Function.comp_def] using hargsEv,
            Or.inr ⟨rfl, rfl, by simp only [Value.type]⟩⟩
      have hfvNd : fvars.Nodup :=
        List.Nodup.map (fun _ _ heq => localName_inj heq) List.nodup_range
      have hcapPs : Backward.EvalCapArgs (fvars.zip psIn ++ [("x", .construct objQName (ctorNameOf idx entry.key) psIn)]) fvars psIn :=
        Backward.EvalCapArgs.of_zip_nodup hfvNd (by simp [fvars, hpsLen])
      -- Evaluate field list back to `BTVRDataFields`
      have hfieldEv :
          ∀ (fl0 : List Shape) (fi : Nat) (fvs' : List String) (fs0 : List Fir.Val) (ps0 : List (SourceValue F))
            (loc' : Environment F Nat) (hA hB : Heap F) (ws0 : List (SourceValue F)),
            fl.drop fi = fl0 →
            BVRs P objQName bytesQName hA fs0 ps0 →
            Fir.Shape.ValsOk cert dummyEnc fl0 fs0 →
            Backward.EvalCapArgs loc' fvs' ps0 →
            EvalArgsN world dDepth [] loc'
              ((((fl0.zip fvs').zipIdx fi).map fun ((sh, fv), fi') =>
                let fr := cx.dataFieldRep d ci fi' sh
                let typed : Lower.Expr := bigObjToDataFieldExpr cx ps.stFinal.needBigNat fr (.load (vE fv))
                if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store typed else typed).map (qualifyExprF F))
              hA ws0 hB →
            BTVRDataFields P cert plan fast hB d ci fi fl0 fs0 ws0 ∧ Heap.Extends hA hB := by
        intro fl0; induction fl0 with
        | nil =>
          intro fi fvs' fs0 ps0 loc' hA hB ws0 _ hvrs0 hvok hcap hargs
          cases hvok; cases hvrs0
          cases fvs' with
          | nil => cases hargs; exact ⟨.nil, Heap.Extends.refl _⟩
          | cons _ _ => exact False.elim hcap
        | cons sh sht ihf =>
          intro fi fvs' fs0 ps0 loc' hA hB ws0 hdrop hvrs0 hvok hcap hargs
          have hfiGet : fl[fi]? = some sh := by
            have h0 : (fl.drop fi)[0]? = some sh := by rw [hdrop]; rfl
            simpa [List.getElem?_drop] using h0
          have hdrop' : fl.drop (fi + 1) = sht := by
            rw [← List.tail_drop, hdrop]; rfl
          obtain ⟨hcoreSh, hbnSh, hvDataSh, hfrBase⟩ := hFieldProps hD hv hciGet hfiGet
          cases hvok with | @cons _ v1 _ vsRest hv1 hvRest =>
          cases hvrs0 with | @cons _ _ addr1 wObj1 psRest hatA hvr1 hvrsRest =>
          cases fvs' with
          | nil => exact False.elim hcap
          | cons fv fvt =>
            obtain ⟨hlocFv, hcapRest⟩ := hcap
            simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons] at hargs
            cases hargs with
            | cons ev1 evRest =>
              rename_i wOut1 hMid wsRest
              have htok1 : ∀ r', cx.dataFieldRep d ci fi sh = .base r' → CoerceTargetOk P cert feat r' v1 := by
                intro r' hr'
                rw [hfrBase r' hr']
                exact CoerceTargetOk.of_valOk hv1
              have hloadCb : ∀ w1 hm1,
                  EvalExprN world dDepth [] loc' (qualifyExprF F (.load (vE fv))) hA w1 hm1 →
                  BTVR P cert plan fast hm1 (.base .obj) v1 w1 ∧ Heap.Extends hA hm1 := by
                intro w1 hm1 evLd
                simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evLd
                obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv evLd
                obtain ⟨hl', rfl⟩ := evalExprN_var_inv evV
                rw [hlocFv, Option.some.injEq, Prod.mk.injEq] at hl'
                obtain ⟨_, rfl⟩ := hl'
                have htyEq : wObj1.type = .enum objQName := hvr1.type_eq
                simp [loadValue, hatA, htyEq] at hload
                subst hload
                exact ⟨.obj hvr1, Heap.Extends.refl _⟩
              cases hp : bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci fi sh) with
              | false =>
                have hp' : cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci fi sh) = false := hp
                simp only [hp', Bool.false_eq_true, ↓reduceIte] at ev1
                obtain ⟨hbtvr1, ext1'⟩ :=
                  hFieldToData (cx.dataFieldRep d ci fi sh) (.load (vE fv)) loc' hA hMid wOut1 v1
                    hcoreSh hbnSh hvDataSh htok1 ev1 hloadCb
                obtain ⟨hdfRest, extRest⟩ :=
                  ihf (fi + 1) fvt vsRest psRest loc' hMid hB wsRest
                    hdrop' (hvrsRest.extend ext1') hvRest hcapRest evRest
                exact ⟨.consInline hp (hbtvr1.extend extRest) hdfRest, ext1'.trans extRest⟩
              | true =>
                have hp' : cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci fi sh) = true := hp
                simp only [hp', ↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev1
                obtain ⟨wTyped, hPre, evTy, rfl, rfl⟩ := evalExprN_store_inv ev1
                obtain ⟨hbtvr1, ext1'⟩ :=
                  hFieldToData (cx.dataFieldRep d ci fi sh) (.load (vE fv)) loc' hA hPre wTyped v1
                    hcoreSh hbnSh hvDataSh htok1 evTy hloadCb
                have extSt : Heap.Extends hA (hPre ++ [wTyped]) :=
                  ext1'.trans (Heap.Extends.append_right hPre [wTyped])
                obtain ⟨hdfRest, extRest⟩ :=
                  ihf (fi + 1) fvt vsRest psRest loc' (hPre ++ [wTyped]) hB wsRest
                    hdrop' (hvrsRest.extend extSt) hvRest hcapRest evRest
                have hatAddr : hB[hPre.length]? = some wTyped := extRest.getElem?_eq (by simp)
                exact ⟨.consPtr hp hatAddr
                  (hbtvr1.extend ((Heap.Extends.append_right hPre [wTyped]).trans extRest)) hdfRest,
                  extSt.trans extRest⟩
      obtain ⟨hdf, ext2⟩ :=
        hfieldEv fl 0 fvars fs psIn _ h hPre wsOut (by simp) hvrs hvalsOk' hcapPs hargsEv'
      have hflLen : fl.length = entry.arity := by
        have := hvrs.length_eq; omega
      rcases hwrap with ⟨hnp, rfl, rfl⟩ | ⟨hp, rfl, rfl⟩
      · refine ⟨?_, ext2⟩
        rw [hkey, ← hck]
        exact .dataVal hnp hD (hck ▸ hciGet) hget (hkey.trans hck.symm) hflen hflLen hdf
      · have extSt : Heap.Extends hPre (hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) wsOut]) :=
          Heap.Extends.append_right hPre _
        have hat : (hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) wsOut])[hPre.length]? =
            some (.construct (dataQName d) (ctorNameOf idx entry.key) wsOut) := by simp
        refine ⟨?_, ext2.trans extSt⟩
        exact .dataPtrVal hp (by rw [hck, ← hkey]; exact hat) hD (hck ▸ hciGet)
          hget (hkey.trans hck.symm) hflen hflLen (hdf.extend extSt)

end BigHelpers



end IxCC.AiurBackend.BigNatWholeProof
