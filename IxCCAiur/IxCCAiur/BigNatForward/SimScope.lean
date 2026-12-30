import IxCCAiur.BigNatForward.SimDomain

/-! # `BigNatForward` Forward Simulation Shard: `SimScope` -/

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

private theorem find?_prepend_disjoint_big {α : Type*} {extra loc0 : List (String × α)}
    (hdisj : ∀ p ∈ extra, p.1 ∉ loc0.map Prod.fst) :
    ∀ {pfx : List (String × α)} {nm : String} {v : α},
      (pfx ++ loc0).find? (·.1 == nm) = some (nm, v) →
      (pfx ++ (extra ++ loc0)).find? (·.1 == nm) = some (nm, v) := by
  intro pfx nm v hfind
  rw [List.find?_append] at hfind
  cases hp : pfx.find? (·.1 == nm) with
  | some pair =>
    rw [hp] at hfind
    simp only [Option.some_or, Option.some.injEq] at hfind
    subst hfind
    rw [List.find?_append, hp]; rfl
  | none =>
    rw [hp] at hfind
    simp only [Option.none_or] at hfind
    have hmem0 : nm ∈ loc0.map Prod.fst :=
      List.mem_map.mpr ⟨(nm, v), List.mem_of_find?_eq_some hfind, rfl⟩
    have hextra : extra.find? (·.1 == nm) = none := by
      rw [List.find?_eq_none]
      intro q hq; simp only [beq_iff_eq]; intro heq
      exact hdisj q hq (heq ▸ hmem0)
    rw [List.find?_append, hp, Option.none_or, List.find?_append, hextra, Option.none_or]
    exact hfind


mutual

private theorem evalExprN_prepend_disjoint_aux {world : World F} {d : Nat} {types : Types}
    {extra loc0 : Environment F Nat}
    (hdisj : ∀ p ∈ extra, p.1 ∉ loc0.map Prod.fst) :
    ∀ {loc : Environment F Nat} {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F},
      EvalExprN world d types loc e h r h' →
      ∀ {pfx : Environment F Nat}, loc = pfx ++ loc0 →
      EvalExprN world d types (pfx ++ (extra ++ loc0)) e h r h'
  | _, _, _, _, _, .literal, _, _ => .literal
  | _, _, _, _, _, .var hfind, _, hEq => .var (find?_prepend_disjoint_big hdisj (hEq ▸ hfind))
  | _, _, _, _, _, .global hl hi ev, _, _ => .global hl hi ev
  | _, _, _, _, _, .tuple xs, _, hEq => .tuple (evalArgsN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, .array xs, _, hEq => .array (evalArgsN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, .repeat x, _, hEq => .repeat (evalExprN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, .index x hp, _, hEq => .index (evalExprN_prepend_disjoint_aux hdisj x hEq) hp
  | _, _, _, _, _, .slice x hs, _, hEq => .slice (evalExprN_prepend_disjoint_aux hdisj x hEq) hs
  | _, _, _, _, _, .builtin xs ha, _, hEq => .builtin (evalArgsN_prepend_disjoint_aux hdisj xs hEq) ha
  | _, _, _, _, _, .update xs ha, _, hEq => .update (evalArgsN_prepend_disjoint_aux hdisj xs hEq) ha
  | _, _, _, _, _, .record xs, _, hEq => .record (evalArgsN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, .member x hp, _, hEq => .member (evalExprN_prepend_disjoint_aux hdisj x hEq) hp
  | _, _, _, _, _, .construct xs, _, hEq => .construct (evalArgsN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, .constructAs xs, _, hEq => .constructAs (evalArgsN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, .project x hp, _, hEq => .project (evalExprN_prepend_disjoint_aux hdisj x hEq) hp
  | _, _, _, _, _, .letValue evV hmp evB, _, hEq =>
    .letValue (evalExprN_prepend_disjoint_aux hdisj evV hEq) hmp (by
      rw [← List.append_assoc]
      exact evalExprN_prepend_disjoint_aux hdisj evB (by rw [hEq, List.append_assoc]))
  | _, _, _, _, _, .store x, _, hEq => .store (evalExprN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, .load x hl, _, hEq => .load (evalExprN_prepend_disjoint_aux hdisj x hEq) hl
  | _, _, _, _, _, .hint x ht, _, hEq => .hint (evalExprN_prepend_disjoint_aux hdisj x hEq) ht
  | _, _, _, _, _, .neg x hop, _, hEq => .neg (evalExprN_prepend_disjoint_aux hdisj x hEq) hop
  | _, _, _, _, _, .binary l r hop, _, hEq =>
    .binary (evalExprN_prepend_disjoint_aux hdisj l hEq) (evalExprN_prepend_disjoint_aux hdisj r hEq) hop
  | _, _, _, _, _, .call hlt args evFn, _, hEq =>
    .call hlt (evalArgsN_prepend_disjoint_aux hdisj args hEq) evFn
  | _, _, _, _, _, .matchValue evS hsel evArm, _, hEq =>
    .matchValue (evalExprN_prepend_disjoint_aux hdisj evS hEq) hsel (by
      rw [← List.append_assoc]
      exact evalExprN_prepend_disjoint_aux hdisj evArm (by rw [hEq, List.append_assoc]))
  | _, _, _, _, _, .block b, _, hEq => .block (evalExprN_prepend_disjoint_aux hdisj b hEq)
  | _, _, _, _, _, .blockExit b, _, hEq => .blockExit (evalExitN_prepend_disjoint_aux hdisj b hEq)

private theorem evalArgsN_prepend_disjoint_aux {world : World F} {d : Nat} {types : Types}
    {extra loc0 : Environment F Nat}
    (hdisj : ∀ p ∈ extra, p.1 ∉ loc0.map Prod.fst) :
    ∀ {loc : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgsN world d types loc es h vs h' →
      ∀ {pfx : Environment F Nat}, loc = pfx ++ loc0 →
      EvalArgsN world d types (pfx ++ (extra ++ loc0)) es h vs h'
  | _, _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, _, .cons hd tl, _, hEq =>
    .cons (evalExprN_prepend_disjoint_aux hdisj hd hEq) (evalArgsN_prepend_disjoint_aux hdisj tl hEq)

private theorem evalExitN_prepend_disjoint_aux {world : World F} {d : Nat} {types : Types}
    {extra loc0 : Environment F Nat}
    (hdisj : ∀ p ∈ extra, p.1 ∉ loc0.map Prod.fst) :
    ∀ {loc : Environment F Nat} {e : Aiur.Generic.Expr F} {h h' : Heap F}
      {tgt : ExitTarget} {r : SourceValue F},
      EvalExitN world d types loc e h tgt r h' →
      ∀ {pfx : Environment F Nat}, loc = pfx ++ loc0 →
      EvalExitN world d types (pfx ++ (extra ++ loc0)) e h tgt r h'
  | _, _, _, _, _, _, .exit x, _, hEq => .exit (evalExprN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .exitPayload x, _, hEq => .exitPayload (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromBlock hne x, _, hEq => .fromBlock hne (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromGlobal hl hi x, _, _ => .fromGlobal hl hi x
  | _, _, _, _, _, _, .fromTuple xs, _, hEq => .fromTuple (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromArray xs, _, hEq => .fromArray (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromRepeat x, _, hEq => .fromRepeat (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromIndex x, _, hEq => .fromIndex (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromSlice x, _, hEq => .fromSlice (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromBuiltin xs, _, hEq => .fromBuiltin (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromUpdate xs, _, hEq => .fromUpdate (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromRecord xs, _, hEq => .fromRecord (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromMember x, _, hEq => .fromMember (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromConstruct xs, _, hEq => .fromConstruct (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromConstructAs xs, _, hEq => .fromConstructAs (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromProject x, _, hEq => .fromProject (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromLetValue x, _, hEq => .fromLetValue (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .letBody evV hmp evB, _, hEq =>
    .letBody (evalExprN_prepend_disjoint_aux hdisj evV hEq) hmp (by
      rw [← List.append_assoc]
      exact evalExitN_prepend_disjoint_aux hdisj evB (by rw [hEq, List.append_assoc]))
  | _, _, _, _, _, _, .fromStore x, _, hEq => .fromStore (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromLoad x, _, hEq => .fromLoad (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromHint x, _, hEq => .fromHint (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .fromNeg x, _, hEq => .fromNeg (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .binaryLeft x, _, hEq => .binaryLeft (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .binaryRight l r, _, hEq =>
    .binaryRight (evalExprN_prepend_disjoint_aux hdisj l hEq) (evalExitN_prepend_disjoint_aux hdisj r hEq)
  | _, _, _, _, _, _, .fromCall xs, _, hEq => .fromCall (evalArgsExitN_prepend_disjoint_aux hdisj xs hEq)
  | _, _, _, _, _, _, .fromMatchValue x, _, hEq => .fromMatchValue (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .matchBody evS hsel evArm, _, hEq =>
    .matchBody (evalExprN_prepend_disjoint_aux hdisj evS hEq) hsel (by
      rw [← List.append_assoc]
      exact evalExitN_prepend_disjoint_aux hdisj evArm (by rw [hEq, List.append_assoc]))

private theorem evalArgsExitN_prepend_disjoint_aux {world : World F} {d : Nat} {types : Types}
    {extra loc0 : Environment F Nat}
    (hdisj : ∀ p ∈ extra, p.1 ∉ loc0.map Prod.fst) :
    ∀ {loc : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {tgt : ExitTarget} {r : SourceValue F},
      EvalArgsExitN world d types loc es h tgt r h' →
      ∀ {pfx : Environment F Nat}, loc = pfx ++ loc0 →
      EvalArgsExitN world d types (pfx ++ (extra ++ loc0)) es h tgt r h'
  | _, _, _, _, _, _, .head x, _, hEq => .head (evalExitN_prepend_disjoint_aux hdisj x hEq)
  | _, _, _, _, _, _, .tail hd tl, _, hEq =>
    .tail (evalExprN_prepend_disjoint_aux hdisj hd hEq) (evalArgsExitN_prepend_disjoint_aux hdisj tl hEq)

end


/-- Prepending fresh bindings disjoint from `loc0` preserves `EvalExprN`. -/
theorem evalExprN_prepend_disjoint {world : World F} {d : Nat} {types : Types}
    {extra loc0 : Environment F Nat} {e : Aiur.Generic.Expr F}
    {h h' : Heap F} {v : SourceValue F}
    (hdisj : ∀ p ∈ extra, p.1 ∉ loc0.map Prod.fst)
    (ev : EvalExprN world d types loc0 e h v h') :
    EvalExprN world d types (extra ++ loc0) e h v h' :=
  evalExprN_prepend_disjoint_aux hdisj ev (pfx := []) rfl


/-- Structural well-typedness and enum well-formedness of a runtime local binding
`(nm, r)` in `locals` for `BigNatLower` (heap-independent!). -/
def BLocalValOk (P : Program) (cert : ShapeCert)
    (enums : String → Option Aiur.EnumDecl) (locals : Environment F Nat)
    (nm : String) (r : BigRep) : Prop :=
  ∀ w, locals.find? (·.1 == nm) = some (nm, w) →
    w.type = bigRepCoreTy (bigFast P cert) r ∧ Generic.wellFormed enums w = true


/-- All entries in `vm` and `jenv.capVars` satisfy `BLocalValOk`. -/
def BScopeValsOk (P : Program) (cert : ShapeCert)
    (enums : String → Option Aiur.EnumDecl) (vm : BVarMap) (jenv : List BJEntry)
    (locals : Environment F Nat) : Prop :=
  (∀ p ∈ vm, BLocalValOk P cert enums locals p.2.1 p.2.2) ∧
  (∀ je ∈ jenv, ∀ q ∈ je.capVars, BLocalValOk P cert enums locals q.1 q.2)


omit [Field F] [DecidableEq F] in
private theorem bLocalValOk_cons_ne {P : Program} {cert : ShapeCert}
    {enums : String → Option Aiur.EnumDecl} {locals : Environment F Nat}
    {nm0 nm : String} {w0 : SourceValue F} {r : BigRep}
    (hne : nm0 ≠ nm) (h : BLocalValOk P cert enums locals nm r) :
    BLocalValOk P cert enums ((nm0, w0) :: locals) nm r := by
  intro w hfind
  simp only [List.find?_cons, beq_false_of_ne hne] at hfind
  exact h w hfind


namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeValsOk_cons_unused {P : Program} {cert : ShapeCert}
    {enums : String → Option Aiur.EnumDecl} {vm : BVarMap} {jenv : List BJEntry}
    {locals : Environment F Nat} {nm0 : String} {w0 : SourceValue F}
    (hvmF : nm0 ∉ vm.map fun p => p.2.1)
    (hjF : nm0 ∉ jenv.flatMap fun je => je.capVars.map Prod.fst)
    (hs : BScopeValsOk P cert enums vm jenv locals) :
    BScopeValsOk P cert enums vm jenv ((nm0, w0) :: locals) := by
  refine ⟨fun p hp => bLocalValOk_cons_ne ?_ (hs.1 p hp),
          fun je hje q hq => bLocalValOk_cons_ne ?_ (hs.2 je hje q hq)⟩
  · intro heq; exact hvmF (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro heq; exact hjF (heq ▸ List.mem_flatMap.mpr ⟨je, hje, List.mem_map.mpr ⟨q, hq, rfl⟩⟩)


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeValsOk_cons_bind {P : Program} {cert : ShapeCert}
    {enums : String → Option Aiur.EnumDecl} {vm : BVarMap} {jenv : List BJEntry}
    {locals : Environment F Nat} {x : Var} {nx : String} {rx : BigRep} {w1 : SourceValue F}
    (hvmF : nx ∉ vm.map fun p => p.2.1)
    (hjF : nx ∉ jenv.flatMap fun je => je.capVars.map Prod.fst)
    (hty : w1.type = bigRepCoreTy (bigFast P cert) rx)
    (hwf : Generic.wellFormed enums w1 = true)
    (hs : BScopeValsOk P cert enums vm jenv locals) :
    BScopeValsOk P cert enums ((x, nx, rx) :: vm) jenv ((nx, w1) :: locals) := by
  have hbase := bScopeValsOk_cons_unused (w0 := w1) hvmF hjF hs
  refine ⟨fun p hp => ?_, hbase.2⟩
  rcases List.mem_cons.mp hp with rfl | htl
  · intro w hfind
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfind
    obtain ⟨_, rfl⟩ := hfind
    exact ⟨hty, hwf⟩
  · exact hbase.1 p htl


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem evalCapArgs_bigTypes_wellFormed {P : Program} {cert : ShapeCert}
    {enums : String → Option Aiur.EnumDecl} {locals : Environment F Nat} :
    ∀ {capVars : List (String × BigRep)} {capWs : List (SourceValue F)},
      (∀ q ∈ capVars, BLocalValOk P cert enums locals q.1 q.2) →
      EvalCapArgs locals (capVars.map Prod.fst) capWs →
      capWs.map Value.type = capVars.map (fun q => bigRepCoreTy (bigFast P cert) q.2) ∧
      (capWs.map (Generic.wellFormed enums)).all id = true
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
  | (nm, r) :: rest, w :: ws, hok, ⟨hfind, htl⟩ => by
    obtain ⟨hty, hwf⟩ := hok (nm, r) List.mem_cons_self w hfind
    obtain ⟨htys, hwfs⟩ := evalCapArgs_bigTypes_wellFormed
      (fun q hq => hok q (List.mem_cons_of_mem _ hq)) htl
    exact ⟨by simp [hty, htys], by simp [hwf, hwfs]⟩


end Internal

private theorem find?_append_left_of_not_mem_big {α : Type*} {base extra : List (String × α)}
    {nm : String} {v : α}
    (hni : nm ∉ extra.map Prod.fst)
    (hfind : (base ++ extra).find? (·.1 == nm) = some (nm, v)) :
    base.find? (·.1 == nm) = some (nm, v) := by
  rw [List.find?_append] at hfind
  cases hb : base.find? (·.1 == nm) with
  | some p => simp only [hb, Option.some_or] at hfind; exact hfind
  | none =>
    simp only [hb, Option.none_or] at hfind
    exact False.elim (hni (List.mem_map.mpr ⟨(nm, v), List.mem_of_find?_eq_some hfind, rfl⟩))


namespace Internal

theorem find?_append_right_of_not_mem_big {α : Type*} {base extra : List (String × α)}
    {nm : String} {v : α}
    (hni : nm ∉ base.map Prod.fst)
    (hfind : (base ++ extra).find? (·.1 == nm) = some (nm, v)) :
    extra.find? (·.1 == nm) = some (nm, v) := by
  have hb : base.find? (·.1 == nm) = none := by
    rw [List.find?_eq_none]
    intro p hp; simp only [beq_iff_eq]; intro heq
    exact hni (List.mem_map.mpr ⟨p, hp, heq⟩)
  rw [List.find?_append, hb, Option.none_or] at hfind
  exact hfind


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem bLocalValOk_of_capZip_append {P : Program} {cert : ShapeCert}
    {enums : String → Option Aiur.EnumDecl} {locals : Environment F Nat}
    {capNames : List String} {capWs : List (SourceValue F)} {extra : Environment F Nat}
    {nm : String} {r : BigRep}
    (hnd : capNames.Nodup)
    (hcap : EvalCapArgs locals capNames capWs)
    (hni : nm ∉ extra.map Prod.fst)
    (h : BLocalValOk P cert enums locals nm r) :
    BLocalValOk P cert enums (capNames.zip capWs ++ extra) nm r := by
  intro w hfind
  have hbase := find?_append_left_of_not_mem_big hni hfind
  have hmem : nm ∈ capNames := (List.of_mem_zip (List.mem_of_find?_eq_some hbase)).1
  rw [Backward.find?_eq_of_evalCapArgs hnd hcap hmem] at hbase
  exact h w hbase


end Internal

namespace Internal

theorem bLocalValOk_zip_pns {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F} {h : Heap F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hdataObj : BigDataObjOk P cert plan lp.demand) :
    ∀ {pns : List String} {rs : List BigRep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      pns.length = rs.length → pns.Nodup →
      (∀ r ∈ rs, r = .base .obj → lp.demand.needObj = true) →
      (∀ r ∈ rs, ∀ did, r = .base (.data did) → (bigFast P cert).validDataArr.getD did false = true) →
      (bps.stFinal.needBigNat = false → noObjBNHeap h = true ∧ noObjBNVals ws = true) →
      BTVRs P cert plan (bigFast P cert) h rs vs ws →
      ∀ nr ∈ pns.zip rs, BLocalValOk P cert enums (pns.zip ws) nr.1 nr.2
  | [], [], [], [], _, _, _, _, _, .nil, _, hm => by cases hm
  | pn :: pnt, r :: rtl, v :: vtl, w :: wtl, hlen, hnd, hobj, hvd, hnb, .cons hbtvr htl, nr, hm => by
    rw [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.mem_cons] at hm
    rcases hm with rfl | hrest
    · intro w' hfind
      simp only [List.zip_cons_cons, List.find?_cons, beq_self_eq_true,
        Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨_, rfl⟩ := hfind
      refine ⟨BTVR.type_eq hbtvr, ?_⟩
      have hdisj : lpHasObjBN lp = true ∨ lp.demand.needObj = false ∨ noObjBNVal w = true := by
        cases hobjD : lp.demand.needObj with
        | false => exact Or.inr (Or.inl rfl)
        | true =>
          cases hbn : bps.stFinal.needBigNat with
          | true => exact Or.inl (bps.hHasObjBN (bps.hDemand ▸ hobjD) hbn)
          | false =>
            obtain ⟨_, hws⟩ := hnb hbn
            simp only [noObjBNVals, Bool.and_eq_true] at hws
            exact Or.inr (Or.inr hws.1)
      exact BTVR.wellFormed_safe_valid fw.enumsOk hfok hdataObj hbtvr
        (hobj r List.mem_cons_self) (hvd r List.mem_cons_self) hdisj
    · have hne : pn ≠ nr.1 := fun heq => hnd.1 (heq ▸ (List.of_mem_zip hrest).1)
      have hnbTl : bps.stFinal.needBigNat = false → noObjBNHeap h = true ∧ noObjBNVals wtl = true := by
        intro hF; obtain ⟨hh, hws⟩ := hnb hF
        simp only [noObjBNVals, Bool.and_eq_true] at hws; exact ⟨hh, hws.2⟩
      have hih := bLocalValOk_zip_pns fw bps hfok hdataObj (Nat.succ.inj hlen) hnd.2
        (fun r' hr' => hobj r' (List.mem_cons_of_mem _ hr'))
        (fun r' hr' => hvd r' (List.mem_cons_of_mem _ hr')) hnbTl htl nr hrest
      exact bLocalValOk_cons_ne hne hih


end Internal

def freeArgNamesB' (vm : BVarMap) (bound : List Var) : Arg → List String
  | .var x =>
    if bound.contains x then []
    else match vm.lookup x with | some (nm, _) => [nm] | none => []
  | _ => []


def freeArgsNamesB' (vm : BVarMap) (bound : List Var) (as : List Arg) : List String :=
  as.flatMap (freeArgNamesB' vm bound)


def freeRhsNamesB' (vm : BVarMap) (bound : List Var) : Rhs → List String
  | .arg a => freeArgNamesB' vm bound a
  | .ctor _ as | .prim _ as | .call _ as => freeArgsNamesB' vm bound as
  | .proj x _ _ => freeArgNamesB' vm bound (.var x)


def addUniqueStrsB' (acc : List String) (xs : List String) : List String :=
  xs.foldl (init := acc) fun a s => if a.contains s then a else s :: a


mutual

def freeCodeNamesBAcc' (vm : BVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (acc : List String) : Code → List String
  | .bind x r k =>
    let acc1 := addUniqueStrsB' acc (freeRhsNamesB' vm bound r)
    freeCodeNamesBAcc' vm (x :: bound) jmap acc1 k
  | .jp j' ps' isRec' b' k' =>
    let bf := freeCodeNamesBAcc' vm (ps' ++ bound) (if isRec' then (j', []) :: jmap else jmap) [] b'
    let acc1 := addUniqueStrsB' acc bf
    freeCodeNamesBAcc' vm bound ((j', bf) :: jmap) acc1 k'
  | .jmp j' as =>
    let acc1 := addUniqueStrsB' acc ((jmap.lookup j').getD [])
    addUniqueStrsB' acc1 (freeArgsNamesB' vm bound as)
  | .case x alts d =>
    let acc1 := addUniqueStrsB' acc (freeArgNamesB' vm bound (.var x))
    let acc2 := freeAltsNamesBAcc' vm bound jmap acc1 alts
    freeOptNamesBAcc' vm bound jmap acc2 d
  | .ret a => addUniqueStrsB' acc (freeArgNamesB' vm bound a)
  | .tcall _ as => addUniqueStrsB' acc (freeArgsNamesB' vm bound as)
  | .trap => acc

def freeAltsNamesBAcc' (vm : BVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (acc : List String) : List Alt → List String
  | [] => acc
  | .mk _ b :: rest =>
    let acc1 := freeCodeNamesBAcc' vm bound jmap acc b
    freeAltsNamesBAcc' vm bound jmap acc1 rest

def freeOptNamesBAcc' (vm : BVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (acc : List String) : Option Code → List String
  | none => acc
  | some c => freeCodeNamesBAcc' vm bound jmap acc c

end


def freeCodeNamesB' (vm : BVarMap) (bound : List Var) (jmap : List (JoinId × List String))
    (c : Code) : List String :=
  freeCodeNamesBAcc' vm bound jmap [] c


def bjenvMapOf (jenv : List BJEntry) : List (JoinId × List String) :=
  jenv.map fun je => (je.id, je.capVars.map Prod.fst)


def collectBigJpCapturesPub (vm : BVarMap) (jenv : List BJEntry) (ps : List Var)
    (j : JoinId) (isRec : Bool) (body : Code) (filterCaps : Bool) : List (String × BigRep) :=
  let allScope : List (String × BigRep) :=
    let fromVm := vm.map fun (_, nm, r) => (nm, r)
    let fromJ := jenv.flatMap fun je => je.capVars
    (fromVm ++ fromJ).foldl (init := []) fun acc p =>
      if acc.any (·.1 == p.1) then acc else acc ++ [p]
  if !filterCaps then allScope
  else
    let initJmap :=
      let base := bjenvMapOf jenv
      if isRec then (j, []) :: base else base
    let needed := freeCodeNamesB' vm ps initJmap body
    allScope.filter fun p => needed.contains p.1


private theorem mem_addUniqueStrsB' (acc xs : List String) (s : String) :
    s ∈ addUniqueStrsB' acc xs ↔ s ∈ acc ∨ s ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [addUniqueStrsB']
  | cons hd tl ih =>
    simp only [addUniqueStrsB', List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases hc : acc.contains hd = true
    · simp only [hc, ↓reduceIte, List.mem_cons]
      have hhd : hd ∈ acc := by simpa [List.contains_iff_mem] using hc
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
      · rintro (h | rfl | h); exact Or.inl h; exact Or.inl hhd; exact Or.inr h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      tauto


mutual

private theorem mem_freeCodeNamesBAcc'_iff (vm : BVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (acc : List String) (s : String) :
    ∀ c : Code, s ∈ freeCodeNamesBAcc' vm bound jmap acc c ↔ s ∈ acc ∨ s ∈ freeCodeNamesB' vm bound jmap c
  | .bind x r k => by
    simp only [freeCodeNamesB', freeCodeNamesBAcc']
    rw [mem_freeCodeNamesBAcc'_iff vm (x :: bound) jmap _ s k,
      mem_freeCodeNamesBAcc'_iff vm (x :: bound) jmap (addUniqueStrsB' [] (freeRhsNamesB' vm bound r)) s k,
      mem_addUniqueStrsB', mem_addUniqueStrsB']
    simp only [List.not_mem_nil, false_or]; tauto
  | .jp j' ps' isRec' b' k' => by
    simp only [freeCodeNamesB', freeCodeNamesBAcc']
    rw [mem_freeCodeNamesBAcc'_iff vm bound _ _ s k',
      mem_freeCodeNamesBAcc'_iff vm bound _ (addUniqueStrsB' [] _) s k',
      mem_addUniqueStrsB', mem_addUniqueStrsB']
    simp only [List.not_mem_nil, false_or]; tauto
  | .jmp j' as => by
    simp only [freeCodeNamesB', freeCodeNamesBAcc', mem_addUniqueStrsB', List.not_mem_nil, false_or]; tauto
  | .case x alts d => by
    simp only [freeCodeNamesB', freeCodeNamesBAcc']
    rw [mem_freeOptNamesBAcc'_iff vm bound jmap _ s d,
      mem_freeOptNamesBAcc'_iff vm bound jmap (freeAltsNamesBAcc' vm bound jmap (addUniqueStrsB' [] _) alts) s d,
      mem_freeAltsNamesBAcc'_iff vm bound jmap _ s alts,
      mem_freeAltsNamesBAcc'_iff vm bound jmap (addUniqueStrsB' [] _) s alts,
      mem_addUniqueStrsB', mem_addUniqueStrsB']
    simp only [List.not_mem_nil, false_or]; tauto
  | .ret a => by
    simp only [freeCodeNamesB', freeCodeNamesBAcc', mem_addUniqueStrsB', List.not_mem_nil, false_or]
  | .tcall _ as => by
    simp only [freeCodeNamesB', freeCodeNamesBAcc', mem_addUniqueStrsB', List.not_mem_nil, false_or]
  | .trap => by
    simp only [freeCodeNamesB', freeCodeNamesBAcc', List.not_mem_nil, or_false]

private theorem mem_freeAltsNamesBAcc'_iff (vm : BVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (acc : List String) (s : String) :
    ∀ alts : List Alt, s ∈ freeAltsNamesBAcc' vm bound jmap acc alts ↔ s ∈ acc ∨ s ∈ freeAltsNamesBAcc' vm bound jmap [] alts
  | [] => by simp [freeAltsNamesBAcc']
  | .mk _ b :: rest => by
    simp only [freeAltsNamesBAcc']
    rw [mem_freeAltsNamesBAcc'_iff vm bound jmap _ s rest,
      mem_freeAltsNamesBAcc'_iff vm bound jmap (freeCodeNamesBAcc' vm bound jmap [] b) s rest,
      mem_freeCodeNamesBAcc'_iff vm bound jmap acc s b]
    simp only [freeCodeNamesB']; tauto

private theorem mem_freeOptNamesBAcc'_iff (vm : BVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (acc : List String) (s : String) :
    ∀ opt : Option Code, s ∈ freeOptNamesBAcc' vm bound jmap acc opt ↔ s ∈ acc ∨ s ∈ freeOptNamesBAcc' vm bound jmap [] opt
  | none => by simp [freeOptNamesBAcc']
  | some c => by
    simp only [freeOptNamesBAcc']
    exact mem_freeCodeNamesBAcc'_iff vm bound jmap acc s c

end


private theorem freeArgNamesB'_mem_scope {vm : BVarMap} {bound : List Var} {a : Arg} {s : String}
    (hs : s ∈ freeArgNamesB' vm bound a) : s ∈ vm.map (fun p => p.2.1) := by
  cases a with
  | var x =>
    simp only [freeArgNamesB'] at hs
    split at hs
    · cases hs
    · cases hl : vm.lookup x with
      | none => simp [hl] at hs
      | some nr =>
        simp only [hl, List.mem_singleton] at hs; subst hs
        exact List.mem_map.mpr ⟨(x, nr), mem_of_lookup_eq_some_fwd hl, rfl⟩
  | lit _ | erased => cases hs


private theorem freeArgsNamesB'_mem_scope {vm : BVarMap} {bound : List Var} {as : List Arg} {s : String}
    (hs : s ∈ freeArgsNamesB' vm bound as) : s ∈ vm.map (fun p => p.2.1) := by
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hs
  exact freeArgNamesB'_mem_scope ha


private theorem freeRhsNamesB'_mem_scope {vm : BVarMap} {bound : List Var} {r : Rhs} {s : String}
    (hs : s ∈ freeRhsNamesB' vm bound r) : s ∈ vm.map (fun p => p.2.1) := by
  cases r with
  | arg a => exact freeArgNamesB'_mem_scope hs
  | ctor _ as | prim _ as | call _ as => exact freeArgsNamesB'_mem_scope hs
  | proj x _ _ => exact freeArgNamesB'_mem_scope (a := .var x) hs


mutual

private theorem freeCodeNamesB'_mem_scope (vm : BVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (s : String) :
    ∀ c : Code, s ∈ freeCodeNamesB' vm bound jmap c →
      s ∈ vm.map (fun p => p.2.1) ∨ ∃ p ∈ jmap, s ∈ p.2
  | .bind x r k, hs => by
    simp only [freeCodeNamesB', freeCodeNamesBAcc'] at hs
    rw [mem_freeCodeNamesBAcc'_iff, mem_addUniqueStrsB'] at hs
    rcases hs with (h | h) | h
    · cases h
    · exact Or.inl (freeRhsNamesB'_mem_scope h)
    · exact freeCodeNamesB'_mem_scope vm (x :: bound) jmap s k h
  | .jp j' ps' isRec' b' k', hs => by
    simp only [freeCodeNamesB', freeCodeNamesBAcc'] at hs
    rw [mem_freeCodeNamesBAcc'_iff, mem_addUniqueStrsB'] at hs
    have hbf : ∀ t ∈ freeCodeNamesB' vm (ps' ++ bound) (if isRec' then (j', []) :: jmap else jmap) b',
        t ∈ vm.map (fun p => p.2.1) ∨ ∃ p ∈ jmap, t ∈ p.2 := by
      intro t ht
      rcases freeCodeNamesB'_mem_scope vm (ps' ++ bound) _ t b' ht with h1 | ⟨p, hp, htp⟩
      · exact Or.inl h1
      · cases isRec' with
        | false => exact Or.inr ⟨p, hp, htp⟩
        | true =>
          rcases List.mem_cons.mp hp with rfl | hp'
          · cases htp
          · exact Or.inr ⟨p, hp', htp⟩
    rcases hs with (h | h) | h
    · cases h
    · exact hbf s h
    · rcases freeCodeNamesB'_mem_scope vm bound _ s k' h with h1 | ⟨p, hp, hsp⟩
      · exact Or.inl h1
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact hbf s hsp
        · exact Or.inr ⟨p, hp', hsp⟩
  | .jmp j' as, hs => by
    simp only [freeCodeNamesB', freeCodeNamesBAcc', mem_addUniqueStrsB', List.not_mem_nil, false_or] at hs
    rcases hs with h1 | h2
    · cases hl : jmap.lookup j' with
      | none => simp [hl] at h1
      | some lst =>
        simp only [hl, Option.getD_some] at h1
        exact Or.inr ⟨(j', lst), mem_of_lookup_eq_some_fwd hl, h1⟩
    · exact Or.inl (freeArgsNamesB'_mem_scope h2)
  | .case x alts d, hs => by
    simp only [freeCodeNamesB', freeCodeNamesBAcc'] at hs
    rw [mem_freeOptNamesBAcc'_iff, mem_freeAltsNamesBAcc'_iff, mem_addUniqueStrsB'] at hs
    rcases hs with ((h | h) | h) | h
    · cases h
    · exact Or.inl (freeArgNamesB'_mem_scope h)
    · exact freeAltsNamesB'_mem_scope vm bound jmap s alts h
    · exact freeOptNamesB'_mem_scope vm bound jmap s d h
  | .ret a, hs => by
    simp only [freeCodeNamesB', freeCodeNamesBAcc', mem_addUniqueStrsB', List.not_mem_nil, false_or] at hs
    exact Or.inl (freeArgNamesB'_mem_scope hs)
  | .tcall _ as, hs => by
    simp only [freeCodeNamesB', freeCodeNamesBAcc', mem_addUniqueStrsB', List.not_mem_nil, false_or] at hs
    exact Or.inl (freeArgsNamesB'_mem_scope hs)
  | .trap, hs => by cases hs

private theorem freeAltsNamesB'_mem_scope (vm : BVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (s : String) :
    ∀ alts : List Alt, s ∈ freeAltsNamesBAcc' vm bound jmap [] alts →
      s ∈ vm.map (fun p => p.2.1) ∨ ∃ p ∈ jmap, s ∈ p.2
  | [], hs => by cases hs
  | .mk _ b :: rest, hs => by
    simp only [freeAltsNamesBAcc'] at hs
    rw [mem_freeAltsNamesBAcc'_iff] at hs
    rcases hs with h1 | h2
    · exact freeCodeNamesB'_mem_scope vm bound jmap s b h1
    · exact freeAltsNamesB'_mem_scope vm bound jmap s rest h2

private theorem freeOptNamesB'_mem_scope (vm : BVarMap) (bound : List Var)
    (jmap : List (JoinId × List String)) (s : String) :
    ∀ opt : Option Code, s ∈ freeOptNamesBAcc' vm bound jmap [] opt →
      s ∈ vm.map (fun p => p.2.1) ∨ ∃ p ∈ jmap, s ∈ p.2
  | none, hs => by cases hs
  | some c, hs => freeCodeNamesB'_mem_scope vm bound jmap s c hs

end


private theorem freeArgNamesB'_sub {vm1 vm2 : BVarMap} {b1 b2 : List Var} {extra : String → Prop}
    (hv : ∀ x nm r, x ∉ b1 → vm1.lookup x = some (nm, r) →
      extra nm ∨ (x ∉ b2 ∧ ∃ r', vm2.lookup x = some (nm, r')))
    {a : Arg} {s : String} (hs : s ∈ freeArgNamesB' vm1 b1 a) :
    extra s ∨ s ∈ freeArgNamesB' vm2 b2 a := by
  cases a with
  | var x =>
    simp only [freeArgNamesB'] at hs ⊢
    by_cases h1 : x ∈ b1
    · simp [h1] at hs
    · simp only [List.contains_eq_mem, decide_eq_true_eq, h1, ↓reduceIte] at hs
      cases hl1 : vm1.lookup x with
      | none => simp [hl1] at hs
      | some nr =>
        simp only [hl1, List.mem_singleton] at hs; subst hs
        rcases hv x nr.1 nr.2 h1 hl1 with he | ⟨hx2, r', hl2⟩
        · exact Or.inl he
        · exact Or.inr (by simp [hx2, hl2])
  | lit _ | erased => cases hs


private theorem freeArgsNamesB'_sub {vm1 vm2 : BVarMap} {b1 b2 : List Var} {extra : String → Prop}
    (hv : ∀ x nm r, x ∉ b1 → vm1.lookup x = some (nm, r) →
      extra nm ∨ (x ∉ b2 ∧ ∃ r', vm2.lookup x = some (nm, r')))
    {as : List Arg} {s : String} (hs : s ∈ freeArgsNamesB' vm1 b1 as) :
    extra s ∨ s ∈ freeArgsNamesB' vm2 b2 as := by
  obtain ⟨a, haMem, ha⟩ := List.mem_flatMap.mp hs
  rcases freeArgNamesB'_sub hv ha with he | h2
  · exact Or.inl he
  · exact Or.inr (List.mem_flatMap.mpr ⟨a, haMem, h2⟩)


private theorem freeRhsNamesB'_sub {vm1 vm2 : BVarMap} {b1 b2 : List Var} {extra : String → Prop}
    (hv : ∀ x nm r, x ∉ b1 → vm1.lookup x = some (nm, r) →
      extra nm ∨ (x ∉ b2 ∧ ∃ r', vm2.lookup x = some (nm, r')))
    {r : Rhs} {s : String} (hs : s ∈ freeRhsNamesB' vm1 b1 r) :
    extra s ∨ s ∈ freeRhsNamesB' vm2 b2 r := by
  cases r with
  | arg a => exact freeArgNamesB'_sub hv hs
  | ctor _ as | prim _ as | call _ as => exact freeArgsNamesB'_sub hv hs
  | proj x _ _ => exact freeArgNamesB'_sub hv (a := .var x) hs


mutual

private theorem freeCodeNamesB'_sub (c : Code) (vm1 vm2 : BVarMap) (b1 b2 : List Var)
    (j1 j2 : List (JoinId × List String)) (extra : String → Prop)
    (hv : ∀ x nm r, x ∉ b1 → vm1.lookup x = some (nm, r) →
      extra nm ∨ (x ∉ b2 ∧ ∃ r', vm2.lookup x = some (nm, r')))
    (hj : ∀ j' s, s ∈ (j1.lookup j').getD [] → extra s ∨ s ∈ (j2.lookup j').getD [])
    (s : String) (hs : s ∈ freeCodeNamesB' vm1 b1 j1 c) :
    extra s ∨ s ∈ freeCodeNamesB' vm2 b2 j2 c := by
  cases c with
  | bind x r k =>
    simp only [freeCodeNamesB', freeCodeNamesBAcc'] at hs ⊢
    rw [mem_freeCodeNamesBAcc'_iff, mem_addUniqueStrsB'] at hs
    rw [mem_freeCodeNamesBAcc'_iff, mem_addUniqueStrsB']
    rcases hs with (h | h) | h
    · cases h
    · rcases freeRhsNamesB'_sub hv h with he | h2
      · exact Or.inl he
      · exact Or.inr (Or.inl (Or.inr h2))
    · have hv' : ∀ y nm ry, y ∉ (x :: b1) → vm1.lookup y = some (nm, ry) →
          extra nm ∨ (y ∉ (x :: b2) ∧ ∃ ry', vm2.lookup y = some (nm, ry')) := by
        intro y nm ry hy hl
        have hne : y ≠ x := fun heq => hy (heq ▸ List.mem_cons_self)
        rcases hv y nm ry (fun hm => hy (List.mem_cons_of_mem _ hm)) hl with he | ⟨hy2, ry', hl2⟩
        · exact Or.inl he
        · exact Or.inr ⟨fun hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hne rfl; exact hy2 hm', ry', hl2⟩
      rcases freeCodeNamesB'_sub k vm1 vm2 (x :: b1) (x :: b2) j1 j2 extra hv' hj s h with he | h2
      · exact Or.inl he
      · exact Or.inr (Or.inr h2)
  | jp j' ps' isRec' b' k' =>
    simp only [freeCodeNamesB', freeCodeNamesBAcc'] at hs ⊢
    rw [mem_freeCodeNamesBAcc'_iff, mem_addUniqueStrsB'] at hs
    rw [mem_freeCodeNamesBAcc'_iff, mem_addUniqueStrsB']
    have hvb : ∀ y nm ry, y ∉ (ps' ++ b1) → vm1.lookup y = some (nm, ry) →
        extra nm ∨ (y ∉ (ps' ++ b2) ∧ ∃ ry', vm2.lookup y = some (nm, ry')) := by
      intro y nm ry hy hl
      rw [List.mem_append] at hy
      rcases hv y nm ry (fun hm => hy (Or.inr hm)) hl with he | ⟨hy2, ry', hl2⟩
      · exact Or.inl he
      · exact Or.inr ⟨fun hm => by rcases List.mem_append.mp hm with h1 | h2; exact hy (Or.inl h1); exact hy2 h2, ry', hl2⟩
    have hjb : ∀ j0 t, t ∈ ((if isRec' then (j', []) :: j1 else j1).lookup j0).getD [] →
        extra t ∨ t ∈ ((if isRec' then (j', []) :: j2 else j2).lookup j0).getD [] := by
      intro j0 t ht
      cases isRec' with
      | false => exact hj j0 t ht
      | true =>
        by_cases heq : j0 = j'
        · subst heq; simp at ht
        · simp only [↓reduceIte, List.lookup_cons, beq_false_of_ne heq] at ht ⊢
          exact hj j0 t ht
    have hbfSub : ∀ t, t ∈ freeCodeNamesB' vm1 (ps' ++ b1) (if isRec' then (j', []) :: j1 else j1) b' →
        extra t ∨ t ∈ freeCodeNamesB' vm2 (ps' ++ b2) (if isRec' then (j', []) :: j2 else j2) b' :=
      freeCodeNamesB'_sub b' vm1 vm2 (ps' ++ b1) (ps' ++ b2) _ _ extra hvb hjb
    have hjk : ∀ j0 t, t ∈ (((j', freeCodeNamesB' vm1 (ps' ++ b1) (if isRec' then (j', []) :: j1 else j1) b') :: j1).lookup j0).getD [] →
        extra t ∨ t ∈ (((j', freeCodeNamesB' vm2 (ps' ++ b2) (if isRec' then (j', []) :: j2 else j2) b') :: j2).lookup j0).getD [] := by
      intro j0 t ht
      by_cases heq : j0 = j'
      · subst heq; simp only [List.lookup_cons, beq_self_eq_true, Option.getD_some] at ht ⊢
        exact hbfSub t ht
      · simp only [List.lookup_cons, beq_false_of_ne heq] at ht ⊢
        exact hj j0 t ht
    rcases hs with (h | h) | h
    · cases h
    · rcases hbfSub s h with he | h2
      · exact Or.inl he
      · exact Or.inr (Or.inl (Or.inr h2))
    · rcases freeCodeNamesB'_sub k' vm1 vm2 b1 b2 _ _ extra hv hjk s h with he | h2
      · exact Or.inl he
      · exact Or.inr (Or.inr h2)
  | jmp j' as =>
    simp only [freeCodeNamesB', freeCodeNamesBAcc', mem_addUniqueStrsB', List.not_mem_nil, false_or] at hs ⊢
    rcases hs with h1 | h2
    · rcases hj j' s h1 with he | h2'; exact Or.inl he; exact Or.inr (Or.inl h2')
    · rcases freeArgsNamesB'_sub hv h2 with he | h2'; exact Or.inl he; exact Or.inr (Or.inr h2')
  | case x alts d =>
    simp only [freeCodeNamesB', freeCodeNamesBAcc'] at hs ⊢
    rw [mem_freeOptNamesBAcc'_iff, mem_freeAltsNamesBAcc'_iff, mem_addUniqueStrsB'] at hs
    rw [mem_freeOptNamesBAcc'_iff, mem_freeAltsNamesBAcc'_iff, mem_addUniqueStrsB']
    rcases hs with ((h | h) | h) | h
    · cases h
    · rcases freeArgNamesB'_sub hv h with he | h2
      · exact Or.inl he
      · exact Or.inr (Or.inl (Or.inl (Or.inr h2)))
    · rcases freeAltsNamesB'_sub alts vm1 vm2 b1 b2 j1 j2 extra hv hj s h with he | h2
      · exact Or.inl he
      · exact Or.inr (Or.inl (Or.inr h2))
    · rcases freeOptNamesB'_sub d vm1 vm2 b1 b2 j1 j2 extra hv hj s h with he | h2
      · exact Or.inl he
      · exact Or.inr (Or.inr h2)
  | ret a =>
    simp only [freeCodeNamesB', freeCodeNamesBAcc', mem_addUniqueStrsB', List.not_mem_nil, false_or] at hs ⊢
    exact freeArgNamesB'_sub hv hs
  | tcall _ as =>
    simp only [freeCodeNamesB', freeCodeNamesBAcc', mem_addUniqueStrsB', List.not_mem_nil, false_or] at hs ⊢
    exact freeArgsNamesB'_sub hv hs
  | trap => cases hs

private theorem freeAltsNamesB'_sub (alts : List Alt) (vm1 vm2 : BVarMap) (b1 b2 : List Var)
    (j1 j2 : List (JoinId × List String)) (extra : String → Prop)
    (hv : ∀ x nm r, x ∉ b1 → vm1.lookup x = some (nm, r) →
      extra nm ∨ (x ∉ b2 ∧ ∃ r', vm2.lookup x = some (nm, r')))
    (hj : ∀ j' s, s ∈ (j1.lookup j').getD [] → extra s ∨ s ∈ (j2.lookup j').getD [])
    (s : String) (hs : s ∈ freeAltsNamesBAcc' vm1 b1 j1 [] alts) :
    extra s ∨ s ∈ freeAltsNamesBAcc' vm2 b2 j2 [] alts := by
  cases alts with
  | nil => cases hs
  | cons a rest =>
    cases a with
    | mk _ b =>
      simp only [freeAltsNamesBAcc'] at hs ⊢
      rw [mem_freeAltsNamesBAcc'_iff] at hs ⊢
      rcases hs with h1 | h2
      · rcases freeCodeNamesB'_sub b vm1 vm2 b1 b2 j1 j2 extra hv hj s h1 with he | h2'
        · exact Or.inl he
        · exact Or.inr (Or.inl h2')
      · rcases freeAltsNamesB'_sub rest vm1 vm2 b1 b2 j1 j2 extra hv hj s h2 with he | h2'
        · exact Or.inl he
        · exact Or.inr (Or.inr h2')

private theorem freeOptNamesB'_sub (opt : Option Code) (vm1 vm2 : BVarMap) (b1 b2 : List Var)
    (j1 j2 : List (JoinId × List String)) (extra : String → Prop)
    (hv : ∀ x nm r, x ∉ b1 → vm1.lookup x = some (nm, r) →
      extra nm ∨ (x ∉ b2 ∧ ∃ r', vm2.lookup x = some (nm, r')))
    (hj : ∀ j' s, s ∈ (j1.lookup j').getD [] → extra s ∨ s ∈ (j2.lookup j').getD [])
    (s : String) (hs : s ∈ freeOptNamesBAcc' vm1 b1 j1 [] opt) :
    extra s ∨ s ∈ freeOptNamesBAcc' vm2 b2 j2 [] opt := by
  cases opt with
  | none => cases hs
  | some c => exact freeCodeNamesB'_sub c vm1 vm2 b1 b2 j1 j2 extra hv hj s hs

end


private theorem foldl_dedup_fst_spec {α : Type} (xs : List (String × α)) :
    ∀ acc : List (String × α),
      (acc.map Prod.fst).Nodup →
      let res := xs.foldl (init := acc) fun a p => if a.any (·.1 == p.1) then a else a ++ [p]
      (res.map Prod.fst).Nodup ∧
      (∀ p ∈ res, p ∈ acc ∨ p ∈ xs) ∧
      (∀ nm, (∃ r, (nm, r) ∈ acc ∨ (nm, r) ∈ xs) → ∃ r, (nm, r) ∈ res) := by
  induction xs with
  | nil =>
    intro acc hnd
    exact ⟨hnd, fun p hp => Or.inl hp, fun nm ⟨r, hr⟩ => ⟨r, hr.elim id (fun h => by cases h)⟩⟩
  | cons hd tl ih =>
    intro acc hnd
    simp only [List.foldl_cons]
    by_cases hany : acc.any (·.1 == hd.1) = true
    · simp only [hany, ↓reduceIte]
      obtain ⟨hnd', hsub, hcov⟩ := ih acc hnd
      refine ⟨hnd', fun p hp => (hsub p hp).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h)), ?_⟩
      intro nm ⟨r, hr⟩
      rcases hr with ha | hcons
      · exact hcov nm ⟨r, Or.inl ha⟩
      · rcases List.mem_cons.mp hcons with heq | htl
        · obtain ⟨q, hqAcc, hqEq⟩ := List.any_eq_true.mp hany
          have hqNm : q.1 = nm := by rw [beq_iff_eq.mp hqEq, ← heq]
          exact hcov nm ⟨q.2, Or.inl (by cases q; dsimp at hqNm; subst hqNm; exact hqAcc)⟩
        · exact hcov nm ⟨r, Or.inr htl⟩
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      have hni : hd.1 ∉ acc.map Prod.fst := by
        intro hm
        obtain ⟨q, hqAcc, hqEq⟩ := List.mem_map.mp hm
        exact hany (List.any_eq_true.mpr ⟨q, hqAcc, beq_iff_eq.mpr hqEq⟩)
      have hnd1 : ((acc ++ [hd]).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
        exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; intro heq; exact hni (heq ▸ ha)⟩
      obtain ⟨hnd', hsub, hcov⟩ := ih (acc ++ [hd]) hnd1
      refine ⟨hnd', fun p hp => ?_, fun nm ⟨r, hr⟩ => ?_⟩
      · rcases hsub p hp with h1 | h2
        · rcases List.mem_append.mp h1 with ha | hhd
          · exact Or.inl ha
          · exact Or.inr (List.mem_singleton.mp hhd ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · rcases hr with ha | hcons
        · exact hcov nm ⟨r, Or.inl (List.mem_append_left _ ha)⟩
        · rcases List.mem_cons.mp hcons with heq | htl
          · exact hcov nm ⟨r, Or.inl (List.mem_append_right _ (by rw [heq]; exact List.mem_singleton.mpr rfl))⟩
          · exact hcov nm ⟨r, Or.inr htl⟩


namespace Internal

theorem collectBigJpCapturesPub_nodup (vm : BVarMap) (jenv : List BJEntry) (ps : List Var)
    (j : JoinId) (isRec : Bool) (body : Code) (filterCaps : Bool) :
    ((collectBigJpCapturesPub vm jenv ps j isRec body filterCaps).map Prod.fst).Nodup := by
  have hnd := (foldl_dedup_fst_spec ((vm.map fun (_, nm, r) => (nm, r)) ++ jenv.flatMap fun je => je.capVars) [] List.nodup_nil).1
  unfold collectBigJpCapturesPub
  cases filterCaps with
  | false => exact hnd
  | true =>
    dsimp only
    have hsub : ∀ {α : Type} (l : List (String × α)) (p : String × α → Bool),
        (l.map Prod.fst).Nodup → ((l.filter p).map Prod.fst).Nodup := by
      intro α l p; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons hd tl ih =>
        intro h; rw [List.map_cons, List.nodup_cons] at h
        simp only [List.filter_cons]
        split
        · rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => by
            obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hm
            exact h.1 (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hqEq⟩), ih h.2⟩
        · exact ih h.2
    exact hsub _ _ hnd


end Internal

namespace Internal

theorem collectBigJpCapturesPub_subset_scope (vm : BVarMap) (jenv : List BJEntry)
    (ps : List Var) (j : JoinId) (isRec : Bool) (body : Code) (filterCaps : Bool)
    {q : String × BigRep} (hq : q ∈ collectBigJpCapturesPub vm jenv ps j isRec body filterCaps) :
    (∃ p ∈ vm, p.2 = q) ∨ (∃ je ∈ jenv, q ∈ je.capVars) := by
  unfold collectBigJpCapturesPub at hq
  have hmemAll : q ∈ ((vm.map fun (p : Var × String × BigRep) => p.2) ++ jenv.flatMap fun je => je.capVars).foldl
      (init := []) fun acc p => if acc.any (·.1 == p.1) then acc else acc ++ [p] := by
    cases filterCaps with
    | false => exact hq
    | true => exact (List.mem_filter.mp hq).1
  have hsub := (foldl_dedup_fst_spec ((vm.map fun (p : Var × String × BigRep) => p.2) ++ jenv.flatMap fun je => je.capVars) [] List.nodup_nil).2.1 q hmemAll
  rcases hsub with hnil | hm
  · cases hnil
  · rcases List.mem_append.mp hm with hvm | hj
    · obtain ⟨p, hp, hpEq⟩ := List.mem_map.mp hvm
      exact Or.inl ⟨p, hp, hpEq⟩
    · exact Or.inr (List.mem_flatMap.mp hj)


end Internal

private theorem collectBigJpCapturesPub_mem_of_needed (vm : BVarMap) (jenv : List BJEntry)
    (ps : List Var) (j : JoinId) (isRec : Bool) (body : Code) (filterCaps : Bool) {nm : String}
    (hneed : filterCaps = true → nm ∈ freeCodeNamesB' vm ps (if isRec then (j, []) :: bjenvMapOf jenv else bjenvMapOf jenv) body)
    (hscope : nm ∈ vm.map (fun p => p.2.1) ∨ nm ∈ jenv.flatMap (fun je => je.capVars.map Prod.fst)) :
    nm ∈ (collectBigJpCapturesPub vm jenv ps j isRec body filterCaps).map Prod.fst := by
  have hex : ∃ r, (nm, r) ∈ (vm.map fun (_, nm, r) => (nm, r)) ++ jenv.flatMap fun je => je.capVars := by
    rcases hscope with hvm | hj
    · obtain ⟨⟨x, nm', r⟩, hm, hEq⟩ := List.mem_map.mp hvm
      dsimp at hEq; subst hEq
      exact ⟨r, List.mem_append_left _ (List.mem_map.mpr ⟨(x, nm', r), hm, rfl⟩)⟩
    · obtain ⟨je, hje, hq⟩ := List.mem_flatMap.mp hj
      obtain ⟨⟨nm', r⟩, hqm, hEq⟩ := List.mem_map.mp hq
      dsimp at hEq; subst hEq
      exact ⟨r, List.mem_append_right _ (List.mem_flatMap.mpr ⟨je, hje, hqm⟩)⟩
  obtain ⟨r, hrAll⟩ := (foldl_dedup_fst_spec ((vm.map fun (_, nm, r) => (nm, r)) ++ jenv.flatMap fun je => je.capVars) [] List.nodup_nil).2.2 nm (by
    obtain ⟨r0, h0⟩ := hex; exact ⟨r0, Or.inr h0⟩)
  unfold collectBigJpCapturesPub
  cases filterCaps with
  | false => exact List.mem_map.mpr ⟨(nm, r), hrAll, rfl⟩
  | true =>
    have hc : (freeCodeNamesB' vm ps (if isRec then (j, []) :: bjenvMapOf jenv else bjenvMapOf jenv) body).contains nm = true := by
      simpa [List.contains_iff_mem] using hneed rfl
    exact List.mem_map.mpr ⟨(nm, r), List.mem_filter.mpr ⟨hrAll, hc⟩, rfl⟩


/-- Unified forward scope-coverage invariant for `BigNatLower` (handles BOTH `filterJpCaptures = true`
and `filterJpCaptures = false`). -/
def BScopeCovered (filterCaps : Bool) (vm : BVarMap) (jenv : List BJEntry)
    (locals : Environment F Nat) (c : Code) : Prop :=
  if filterCaps then
    ∀ nm ∈ freeCodeNamesB' vm [] (bjenvMapOf jenv) c, TypedForward.LocalsBound locals nm
  else
    (∀ nm ∈ vm.map (fun p => p.2.1), TypedForward.LocalsBound locals nm) ∧
    (∀ nm ∈ jenv.flatMap (fun je => je.capVars.map Prod.fst), TypedForward.LocalsBound locals nm)


/-- Forward scope-coverage for a `BigNatLower` right-hand side. -/
def BRhsCovered (vm : BVarMap) (locals : Environment F Nat) : Rhs → Prop
  | .arg a => BArgCovered vm locals a
  | .ctor _ as | .prim _ as | .call _ as => BArgsCovered vm locals as
  | .proj x _ _ => BArgCovered vm locals (.var x)


omit [Field F] [DecidableEq F] in
private theorem bLocalsBound_cons {locals : Environment F Nat} {nm0 nm : String} {w0 : SourceValue F}
    (h : TypedForward.LocalsBound locals nm) : TypedForward.LocalsBound ((nm0, w0) :: locals) nm := by
  by_cases heq : nm0 = nm
  · subst heq; exact ⟨w0, by simp⟩
  · obtain ⟨w, hfind⟩ := h
    exact ⟨w, by simp [beq_false_of_ne heq, hfind]⟩


namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeCovered_cons_unused {fc : Bool} {vm : BVarMap} {jenv : List BJEntry}
    {locals : Environment F Nat} {c : Code} {nm0 : String} {w0 : SourceValue F}
    (h : BScopeCovered fc vm jenv locals c) :
    BScopeCovered fc vm jenv ((nm0, w0) :: locals) c := by
  unfold BScopeCovered at h ⊢
  cases fc with
  | true => exact fun nm hnm => bLocalsBound_cons (h nm hnm)
  | false => exact ⟨fun nm hnm => bLocalsBound_cons (h.1 nm hnm),
                    fun nm hnm => bLocalsBound_cons (h.2 nm hnm)⟩


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeCovered_of_allVm {fc : Bool} {vm : BVarMap}
    {locals : Environment F Nat} {c : Code}
    (h : ∀ nm ∈ vm.map (fun p => p.2.1), TypedForward.LocalsBound locals nm) :
    BScopeCovered fc vm [] locals c := by
  unfold BScopeCovered
  cases fc with
  | true =>
    intro nm hnm
    rcases freeCodeNamesB'_mem_scope vm [] (bjenvMapOf []) nm c hnm with h1 | ⟨p, hp, _⟩
    · exact h nm h1
    · simp [bjenvMapOf] at hp
  | false => exact ⟨h, fun _ hm => by simp at hm⟩


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeCovered_bind_rhs {fc : Bool} {vm : BVarMap} {jenv : List BJEntry}
    {locals : Environment F Nat} {x : Var} {r : Rhs} {k : Code}
    (h : BScopeCovered fc vm jenv locals (.bind x r k)) :
    BRhsCovered vm locals r := by
  have hArg : ∀ a, (∀ nm ∈ freeArgNamesB' vm [] a, TypedForward.LocalsBound locals nm) →
      BArgCovered vm locals a := by
    intro a ha
    cases a with
    | var y => intro ny ry hl; exact ha ny (by simp [freeArgNamesB', hl])
    | lit _ | erased => trivial
  have hArgs : ∀ as, (∀ nm ∈ freeArgsNamesB' vm [] as, TypedForward.LocalsBound locals nm) →
      BArgsCovered vm locals as :=
    fun as has a haMem => hArg a (fun nm hnm => has nm (List.mem_flatMap.mpr ⟨a, haMem, hnm⟩))
  unfold BScopeCovered at h
  cases fc with
  | true =>
    have hr : ∀ nm ∈ freeRhsNamesB' vm [] r, TypedForward.LocalsBound locals nm := by
      intro nm hnm
      apply h nm
      simp only [freeCodeNamesB', freeCodeNamesBAcc']
      rw [mem_freeCodeNamesBAcc'_iff, mem_addUniqueStrsB']
      exact Or.inl (Or.inr hnm)
    cases r with
    | arg a => exact hArg a hr
    | ctor _ as | prim _ as | call _ as => exact hArgs as hr
    | proj y _ _ => exact hArg (.var y) hr
  | false =>
    have hAll : ∀ a, BArgCovered vm locals a := by
      intro a; cases a with
      | var y => intro ny ry hl; exact h.1 ny (List.mem_map.mpr ⟨(y, (ny, ry)), mem_of_lookup_eq_some_fwd hl, rfl⟩)
      | lit _ | erased => trivial
    cases r with
    | arg a => exact hAll a
    | ctor _ as | prim _ as | call _ as => exact fun a _ => hAll a
    | proj y _ _ => exact hAll (.var y)


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeCovered_bind_cont {fc : Bool} {vm : BVarMap} {jenv : List BJEntry}
    {locals : Environment F Nat} {x : Var} {r : Rhs} {k : Code}
    {nx : String} {rx : BigRep} {w1 : SourceValue F}
    (h : BScopeCovered fc vm jenv locals (.bind x r k)) :
    BScopeCovered fc ((x, nx, rx) :: vm) jenv ((nx, w1) :: locals) k := by
  unfold BScopeCovered at h ⊢
  cases fc with
  | true =>
    intro nm hnm
    have hsub := freeCodeNamesB'_sub k ((x, nx, rx) :: vm) vm [] [x]
      (bjenvMapOf jenv) (bjenvMapOf jenv) (fun s => s = nx)
      (fun y ny ry _ hl => by
        by_cases hyx : y = x
        · subst hyx
          simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
          exact Or.inl hl.1.symm
        · simp only [List.lookup, beq_false_of_ne hyx] at hl
          exact Or.inr ⟨by simp [hyx], ry, hl⟩)
      (fun _ _ h0 => Or.inr h0) nm hnm
    rcases hsub with rfl | h2
    · exact ⟨w1, by simp⟩
    · apply bLocalsBound_cons
      apply h nm
      simp only [freeCodeNamesB', freeCodeNamesBAcc']
      rw [mem_freeCodeNamesBAcc'_iff]
      exact Or.inr h2
  | false =>
    refine ⟨fun nm hnm => ?_, fun nm hnm => bLocalsBound_cons (h.2 nm hnm)⟩
    rcases List.mem_cons.mp hnm with rfl | htl
    · exact ⟨w1, by simp⟩
    · exact bLocalsBound_cons (h.1 nm htl)


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeCovered_ret {fc : Bool} {vm : BVarMap} {jenv : List BJEntry}
    {locals : Environment F Nat} {a : Arg}
    (h : BScopeCovered fc vm jenv locals (.ret a)) :
    BArgCovered vm locals a := by
  unfold BScopeCovered at h
  cases fc with
  | true =>
    cases a with
    | var y => intro ny ry hl; exact h ny (by simp [freeCodeNamesB', freeCodeNamesBAcc', freeArgNamesB', mem_addUniqueStrsB', hl])
    | lit _ | erased => trivial
  | false =>
    cases a with
    | var y => intro ny ry hl; exact h.1 ny (List.mem_map.mpr ⟨(y, (ny, ry)), mem_of_lookup_eq_some_fwd hl, rfl⟩)
    | lit _ | erased => trivial


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeCovered_tcall {fc : Bool} {vm : BVarMap} {jenv : List BJEntry}
    {locals : Environment F Nat} {g : FunId} {as : List Arg}
    (h : BScopeCovered fc vm jenv locals (.tcall g as)) :
    BArgsCovered vm locals as := by
  unfold BScopeCovered at h
  cases fc with
  | true =>
    intro a haMem
    cases a with
    | var y =>
      intro ny ry hl
      apply h ny
      simp only [freeCodeNamesB', freeCodeNamesBAcc', mem_addUniqueStrsB', List.not_mem_nil, false_or]
      exact List.mem_flatMap.mpr ⟨.var y, haMem, by simp [freeArgNamesB', hl]⟩
    | lit _ | erased => trivial
  | false =>
    intro a _
    cases a with
    | var y => intro ny ry hl; exact h.1 ny (List.mem_map.mpr ⟨(y, (ny, ry)), mem_of_lookup_eq_some_fwd hl, rfl⟩)
    | lit _ | erased => trivial


end Internal

private theorem bjenvMapOf_lookup_of_find? :
    ∀ {jenv : List BJEntry} {j : JoinId} {ji : BJEntry},
      jenv.find? (·.id == j) = some ji →
      (bjenvMapOf jenv).lookup j = some (ji.capVars.map Prod.fst)
  | [], _, _, hf => by cases hf
  | hd :: tl, j, ji, hf => by
    simp only [List.find?_cons] at hf
    by_cases heq : (hd.id == j) = true
    · simp only [heq, Option.some.injEq] at hf; subst hf
      simp [bjenvMapOf, beq_iff_eq.mp heq]
    · simp only [heq] at hf
      have hne : (j == hd.id) = false := by
        rw [Bool.eq_false_iff]; intro h; exact heq (beq_iff_eq.mpr (beq_iff_eq.mp h).symm)
      simp only [bjenvMapOf, List.map_cons, List.lookup_cons, hne]
      exact bjenvMapOf_lookup_of_find? hf


namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeCovered_jmp {fc : Bool} {vm : BVarMap} {jenv : List BJEntry}
    {locals : Environment F Nat} {j : JoinId} {as : List Arg} {ji : BJEntry}
    (hf : jenv.find? (·.id == j) = some ji)
    (h : BScopeCovered fc vm jenv locals (.jmp j as)) :
    BArgsCovered vm locals as ∧ ∀ nm ∈ ji.capVars.map Prod.fst, TypedForward.LocalsBound locals nm := by
  unfold BScopeCovered at h
  cases fc with
  | true =>
    constructor
    · intro a haMem
      cases a with
      | var y =>
        intro ny ry hl
        apply h ny
        simp only [freeCodeNamesB', freeCodeNamesBAcc', mem_addUniqueStrsB', List.not_mem_nil, false_or]
        exact Or.inr (List.mem_flatMap.mpr ⟨.var y, haMem, by simp [freeArgNamesB', hl]⟩)
      | lit _ | erased => trivial
    · intro nm hnm
      apply h nm
      simp only [freeCodeNamesB', freeCodeNamesBAcc', mem_addUniqueStrsB', List.not_mem_nil, false_or]
      rw [bjenvMapOf_lookup_of_find? hf]; exact Or.inl hnm
  | false =>
    refine ⟨fun a _ => ?_, fun nm hnm => h.2 nm (List.mem_flatMap.mpr ⟨ji, List.mem_of_find?_eq_some hf, hnm⟩)⟩
    cases a with
    | var y => intro ny ry hl; exact h.1 ny (List.mem_map.mpr ⟨(y, (ny, ry)), mem_of_lookup_eq_some_fwd hl, rfl⟩)
    | lit _ | erased => trivial


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeCovered_case_scrut {fc : Bool} {vm : BVarMap} {jenv : List BJEntry}
    {locals : Environment F Nat} {x : Var} {alts : List Alt} {d : Option Code}
    (h : BScopeCovered fc vm jenv locals (.case x alts d)) :
    BArgCovered vm locals (.var x) := by
  unfold BScopeCovered at h
  cases fc with
  | true =>
    intro nx rx hl
    apply h nx
    simp only [freeCodeNamesB', freeCodeNamesBAcc']
    rw [mem_freeOptNamesBAcc'_iff, mem_freeAltsNamesBAcc'_iff, mem_addUniqueStrsB']
    exact Or.inl (Or.inl (Or.inr (by simp [freeArgNamesB', hl])))
  | false =>
    intro nx rx hl
    exact h.1 nx (List.mem_map.mpr ⟨(x, (nx, rx)), mem_of_lookup_eq_some_fwd hl, rfl⟩)


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeCovered_case_alt {fc : Bool} {vm : BVarMap} {jenv : List BJEntry}
    {locals : Environment F Nat} {x : Var} {alts : List Alt} {d : Option Code}
    {k : CtorKey} {b : Code} (hmem : Alt.mk k b ∈ alts)
    (h : BScopeCovered fc vm jenv locals (.case x alts d)) :
    BScopeCovered fc vm jenv locals b := by
  unfold BScopeCovered at h ⊢
  cases fc with
  | true =>
    have halt : ∀ (as : List Alt), Alt.mk k b ∈ as →
        ∀ nm ∈ freeCodeNamesB' vm [] (bjenvMapOf jenv) b,
        nm ∈ freeAltsNamesBAcc' vm [] (bjenvMapOf jenv) [] as := by
      intro as; induction as with
      | nil => intro hm; cases hm
      | cons a rest ih =>
        intro hm nm hnm
        cases a with
        | mk k' b' =>
          simp only [freeAltsNamesBAcc']
          rw [mem_freeAltsNamesBAcc'_iff]
          rcases List.mem_cons.mp hm with heq | htl
          · cases heq; exact Or.inl hnm
          · exact Or.inr (ih htl nm hnm)
    intro nm hnm
    apply h nm
    simp only [freeCodeNamesB', freeCodeNamesBAcc']
    rw [mem_freeOptNamesBAcc'_iff, mem_freeAltsNamesBAcc'_iff]
    exact Or.inl (Or.inr (halt alts hmem nm hnm))
  | false => exact h


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeCovered_case_dflt {fc : Bool} {vm : BVarMap} {jenv : List BJEntry}
    {locals : Environment F Nat} {x : Var} {alts : List Alt} {c : Code}
    (h : BScopeCovered fc vm jenv locals (.case x alts (some c))) :
    BScopeCovered fc vm jenv locals c := by
  unfold BScopeCovered at h ⊢
  cases fc with
  | true =>
    intro nm hnm
    apply h nm
    simp only [freeCodeNamesB', freeCodeNamesBAcc']
    rw [mem_freeOptNamesBAcc'_iff]
    exact Or.inr hnm
  | false => exact h


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeCovered_jp_caps_and_k {fc : Bool} {vm : BVarMap} {jenv : List BJEntry}
    {locals : Environment F Nat} {j : JoinId} {ps : List Var} {isRec : Bool} {b k : Code}
    {ji : BJEntry}
    (hid : ji.id = j)
    (hcaps : ji.capVars = collectBigJpCapturesPub vm jenv ps j isRec b fc)
    (h : BScopeCovered fc vm jenv locals (.jp j ps isRec b k)) :
    (∀ nm ∈ ji.capVars.map Prod.fst, TypedForward.LocalsBound locals nm) ∧
    BScopeCovered fc vm (ji :: jenv) locals k := by
  unfold BScopeCovered at h ⊢
  cases fc with
  | true =>
    have hcapsBound : ∀ nm ∈ ji.capVars.map Prod.fst, TypedForward.LocalsBound locals nm := by
      intro nm hnm
      rw [hcaps] at hnm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hnm
      unfold collectBigJpCapturesPub at hq
      have hneed : q.1 ∈ freeCodeNamesB' vm ps (if isRec then (j, []) :: bjenvMapOf jenv else bjenvMapOf jenv) b := by
        simpa [List.contains_iff_mem] using (List.mem_filter.mp hq).2
      apply h q.1
      simp only [freeCodeNamesB', freeCodeNamesBAcc']
      rw [mem_freeCodeNamesBAcc'_iff, mem_addUniqueStrsB']
      exact Or.inl (Or.inr (by simpa [freeCodeNamesB'] using hneed))
    refine ⟨hcapsBound, fun nm hnm => ?_⟩
    have hsub := freeCodeNamesB'_sub k vm vm [] []
      (bjenvMapOf (ji :: jenv))
      ((j, freeCodeNamesB' vm ps (if isRec then (j, []) :: bjenvMapOf jenv else bjenvMapOf jenv) b) :: bjenvMapOf jenv)
      (fun _ => False)
      (fun y ny ry _ hl => Or.inr ⟨by simp, ry, hl⟩)
      (fun j0 s hs => by
        by_cases hj : j0 = j
        · subst hj
          simp only [bjenvMapOf, List.map_cons, hid, List.lookup_cons, beq_self_eq_true, Option.getD_some] at hs ⊢
          rw [hcaps] at hs
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          unfold collectBigJpCapturesPub at hq
          exact Or.inr (by simpa [freeCodeNamesB', bjenvMapOf, List.contains_iff_mem] using (List.mem_filter.mp hq).2)
        · simp only [bjenvMapOf, List.map_cons, hid, List.lookup_cons, beq_false_of_ne hj] at hs ⊢
          exact Or.inr hs) nm hnm
    rcases hsub with hfalse | h2
    · exact False.elim hfalse
    · apply h nm
      simp only [freeCodeNamesB', freeCodeNamesBAcc']
      rw [mem_freeCodeNamesBAcc'_iff]
      exact Or.inr (by simpa [freeCodeNamesB'] using h2)
  | false =>
    have hcapsBound : ∀ nm ∈ ji.capVars.map Prod.fst, TypedForward.LocalsBound locals nm := by
      intro nm hnm
      rw [hcaps] at hnm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hnm
      rcases collectBigJpCapturesPub_subset_scope vm jenv ps j isRec b false hq with ⟨p, hp, hpEq⟩ | ⟨je, hje, hqm⟩
      · exact h.1 q.1 (List.mem_map.mpr ⟨p, hp, by rw [hpEq]⟩)
      · exact h.2 q.1 (List.mem_flatMap.mpr ⟨je, hje, List.mem_map.mpr ⟨q, hqm, rfl⟩⟩)
    exact ⟨hcapsBound, h.1, fun nm hnm => by
      simp only [List.flatMap_cons, List.mem_append] at hnm
      rcases hnm with h1 | h2
      · exact hcapsBound nm h1
      · exact h.2 nm h2⟩


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem evalCapArgs_of_all_bound {locals : Environment F Nat} :
    ∀ {capNames : List String},
      (∀ nm ∈ capNames, TypedForward.LocalsBound locals nm) →
      ∃ capWs, EvalCapArgs locals capNames capWs ∧ capWs.length = capNames.length
  | [], _ => ⟨[], trivial, rfl⟩
  | nm :: rest, h => by
    obtain ⟨w, hfind⟩ := h nm List.mem_cons_self
    obtain ⟨ws, htl, hlen⟩ := evalCapArgs_of_all_bound (fun s hs => h s (List.mem_cons_of_mem _ hs))
    exact ⟨w :: ws, ⟨hfind, htl⟩, by simp [hlen]⟩


end Internal

omit [Field F] [DecidableEq F] in
private theorem localsBound_of_capZip_append {capNames : List String}
    {capWs : List (SourceValue F)} {extra : Environment F Nat} {nm : String}
    (hlen : capNames.length = capWs.length) (hmem : nm ∈ capNames) :
    TypedForward.LocalsBound (capNames.zip capWs ++ extra) nm := by
  induction capNames generalizing capWs with
  | nil => cases hmem
  | cons hd tl ih =>
    cases capWs with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.zip_cons_cons, List.cons_append]
      by_cases heq : hd = nm
      · subst heq; exact ⟨w, by simp⟩
      · rcases List.mem_cons.mp hmem with rfl | htl
        · exact False.elim (heq rfl)
        · exact bLocalsBound_cons (ih (Nat.succ.inj hlen) htl)


namespace Internal

theorem bBindVmPub_lookup_spec {vm : BVarMap} :
    ∀ {ps : List Var} {pns : List String} {prs : List BigRep},
      ps.length = pns.length → pns.length = prs.length →
      ∀ x nm r, (bBindVmPub vm ps (pns.zip prs)).lookup x = some (nm, r) →
        nm ∈ pns ∨ (x ∉ ps ∧ vm.lookup x = some (nm, r))
  | [], [], [], _, _, x, nm, r, hl => Or.inr ⟨by simp, hl⟩
  | p :: pt, pn :: pnt, pr :: prt, h1, h2, x, nm, r, hl => by
    simp only [List.zip_cons_cons, bBindVmPub] at hl
    rcases bBindVmPub_lookup_spec (Nat.succ.inj h1) (Nat.succ.inj h2) x nm r hl with hmem | ⟨hni, hl'⟩
    · exact Or.inl (List.mem_cons_of_mem _ hmem)
    · by_cases hxp : x = p
      · subst hxp
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl'
        exact Or.inl (hl'.1 ▸ List.mem_cons_self)
      · simp only [List.lookup_cons, beq_false_of_ne hxp] at hl'
        exact Or.inr ⟨fun hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hxp rfl; exact hni hm', hl'⟩


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem bScopeCovered_jp_body {fc : Bool} {vm : BVarMap} {jenv : List BJEntry}
    {j : JoinId} {ps : List Var} {isRec : Bool} {b : Code}
    {pns : List String} {prs : List BigRep} {ji : BJEntry}
    {capWs paramWs : List (SourceValue F)}
    (hid : ji.id = j)
    (hcaps : ji.capVars = collectBigJpCapturesPub vm jenv ps j isRec b fc)
    (hlen1 : ps.length = pns.length) (hlen2 : pns.length = prs.length)
    (hlenCap : ji.capVars.length = capWs.length) (hlenPar : pns.length = paramWs.length) :
    BScopeCovered fc (bBindVmPub vm ps (pns.zip prs)) (if isRec then ji :: jenv else jenv)
      ((ji.capVars.map Prod.fst).zip capWs ++ pns.zip paramWs) b := by
  have hCapB : ∀ nm ∈ ji.capVars.map Prod.fst,
      TypedForward.LocalsBound ((ji.capVars.map Prod.fst).zip capWs ++ pns.zip paramWs) nm :=
    fun nm hnm => localsBound_of_capZip_append (by simp [hlenCap]) hnm
  have hParB : ∀ nm ∈ pns,
      TypedForward.LocalsBound ((ji.capVars.map Prod.fst).zip capWs ++ pns.zip paramWs) nm := by
    intro nm hnm
    have hright : TypedForward.LocalsBound (pns.zip paramWs) nm := by
      simpa using localsBound_of_capZip_append (extra := []) hlenPar hnm
    obtain ⟨w, hf⟩ := hright
    cases hleft : ((ji.capVars.map Prod.fst).zip capWs).find? (·.1 == nm) with
    | some p =>
      have hp1 : p.1 = nm := beq_iff_eq.mp (by simpa using List.find?_some hleft)
      exact ⟨p.2, by rw [List.find?_append, hleft, Option.some_or]; cases p; dsimp at hp1; subst hp1; rfl⟩
    | none => exact ⟨w, by rw [List.find?_append, hleft, Option.none_or]; exact hf⟩
  unfold BScopeCovered
  cases fc with
  | true =>
    intro nm hnm
    have hsub := freeCodeNamesB'_sub b (bBindVmPub vm ps (pns.zip prs)) vm [] ps
      (bjenvMapOf (if isRec then ji :: jenv else jenv))
      (if isRec then (j, []) :: bjenvMapOf jenv else bjenvMapOf jenv)
      (fun s => s ∈ pns ∨ s ∈ ji.capVars.map Prod.fst)
      (fun x nm' r _ hl => by
        rcases bBindVmPub_lookup_spec hlen1 hlen2 x nm' r hl with hpn | ⟨hni, hl'⟩
        · exact Or.inl (Or.inl hpn)
        · exact Or.inr ⟨hni, r, hl'⟩)
      (fun j0 s hs => by
        cases isRec with
        | false => exact Or.inr hs
        | true =>
          simp only [↓reduceIte] at hs ⊢
          by_cases hj : j0 = j
          · subst hj
            simp only [bjenvMapOf, List.map_cons, hid, List.lookup_cons, beq_self_eq_true, Option.getD_some] at hs
            exact Or.inl (Or.inr hs)
          · simp only [bjenvMapOf, List.map_cons, hid, List.lookup_cons, beq_false_of_ne hj] at hs ⊢
            exact Or.inr hs) nm hnm
    rcases hsub with (hpn | hcap) | hneed
    · exact hParB nm hpn
    · exact hCapB nm hcap
    · apply hCapB nm
      rw [hcaps]
      apply collectBigJpCapturesPub_mem_of_needed vm jenv ps j isRec b true (fun _ => hneed)
      rcases freeCodeNamesB'_mem_scope vm ps _ nm b hneed with hvm | ⟨p, hp, hsp⟩
      · exact Or.inl hvm
      · apply Or.inr
        have hp' : p ∈ bjenvMapOf jenv := by
          cases isRec with
          | false => exact hp
          | true => rcases List.mem_cons.mp hp with rfl | htl; cases hsp; exact htl
        obtain ⟨je, hje, rfl⟩ := List.mem_map.mp hp'
        exact List.mem_flatMap.mpr ⟨je, hje, hsp⟩
  | false =>
    have hVmInCap : ∀ nm ∈ vm.map (fun p => p.2.1), nm ∈ ji.capVars.map Prod.fst := fun nm hnm => by
      rw [hcaps]; exact collectBigJpCapturesPub_mem_of_needed vm jenv ps j isRec b false (fun h => by cases h) (Or.inl hnm)
    have hJInCap : ∀ nm ∈ jenv.flatMap (fun je => je.capVars.map Prod.fst), nm ∈ ji.capVars.map Prod.fst := fun nm hnm => by
      rw [hcaps]; exact collectBigJpCapturesPub_mem_of_needed vm jenv ps j isRec b false (fun h => by cases h) (Or.inr hnm)
    constructor
    · intro nm hnm
      have hmemBind : ∀ {ps' : List Var} {nrs' : List (String × BigRep)} {vm0 : BVarMap},
          nm ∈ (bBindVmPub vm0 ps' nrs').map (fun p => p.2.1) →
          nm ∈ nrs'.map Prod.fst ∨ nm ∈ vm0.map (fun p => p.2.1) := by
        intro ps'; induction ps' with
        | nil => intro _ _ hm; exact Or.inr hm
        | cons _ tl ih =>
          intro nrs' vm0 hm; cases nrs' with
          | nil => exact Or.inr hm
          | cons nr nrt =>
            rcases ih hm with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact Or.inl List.mem_cons_self
              · exact Or.inr h2'
      rcases hmemBind hnm with hzip | hvm0
      · have hpn : nm ∈ pns := by
          obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp hzip
          exact (List.of_mem_zip hnr).1
        exact hParB nm hpn
      · exact hCapB nm (hVmInCap nm hvm0)
    · intro nm hnm
      cases isRec with
      | false => exact hCapB nm (hJInCap nm hnm)
      | true =>
        simp only [↓reduceIte, List.flatMap_cons, List.mem_append] at hnm
        rcases hnm with h1 | h2
        · exact hCapB nm h1
        · exact hCapB nm (hJInCap nm h2)


end Internal

namespace Internal

theorem noRawNatSuccVal_of_arg {P : Program} {ρ : Env} {a : Arg} {v : Fir.Val}
    (hρ : NoRawNatSuccEnv P ρ) (he : a.eval ρ = some v) : NoRawNatSuccVal P v := by
  cases a with
  | var x => exact hρ x v he
  | lit l => simp only [Arg.eval, Option.some.injEq] at he; subst he; simp [NoRawNatSuccVal]
  | erased => simp only [Arg.eval, Option.some.injEq] at he; subst he; simp [NoRawNatSuccVal]


end Internal

namespace Internal

theorem noRawNatSuccVal_of_args {P : Program} {ρ : Env} (hρ : NoRawNatSuccEnv P ρ) :
    ∀ {as : List Arg} {vs : List Fir.Val},
      Fir.evalArgs ρ as = some vs → ∀ v ∈ vs, NoRawNatSuccVal P v
  | [], _, he, v, hv => by
    simp only [Fir.evalArgs, Option.some.injEq] at he; subst he; cases hv
  | a :: at_, vs, he, v, hv => by
    simp only [Fir.evalArgs] at he
    cases ha : a.eval ρ with
    | none => simp [ha] at he
    | some va =>
      simp only [ha] at he
      cases htl : Fir.evalArgs ρ at_ with
      | none => simp [htl] at he
      | some vtl =>
        simp only [htl, Option.some.injEq] at he; subst he
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact noRawNatSuccVal_of_arg hρ ha
        · exact noRawNatSuccVal_of_args hρ htl v hv'


end Internal

namespace Internal

theorem noRawNatSuccEnv_insert {P : Program} {ρ : Env} {x : Var} {v : Fir.Val}
    (hρ : NoRawNatSuccEnv P ρ) (hv : NoRawNatSuccVal P v) : NoRawNatSuccEnv P (ρ.insert x v) := by
  intro y vy hy
  by_cases hyx : y = x
  · subst hyx; rw [Src.NatMap.get?_insert_self, Option.some.injEq] at hy; exact hy ▸ hv
  · rw [FirFacts.get?_insert_ne ρ v (Ne.symm hyx)] at hy; exact hρ y vy hy


end Internal

namespace Internal

theorem noRawNatSuccEnv_bindAll {P : Program} :
    ∀ {ps : List Var} {vs : List Fir.Val} {ρ : Env},
      NoRawNatSuccEnv P ρ → (∀ v ∈ vs, NoRawNatSuccVal P v) →
      NoRawNatSuccEnv P (Fir.bindAll ρ ps vs)
  | [], _, _, hρ, _ => hρ
  | _ :: _, [], _, hρ, _ => hρ
  | _p :: pt, v :: vt, _ρ, hρ, hvs =>
    noRawNatSuccEnv_bindAll (ps := pt) (vs := vt)
      (noRawNatSuccEnv_insert hρ (hvs v List.mem_cons_self))
      (fun u hu => hvs u (List.mem_cons_of_mem _ hu))


end Internal

private theorem noRawNatSuccVal_boolVal {P : Program}
    (hnrs : noRawNatSuccCtor P = true) (b : Bool) {v : Fir.Val} (hb : boolVal P b = some v) :
    NoRawNatSuccVal P v := by
  unfold noRawNatSuccCtor at hnrs
  simp only [Bool.and_eq_true] at hnrs
  have hdisj := hnrs.1
  unfold boolVal at hb
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    cases hf : P.known.boolFalse with
    | none => simp [hf] at hb
    | some kf =>
      simp only [hf, Program.ctorInfo?, CtorInfo.ofKey] at hb
      cases hfind : P.ctors.find? (·.key == kf) with
      | none => simp [hfind] at hb
      | some e =>
        simp only [hfind, Option.map_some, Option.some.injEq] at hb; subst hb
        unfold NoRawNatSuccVal
        exact ⟨fun hEq => by rw [hEq, hf] at hdisj; simp at hdisj, fun _ hm => by cases hm⟩
  | true =>
    simp only [↓reduceIte] at hb
    cases ht : P.known.boolTrue with
    | none => simp [ht] at hb
    | some kt =>
      simp only [ht, Program.ctorInfo?, CtorInfo.ofKey] at hb
      cases hfind : P.ctors.find? (·.key == kt) with
      | none => simp [hfind] at hb
      | some e =>
        simp only [hfind, Option.map_some, Option.some.injEq] at hb; subst hb
        unfold NoRawNatSuccVal
        exact ⟨fun hEq => by rw [hEq, ht] at hdisj; simp at hdisj, fun _ hm => by cases hm⟩


namespace Internal

theorem noRawNatSuccVal_primResult {P : Program}
    (hnrs : noRawNatSuccCtor P = true) {op : Prim} {vs : List Fir.Val} {v : Fir.Val}
    (hallow : bigAllowedPrim op = true) (hpr : primResult P op vs = .ok v) :
    NoRawNatSuccVal P v := by
  have hNotArr : op.isArr = false := by
    cases op with | arr _ => simp [bigAllowedPrim] at hallow | _ => rfl
  unfold primResult at hpr
  cases hna : natArgs vs with
  | none =>
    simp only [hna, Fir.arrResult_of_not_arr hNotArr] at hpr; cases hpr
  | some ns =>
    simp only [hna] at hpr
    cases hs : op.sem ns with
    | none =>
      simp only [hs, Fir.arrResult_of_not_arr hNotArr] at hpr; cases hpr
    | some l =>
      simp only [hs] at hpr
      cases l with
      | nat n =>
        simp only [IxCC.Sem.Result.ok.injEq] at hpr; subst hpr
        simp [NoRawNatSuccVal]
      | «bool» b =>
        exact noRawNatSuccVal_boolVal hnrs b (Fir.Proof.Shape.ofOption_ok hpr)


end Internal

namespace Internal

/-- Derive `validData P cert d = true` whenever `repOf P cert feat sh = .data d`. -/
theorem validData_of_repOf_eq_data {P : Program} {cert : ShapeCert} {feat : Features}
    {sh : Shape} {d : Nat} (h : repOf P cert feat sh = .data d) :
    validData P cert d = true ∧ sh = .data d := by
  cases sh with
  | data d' =>
    simp only [repOf] at h
    split at h
    · cases h; exact ⟨‹_›, rfl⟩
    · cases h
  | nat | irr | any | «fn» | inter _ _ | arr _ _ => simp [repOf] at h
  | word w => cases w <;> simp [repOf] at h
  | natLt b =>
    simp only [repOf] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  | «enum» ind => simp only [repOf] at h; split at h <;> cases h


end Internal

private theorem valDepth_pos_big (v : Fir.Val) : 0 < TypedForward.valDepth v := by
  cases v <;> simp [TypedForward.valDepth]


namespace Internal

omit [DecidableEq F] in
/-- When `bps.stFinal.needBigNat = false`, any `BTVR`-related value on a valid core non-`.bigNat`
rep with `noObjBNHeap h = true ∧ noObjBNVal w = true` automatically satisfies `ValWithinLimit v`! -/
theorem btvr_valWithinLimit_of_noBN {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {h : Heap F}
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hnoBigField : ∀ d D ci k fl fi sh, cert.data? d = some D →
      (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh ≠ .bigNat)
    (hh : noObjBNHeap h = true) :
    ∀ {r : BigRep} {v : Fir.Val} {w : SourceValue F},
      BTVR P cert plan (bigFast P cert) h r v w →
      isBigCoreRep r = true → r ≠ .bigNat →
      (∀ d, r = .base (.data d) → (bigFast P cert).validDataArr.getD d false = true) →
      noObjBNVal w = true → ValWithinLimit v := by
  have hhAt : ∀ a w0, h[a]? = some w0 → noObjBNVal w0 = true := fun a w0 hget =>
    noObjBNVals_mem hh (List.mem_of_getElem? hget)
  have hBVR : ∀ (m : Nat) (v : Fir.Val) (w : SourceValue F),
      TypedForward.valDepth v ≤ m →
      BVR P objQName bytesQName h v w → noObjBNVal w = true → ValWithinLimit v := by
    intro m; induction m with
    | zero => intro v _ hdep _ _; have := valDepth_pos_big v; omega
    | succ m ih =>
      intro v w hdep hvr hnw
      cases hvr with
      | erased => exact .erased
      | nat hn => exact .nat hn
      | natBig => simp [noObjBNVal] at hnw
      | str _ => exact .str _
      | @ctor c idx entry fs ps atIdx keyEq arEq hvs =>
        refine .ctor c (fun u hu => ?_)
        have hps : noObjBNVals ps = true := by
          simp only [noObjBNVal, Bool.and_eq_true] at hnw; exact hnw.2
        have hmem : ∀ (vs' : List Fir.Val) (ps' : List (SourceValue F)),
            BVRs P objQName bytesQName h vs' ps' → noObjBNVals ps' = true →
            (∀ u' ∈ vs', TypedForward.valDepth u' ≤ m) → ∀ u' ∈ vs', ValWithinLimit u' := by
          intro vs'; induction vs' with
          | nil => intro _ _ _ _ _ hu'; cases hu'
          | cons v0 vt ihv =>
            intro ps' hvs' hps' hle' u' hu'
            cases ps' with
            | nil => cases hvs'
            | cons p0 pt =>
              cases hvs' with
              | cons haddr hv0 htl =>
                simp only [noObjBNVals, Bool.and_eq_true] at hps'
                rcases List.mem_cons.mp hu' with rfl | hut
                · exact ih u' _ (hle' u' List.mem_cons_self) hv0 (hhAt _ _ haddr)
                · exact ihv pt htl hps'.2 (fun x hx => hle' x (List.mem_cons_of_mem _ hx)) u' hut
        exact hmem fs ps hvs hps
          (fun u' hu' => Nat.le_of_lt_succ (lt_of_lt_of_le (TypedForward.valDepth_lt_ctor hu') hdep)) u hu
  have hInd : ∀ (m : Nat) (r : BigRep) (v : Fir.Val) (w : SourceValue F),
      TypedForward.valDepth v ≤ m →
      BTVR P cert plan (bigFast P cert) h r v w →
      isBigCoreRep r = true → r ≠ .bigNat →
      (∀ d, r = .base (.data d) → (bigFast P cert).validDataArr.getD d false = true) →
      noObjBNVal w = true → ValWithinLimit v := by
    intro m; induction m with
    | zero => intro _ v _ hdep _ _ _ _ _; have := valDepth_pos_big v; omega
    | succ m ih =>
      have hFields : ∀ (d ci : Nat) (D : DataDecl CtorKey) (k : CtorKey) (fl0 : List Shape),
          cert.data? d = some D → (bigFast P cert).validDataArr.getD d false = true →
          D.ctors[ci]? = some (k, fl0) →
          ∀ (fl : List Shape) (fi : Nat) (fs : List Fir.Val) (ws : List (SourceValue F)),
            BTVRDataFields P cert plan (bigFast P cert) h d ci fi fl fs ws →
            (∀ j (hj : j < fl.length), fl0[fi + j]? = some fl[j]) →
            (∀ u ∈ fs, TypedForward.valDepth u ≤ m) →
            noObjBNVals ws = true →
            ∀ u ∈ fs, ValWithinLimit u := by
        intro d ci D k fl0 hD hvd hci fl
        induction fl with
        | nil =>
          intro _ fs _ hfs _ _ _ _ hu
          cases hfs; cases hu
        | cons sh flt ihf =>
          intro fi0 fs ws hfs hidx hle hnw u hu
          have hshAt : fl0[fi0]? = some sh := by simpa using hidx 0 (Nat.zero_lt_succ _)
          obtain ⟨hrep, hcore⟩ := (fastRepEnvOk_dataField hfok hD (List.mem_of_getElem? hci)).2 sh (List.mem_of_getElem? hshAt)
          have hfrCore : isBigCoreRep (bigDataFieldRep plan (bigFast P cert) d ci fi0 sh) = true := by
            unfold bigDataFieldRep; rw [hrep]
            cases hr : repOf P cert (scanFeatures P) sh with
            | nat _ => by_cases hbp : plan.isBigDataField d ci fi0 = true <;> simp [hbp, isBigCoreRep, isNatCoreRep]
            | _ => rw [hr] at hcore; simpa [isBigCoreRep] using hcore
          have hfrNotBig := hnoBigField d D ci k fl0 fi0 sh hD hvd hci hshAt
          have hfrVd : ∀ d', bigDataFieldRep plan (bigFast P cert) d ci fi0 sh = .base (.data d') →
              (bigFast P cert).validDataArr.getD d' false = true := by
            intro d' hEq
            have hrEq : repOf P cert (scanFeatures P) sh = .data d' := by
              unfold bigDataFieldRep at hEq; rw [hrep] at hEq
              cases hr : repOf P cert (scanFeatures P) sh with
              | nat _ =>
                rw [hr] at hEq
                by_cases hbp : plan.isBigDataField d ci fi0 = true <;> simp [hbp] at hEq
              | data _ => rw [hr] at hEq; cases hEq; rfl
              | irr | w8 | w16 | w32 | w64 | «enum» _ | obj => rw [hr] at hEq; cases hEq
            rw [fastRepEnvOk_validData hfok]
            exact (validData_of_repOf_eq_data hrEq).1
          cases fs with
          | nil => cases hfs
          | cons v0 vt =>
            cases ws with
            | nil => cases hfs
            | cons w0 wt =>
              cases hfs with
              | consInline _ hb0 htl =>
                simp only [noObjBNVals, Bool.and_eq_true] at hnw
                rcases List.mem_cons.mp hu with rfl | hut
                · exact ih _ _ _ (hle u List.mem_cons_self) hb0 hfrCore hfrNotBig hfrVd hnw.1
                · exact ihf (fi0 + 1) vt wt htl
                    (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hidx (j + 1) (Nat.succ_lt_succ hj))
                    (fun x hx => hle x (List.mem_cons_of_mem _ hx)) hnw.2 u hut
              | consPtr _ haddr hb0 htl =>
                simp only [noObjBNVals, Bool.and_eq_true] at hnw
                rcases List.mem_cons.mp hu with rfl | hut
                · exact ih _ _ _ (hle u List.mem_cons_self) hb0 hfrCore hfrNotBig hfrVd (hhAt _ _ haddr)
                · exact ihf (fi0 + 1) vt wt htl
                    (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hidx (j + 1) (Nat.succ_lt_succ hj))
                    (fun x hx => hle x (List.mem_cons_of_mem _ hx)) hnw.2 u hut
      intro r v w hdep hb hcore hne hvd hnw
      cases hb with
      | irr => exact .erased
      | nat hmin => exact .nat (lt_of_lt_of_le hmin (Nat.min_le_right _ _))
      | w8 h256 => exact .nat (lt_trans h256 (by unfold natLimit; omega))
      | w16 h65536 => exact .nat (lt_trans h65536 (by unfold natLimit; omega))
      | w32 => simp [isBigCoreRep, isNatCoreRep] at hcore
      | w64 => simp [isBigCoreRep, isNatCoreRep] at hcore
      | bigNat => exact False.elim (hne rfl)
      | enumVal => exact .ctor _ (fun _ hu => by cases hu)
      | obj hvr => exact hBVR _ v w (Nat.le_refl _) hvr hnw
      | dataVal _ hD hci _ _ _ _ hfields =>
        refine .ctor _ (hFields _ _ _ _ _ hD (hvd _ rfl) hci _ 0 _ _ hfields
          (fun j hj => by simp [List.getElem?_eq_getElem hj])
          (fun u hu => Nat.le_of_lt_succ (lt_of_lt_of_le (TypedForward.valDepth_lt_ctor hu) hdep))
          (by simp only [noObjBNVal, Bool.and_eq_true] at hnw; exact hnw.2))
      | dataPtrVal _ haddr hD hci _ _ _ _ hfields =>
        have hnwNode : noObjBNVal (.construct _ _ _) = true := hhAt _ _ haddr
        refine .ctor _ (hFields _ _ _ _ _ hD (hvd _ rfl) hci _ 0 _ _ hfields
          (fun j hj => by simp [List.getElem?_eq_getElem hj])
          (fun u hu => Nat.le_of_lt_succ (lt_of_lt_of_le (TypedForward.valDepth_lt_ctor hu) hdep))
          (by simp only [noObjBNVal, Bool.and_eq_true] at hnwNode; exact hnwNode.2))
  intro r v w hb hcore hne hvd hnw
  exact hInd _ r v w (Nat.le_refl _) hb hcore hne hvd hnw


end Internal

namespace Internal

omit [DecidableEq F] in
/-- Any `BTVR`-related value on `.base (.data d)` automatically satisfies `BigValFitsData`
(used to discharge `BFwdTargetOk` on identity `.data d → .data d` coercions without needing
`usesObjToData`)! -/
theorem bigValFitsData_of_btvr {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {h : Heap F} (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hasBN : Bool) :
    ∀ {d : Nat} {v : Fir.Val} {w : SourceValue F},
      BTVR P cert plan (bigFast P cert) h (.base (.data d)) v w →
      BigValFitsData P cert plan (bigFast P cert) hasBN d v := by
  have hFits : ∀ (r : BigRep) (u : Fir.Val) (wu : SourceValue F),
      isBigCoreRep r = true → BTVR P cert plan (bigFast P cert) h r u wu →
      BigValFitsRep hasBN r u := by
    intro r u wu hcore hb
    cases hb with
    | irr => trivial
    | nat hmin => exact hmin
    | w8 h256 => exact h256
    | w16 h65536 => exact h65536
    | w32 => simp [isBigCoreRep, isNatCoreRep] at hcore
    | w64 => simp [isBigCoreRep, isNatCoreRep] at hcore
    | bigNat => trivial
    | enumVal => trivial
    | dataVal => trivial
    | dataPtrVal => trivial
    | obj => trivial
  have hEnum : ∀ (ind : IxCC.Src.CId) (u : Fir.Val) (wu : SourceValue F),
      BTVR P cert plan (bigFast P cert) h (.base (.enum ind)) u wu →
      ∃ (ks : List CtorKey) (c' : CtorInfo) (idx : Nat) (entry : Lam.CtorInfo),
        cert.enum? ind = some ks ∧ u = .ctor c' [] ∧ c'.key ∈ ks ∧
        P.ctors[idx]? = some entry ∧ entry.key = c'.key ∧ entry.arity = 0 := by
    intro ind u wu hb
    cases hb with
    | @enumVal _ ks c' idx entry hE hmem atIdx keyEq arEq =>
      exact ⟨ks, c', idx, entry, hE, rfl, hmem, atIdx, keyEq, arEq⟩
  have hInd : ∀ (m : Nat) (d : Nat) (v : Fir.Val) (w : SourceValue F),
      TypedForward.valDepth v ≤ m →
      BTVR P cert plan (bigFast P cert) h (.base (.data d)) v w →
      BigValFitsData P cert plan (bigFast P cert) hasBN d v := by
    intro m; induction m with
    | zero => intro _ v _ hdep _; have := valDepth_pos_big v; omega
    | succ m ih =>
      intro d v w hdep hb
      have hNode : ∀ (ci : Nat) (D : DataDecl CtorKey) (c : CtorInfo) (fl : List Shape)
          (fs : List Fir.Val) (ws : List (SourceValue F)),
          v = .ctor c fs → cert.data? d = some D → D.ctors[ci]? = some (c.key, fl) →
          fs.length = fl.length →
          BTVRDataFields P cert plan (bigFast P cert) h d ci 0 fl fs ws →
          BigValFitsData P cert plan (bigFast P cert) hasBN d (.ctor c fs) := by
        intro ci D c fl fs ws hvEq hD hci hflLen hfields
        have hwsLen : ws.length = fl.length := by
          have := BigNatWholeProof.BTVRDataFields.length_eq hfields; omega
        have hAt : ∀ i (hi : i < fl.length),
            ∃ wf, BTVR P cert plan (bigFast P cert) h
              (bigDataFieldRep plan (bigFast P cert) d ci i fl[i]) (fs[i]'(hflLen ▸ hi)) wf := by
          intro i hi
          have hflGet : fl[i]? = some fl[i] := List.getElem?_eq_getElem hi
          have hwsGet : ws[i]? = some (ws[i]'(hwsLen ▸ hi)) := List.getElem?_eq_getElem (hwsLen ▸ hi)
          obtain ⟨v0, hv0, hcase⟩ := BigNatWholeProof.BTVRDataFields.getElem?_some hfields hflGet hwsGet
          have hv0Eq : v0 = fs[i]'(hflLen ▸ hi) := by
            rw [List.getElem?_eq_getElem (hflLen ▸ hi), Option.some.injEq] at hv0; exact hv0.symm
          subst hv0Eq
          rcases hcase with ⟨_, hb0⟩ | ⟨_, _, w0, _, _, hb0⟩
          · exact ⟨_, by simpa using hb0⟩
          · exact ⟨w0, by simpa using hb0⟩
        refine BigValFitsData.ctor hD hci hflLen ?_ ?_ ?_
        · intro i hi
          obtain ⟨wf, hbf⟩ := hAt i hi
          obtain ⟨hrep, hcore⟩ := (fastRepEnvOk_dataField hfok hD (List.mem_of_getElem? hci)).2 fl[i] (List.getElem_mem hi)
          have hfrCore : isBigCoreRep (bigDataFieldRep plan (bigFast P cert) d ci i fl[i]) = true := by
            unfold bigDataFieldRep; rw [hrep]
            cases hr : repOf P cert (scanFeatures P) fl[i] with
            | nat _ => by_cases hbp : plan.isBigDataField d ci i = true <;> simp [hbp, isBigCoreRep, isNatCoreRep]
            | _ => rw [hr] at hcore; simpa [isBigCoreRep] using hcore
          exact hFits _ _ wf hfrCore hbf
        · intro i hi ind hEq
          obtain ⟨wf, hbf⟩ := hAt i hi
          exact hEnum ind _ wf (hEq ▸ hbf)
        · intro i hi d' hEq
          obtain ⟨wf, hbf⟩ := hAt i hi
          rw [hEq] at hbf
          have hdepLt : TypedForward.valDepth (fs[i]'(hflLen ▸ hi)) ≤ m := by
            have hlt := TypedForward.valDepth_lt_ctor (c := c) (List.getElem_mem (hflLen ▸ hi))
            rw [← hvEq] at hlt; omega
          exact ih d' _ wf hdepLt hbf
      cases hb with
      | dataVal _ hD hci _ _ harEq hflLen hfields =>
        exact hNode _ _ _ _ _ _ rfl hD hci (harEq.trans hflLen.symm) hfields
      | dataPtrVal _ _ hD hci _ _ harEq hflLen hfields =>
        exact hNode _ _ _ _ _ _ rfl hD hci (harEq.trans hflLen.symm) hfields
  intro d v w hb; exact hInd _ d v w (Nat.le_refl _) hb


end Internal

namespace Internal

/-- Derive `BFwdTargetOk` for any target `BigRep` derived from a shape `σ` (either upgraded to
`.bigNat` when `repOf σ = .nat _`, or `.base (fast.repOf σ)`). -/
theorem bFwdTargetOk_of_valOk_gen {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (dom : BigNatForwardDom P cert plan)
    {hasBN : Bool} {σ : Shape} {v : Fir.Val} {target : BigRep}
    (hv : ValOk cert dummyEnc σ v)
    (hrep : (bigFast P cert).repOf σ = repOf P cert (scanFeatures P) σ)
    (htarg : target = .base ((bigFast P cert).repOf σ) ∨
             (target = .bigNat ∧ ∃ b, repOf P cert (scanFeatures P) σ = .nat b))
    (hdata : ∀ d, target = .base (.data d) →
      (usesObjToData P cert plan d = true ∧ (hasBN = false → ValWithinLimit v)) ∨
      BigValFitsData P cert plan (bigFast P cert) hasBN d v) :
    BFwdTargetOk P cert plan (bigFast P cert) hasBN target v := by
  have hNatOf : ∀ b, repOf P cert (scanFeatures P) σ = .nat b → ∃ n, v = .lit (.nat n) := by
    intro b hnat
    cases σ with
    | nat => cases hv with | nat => exact ⟨_, rfl⟩
    | natLt _ => cases hv with | natLt _ => exact ⟨_, rfl⟩
    | irr | any | «fn» | inter _ _ | arr _ _ => simp [repOf] at hnat
    | word w => cases w <;> simp [repOf] at hnat
    | «enum» _ => simp only [repOf] at hnat; split at hnat <;> cases hnat
    | data _ => simp only [repOf] at hnat; split at hnat <;> cases hnat
  rcases htarg with rfl | ⟨rfl, b, hnat⟩
  · rw [hrep] at hdata ⊢
    cases hr : repOf P cert (scanFeatures P) σ with
    | irr =>
      have hσ : σ = .irr := by
        cases σ with
        | irr => rfl
        | nat | any | «fn» | inter _ _ | arr _ _ => simp [repOf] at hr
        | word w => cases w <;> simp [repOf] at hr
        | natLt _ =>
          simp only [repOf] at hr
          split at hr
          · cases hr
          · split at hr
            · cases hr
            · split at hr <;> cases hr
        | «enum» _ => simp only [repOf] at hr; split at hr <;> cases hr
        | data _ => simp only [repOf] at hr; split at hr <;> cases hr
      subst hσ; cases hv; trivial
    | nat _ | w8 | w16 | w32 | w64 | obj => trivial
    | «enum» ind =>
      have hσ : σ = .enum ind := by
        cases σ with
        | «enum» ind' => simp only [repOf] at hr; split at hr <;> cases hr; rfl
        | nat | irr | any | «fn» | inter _ _ | arr _ _ => simp [repOf] at hr
        | word w => cases w <;> simp [repOf] at hr
        | natLt _ =>
          simp only [repOf] at hr
          split at hr
          · cases hr
          · split at hr
            · cases hr
            · split at hr <;> cases hr
        | data _ => simp only [repOf] at hr; split at hr <;> cases hr
      subst hσ
      cases hv with
      | «enum» hE hmem =>
        obtain ⟨idx, entry, atIdx, keyEq, arEq⟩ := enumCtorsInTable_lookup dom.enumCtors hE hmem
        exact ⟨_, idx, entry, hE, hmem, atIdx, keyEq, arEq⟩
    | data d =>
      rcases hdata d (by rw [hr]) with ⟨huses, hlim⟩ | hfits
      · obtain ⟨hvd, hσ⟩ := validData_of_repOf_eq_data hr
        subst hσ
        exact dom.withinDom hasBN d v huses (by rw [fastRepEnvOk_validData dom.fastOk]; exact hvd) hv hlim
      · exact hfits
  · obtain ⟨n, rfl⟩ := hNatOf b hnat; trivial


end Internal

namespace Internal

mutual

theorem codeUsesObjToData_sched_indep_aux (P : Program) (cert : ShapeCert) (feat : Features)
    (plan : BigNatPlan) (fast : FastRepEnv) (s1 s2 : CircuitSchedule)
    (f : FunId) (retR : BigRep) (d : Nat) :
    ∀ (c : Code) (jps : List (JoinId × List Var)),
      codeUsesObjToData { base := { P, cert, feat, sched := s1 }, bigPlan := plan, fast } f retR jps d c =
      codeUsesObjToData { base := { P, cert, feat, sched := s2 }, bigPlan := plan, fast } f retR jps d c
  | .bind y r k, jps => by
    have ih := codeUsesObjToData_sched_indep_aux P cert feat plan fast s1 s2 f retR d k jps
    unfold codeUsesObjToData; dsimp only; rw [ih]; congr 1
  | .jp j ps isRec b k, jps => by
    unfold codeUsesObjToData; dsimp only
    rw [codeUsesObjToData_sched_indep_aux P cert feat plan fast s1 s2 f retR d b ((j, ps) :: jps),
        codeUsesObjToData_sched_indep_aux P cert feat plan fast s1 s2 f retR d k ((j, ps) :: jps)]
  | .jmp j as, jps => by
    have hau : ∀ g a t,
        argUsesObjToData { base := { P, cert, feat, sched := s1 }, bigPlan := plan, fast } g d a t =
        argUsesObjToData { base := { P, cert, feat, sched := s2 }, bigPlan := plan, fast } g d a t := by
      intro g a t; unfold argUsesObjToData bigArgRepOfPub; cases a with
      | var _ => rfl | lit l => cases l <;> rfl | erased => rfl
    unfold codeUsesObjToData; dsimp only
    cases jps.lookup j with | none => rfl | some ps => simp only [hau]; rfl
  | .case _ alts dflt, jps => by
    unfold codeUsesObjToData
    rw [altsUsesObjToData_sched_indep_aux P cert feat plan fast s1 s2 f retR d alts,
        optUsesObjToData_sched_indep_aux P cert feat plan fast s1 s2 f retR d dflt]
  | .ret a, jps => by
    unfold codeUsesObjToData argUsesObjToData bigArgRepOfPub
    cases a with | var _ => rfl | lit l => cases l <;> rfl | erased => rfl
  | .tcall g as, jps => by
    have hau : ∀ g a t,
        argUsesObjToData { base := { P, cert, feat, sched := s1 }, bigPlan := plan, fast } g d a t =
        argUsesObjToData { base := { P, cert, feat, sched := s2 }, bigPlan := plan, fast } g d a t := by
      intro g a t; unfold argUsesObjToData bigArgRepOfPub; cases a with
      | var _ => rfl | lit l => cases l <;> rfl | erased => rfl
    unfold codeUsesObjToData; dsimp only
    cases P.fun? g with | none => rfl | some gfd => simp only [hau]; rfl
  | .trap, jps => rfl

theorem altsUsesObjToData_sched_indep_aux (P : Program) (cert : ShapeCert) (feat : Features)
    (plan : BigNatPlan) (fast : FastRepEnv) (s1 s2 : CircuitSchedule)
    (f : FunId) (retR : BigRep) (d : Nat) :
    ∀ (alts : List Alt) (jps : List (JoinId × List Var)),
      altsUsesObjToData { base := { P, cert, feat, sched := s1 }, bigPlan := plan, fast } f retR jps d alts =
      altsUsesObjToData { base := { P, cert, feat, sched := s2 }, bigPlan := plan, fast } f retR jps d alts
  | [], _ => rfl
  | .mk _ b :: rest, jps => by
    unfold altsUsesObjToData
    rw [codeUsesObjToData_sched_indep_aux P cert feat plan fast s1 s2 f retR d b,
        altsUsesObjToData_sched_indep_aux P cert feat plan fast s1 s2 f retR d rest]

theorem optUsesObjToData_sched_indep_aux (P : Program) (cert : ShapeCert) (feat : Features)
    (plan : BigNatPlan) (fast : FastRepEnv) (s1 s2 : CircuitSchedule)
    (f : FunId) (retR : BigRep) (d : Nat) :
    ∀ (opt : Option Code) (jps : List (JoinId × List Var)),
      optUsesObjToData { base := { P, cert, feat, sched := s1 }, bigPlan := plan, fast } f retR jps d opt =
      optUsesObjToData { base := { P, cert, feat, sched := s2 }, bigPlan := plan, fast } f retR jps d opt
  | none, _ => rfl
  | some c, jps => codeUsesObjToData_sched_indep_aux P cert feat plan fast s1 s2 f retR d c jps

end


end Internal

namespace Internal

omit [DecidableEq F] in
/-- Forward-strong `OffsFwdRel` for initial function/JP parameter offsets in `BigNatLower`. -/
theorem offsFwdRel_of_initBigOffs {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {h : Heap F} {fid : FunId} :
    ∀ {ps : List Var} {pns : List String} {vs : List Fir.Val} {ws : List (SourceValue F)}
      {ρ : Env} {base : Environment F Nat},
      ps.Nodup → ps.length = pns.length → pns.Nodup →
      (∀ p ∈ pns, p ∉ base.map Prod.fst) →
      BTVRs P cert plan (bigFast P cert) h (ps.map (varBigRep P cert plan fid)) vs ws →
      OffsFwdRel (Fir.bindAll ρ ps vs) (base ++ pns.zip ws)
        ((ps.zip (pns.zip (ps.map (varBigRep P cert plan fid)))).filterMap
          fun (p, nm, r) => match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none) := by
  intro ps; induction ps with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hl; cases hl
  | cons x xs ih =>
    intro pns vs ws ρ base hpsNd hlen hpnsNd hdisjB hbtvrs
    cases pns with
    | nil => simp at hlen
    | cons pn pnt =>
      cases hbtvrs with
      | @cons _ _ v vs' w ws' hb htl =>
        rw [List.nodup_cons] at hpsNd hpnsNd
        have hlen' : xs.length = pnt.length := by simpa using hlen
        have hpnDisjB : pn ∉ base.map Prod.fst := hdisjB pn List.mem_cons_self
        have hnoneBase : base.find? (·.1 == pn) = none := by
          rw [List.find?_eq_none]
          intro p hp; simp only [beq_iff_eq]; intro heq
          exact hpnDisjB (List.mem_map.mpr ⟨p, hp, heq⟩)
        have hdisjB' : ∀ p ∈ pnt, p ∉ (base ++ [(pn, w)]).map Prod.fst := by
          intro p hp hmem
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hmem
          rcases hmem with hm | rfl
          · exact hdisjB p (List.mem_cons_of_mem _ hp) hm
          · exact hpnsNd.1 hp
        have htail : OffsFwdRel (Fir.bindAll (ρ.insert x v) xs vs') (base ++ (pn, w) :: pnt.zip ws')
            ((xs.zip (pnt.zip (xs.map (varBigRep P cert plan fid)))).filterMap
              fun (p, nm, r) => match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none) := by
          simpa [List.append_assoc] using
            ih (ρ := ρ.insert x v) (base := base ++ [(pn, w)]) hpsNd.2 hlen' hpnsNd.2 hdisjB' htl
        simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, Fir.bindAll]
        cases hr : varBigRep P cert plan fid x with
        | bigNat => exact htail
        | base rb =>
          cases rb with
          | nat b =>
            intro y baseNm d hl
            by_cases hyx : y = x
            · subst hyx
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨rfl, rfl⟩ := hl
              rw [hr] at hb
              cases hb with
              | @nat _ n hmin =>
                have hn : n < natLimit := (Nat.lt_min.mp hmin).2
                refine ⟨n, ?_, by omega, ?_⟩
                · have hget : ∀ (xs' : List Var) (vs'' : List Fir.Val) (ρ' : Env),
                      y ∉ xs' → (Fir.bindAll ρ' xs' vs'').get? y = ρ'.get? y := by
                    intro xs'; induction xs' with
                    | nil => intro _ _ _; rfl
                    | cons a at_ iha =>
                      intro vs'' ρ' hni; cases vs'' with
                      | nil => rfl
                      | cons u ut =>
                        have hne : a ≠ y := fun heq => hni (heq ▸ List.mem_cons_self)
                        rw [Fir.bindAll, iha ut _ (fun hm => hni (List.mem_cons_of_mem _ hm)),
                          FirFacts.get?_insert_ne _ _ hne]
                  rw [hget xs vs' _ hpsNd.1, Src.NatMap.get?_insert_self]
                · rw [List.find?_append, hnoneBase]
                  simp only [Option.none_or, List.find?_cons, beq_self_eq_true, Nat.add_zero]
            · simp only [List.lookup, beq_false_of_ne hyx] at hl
              exact htail y baseNm d hl
          | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact htail


end Internal

omit [Field F] [DecidableEq F] in
private theorem matchListWith_map_big {α β : Type} (f : α → β)
    (matchOne : β → SourceValue F → Except EvalError (Option (Environment F Nat))) :
    ∀ (xs : List α) (vals : List (SourceValue F)),
      matchListWith matchOne (xs.map f) vals =
      matchListWith (fun a v => matchOne (f a) v) xs vals
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, v :: vs => by
    simp only [List.map_cons, matchListWith, bind, Except.bind]
    cases matchOne (f x) v with
    | error e => rfl
    | ok res => cases res with | none => rfl | some b => simp only [matchListWith_map_big f matchOne xs vs]


namespace Internal

omit [Field F] in
theorem matchListWith_attach_eq_big {world : World F} {h : Heap F} :
    ∀ (pats : List (Aiur.Generic.Pattern F)) (vals : List (SourceValue F)),
      matchListWith (fun pat val => matchPatternWith world.constant world.constDepth [] h pat.val val)
        pats.attach vals =
      matchListWith (World.matchPattern world [] h) pats vals
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, v :: vs => by
    simp only [List.attach_cons, matchListWith, World.matchPattern, bind, Except.bind]
    cases matchPatternWith world.constant world.constDepth [] h p v with
    | error e => rfl
    | ok res =>
      cases res with
      | none => rfl
      | some b =>
        rw [matchListWith_map_big]
        simp only [matchListWith_attach_eq_big ps vs, World.matchPattern]


end Internal

namespace Internal

omit [Field F] in
theorem matchListWith_replicate_wild_big {world : World F} {h : Heap F} :
    ∀ {n : Nat} {ws : List (SourceValue F)}, ws.length = n →
      matchListWith (fun p v => world.matchPattern [] h p v) (List.replicate n Aiur.Generic.Pattern.wildcard) ws = .ok (some [])
  | 0, [], _ => rfl
  | 0, _ :: _, hlen => by simp at hlen
  | _ + 1, [], hlen => by simp at hlen
  | n + 1, w0 :: wt, hlen => by
    have hw0 : world.matchPattern [] h .wildcard w0 = .ok (some []) := by
      simp [World.matchPattern, matchPatternWith, pure, Except.pure]
    simp only [List.replicate_succ, matchListWith, bind, Except.bind, hw0]
    rw [matchListWith_replicate_wild_big (by simpa using hlen)]
    rfl


end Internal

namespace Internal

omit [Field F] in
theorem matchListWith_projPats_big {world : World F} {h : Heap F} {nm : String} :
    ∀ (off n i : Nat) (ws : List (SourceValue F)) (w : SourceValue F),
      ws.length = n → i < n → ws[i]? = some w →
      matchListWith (fun p v => world.matchPattern [] h p v)
        ((List.range n).map fun j => if off + j = off + i then Aiur.Generic.Pattern.bind nm else .wildcard)
        ws = .ok (some [(nm, w)])
  | _, 0, _, _, _, _, hi, _ => by omega
  | off, n + 1, 0, [], _, hlen, _, _ => by simp at hlen
  | off, n + 1, 0, w0 :: wt, w, hlen, _, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, ↓reduceIte, Function.comp_def, matchListWith, bind, Except.bind]
    have hhead : world.matchPattern [] h (.bind nm) w0 = .ok (some [(nm, w0)]) := by
      simp [World.matchPattern, matchPatternWith, pure, Except.pure]
    simp only [hhead]
    have hmap : List.map (fun x => if off + (x + 1) = off then (Aiur.Generic.Pattern.bind nm : Aiur.Generic.Pattern F) else .wildcard) (List.range n) =
        List.replicate n .wildcard := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2; simp
    rw [hmap, matchListWith_replicate_wild_big (by simpa using hlen)]
    rfl
  | off, n + 1, i + 1, [], _, hlen, _, _ => by simp at hlen
  | off, n + 1, i + 1, w0 :: wt, w, hlen, hi, hget => by
    simp only [List.getElem?_cons_succ] at hget
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hne : off + 0 ≠ off + (i + 1) := by omega
    simp only [hne, ↓reduceIte, Function.comp_def, matchListWith, bind, Except.bind]
    have hhead : world.matchPattern [] h .wildcard w0 = .ok (some []) := by
      simp [World.matchPattern, matchPatternWith, pure, Except.pure]
    simp only [hhead]
    have hrew : (fun x => if off + (x + 1) = off + (i + 1) then (Aiur.Generic.Pattern.bind nm : Aiur.Generic.Pattern F) else .wildcard) =
        (fun x => if (off + 1) + x = (off + 1) + i then Aiur.Generic.Pattern.bind nm else .wildcard) := by
      funext x
      have : (off + (x + 1) = off + (i + 1)) ↔ ((off + 1) + x = (off + 1) + i) := by omega
      simp only [this]
    rw [hrew, matchListWith_projPats_big (off + 1) n i wt w (by simpa using hlen) (by omega) hget]
    rfl


end Internal

namespace Internal

/-- Constructive forward simulation of `Lower.projE` on `BVR.ctor` values (for non-`natSucc`
projections on `.base .obj` in `tRhsBigE`). -/
theorem eval_projE_big_ctor_fwd {P : Program} {world : World F} {d : Nat}
    {locals : Environment F Nat} {h : Heap F} {nx : String} {c : CtorKey} {i : Nat}
    {cInfo : CtorInfo} {fs : List Fir.Val} {fv : Fir.Val} {wx : SourceValue F}
    (hkeys : (P.ctors.map (·.key)).Nodup)
    (hloc : locals.find? (·.1 == nx) = some (nx, wx))
    (hvr : BVR P objQName bytesQName h (.ctor cInfo fs) wx)
    (hcEq : cInfo.key = c)
    (hfi : fs[i]? = some fv) :
    ∃ wf, EvalExprN world d [] locals (qualifyExprF F (Lower.projE ⟨P⟩ nx c i)) h wf h ∧
      BVR P objQName bytesQName h fv wf ∧
      (noObjBNHeap h = true → noObjBNVal wf = true) := by
  have hBVRsLen : ∀ {vs : List Fir.Val} {ps : List (SourceValue F)},
      BVRs P objQName bytesQName h vs ps → ps.length = vs.length := by
    intro vs; induction vs with
    | nil => intro ps hvs; cases hvs; rfl
    | cons _ _ ih => intro ps hvs; cases hvs with | cons _ _ htl => exact congrArg Nat.succ (ih htl)
  have hBVRsGet : ∀ (vs : List Fir.Val) (ps : List (SourceValue F)) (j : Nat) (v0 : Fir.Val),
      BVRs P objQName bytesQName h vs ps → vs[j]? = some v0 →
      ∃ p addr wf, ps[j]? = some p ∧ p = .ptr (.enum objQName) addr ∧
        h[addr]? = some wf ∧ BVR P objQName bytesQName h v0 wf := by
    intro vs; induction vs with
    | nil => intro _ _ _ hvs hg; cases hvs; cases hg
    | cons _ _ ih =>
      intro ps' j v0 hvs hg
      cases hvs with
      | @cons _ _ a1 w1 _ haddr hv1 htl =>
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg
          exact ⟨.ptr (.enum objQName) a1, a1, w1, rfl, rfl, haddr, hv1⟩
        | succ j' => exact ih _ j' v0 htl hg
  cases hvr with
  | @ctor _ idx entry _ ps atIdx keyEq arityEq hvs =>
    subst hcEq
    have hce : Lower.ctorEntry? P cInfo.key = some (idx, entry) :=
      keyEq ▸ ctorEntry?_complete hkeys atIdx
    have hiLt : i < entry.arity := by
      have : i < fs.length := (List.getElem?_eq_some_iff.mp hfi).1
      omega
    obtain ⟨p, addr, wf, hpi, rfl, haddr, hvrF⟩ := hBVRsGet fs ps i fv hvs hfi
    have hpsLen : ps.length = entry.arity := (hBVRsLen hvs).trans arityEq
    have hce' : (Lower.Cx.mk P).ctorEntry? cInfo.key = some (idx, entry) := hce
    unfold Lower.projE
    simp only [hce', hiLt, ↓reduceIte]
    have hnoBNf : noObjBNHeap h = true → noObjBNVal wf = true := fun hh =>
      noObjBNVals_mem hh (List.mem_of_getElem? haddr)
    refine ⟨wf, ?_, hvrF, hnoBNf⟩
    have hmp : world.matchPattern [] h
        (qualifyPatF F (pC (ctorNameOf idx entry.key)
          ((List.range entry.arity).map fun j => if j = i then .bind "q" else .wildcard)))
        (.construct objQName (ctorNameOf idx cInfo.key) ps) =
        .ok (some [("q", .ptr (.enum objQName) addr)]) := by
      have hmapP :
          ((List.range entry.arity).map fun x =>
            (qualifyPat (if x = i then Aiur.Generic.Pattern.bind "q" else .wildcard)).map (Nat.cast : Nat → F)) =
          ((List.range entry.arity).map fun j => if 0 + j = 0 + i then Aiur.Generic.Pattern.bind "q" else .wildcard) := by
        simp only [Nat.zero_add]
        congr 1; funext j; split <;> simp [qualifyPat, Aiur.Generic.Pattern.map]
      simp only [qualifyPatF, pC, objTy, qualifyPat, qualifyTy, qualifyName_obj,
        Aiur.Generic.Pattern.map, List.map_map, Function.comp_def, List.map_nil]
      rw [hmapP, keyEq]
      simp only [World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.subst,
        Aiur.Generic.Ty.toCore, List.map_nil, Instance.symbol, List.isEmpty_nil,
        List.length_map, List.length_range, hpsLen, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      rw [matchListWith_attach_eq_big]
      exact matchListWith_projPats_big 0 entry.arity i ps (.ptr (.enum objQName) addr) hpsLen hiLt hpi
    simp only [List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    have evLoad : EvalExprN world d [] ([("q", .ptr (.enum objQName) addr)] ++ locals)
        (qualifyExprF F (.load (vE "q"))) h wf h := by
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      exact .load (value := .ptr (.enum objQName) addr) (.var (by simp))
        (by simp [loadValue, haddr, BVR.type_eq hvrF, bind, Except.bind, pure, Except.pure])
    refine .matchValue (.var hloc) ?_ evLoad
    rw [TypedForward.map_qualifyArmsF_fwd]
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, hmp]
    rfl


end Internal

/-- Clock-bounded whole-program function forward simulation invariant for `BigNatLower`:
every call `Fir.evalCall P k' f vs = .ok v` with `k' < k` on `BTVR`-related arguments
constructively evaluates `Prog::f<f>` in `world`, preserving `noObjBN` when `needBigNat = false`. -/
def BFunFwdAt (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan)
    (world : World F) (bps : BigFwdProgramState P cert sched lp plan) (k : Nat) : Prop :=
  ∀ k', k' ≤ k → ∀ (f : FunId) (fd : Fun),
    P.fun? f = some fd → f < P.size →
    ∀ (vs : List Fir.Val) (ws : List (SourceValue F)) (h : Heap F) (v : Fir.Val),
      BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws →
      ValsOk cert dummyEnc (cert.fn f).params vs →
      (∀ u ∈ vs, NoRawNatSuccVal P u) →
      (bps.stFinal.needBigNat = false → noObjBNHeap h = true ∧ noObjBNVals ws = true) →
      Fir.evalCall P k' f vs = .ok v →
      ∃ d w h', Heap.Extends h h' ∧
        EvalFnN world d (qualified (funName f)) ws h w h' ∧
        BTVR P cert plan (bigFast P cert) h' (retBigRep P cert plan f) v w ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
        (bps.stFinal.needBigNat = false → retBigRep P cert plan f ≠ .bigNat) ∧
        NoRawNatSuccVal P v


/-- Forward-strong join-point stack invariant for `BigNatLower`:
tracks exact `BJEntry` / `Fir.JEntry` correspondence, exact capture values at jump time,
and semantic forward simulation of every jump whose clock is `≤ k` (strictly `< k` when charged). -/
inductive BJEnvFwdRel (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan)
    (enums : String → Option Aiur.EnumDecl) (world : World F)
    (bps : BigFwdProgramState P cert sched lp plan)
    (k : Nat) (fid : FunId) (retR : BigRep) :
    Heap F → List BJEntry → List Fir.JEntry → Environment F Nat → Prop where
  | nil {h : Heap F} {locals : Environment F Nat} :
      BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h [] [] locals
  | cons {h : Heap F} {ji : BJEntry} {jrest : List BJEntry}
      {je : Fir.JEntry} {Jrest : List Fir.JEntry} {locals : Environment F Nat}
      (idEq : ji.id = je.id)
      (qualName : qualifyName ji.fnName = qualified ji.fnName)
      (retEq : ji.retRep = retR)
      (pRepsEq : ji.paramReps = je.params.map (varBigRep P cert plan fid))
      (pRepFast : ∀ p ∈ je.params,
        (bigFast P cert).repOf ((cert.fn fid).var p) = repOf P cert (scanFeatures P) ((cert.fn fid).var p) ∧
        isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn fid).var p)) = true)
      (pNotBig : bps.stFinal.needBigNat = false → ∀ pr ∈ ji.paramReps, pr ≠ .bigNat)
      (paramsOk : ParamsOk (cert.fn fid) je.params ((cert.fn fid).join je.id))
      (capNd : (ji.capVars.map Prod.fst).Nodup)
      (evalCall : ∀ {h1 : Heap F} {vs : List Fir.Val} {ws capWs : List (SourceValue F)}
        {v : Fir.Val} {k1 : Nat},
        k1 ≤ k → Heap.Extends h h1 →
        (je.charged = true → k1 < k) →
        EvalCapArgs locals (ji.capVars.map Prod.fst) capWs →
        BTVRs P cert plan (bigFast P cert) h1 ji.paramReps vs ws →
        ValsOk cert dummyEnc ((cert.fn fid).join je.id) vs →
        (∀ u ∈ vs, NoRawNatSuccVal P u) →
        (bps.stFinal.needBigNat = false →
          noObjBNHeap h1 = true ∧ noObjBNVals capWs = true ∧ noObjBNVals ws = true) →
        Fir.eval P k1 (Fir.bindAll je.env je.params vs) (je.after Jrest) je.body = .ok v →
        ∃ d w h2, Heap.Extends h1 h2 ∧
          EvalFnN world d (qualified ji.fnName) (capWs ++ ws) h1 w h2 ∧
          BTVR P cert plan (bigFast P cert) h2 retR v w ∧
          (bps.stFinal.needBigNat = false → noObjBNHeap h2 = true ∧ noObjBNVal w = true) ∧
          NoRawNatSuccVal P v)
      (tail : BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jrest Jrest locals) :
      BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h (ji :: jrest) (je :: Jrest) locals


theorem BJEnvFwdRel.extend {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    {bps : BigFwdProgramState P cert sched lp plan}
    {k : Nat} {fid : FunId} {retR : BigRep}
    {h h' : Heap F} (ext : Heap.Extends h h')
    {jenv : List BJEntry} {J : List Fir.JEntry} {locals : Environment F Nat}
    (hr : BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J locals) :
    BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h' jenv J locals := by
  induction hr with
  | nil => exact .nil
  | cons idEq qn retEq pRepsEq pRF pNB pOk capNd evCall _ ih =>
    exact .cons idEq qn retEq pRepsEq pRF pNB pOk capNd
      (fun hk1 ext1 => evCall hk1 (ext.trans ext1)) ih


theorem BJEnvFwdRel.mono_clock {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    {bps : BigFwdProgramState P cert sched lp plan}
    {k k' : Nat} (hle : k' ≤ k) {fid : FunId} {retR : BigRep} {h : Heap F}
    {jenv : List BJEntry} {J : List Fir.JEntry} {locals : Environment F Nat}
    (hr : BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J locals) :
    BJEnvFwdRel P cert sched lp plan enums world bps k' fid retR h jenv J locals := by
  induction hr with
  | nil => exact .nil
  | cons idEq qn retEq pRepsEq pRF pNB pOk capNd evCall _ ih =>
    exact .cons idEq qn retEq pRepsEq pRF pNB pOk capNd
      (fun hk1 ext1 hch => evCall (Nat.le_trans hk1 hle) ext1 (fun hc => Nat.lt_of_lt_of_le (hch hc) hle)) ih


omit [Field F] [DecidableEq F] in
private theorem evalCapArgs_cons_unused {locals : Environment F Nat} {nm0 : String}
    {w0 : SourceValue F} :
    ∀ {capNames : List String} {capWs : List (SourceValue F)},
      nm0 ∉ capNames →
      EvalCapArgs ((nm0, w0) :: locals) capNames capWs →
      EvalCapArgs locals capNames capWs
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
  | nm :: rest, w :: ws, hni, ⟨hfind, htl⟩ => by
    have hne : nm0 ≠ nm := fun heq => hni (heq ▸ List.mem_cons_self)
    simp only [List.find?_cons, beq_false_of_ne hne] at hfind
    exact ⟨hfind, evalCapArgs_cons_unused (fun hm => hni (List.mem_cons_of_mem _ hm)) htl⟩


namespace Internal

omit [Field F] [DecidableEq F] in
theorem evalCapArgs_of_capZip {locals : Environment F Nat}
    {capNames : List String} {capVals : List (SourceValue F)}
    (hnd : capNames.Nodup) (hcap : EvalCapArgs locals capNames capVals) :
    ∀ {ns : List String} {ws : List (SourceValue F)},
      EvalCapArgs (capNames.zip capVals) ns ws → EvalCapArgs locals ns ws
  | [], [], _ => trivial
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | nm :: rest, w :: ws, ⟨hfind, htl⟩ => by
    have hmem : nm ∈ capNames := (List.of_mem_zip (List.mem_of_find?_eq_some hfind)).1
    rw [Backward.find?_eq_of_evalCapArgs hnd hcap hmem] at hfind
    exact ⟨hfind, evalCapArgs_of_capZip hnd hcap htl⟩


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem evalCapArgs_of_append_right {base extra : Environment F Nat} :
    ∀ {ns : List String} {ws : List (SourceValue F)},
      (∀ nm ∈ ns, nm ∉ extra.map Prod.fst) →
      EvalCapArgs (base ++ extra) ns ws → EvalCapArgs base ns ws
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
  | nm :: _, _ :: _, hdisj, ⟨hfind, htl⟩ =>
    ⟨find?_append_left_of_not_mem_big (hdisj nm List.mem_cons_self) hfind,
     evalCapArgs_of_append_right (fun x hx => hdisj x (List.mem_cons_of_mem _ hx)) htl⟩


end Internal

theorem BJEnvFwdRel.cons_unused {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    {bps : BigFwdProgramState P cert sched lp plan}
    {k : Nat} {fid : FunId} {retR : BigRep}
    {h : Heap F} {nm0 : String} {w0 : SourceValue F} :
    ∀ {jenv : List BJEntry} {J : List Fir.JEntry} {locals : Environment F Nat},
      nm0 ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) →
      BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J locals →
      BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J ((nm0, w0) :: locals)
  | [], [], _, _, .nil => .nil
  | ji :: jrest, _ :: _, _, hfresh, .cons idEq qn retEq pRepsEq pRF pNB pOk capNd evCall tl => by
    have hniHd : nm0 ∉ ji.capVars.map Prod.fst := fun hm =>
      hfresh (List.mem_flatMap.mpr ⟨ji, List.mem_cons_self, hm⟩)
    have hniTl : nm0 ∉ jrest.flatMap fun je => je.capVars.map Prod.fst := fun hm => by
      obtain ⟨je0, hje0, hm0⟩ := List.mem_flatMap.mp hm
      exact hfresh (List.mem_flatMap.mpr ⟨je0, List.mem_cons_of_mem _ hje0, hm0⟩)
    refine .cons idEq qn retEq pRepsEq pRF pNB pOk capNd ?_ (BJEnvFwdRel.cons_unused hniTl tl)
    intro h1 vs ws capWs v k1 hk1 ext1 hch hcap hbtvrs hvsOk hnoS hnb hev
    exact evCall hk1 ext1 hch (evalCapArgs_cons_unused hniHd hcap) hbtvrs hvsOk hnoS hnb hev


theorem BJEnvFwdRel.of_capZip {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    {bps : BigFwdProgramState P cert sched lp plan}
    {k : Nat} {fid : FunId} {retR : BigRep} {h : Heap F}
    {locals : Environment F Nat} {capNames : List String} {capVals : List (SourceValue F)}
    (hnd : capNames.Nodup) (hcap : EvalCapArgs locals capNames capVals) :
    ∀ {jenv : List BJEntry} {J : List Fir.JEntry},
      BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J locals →
      BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J (capNames.zip capVals)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons idEq qn retEq pRepsEq pRF pNB pOk capNd evCall tl =>
    .cons idEq qn retEq pRepsEq pRF pNB pOk capNd
      (fun hk1 ext1 hch hcapSub => evCall hk1 ext1 hch (evalCapArgs_of_capZip hnd hcap hcapSub))
      (BJEnvFwdRel.of_capZip hnd hcap tl)


theorem BJEnvFwdRel.append_right {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    {bps : BigFwdProgramState P cert sched lp plan}
    {k : Nat} {fid : FunId} {retR : BigRep} {h : Heap F}
    {base extra : Environment F Nat} :
    ∀ {jenv : List BJEntry} {J : List Fir.JEntry},
      (∀ p ∈ extra, p.1 ∉ jenv.flatMap fun je => je.capVars.map Prod.fst) →
      BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J base →
      BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J (base ++ extra)
  | [], [], _, .nil => .nil
  | ji :: jrest, _ :: _, hdisj, .cons idEq qn retEq pRepsEq pRF pNB pOk capNd evCall tl => by
    have hdisjHd : ∀ nm ∈ ji.capVars.map Prod.fst, nm ∉ extra.map Prod.fst := by
      intro nm hnm hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      exact hdisj p hp (List.mem_flatMap.mpr ⟨ji, List.mem_cons_self, hnm⟩)
    have hdisjTl : ∀ p ∈ extra, p.1 ∉ jrest.flatMap fun je => je.capVars.map Prod.fst := by
      intro p hp hm
      obtain ⟨je0, hje0, hm0⟩ := List.mem_flatMap.mp hm
      exact hdisj p hp (List.mem_flatMap.mpr ⟨je0, List.mem_cons_of_mem _ hje0, hm0⟩)
    exact .cons idEq qn retEq pRepsEq pRF pNB pOk capNd
      (fun hk1 ext1 hch hcapSub => evCall hk1 ext1 hch (evalCapArgs_of_append_right hdisjHd hcapSub))
      (BJEnvFwdRel.append_right hdisjTl tl)


namespace Internal

theorem bJEnvFwdRel_lookup {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    {bps : BigFwdProgramState P cert sched lp plan}
    {k : Nat} {fid : FunId} {retR : BigRep} {h : Heap F} :
    ∀ {jenv : List BJEntry} {J : List Fir.JEntry} {locals : Environment F Nat}
      {j : JoinId} {je : Fir.JEntry} {Jtail : List Fir.JEntry},
      BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J locals →
      Fir.lookupJ j J = some (je, Jtail) →
      ∃ ji, jenv.find? (·.id == j) = some ji ∧
        ji.id = je.id ∧ qualifyName ji.fnName = qualified ji.fnName ∧ ji.retRep = retR ∧
        ji.paramReps = je.params.map (varBigRep P cert plan fid) ∧
        (∀ p ∈ je.params,
          (bigFast P cert).repOf ((cert.fn fid).var p) = repOf P cert (scanFeatures P) ((cert.fn fid).var p) ∧
          isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn fid).var p)) = true) ∧
        (bps.stFinal.needBigNat = false → ∀ pr ∈ ji.paramReps, pr ≠ .bigNat) ∧
        ParamsOk (cert.fn fid) je.params ((cert.fn fid).join je.id) ∧
        (ji.capVars.map Prod.fst).Nodup ∧
        ∀ {h1 : Heap F} {vs : List Fir.Val} {ws capWs : List (SourceValue F)}
          {v : Fir.Val} {k1 : Nat},
          k1 ≤ k → Heap.Extends h h1 →
          (je.charged = true → k1 < k) →
          EvalCapArgs locals (ji.capVars.map Prod.fst) capWs →
          BTVRs P cert plan (bigFast P cert) h1 ji.paramReps vs ws →
          ValsOk cert dummyEnc ((cert.fn fid).join je.id) vs →
          (∀ u ∈ vs, NoRawNatSuccVal P u) →
          (bps.stFinal.needBigNat = false →
            noObjBNHeap h1 = true ∧ noObjBNVals capWs = true ∧ noObjBNVals ws = true) →
          Fir.eval P k1 (Fir.bindAll je.env je.params vs) (je.after Jtail) je.body = .ok v →
          ∃ d w h2, Heap.Extends h1 h2 ∧
            EvalFnN world d (qualified ji.fnName) (capWs ++ ws) h1 w h2 ∧
            BTVR P cert plan (bigFast P cert) h2 retR v w ∧
            (bps.stFinal.needBigNat = false → noObjBNHeap h2 = true ∧ noObjBNVal w = true) ∧
            NoRawNatSuccVal P v
  | [], [], _, _, _, _, .nil, hlook => by simp [Fir.lookupJ] at hlook
  | ji :: _, je' :: _, _, j, _, _, .cons idEq qn retEq pRepsEq pRF pNB pOk capNd evCall tl, hlook => by
    simp only [Fir.lookupJ] at hlook
    by_cases heq : je'.id = j
    · subst heq
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlook
      obtain ⟨rfl, rfl⟩ := hlook
      exact ⟨ji, by simp [idEq], idEq, qn, retEq, pRepsEq, pRF, pNB, pOk, capNd, evCall⟩
    · simp only [heq, ↓reduceIte] at hlook
      obtain ⟨ji0, hf0, hrest⟩ := bJEnvFwdRel_lookup tl hlook
      refine ⟨ji0, ?_, hrest⟩
      have hne : (ji.id == j) = false := by rw [idEq]; exact beq_false_of_ne heq
      simp only [List.find?_cons, hne]; exact hf0


end Internal

private theorem bJEnvFwdRel_ids_eq {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    {bps : BigFwdProgramState P cert sched lp plan}
    {k : Nat} {fid : FunId} {retR : BigRep} {h : Heap F}
    {jenv : List BJEntry} {J : List Fir.JEntry} {locals : Environment F Nat}
    (hr : BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J locals) :
    jenv.map (·.id) = J.map (·.id) := by
  induction hr with
  | nil => rfl
  | cons idEq _ _ _ _ _ _ _ _ _ ih => simp [idEq, ih]


/-- Syntactic `jps` in `bigOverflowFreeCode`/`bigNoNarrowCode`/`codeUsesObjToData` agrees with
dynamic `jenv` on every in-scope join point. -/
def JpsMatches (cx : BigCx) (fid : FunId) (jps : List (JoinId × List Var)) (jenv : List BJEntry) : Prop :=
  ∀ j ji, jenv.find? (·.id == j) = some ji →
    ∃ ps, jps.lookup j = some ps ∧ ji.paramReps = ps.map (cx.varRep fid)


namespace Internal

theorem jpsMatches_cons {cx : BigCx} {fid : FunId} {jps : List (JoinId × List Var)}
    {jenv : List BJEntry} {j : JoinId} {ps : List Var} {ji : BJEntry}
    (hjm : JpsMatches cx fid jps jenv) (hid : ji.id = j)
    (hp : ji.paramReps = ps.map (cx.varRep fid)) :
    JpsMatches cx fid ((j, ps) :: jps) (ji :: jenv) := by
  intro j' ji' hf
  simp only [List.find?_cons, hid] at hf
  by_cases heq : (j == j') = true
  · simp only [heq, Option.some.injEq] at hf; subst hf
    have hjEq : j' = j := (beq_iff_eq.mp heq).symm
    subst hjEq; exact ⟨ps, by simp, hp⟩
  · simp only [heq] at hf
    have hne : (j' == j) = false := by
      rw [Bool.eq_false_iff]; intro h; exact heq (beq_iff_eq.mpr (beq_iff_eq.mp h).symm)
    simp only [List.lookup_cons, hne]
    exact hjm j' ji' hf


end Internal

namespace Internal

theorem jpsMatches_cons_unused {cx : BigCx} {fid : FunId} {jps : List (JoinId × List Var)}
    {jenv : List BJEntry} {j : JoinId} {ps : List Var}
    (hjm : JpsMatches cx fid jps jenv) (hni : j ∉ jenv.map (·.id)) :
    JpsMatches cx fid ((j, ps) :: jps) jenv := by
  intro j' ji' hf
  have hmem : ji'.id ∈ jenv.map (·.id) := List.mem_map.mpr ⟨ji', List.mem_of_find?_eq_some hf, rfl⟩
  have hj'Eq : ji'.id = j' := beq_iff_eq.mp (by simpa using List.find?_some hf)
  have hne : j' ≠ j := fun hEq => hni (hEq ▸ hj'Eq ▸ hmem)
  simp only [List.lookup_cons, beq_false_of_ne hne]
  exact hjm j' ji' hf


end Internal

private theorem bTrapE_bStateLe {cx : BigCx} {r : BigRep} {msg : String} {st st' : BState} {e : Lower.Expr}
    {fT : BigCx → BigRep → String → BLowerM Lower.Expr}
    {fD : Nat → BigCx → BigRep → BLowerM Lower.Expr}
    (hT : fT cx r msg st = .ok (e, st'))
    (hfT : ∀ c0 r0 m0, fT c0 r0 m0 = do
      let dv ← fD (c0.base.cert.datas.length + 2) c0 r0
      return seqE (.builtin (.assertEq (assertion m0)) [litE 0, litE 1]) dv)
    (hfD : ∀ fuel c0 r0 s0 e0 s1, fD fuel c0 r0 s0 = .ok (e0, s1) →
      match r0 with
      | .bigNat => s1 = { s0 with needBigNat := true, base := { s0.base with demand := { s0.base.demand with needU64Bitwise := true } } }
      | .base .irr | .base (.nat _) | .base .w8 | .base .w16 | .base .w32 | .base (.enum _) => s1 = s0
      | .base .w64 => s1 = { s0 with base := { s0.base with demand := { s0.base.demand with needU64Bitwise := true } } }
      | .base .obj => s1 = { s0 with base := { s0.base with demand := { s0.base.demand with needObj := true } } }
      | .base (.data d) =>
        match fuel with
        | 0 => False
        | fuel' + 1 =>
          ∃ (fl : List Shape) (ci : Nat) (args : List Lower.Expr),
            (fl.zipIdx.mapM (m := BLowerM) fun (s, fi) => do
              let fr := c0.dataFieldRep d ci fi s
              let dv ← fD fuel' c0 fr
              return if c0.dataFieldNeedsPtr d fr then .store dv else dv) s0 = .ok (args, s1)) :
    BStateLe st st' := by
  have hDLe : ∀ fuel c0 r0 s0 e0 s1, fD fuel c0 r0 s0 = .ok (e0, s1) → BStateLe s0 s1 := by
    intro fuel; induction fuel with
    | zero =>
      intro c0 r0 s0 e0 s1 h0
      have h1 := hfD 0 c0 r0 s0 e0 s1 h0
      cases r0 with
      | bigNat => subst h1; exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | exact fun _ => rfl⟩, by constructor <;> first | exact id | exact fun _ => rfl⟩
      | base rb =>
        cases rb with
        | irr | nat _ | w8 | w16 | w32 | «enum» _ => subst h1; exact BStateLe.refl _
        | w64 | obj => subst h1; exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | exact fun _ => rfl⟩, BFlagsLe.withBase s0 _⟩
        | data _ => exact False.elim h1
    | succ fuel' ih =>
      intro c0 r0 s0 e0 s1 h0
      have h1 := hfD (fuel' + 1) c0 r0 s0 e0 s1 h0
      cases r0 with
      | bigNat => subst h1; exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | exact fun _ => rfl⟩, by constructor <;> first | exact id | exact fun _ => rfl⟩
      | base rb =>
        cases rb with
        | irr | nat _ | w8 | w16 | w32 | «enum» _ => subst h1; exact BStateLe.refl _
        | w64 | obj => subst h1; exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | exact fun _ => rfl⟩, BFlagsLe.withBase s0 _⟩
        | data d =>
          obtain ⟨fl, ci, args, hmap⟩ := h1
          have hml : ∀ (xs : List (Shape × Nat)) sa ys sb,
              (xs.mapM (m := BLowerM) fun (s, fi) => do
                let fr := c0.dataFieldRep d ci fi s
                let dv ← fD fuel' c0 fr
                return if c0.dataFieldNeedsPtr d fr then .store dv else dv) sa = .ok (ys, sb) →
              BStateLe sa sb := by
            intro xs; induction xs with
            | nil =>
              intro sa ys sb hm
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
              obtain ⟨_, rfl⟩ := hm; exact BStateLe.refl _
            | cons hd tl ihtl =>
              intro sa ys sb hm
              rw [List.mapM_cons] at hm
              obtain ⟨_, sA, hhd, hm⟩ := bBind_ok_inv hm
              obtain ⟨_, sB, htl, hm⟩ := bBind_ok_inv hm
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
              obtain ⟨_, rfl⟩ := hm
              obtain ⟨dv, sD, hdv, hret⟩ := bBind_ok_inv hhd
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
              obtain ⟨_, rfl⟩ := hret
              exact (ih c0 _ sa dv sD hdv).trans (ihtl sD _ sB htl)
          exact hml fl.zipIdx s0 args s1 hmap
  rw [hfT] at hT
  obtain ⟨dv, s1, hdv, hret⟩ := bBind_ok_inv hT
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  obtain ⟨_, rfl⟩ := hret
  exact hDLe _ _ _ _ _ _ hdv


namespace Internal

theorem bTrapE_bStateLe_direct {cx : BigCx} {r : BigRep} {msg : String} {st st' : BState}
    {e : Lower.Expr}
    {fT : BigCx → BigRep → String → BLowerM Lower.Expr}
    {fD : Nat → BigCx → BigRep → BLowerM Lower.Expr}
    {fL : ∀ {α : Type}, Except String α → BLowerM α}
    {fMBig : BLowerM Unit}
    {fM : (Demand → Demand) → BLowerM Unit}
    (hT : fT cx r msg st = .ok (e, st'))
    (hfT : ∀ c0 r0 m0, fT c0 r0 m0 = do
      let dv ← fD (c0.base.cert.datas.length + 2) c0 r0
      return seqE (.builtin (.assertEq (assertion m0)) [litE 0, litE 1]) dv)
    (hfD_def : ∀ fuel c0 r0, fD fuel c0 r0 =
      match r0 with
      | .bigNat => do
        fMBig
        return callE "KernelPrim::klimbs_nil" []
      | .base .irr => pure (.tuple [])
      | .base (.nat _) | .base .w8 | .base .w16 => pure (litE 0)
      | .base .w32 => pure (callE "UInt32::from_field" [litE 0])
      | .base .w64 => do
        fM fun d => { d with needU64Bitwise := true }
        pure (callE "UInt64::from_field" [litE 0])
      | .base (.enum ind) => do
        let some (k :: _) := c0.base.cert.enum? ind | fL (throw s!"dummy: empty enum {ind}")
        let some (idx, e) := c0.fast.ctorEntry? c0.base.P k | fL (throw "dummy: missing enum ctor")
        return .construct (enumName ind) (some []) (ctorNameOf idx e.key) []
      | .base (.data d) =>
        match fuel with
        | 0 => fL (throw s!"dummy: data {d} exceeded depth")
        | fuel' + 1 => do
          let some D := c0.fast.datasArr[d]? | fL (throw s!"dummy: missing data {d}")
          let indexed := D.ctors.zipIdx
          let basePick :=
            indexed.find? (fun ((_, fl), _) =>
              fl.all fun s => match c0.fast.repOf s with | .data _ => false | _ => true)
            |>.orElse fun _ =>
              indexed.find? (fun ((_, fl), _) => fl.all fun s => c0.fast.repOf s != .data d)
          let some ((k, fl), ci) := basePick
            | fL (throw s!"dummy: data {d} has no base constructor")
          let some (idx, e) := c0.fast.ctorEntry? c0.base.P k | fL (throw "dummy: missing data ctor")
          let args ← fl.zipIdx.mapM fun (s, fi) => do
            let fr := c0.dataFieldRep d ci fi s
            let dv ← fD fuel' c0 fr
            return if c0.dataFieldNeedsPtr d fr then .store dv else dv
          let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx e.key) args
          return if c0.isPtrData d then .store node else node
      | .base .obj => do
        fM fun d => { d with needObj := true }
        pure erasedE)
    (hfL : ∀ {α} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error e => .error e)
    (hfMBig : ∀ s, fMBig s = .ok ((), { s with needBigNat := true, base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hfM : ∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) :
    BStateLe st st' := by
  refine bTrapE_bStateLe hT hfT (fun fuel c0 r0 s0 e0 s1 h0 => ?_)
  rw [hfD_def] at h0
  cases r0 with
  | bigNat =>
    obtain ⟨_, sA, hA, hret⟩ := bBind_ok_inv h0
    rw [hfMBig] at hA; cases hA
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
    exact hret.2.symm
  | base rb =>
    cases rb with
    | irr | nat _ | w8 | w16 | w32 =>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
      exact h0.2.symm
    | w64 | obj =>
      obtain ⟨_, sA, hA, hret⟩ := bBind_ok_inv h0
      rw [hfM] at hA; cases hA
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
      exact hret.2.symm
    | «enum» ind =>
      cases h1 : c0.base.cert.enum? ind with
      | none => simp only [h1] at h0; exact False.elim (bLift_err_elim h0 hfL)
      | some ks =>
        cases ks with
        | nil => simp only [h1] at h0; exact False.elim (bLift_err_elim h0 hfL)
        | cons k _ =>
          simp only [h1] at h0
          cases h2 : c0.fast.ctorEntry? c0.base.P k with
          | none => simp only [h2] at h0; exact False.elim (bLift_err_elim h0 hfL)
          | some ie =>
            simp only [h2, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            exact h0.2.symm
    | data d =>
      cases fuel with
      | zero => exact False.elim (bLift_err_elim h0 hfL)
      | succ fuel' =>
        cases h1 : c0.fast.datasArr[d]? with
        | none => simp only [h1] at h0; exact False.elim (bLift_err_elim h0 hfL)
        | some D =>
          simp only [h1] at h0
          cases hbp : ((D.ctors.zipIdx.find? fun x =>
              x.1.2.all fun s => match c0.fast.repOf s with | .data _ => false | _ => true).orElse
              fun _ => D.ctors.zipIdx.find? fun x => x.1.2.all fun s => c0.fast.repOf s != Rep.data d) with
          | none =>
            simp only [hbp] at h0; exact False.elim (bLift_err_elim h0 hfL)
          | some kf =>
            rcases kf with ⟨⟨k, fl⟩, ci⟩
            simp only [hbp] at h0
            cases h3 : c0.fast.ctorEntry? c0.base.P k with
            | none => simp only [h3] at h0; exact False.elim (bLift_err_elim h0 hfL)
            | some ie =>
              simp only [h3] at h0
              obtain ⟨args, sM, hmap, hret⟩ := bBind_ok_inv h0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
              obtain ⟨_, rfl⟩ := hret
              exact ⟨fl, ci, args, hmap⟩


end Internal

namespace Internal

theorem markBigRep_step_inv_fwd
    {fMR : BigRep → BLowerM Unit} {r : BigRep} {st st' : BState}
    (h : fMR r st = .ok ((), st'))
    (hBig : ∀ s, fMR .bigNat s = .ok ((), { s with
      needBigNat := true,
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hObj : ∀ s, fMR (.base .obj) s = .ok ((), { s with
      base := { s.base with demand := { s.base.demand with needObj := true } } }))
    (hW64 : ∀ s, fMR (.base .w64) s = .ok ((), { s with
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hOther : ∀ r' s, r' ≠ .bigNat → r' ≠ .base .obj → r' ≠ .base .w64 → fMR r' s = .ok ((), s)) :
    st'.base.nextLocal = st.base.nextLocal ∧ st'.base.nextJp = st.base.nextJp ∧
    st'.base.lifted = st.base.lifted ∧ BStateLe st st' ∧
    (r = .bigNat → st'.needBigNat = true) ∧
    (r = .base .obj → st'.base.demand.needObj = true) := by
  cases r with
  | bigNat =>
    rw [hBig, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, rfl, rfl,
      ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
       by constructor <;> first | exact id | (intro _; rfl)⟩,
      fun _ => rfl, fun h0 => (by cases h0)⟩
  | base rb =>
    cases rb with
    | obj =>
      rw [hObj, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨rfl, rfl, rfl,
        ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
         BFlagsLe.withBase _ _⟩,
        fun h0 => (by cases h0), fun _ => rfl⟩
    | w64 =>
      rw [hW64, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨rfl, rfl, rfl,
        ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
         BFlagsLe.withBase _ _⟩,
        fun h0 => (by cases h0), fun h0 => (by cases h0)⟩
    | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ =>
      rw [hOther _ st (by simp) (by simp) (by simp), Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, BStateLe.refl _, fun h0 => (by cases h0), fun h0 => (by cases h0)⟩


end Internal

private theorem forIn_markBigRep_fwd_aux {α : Type} (g : α → BigRep)
    (fMR : BigRep → BLowerM Unit)
    (hMR : ∀ r st, ∃ st', fMR r st = .ok ((), st') ∧
      st'.base.nextLocal = st.base.nextLocal ∧ st'.base.nextJp = st.base.nextJp ∧
      st'.base.lifted = st.base.lifted ∧ BStateLe st st' ∧
      (r = .bigNat → st'.needBigNat = true) ∧
      (r = .base .obj → st'.base.demand.needObj = true)) :
    ∀ (xs : List α) (st : BState),
      ∃ st',
        (forIn xs PUnit.unit (fun x _ => StateT.bind (fMR (g x)) fun _ =>
          StateT.pure (ForInStep.yield PUnit.unit)) : BLowerM PUnit) st = .ok (PUnit.unit, st') ∧
        st'.base.nextLocal = st.base.nextLocal ∧ st'.base.nextJp = st.base.nextJp ∧
        st'.base.lifted = st.base.lifted ∧ BStateLe st st' ∧
        (∀ x ∈ xs, g x = .bigNat → st'.needBigNat = true) ∧
        (∀ x ∈ xs, g x = .base .obj → st'.base.demand.needObj = true)
  | [], st => ⟨st, rfl, rfl, rfl, rfl, BStateLe.refl _, fun _ hm => (by cases hm), fun _ hm => (by cases hm)⟩
  | a :: tl, st => by
    obtain ⟨s1, h1, hnl1, hnj1, hlf1, hle1, hbn1, hobj1⟩ := hMR (g a) st
    obtain ⟨s2, h2, hnl2, hnj2, hlf2, hle2, hbn2, hobj2⟩ := forIn_markBigRep_fwd_aux g fMR hMR tl s1
    refine ⟨s2, ?_, hnl2.trans hnl1, hnj2.trans hnj1, hlf2.trans hlf1, hle1.trans hle2, ?_, ?_⟩
    · simp only [forIn, List.forIn'_cons, bind, StateT.bind, StateT.pure, Except.bind, h1]; exact h2
    · intro x hx hbg
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hle2.flags.needBigNat (hbn1 hbg)
      · exact hbn2 x htl hbg
    · intro x hx hobj
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hle2.base.demand.needObj (hobj1 hobj)
      · exact hobj2 x htl hobj


namespace Internal

theorem forIn_markBigRep_id_step_inv_fwd
    {fMR : BigRep → BLowerM Unit} {xs : List BigRep} {st st' : BState}
    (h : (forIn xs PUnit.unit (fun pr _ => do fMR pr; pure (ForInStep.yield PUnit.unit)) : BLowerM PUnit) st =
      .ok (PUnit.unit, st'))
    (hBig : ∀ s, fMR .bigNat s = .ok ((), { s with
      needBigNat := true,
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hObj : ∀ s, fMR (.base .obj) s = .ok ((), { s with
      base := { s.base with demand := { s.base.demand with needObj := true } } }))
    (hW64 : ∀ s, fMR (.base .w64) s = .ok ((), { s with
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hOther : ∀ r' s, r' ≠ .bigNat → r' ≠ .base .obj → r' ≠ .base .w64 → fMR r' s = .ok ((), s)) :
    st'.base.nextLocal = st.base.nextLocal ∧ st'.base.nextJp = st.base.nextJp ∧
    st'.base.lifted = st.base.lifted ∧ BStateLe st st' ∧
    (∀ r ∈ xs, r = .bigNat → st'.needBigNat = true) ∧
    (∀ r ∈ xs, r = .base .obj → st'.base.demand.needObj = true) := by
  have hMR : ∀ r s, ∃ s', fMR r s = .ok ((), s') ∧
      s'.base.nextLocal = s.base.nextLocal ∧ s'.base.nextJp = s.base.nextJp ∧
      s'.base.lifted = s.base.lifted ∧ BStateLe s s' ∧
      (r = .bigNat → s'.needBigNat = true) ∧ (r = .base .obj → s'.base.demand.needObj = true) := by
    intro r s
    cases r with
    | bigNat =>
      have := hBig s
      exact ⟨_, this, markBigRep_step_inv_fwd this hBig hObj hW64 hOther⟩
    | base rb =>
      by_cases h1 : rb = .obj
      · subst h1; have := hObj s; exact ⟨_, this, markBigRep_step_inv_fwd this hBig hObj hW64 hOther⟩
      · by_cases h2 : rb = .w64
        · subst h2; have := hW64 s; exact ⟨_, this, markBigRep_step_inv_fwd this hBig hObj hW64 hOther⟩
        · have := hOther (.base rb) s (by simp) (fun h => h1 (BigRep.base.inj h)) (fun h => h2 (BigRep.base.inj h))
          exact ⟨_, this, markBigRep_step_inv_fwd this hBig hObj hW64 hOther⟩
  obtain ⟨s1, heq, hres⟩ := forIn_markBigRep_fwd_aux id fMR hMR xs st
  have hfn : (fun (pr : BigRep) (_ : PUnit) =>
      (do fMR pr; pure (ForInStep.yield PUnit.unit) : BLowerM (ForInStep PUnit))) =
      (fun (x : BigRep) (_ : PUnit) =>
        StateT.bind (fMR (id x)) fun _ => StateT.pure (ForInStep.yield PUnit.unit)) := by
    funext _ _; rfl
  rw [hfn, heq, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  exact hres


end Internal

namespace Internal

theorem forIn_markBigRep_snd_step_inv_fwd {α : Type}
    {fMR : BigRep → BLowerM Unit} {xs : List (α × BigRep)} {st st' : BState}
    (h : (forIn xs PUnit.unit (fun (_, cr) _ => do fMR cr; pure (ForInStep.yield PUnit.unit)) : BLowerM PUnit) st =
      .ok (PUnit.unit, st'))
    (hBig : ∀ s, fMR .bigNat s = .ok ((), { s with
      needBigNat := true,
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hObj : ∀ s, fMR (.base .obj) s = .ok ((), { s with
      base := { s.base with demand := { s.base.demand with needObj := true } } }))
    (hW64 : ∀ s, fMR (.base .w64) s = .ok ((), { s with
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hOther : ∀ r' s, r' ≠ .bigNat → r' ≠ .base .obj → r' ≠ .base .w64 → fMR r' s = .ok ((), s)) :
    st'.base.nextLocal = st.base.nextLocal ∧ st'.base.nextJp = st.base.nextJp ∧
    st'.base.lifted = st.base.lifted ∧ BStateLe st st' ∧
    (∀ p ∈ xs, p.2 = .bigNat → st'.needBigNat = true) ∧
    (∀ p ∈ xs, p.2 = .base .obj → st'.base.demand.needObj = true) := by
  have hMR : ∀ r s, ∃ s', fMR r s = .ok ((), s') ∧
      s'.base.nextLocal = s.base.nextLocal ∧ s'.base.nextJp = s.base.nextJp ∧
      s'.base.lifted = s.base.lifted ∧ BStateLe s s' ∧
      (r = .bigNat → s'.needBigNat = true) ∧ (r = .base .obj → s'.base.demand.needObj = true) := by
    intro r s
    cases r with
    | bigNat =>
      have := hBig s
      exact ⟨_, this, markBigRep_step_inv_fwd this hBig hObj hW64 hOther⟩
    | base rb =>
      by_cases h1 : rb = .obj
      · subst h1; have := hObj s; exact ⟨_, this, markBigRep_step_inv_fwd this hBig hObj hW64 hOther⟩
      · by_cases h2 : rb = .w64
        · subst h2; have := hW64 s; exact ⟨_, this, markBigRep_step_inv_fwd this hBig hObj hW64 hOther⟩
        · have := hOther (.base rb) s (by simp) (fun h => h1 (BigRep.base.inj h)) (fun h => h2 (BigRep.base.inj h))
          exact ⟨_, this, markBigRep_step_inv_fwd this hBig hObj hW64 hOther⟩
  obtain ⟨s1, heq, hres⟩ := forIn_markBigRep_fwd_aux Prod.snd fMR hMR xs st
  have hfn : (fun ((_, cr) : α × BigRep) (_ : PUnit) =>
      (do fMR cr; pure (ForInStep.yield PUnit.unit) : BLowerM (ForInStep PUnit))) =
      (fun (p : α × BigRep) (_ : PUnit) =>
        StateT.bind (fMR p.2) fun _ => StateT.pure (ForInStep.yield PUnit.unit)) := by
    funext ⟨_, _⟩ _; rfl
  rw [hfn, heq, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  exact hres


end Internal

namespace Internal

theorem bFreshJp_ok_inv {fJp : BLowerM Nat} {st st' : BState} {uid : Nat}
    (h : fJp st = .ok (uid, st'))
    (hf : ∀ s, fJp s = .ok (s.base.nextJp, { s with base := { s.base with nextJp := s.base.nextJp + 1 } })) :
    uid = st.base.nextJp ∧
    st' = { st with base := { st.base with nextJp := st.base.nextJp + 1 } } := by
  rw [hf, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩


end Internal

namespace Internal

theorem bFreshLocals_ok_inv_fwd {fFL : Nat → BLowerM (List String)}
    {n : Nat} {st st' : BState} {pns : List String}
    (h : fFL n st = .ok (pns, st'))
    (h0 : ∀ s, fFL 0 s = .ok ([], s))
    (hS : ∀ k s, fFL (k + 1) s =
      (fFL k { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } }).bind
        fun (t, s') => .ok (localName s.base.nextLocal :: t, s')) :
    pns = (List.range n).map (fun i => localName (st.base.nextLocal + i)) ∧
    st' = { st with base := { st.base with nextLocal := st.base.nextLocal + n } } := by
  have hpoly : ∀ m s, fFL m s =
      .ok ((List.range m).map (fun i => localName (s.base.nextLocal + i)),
        { s with base := { s.base with nextLocal := s.base.nextLocal + m } }) := by
    intro m; induction m with
    | zero => intro s; simpa using h0 s
    | succ m ih =>
      intro s; rw [hS, ih]
      simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq, BState.mk.injEq, TState.mk.injEq, and_true]
      constructor
      · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1; apply List.map_congr_left; intro i _; simp [Nat.add_assoc, Nat.add_comm 1 i]
      · omega
  rw [hpoly n st, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩


end Internal

namespace Internal

theorem bEmitLifted_ok_inv {fEm : Lower.Fn → BLowerM Unit} {fn0 : Lower.Fn} {st st' : BState}
    (h : fEm fn0 st = .ok ((), st'))
    (hf : ∀ f s, fEm f s = .ok ((), { s with base := { s.base with lifted := s.base.lifted ++ [f] } })) :
    st' = { st with base := { st.base with lifted := st.base.lifted ++ [fn0] } } := by
  rw [hf, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm


end Internal

namespace Internal

theorem bBindVm_eq_pub_poly
    (fBV : BVarMap → List Var → List (String × BigRep) → BVarMap)
    (hCons : ∀ vm x xs nr nrs, fBV vm (x :: xs) (nr :: nrs) = fBV ((x, nr) :: vm) xs nrs)
    (hNil1 : ∀ vm nrs, fBV vm [] nrs = vm)
    (hNil2 : ∀ vm x xs, fBV vm (x :: xs) [] = vm) :
    ∀ vm ps nrs, fBV vm ps nrs = bBindVmPub vm ps nrs := by
  intro vm ps; induction ps generalizing vm with
  | nil => intro nrs; exact hNil1 vm nrs
  | cons x xs ih =>
    intro nrs; cases nrs with
    | nil => exact hNil2 vm x xs
    | cons nr nrs => rw [hCons, ih]; rfl


end Internal

namespace Internal

theorem freeCodeNamesBAcc_eq_poly
    (fArg : BVarMap → List Var → Arg → List String)
    (fArgs : BVarMap → List Var → List Arg → List String)
    (fRhs : BVarMap → List Var → Rhs → List String)
    (fAdd : List String → List String → List String)
    (fCode : BVarMap → List Var → List (JoinId × List String) → List String → Code → List String)
    (fAlts : BVarMap → List Var → List (JoinId × List String) → List String → List Alt → List String)
    (fOpt : BVarMap → List Var → List (JoinId × List String) → List String → Option Code → List String)
    (hCode : ∀ vm b jm acc c, fCode vm b jm acc c = match c with
      | .bind x r k => fCode vm (x :: b) jm (fAdd acc (fRhs vm b r)) k
      | .jp j' ps' isRec' b' k' =>
        let bf := fCode vm (ps' ++ b) (if isRec' then (j', []) :: jm else jm) [] b'
        fCode vm b ((j', bf) :: jm) (fAdd acc bf) k'
      | .jmp j' as => fAdd (fAdd acc ((jm.lookup j').getD [])) (fArgs vm b as)
      | .case x alts d => fOpt vm b jm (fAlts vm b jm (fAdd acc (fArg vm b (.var x))) alts) d
      | .ret a => fAdd acc (fArg vm b a)
      | .tcall _ as => fAdd acc (fArgs vm b as)
      | .trap => acc)
    (hAlts : ∀ vm b jm acc alts, fAlts vm b jm acc alts = match alts with
      | [] => acc
      | .mk _ body :: rest => fAlts vm b jm (fCode vm b jm acc body) rest)
    (hOpt : ∀ vm b jm acc d, fOpt vm b jm acc d = match d with
      | none => acc
      | some c => fCode vm b jm acc c)
    (hRhs : ∀ vm b r, fRhs vm b r = match r with
      | .arg a => fArg vm b a
      | .ctor _ as | .prim _ as | .call _ as => fArgs vm b as
      | .proj x _ _ => fArg vm b (.var x))
    (hArgs : ∀ vm b as, fArgs vm b as = as.flatMap (fArg vm b))
    (hArg : ∀ vm b a, fArg vm b a = freeArgNamesB' vm b a)
    (hAdd : ∀ acc xs, fAdd acc xs = addUniqueStrsB' acc xs) :
    ∀ vm b jm acc c, fCode vm b jm acc c = freeCodeNamesBAcc' vm b jm acc c := by
  have hArgs' : ∀ vm b as, fArgs vm b as = freeArgsNamesB' vm b as := by
    intro vm b as; rw [hArgs]; unfold freeArgsNamesB'; congr 1; funext a; exact hArg vm b a
  have hRhs' : ∀ vm b r, fRhs vm b r = freeRhsNamesB' vm b r := by
    intro vm b r; rw [hRhs]; cases r <;> simp [freeRhsNamesB', hArg, hArgs']
  have hMut : ∀ n,
      (∀ c, c.size ≤ n → ∀ vm b jm acc, fCode vm b jm acc c = freeCodeNamesBAcc' vm b jm acc c) ∧
      (∀ alts, Code.altsSize alts ≤ n → ∀ vm b jm acc, fAlts vm b jm acc alts = freeAltsNamesBAcc' vm b jm acc alts) ∧
      (∀ d, Code.optSize d ≤ n → ∀ vm b jm acc, fOpt vm b jm acc d = freeOptNamesBAcc' vm b jm acc d) := by
    intro n; induction n using Nat.strongRecOn with
    | _ n ih =>
      have hCodeN : ∀ c, c.size ≤ n → ∀ vm b jm acc, fCode vm b jm acc c = freeCodeNamesBAcc' vm b jm acc c := by
        intro c hc vm b jm acc
        rw [hCode]
        cases c with
        | bind x r k =>
          simp only [freeCodeNamesBAcc', hAdd, hRhs']
          exact (ih (n - 1) (by simp [Code.size] at hc; omega)).1 k (by simp [Code.size] at hc; omega) _ _ _ _
        | jp j' ps' isRec' b' k' =>
          simp only [freeCodeNamesBAcc', hAdd]
          have hbEq := (ih (n - 1) (by simp [Code.size] at hc; omega)).1 b' (by simp [Code.size] at hc; omega)
            vm (ps' ++ b) (if isRec' then (j', []) :: jm else jm) []
          rw [hbEq]
          exact (ih (n - 1) (by simp [Code.size] at hc; omega)).1 k' (by simp [Code.size] at hc; omega) _ _ _ _
        | jmp j' as => simp [freeCodeNamesBAcc', hAdd, hArgs']
        | case x alts d =>
          simp only [freeCodeNamesBAcc', hAdd, hArg]
          have haEq := (ih (n - 1) (by simp [Code.size] at hc; omega)).2.1 alts (by simp [Code.size] at hc; omega)
            vm b jm (addUniqueStrsB' acc (freeArgNamesB' vm b (.var x)))
          rw [haEq]
          exact (ih (n - 1) (by simp [Code.size] at hc; omega)).2.2 d (by simp [Code.size] at hc; omega) _ _ _ _
        | ret a => simp [freeCodeNamesBAcc', hAdd, hArg]
        | tcall _ as => simp [freeCodeNamesBAcc', hAdd, hArgs']
        | trap => rfl
      refine ⟨hCodeN, ?_, ?_⟩
      · intro alts
        induction alts with
        | nil => intro _ vm b jm acc; rw [hAlts]; rfl
        | cons alt rest ihA =>
          intro ha vm b jm acc
          rw [hAlts]
          cases alt with
          | mk _ body =>
            simp only [freeAltsNamesBAcc']
            have hbEq := hCodeN body (by simp [Code.altsSize] at ha; omega) vm b jm acc
            rw [hbEq]
            exact ihA (by simp [Code.altsSize] at ha; omega) _ _ _ _
      · intro d hd vm b jm acc
        rw [hOpt]
        cases d with
        | none => rfl
        | some c =>
          simp only [freeOptNamesBAcc']
          exact hCodeN c (by simp [Code.optSize] at hd; omega) _ _ _ _
  intro vm b jm acc c
  exact (hMut c.size).1 c (Nat.le_refl _) vm b jm acc


end Internal

namespace Internal

theorem collectBigJpCaptures_eq_pub_poly
    (fCap : BVarMap → List BJEntry → List Var → JoinId → Bool → Code → Bool → List (String × BigRep))
    (fCode : BVarMap → List Var → List (JoinId × List String) → List String → Code → List String)
    (hCap : ∀ (vm : BVarMap) (jenv : List BJEntry) (ps : List Var) (j : JoinId)
        (isRec : Bool) (body : Code) (fc : Bool),
      fCap vm jenv ps j isRec body fc =
        let allScope : List (String × BigRep) :=
          ((vm.map fun (q : Var × String × BigRep) => q.2) ++ jenv.flatMap fun (je : BJEntry) => je.capVars).foldl (init := [])
            fun (acc : List (String × BigRep)) (p : String × BigRep) =>
              if acc.any (·.1 == p.1) then acc else acc ++ [p]
        if !fc then allScope
        else
          let initJmap : List (JoinId × List String) :=
            let base := jenv.map fun (je : BJEntry) => (je.id, je.capVars.map (·.1))
            if isRec then (j, []) :: base else base
          let needed := fCode vm ps initJmap [] body
          allScope.filter fun (p : String × BigRep) => needed.contains p.1)
    (hCode : ∀ vm b jm acc c, fCode vm b jm acc c = freeCodeNamesBAcc' vm b jm acc c) :
    ∀ vm jenv ps j isRec body fc,
      fCap vm jenv ps j isRec body fc = collectBigJpCapturesPub vm jenv ps j isRec body fc := by
  intro vm jenv ps j isRec body fc
  rw [hCap]
  unfold collectBigJpCapturesPub freeCodeNamesB' bjenvMapOf
  cases fc <;> simp [hCode]


end Internal

namespace Internal

theorem mem_zip_of_getElem_big {α β : Type} (l1 : List α) (l2 : List β) :
    ∀ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length), (l1[i], l2[i]) ∈ l1.zip l2 := by
  induction l1 generalizing l2 with
  | nil => intro _ h1 _; cases h1
  | cons a t1 ih =>
    cases l2 with
    | nil => intro _ _ h2; cases h2
    | cons b t2 =>
      intro i h1 h2
      cases i with
      | zero => exact List.mem_cons_self
      | succ i' => exact List.mem_cons_of_mem _ (ih t2 i' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2))


end Internal

namespace Internal

theorem allLocalLt_to_namesBelow {n : Nat} {nms : List String}
    (h : AllLocalLt n nms) : TypedForward.NamesBelow nms n := by
  intro nm hnm k hk heq
  obtain ⟨j, hj, hjeq⟩ := h nm hnm
  have := localName_inj (hjeq.symm.trans heq)
  omega


end Internal

namespace Internal

def updateOffsBig (offs : OffMap) (x : Var) : Option (String × Nat) → OffMap
  | some off => (x, off) :: offs.filter (·.1 != x)
  | none => offs.filter (·.1 != x)


end Internal

namespace Internal

theorem allLocalLt_offs_update_big {n m : Nat} {offs : OffMap} {x : Var}
    {xOff? : Option (String × Nat)}
    (h : AllLocalLt n (offs.map fun p => p.2.1))
    (hnew : ∀ nm d, xOff? = some (nm, d) → ∃ k < m, nm = localName k)
    (hle : n ≤ m) :
    AllLocalLt m ((updateOffsBig offs x xOff?).map fun p => p.2.1) := by
  cases xOff? with
  | none =>
    intro s hs
    simp only [updateOffsBig, List.mem_map, List.mem_filter] at hs
    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hs
    exact (h.mono hle) _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  | some off =>
    intro s hs
    simp only [updateOffsBig, List.map_cons, List.mem_cons, List.mem_map, List.mem_filter] at hs
    rcases hs with rfl | ⟨p, ⟨hp, _⟩, rfl⟩
    · exact hnew off.1 off.2 rfl
    · exact (h.mono hle) _ (List.mem_map.mpr ⟨p, hp, rfl⟩)


end Internal

namespace Internal

omit [DecidableEq F] in
theorem offsFwdRel_updateOffsBig {ρ : Env} {locals : Environment F Nat} {offs : OffMap}
    {x : Var} {nx : String} {v : Fir.Val} {w : SourceValue F} {xOff? : Option (String × Nat)}
    (hoffs : OffsFwdRel ρ locals offs)
    (hfreshOld : nx ∉ offs.map fun p => p.2.1)
    (hnew : ∀ baseNm offD, xOff? = some (baseNm, offD) →
      nx ≠ baseNm ∧ ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
        locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) :
    OffsFwdRel (ρ.insert x v) ((nx, w) :: locals) (updateOffsBig offs x xOff?) := by
  cases xOff? with
  | none =>
    exact OffsFwdRel.update (xOff? := none) hoffs hfreshOld (fun _ _ h => by cases h)
  | some off =>
    exact OffsFwdRel.update (xOff? := some off) hoffs hfreshOld (fun b d h => hnew b d h)


end Internal

namespace Internal

theorem evalArgs_getElem_big {ρ : Env} :
    ∀ {as : List Arg} {vs : List Fir.Val}, Fir.evalArgs ρ as = some vs →
      ∀ (i : Nat) (ha : i < as.length) (hv : i < vs.length), as[i].eval ρ = some vs[i]
  | [], [], _, i, ha, _ => by simp at ha
  | [], _ :: _, h, _, _, _ => by simp [Fir.evalArgs] at h
  | _ :: _, [], _, _, _, hv => by simp at hv
  | a :: at_, v :: vt, h, i, ha, hv => by
    simp only [Fir.evalArgs] at h
    cases ha0 : a.eval ρ with
    | none => simp [ha0] at h
    | some v0 =>
      simp only [ha0] at h
      cases htl : Fir.evalArgs ρ at_ with
      | none => simp [htl] at h
      | some vt0 =>
        simp only [htl, Option.some.injEq, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases i with
        | zero => exact ha0
        | succ i' => exact evalArgs_getElem_big htl i' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hv)


end Internal

namespace Internal

theorem allLocalLt_loaded_filter_big {n m : Nat} {loaded : LoadedMap} {x : Var}
    (h : AllLocalLt n (loaded.map fun p => p.2.1)) (hle : n ≤ m) :
    AllLocalLt m ((loaded.filter (·.1 != x)).map fun p => p.2.1) := by
  intro s hs
  simp only [List.mem_map, List.mem_filter] at hs
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hs
  exact (h.mono hle) _ (List.mem_map.mpr ⟨p, hp, rfl⟩)


end Internal

namespace Internal

theorem allLocalLt_loaded_insert_big {n m k : Nat} {loaded : LoadedMap} {x : Var} {d : Nat}
    (h : AllLocalLt n (loaded.map fun p => p.2.1)) (hk : k < m) (hle : n ≤ m) :
    AllLocalLt m (((x, (localName k, d)) :: loaded.filter (·.1 != x)).map fun p => p.2.1) := by
  intro s hs
  simp only [List.map_cons, List.mem_cons] at hs
  rcases hs with rfl | htl
  · exact ⟨k, hk, rfl⟩
  · exact allLocalLt_loaded_filter_big h hle s htl


end Internal

namespace Internal

theorem bBindVmPub_mem_big :
    ∀ {vm : BVarMap} {ps : List Var} {nrs : List (String × BigRep)} {p : Var × String × BigRep},
      p ∈ bBindVmPub vm ps nrs →
      p ∈ vm ∨ ∃ x nr, (x, nr) ∈ ps.zip nrs ∧ p = (x, nr)
  | _, [], _, _, hp => Or.inl hp
  | _, _ :: _, [], _, hp => Or.inl hp
  | vm, x :: xs, nr :: nrs, p, hp => by
    simp only [bBindVmPub] at hp
    rcases bBindVmPub_mem_big hp with h1 | ⟨y, nr', hmem, rfl⟩
    · rcases List.mem_cons.mp h1 with rfl | hvm
      · exact Or.inr ⟨x, nr, List.mem_cons_self, rfl⟩
      · exact Or.inl hvm
    · exact Or.inr ⟨y, nr', List.mem_cons_of_mem _ hmem, rfl⟩


end Internal

namespace Internal

theorem allLocalLt_bBindVmPub_big {n m : Nat} {vm : BVarMap} {ps : List Var}
    {nrs : List (String × BigRep)}
    (hvm : AllLocalLt n (vm.map fun p => p.2.1))
    (hnrs : AllLocalLt m (nrs.map Prod.fst))
    (hle : n ≤ m) :
    AllLocalLt m ((bBindVmPub vm ps nrs).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  rcases bBindVmPub_mem_big hp with h1 | ⟨_, nr, hmem, rfl⟩
  · exact (hvm.mono hle) _ (List.mem_map.mpr ⟨p, h1, rfl⟩)
  · exact hnrs _ (List.mem_map.mpr ⟨nr, (List.of_mem_zip hmem).2, rfl⟩)


end Internal

namespace Internal

theorem allLocalLt_initBigOffs_big {m : Nat} {ps : List Var} {pns : List String} {prs : List BigRep}
    (hpns : AllLocalLt m pns) :
    AllLocalLt m ((((ps.zip (pns.zip prs)).filterMap fun (p, nm, r) =>
      match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none) : OffMap).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
  obtain ⟨⟨p, nm, r⟩, hmem, hfm⟩ := List.mem_filterMap.mp hq
  cases r with
  | bigNat => simp at hfm
  | base rb =>
    cases rb with
    | nat _ =>
      simp only [Option.some.injEq] at hfm; subst hfm
      exact hpns nm (List.of_mem_zip (List.of_mem_zip hmem).2).1
    | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => simp at hfm


end Internal

namespace Internal

theorem evalArgsN_of_evalCapArgs_big {world : World F} {h : Heap F}
    {locals : Environment F Nat} :
    ∀ {capNames : List String} {capWs : List (SourceValue F)},
      EvalCapArgs locals capNames capWs →
      EvalArgsN world 0 [] locals (capNames.map fun nm => qualifyExprF F (vE nm)) h capWs h
  | [], [], _ => .nil
  | [], _ :: _, h0 => False.elim h0
  | _ :: _, [], h0 => False.elim h0
  | nm :: _, _ :: _, ⟨hfind, htl⟩ =>
    .cons (by simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using
      (EvalExprN.var (world := world) (d := 0) (types := []) (heap := h) hfind))
      (evalArgsN_of_evalCapArgs_big htl)


end Internal

namespace Internal

theorem evalArgsN_append_big {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} :
    ∀ {es1 es2 : List (Aiur.Generic.Expr F)} {vs1 vs2 : List (SourceValue F)} {h0 h1 h2 : Heap F},
      EvalArgsN world d types locals es1 h0 vs1 h1 →
      EvalArgsN world d types locals es2 h1 vs2 h2 →
      EvalArgsN world d types locals (es1 ++ es2) h0 (vs1 ++ vs2) h2
  | [], _, [], _, _, _, _, .nil, ev2 => ev2
  | _ :: _, _, _ :: _, _, _, _, _, .cons hd tl, ev2 =>
    .cons hd (evalArgsN_append_big tl ev2)


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem noObjBNVals_of_evalCapArgs_big {h : Heap F} {locals : Environment F Nat}
    (hnb : NoObjBNEnv h locals) :
    ∀ {capNames : List String} {capWs : List (SourceValue F)},
      EvalCapArgs locals capNames capWs → noObjBNVals capWs = true
  | [], [], _ => rfl
  | [], _ :: _, h0 => False.elim h0
  | _ :: _, [], h0 => False.elim h0
  | nm :: _, w :: _, ⟨hfind, htl⟩ => by
    simp only [noObjBNVals, Bool.and_eq_true]
    exact ⟨hnb.2 nm w hfind, noObjBNVals_of_evalCapArgs_big hnb htl⟩


end Internal

namespace Internal

omit [Field F] [DecidableEq F] in
theorem noObjBNEnv_of_capZip_append_big {h : Heap F}
    {capNames pns : List String} {capWs ws : List (SourceValue F)}
    (hh : noObjBNHeap h = true)
    (hc : noObjBNVals capWs = true) (hw : noObjBNVals ws = true) :
    NoObjBNEnv h (capNames.zip capWs ++ pns.zip ws) := by
  have hmemBN : ∀ {l : List (SourceValue F)}, noObjBNVals l = true → ∀ v ∈ l, noObjBNVal v = true := by
    intro l; induction l with
    | nil => intro _ _ hm; cases hm
    | cons hd tl ih =>
      intro hl v hv
      simp only [noObjBNVals, Bool.and_eq_true] at hl
      rcases List.mem_cons.mp hv with rfl | htl
      · exact hl.1
      · exact ih hl.2 v htl
  refine ⟨hh, fun nm w hf => ?_⟩
  have hm := List.mem_of_find?_eq_some hf
  rcases List.mem_append.mp hm with h1 | h2
  · exact hmemBN hc w (List.of_mem_zip h1).2
  · exact hmemBN hw w (List.of_mem_zip h2).2


end Internal

namespace Internal

/-- Extract parameter/return `markBigRep` facts for any function `g` lowered by `bps.hFuns`. -/
theorem fun_reps_marked_of_bps {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (bps : BigFwdProgramState P cert sched lp plan)
    (hFunsLe : BStateLe bps.stFuns bps.stFinal)
    (hcore : bigCoreProgram P cert plan = true)
    {g : FunId} {gd : Fun} (hfun : P.fun? g = some gd) (hsz : g < P.size) :
    (bps.stFinal.needBigNat = false →
      (∀ p ∈ gd.params.map Prod.fst, varBigRep P cert plan g p ≠ .bigNat) ∧
      retBigRep P cert plan g ≠ .bigNat) ∧
    (∀ p ∈ gd.params.map Prod.fst, varBigRep P cert plan g p = .base .obj → bps.stFinal.base.demand.needObj = true) ∧
    (retBigRep P cert plan g = .base .obj → bps.stFinal.base.demand.needObj = true) := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  let ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
  let repDataId : Shape → Option Nat := fun s => match fast.repOf s with | .data d => some d | _ => none
  let repEnumId : Shape → Option IxCC.Src.CId := fun s => match fast.repOf s with | .enum ind => some ind | _ => none
  let ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands
  have hcodeAll : ∀ f fd, (f, fd) ∈ P.funList →
      codeBigOk P cert feat fast (cert.fn f) fd.body = true := by
    unfold bigCoreProgram at hcore; simp only [Bool.and_eq_true] at hcore
    intro f fd hm
    have h1 := List.all_eq_true.mp hcore.1.2 (f, fd) hm
    simp only [Bool.and_eq_true] at h1; exact h1.2
  have hmapM : ∀ (xs : List (FunId × Fun)) (st0 st1 : BState) (gs : List (List Lower.Fn)),
      (∀ x ∈ xs, codeBigOk P cert feat fast (cert.fn x.1) x.2.body = true) →
      xs.mapM (m := BLowerM) (fun (f, fd) => tFunBigE cx f fd (ptrEqWraps.find? (·.fid == f))) st0 = .ok (gs, st1) →
      BStateLe st0 st1 ∧
      ((g, gd) ∈ xs → ∃ stA stB fnsG,
        tFunBigE cx g gd (ptrEqWraps.find? (·.fid == g)) stA = .ok (fnsG, stB) ∧ BStateLe stB st1) := by
    intro xs; induction xs with
    | nil =>
      intro st0 st1 gs _ hm
      simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨_, rfl⟩ := hm
      exact ⟨BStateLe.refl _, fun h => by cases h⟩
    | cons hd tl ih =>
      intro st0 st1 gs hok hm
      have hm' : (do
          let r ← tFunBigE cx hd.1 hd.2 (ptrEqWraps.find? (·.fid == hd.1))
          let rs ← tl.mapM (m := BLowerM) (fun (f, fd) => tFunBigE cx f fd (ptrEqWraps.find? (·.fid == f)))
          pure (r :: rs)) st0 = .ok (gs, st1) := by
        simpa [List.mapM_cons] using hm
      obtain ⟨fnsH, s1, hhd, hm'⟩ := bBind_ok_inv hm'
      obtain ⟨gsT, s2, htl, hret⟩ := bBind_ok_inv hm'
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
      obtain ⟨_, rfl⟩ := hret
      have hleH := (tFunBigE_spec (hok hd List.mem_cons_self) hhd).1
      obtain ⟨hleT, hmemT⟩ := ih s1 s2 gsT (fun x hx => hok x (List.mem_cons_of_mem _ hx)) htl
      refine ⟨hleH.trans hleT, fun hmem => ?_⟩
      rcases List.mem_cons.mp hmem with heq | hmemTl
      · cases heq; exact ⟨st0, s1, fnsH, hhd, hleT⟩
      · exact hmemT hmemTl
  obtain ⟨_, hmemG⟩ := hmapM P.funList bps.stDatas bps.stFuns bps.fnGroups (fun x hx => hcodeAll x.1 x.2 hx) bps.hFuns
  obtain ⟨stA, stB, fnsG, htf, hleB⟩ := hmemG (TypedBackward.funList_mem_of_fun? hfun hsz)
  have hleFinal : BStateLe stB bps.stFinal := hleB.trans hFunsLe
  have hcodeG : codeBigOk P cert feat fast (cert.fn g) gd.body = true :=
    hcodeAll g gd (TypedBackward.funList_mem_of_fun? hfun hsz)
  unfold tFunBigE at htf
  obtain ⟨_, s1, hmP, htf⟩ := bBind_ok_inv htf
  obtain ⟨_, s2, hmR, htf⟩ := bBind_ok_inv htf
  obtain ⟨pns, s3, hpns, htf⟩ := bBind_ok_inv htf
  obtain ⟨hnl1, hnj1, hlf1, hle1, hPbn, hPobj⟩ :=
    forIn_markBigRep_id_step_inv_fwd hmP (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)
  obtain ⟨hnl2, hnj2, hlf2, hle2, hRbn, hRobj⟩ :=
    markBigRep_step_inv_fwd hmR (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)
  obtain ⟨rfl, rfl⟩ := bFreshLocals_ok_inv_fwd hpns (fun _ => rfl) (fun _ _ => rfl)
  obtain ⟨prevL, s4, hget1, htf⟩ := bBind_ok_inv htf
  obtain ⟨_, s5, hmod1, htf⟩ := bBind_ok_inv htf
  obtain ⟨body, s6, hcodeB, htf⟩ := bBind_ok_inv htf
  obtain ⟨liftedH, s7, hget2, htf⟩ := bBind_ok_inv htf
  obtain ⟨_, s8, hmod2, htf⟩ := bBind_ok_inv htf
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hget1 hget2
  obtain ⟨rfl, rfl⟩ := hget1; obtain ⟨rfl, rfl⟩ := hget2
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmod1 hmod2
  obtain ⟨_, rfl⟩ := hmod1; obtain ⟨_, rfl⟩ := hmod2
  let pnsG := (List.range gd.params.length).map fun k => localName (s2.base.nextLocal + k)
  let prsG := (gd.params.map Prod.fst).map fun p => cx.varRep g p
  let initOffsG : OffMap :=
    ((gd.params.map Prod.fst).zip (pnsG.zip prsG)).filterMap fun (p, nm, r) =>
      match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
  have hcodeB' : tCodeBigE cx g (cx.retRep g)
      (bBindVmPub [] (gd.params.map Prod.fst) (pnsG.zip prsG))
      [] [] initOffsG [] gd.body
      { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + gd.params.length, lifted := [] } } = .ok (body, s6) := by
    have hBVSpec : ∀ (fBV : BVarMap → List Var → List (String × BigRep) → BVarMap),
        (∀ vm0 ps0 nrs0, fBV vm0 ps0 nrs0 = bBindVmPub vm0 ps0 nrs0) →
        tCodeBigE cx g (cx.retRep g) (fBV [] (gd.params.map Prod.fst) (pnsG.zip prsG))
          [] [] initOffsG [] gd.body
          { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + gd.params.length, lifted := [] } } = .ok (body, s6) →
        tCodeBigE cx g (cx.retRep g) (bBindVmPub [] (gd.params.map Prod.fst) (pnsG.zip prsG))
          [] [] initOffsG [] gd.body
          { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + gd.params.length, lifted := [] } } = .ok (body, s6) := by
      intro fBV hEq h; rw [hEq] at h; exact h
    exact hBVSpec _ (bBindVm_eq_pub_poly _ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)) hcodeB
  have hs2ToFinal : DemandLe s2.base.demand bps.stFinal.base.demand ∧ BFlagsLe s2 bps.stFinal := by
    have hleCode := (tCodeBigE_spec hcodeG hcodeB').1
    have hs8Eq : stB = { s6 with base := { s6.base with lifted := s2.base.lifted } } := by
      cases hpw : ptrEqWraps.find? (·.fid == g) with
      | none =>
        simp only [hpw, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htf
        exact htf.2.symm
      | some w =>
        simp only [hpw] at htf
        by_cases hlenW : (((List.range gd.params.length).map fun i => localName (s2.base.nextLocal + i)).length == w.prefixLen + 2) = true
        · simp only [hlenW, ↓reduceIte] at htf
          cases hdp : ((List.range gd.params.length).map fun i => localName (s2.base.nextLocal + i)).drop w.prefixLen with
          | nil =>
            simp only [hdp, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htf
            exact htf.2.symm
          | cons p0 rest =>
            cases rest with
            | nil =>
              simp only [hdp, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htf
              exact htf.2.symm
            | cons p1 rest2 =>
              cases rest2 with
              | nil =>
                simp only [hdp, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htf
                exact htf.2.symm
              | cons _ _ =>
                simp only [hdp, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htf
                exact htf.2.symm
        · simp only [hlenW, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htf
          exact htf.2.symm
    have hd1 : DemandLe s2.base.demand stB.base.demand := by rw [hs8Eq]; exact hleCode.base.demand
    have hf1 : BFlagsLe s2 stB := by
      rw [hs8Eq]
      exact (BFlagsLe.withBase s2 _).trans (hleCode.flags.trans (BFlagsLe.withBase s6 _))
    exact ⟨hd1.trans hleFinal.base.demand, hf1.trans hleFinal.flags⟩
  have hs1ToFinal : DemandLe s1.base.demand bps.stFinal.base.demand ∧ BFlagsLe s1 bps.stFinal :=
    ⟨hle2.base.demand.trans hs2ToFinal.1, hle2.flags.trans hs2ToFinal.2⟩
  refine ⟨fun hbnF => ⟨fun p hp hbig => ?_, fun hbig => ?_⟩, fun p hp hobj => ?_, fun hobj => ?_⟩
  · have hmem : varBigRep P cert plan g p ∈ (gd.params.map (·.1)).map fun q => cx.varRep g q :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    exact absurd (hs1ToFinal.2.needBigNat (hPbn _ hmem hbig)) (by rw [hbnF]; decide)
  · exact absurd (hs2ToFinal.2.needBigNat (hRbn hbig)) (by rw [hbnF]; decide)
  · have hmem : varBigRep P cert plan g p ∈ (gd.params.map (·.1)).map fun q => cx.varRep g q :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    exact hs1ToFinal.1.needObj (hPobj _ hmem hobj)
  · exact hs2ToFinal.1.needObj (hRobj hobj)


end Internal

/-- Clock-indexed forward-simulation invariant for `BigNatLower.tCodeBigE` at FIR clock `k`, for
code that is narrow-free (`codeNarrowFree`: no branch narrowing after a `Nat` bound test), as the
gate `noNatBoundNarrowing` guarantees for every function body. -/
def BCodeFwdAt (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan)
    (enums : String → Option Aiur.EnumDecl) (world : World F)
    (bps : BigFwdProgramState P cert sched lp plan) (k : Nat) : Prop :=
  let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  ∀ (fid : FunId) (retR : BigRep) (vm : BVarMap) (jenv : List BJEntry)
    (jps : List (JoinId × List Var)) (nz : List Var) (offs : OffMap) (loaded : LoadedMap)
    (c : Code) (st st' : BState) (e : Lower.Expr)
    (ρ : Env) (J : List Fir.JEntry) (locals : Environment F Nat) (h : Heap F) (v : Fir.Val),
    retR = retBigRep P cert plan fid →
    (bigFast P cert).repOf (cert.fn fid).ret = repOf P cert (scanFeatures P) (cert.fn fid).ret →
    isBigCoreRep retR = true →
    (bps.stFinal.needBigNat = false → retR ≠ .bigNat) →
    CodeOk P cert (cert.fn fid) c →
    TypedBackward.codeNarrowFree P cert (cert.fn fid) c = true →
    TypedBackward.codeParamsNodup c = true →
    codeBigOk P cert (scanFeatures P) (bigFast P cert) (cert.fn fid) c = true →
    codeNoRawNatSucc P c = true →
    codeNoShadowJp (jenv.map (·.id)) c = true →
    bigOverflowFreeCode cx fid retR jps c = true →
    bigNoNarrowCode cx fid retR jps c = true →
    (∀ d, codeUsesObjToData cx fid retR jps d c = true → usesObjToData P cert plan d = true) →
    BVarMapBigCore vm →
    BVarMapDom vm ρ →
    BVarMapMatches cx fid vm →
    (bps.stFinal.needBigNat = false → ∀ p ∈ vm, p.2.2 ≠ .bigNat) →
    (∀ p ∈ vm, ∀ d, p.2.2 = .base (.data d) → (bigFast P cert).validDataArr.getD d false = true) →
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
    BEnvRel P cert plan (bigFast P cert) h vm ρ locals →
    BScopeValsOk P cert enums vm jenv locals →
    BScopeCovered sched.filterJpCaptures vm jenv locals c →
    BJEnvFwdRel P cert sched lp plan enums world bps k fid retR h jenv J locals →
    NzRel ρ nz →
    OffsFwdRel ρ locals offs →
    BLoadedRel P cert plan (bigFast P cert) h ρ vm locals loaded →
    (bps.stFinal.needBigNat = false → NoObjBNEnv h locals) →
    Fir.eval P k ρ J c = .ok v →
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' retR v w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
      NoRawNatSuccVal P v


end


namespace Internal

/-- Contract of `eval_tPrimBigE_complete`, enabling `SimRhs` to compile in parallel with `SimBasePrim` and `SimPrim`. -/
def TPrimBigEContract : Prop :=
  ∀ {F : Type} [Field F] [DecidableEq F], FieldCompatible64 F →
    ∀ {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
      {lp : LoweredProgram} {plan : BigNatPlan}
      {enums : String → Option Aiur.EnumDecl} {world : World F},
    BigNatForwardWorld P cert sched lp plan enums world →
    ∀ (bps : BigFwdProgramState P cert sched lp plan),
    fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true →
    ∀ {f : FunId} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
      {h : Heap F} {op : Prim} {as : List Arg} {target : BigRep} {v : Fir.Val}
      {e : Lower.Expr} {st st' : BState},
    TypedForward.NamesBelow (vm.map fun p => p.2.1) st.base.nextLocal →
    BEnvRel P cert plan (bigFast P cert) h vm ρ locals →
    BArgsCovered vm locals as →
    BVarMapBigCore vm →
    BVarMapDom vm ρ →
    BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f vm →
    isBigCoreRep target = true →
    bigAllowedPrim op = true →
    tPrimBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm op as target st = .ok (e, st') →
    BStateLe st' bps.stFinal →
    Fir.evalRhs P ρ (.prim op as) = .ok v →
    bigOverflowFreePrim { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f op as target = true →
    bigNoNarrowPrim { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } f op as target = true →
    (bps.stFinal.needBigNat = false → NoObjBNEnv h locals) →
    BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target v →
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' target v w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true)

/-- Contract of `eval_tRhsBigE_complete`, enabling `SimCode` to compile in parallel with `SimRhs`. -/
def TRhsBigEContract : Prop :=
  ∀ {F : Type} [Field F] [DecidableEq F], FieldCompatible64 F →
    ∀ {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
      {lp : LoweredProgram} {plan : BigNatPlan}
      {enums : String → Option Aiur.EnumDecl} {world : World F},
    BigNatForwardWorld P cert sched lp plan enums world →
    ∀ (bps : BigFwdProgramState P cert sched lp plan),
    BigNatForwardDom P cert plan →
    ∀ {k : Nat}, BFunFwdAt P cert sched lp plan world bps k →
    ∀ {fid : FunId} {y : Var} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
      {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
      {h : Heap F} {r : Rhs} {v : Fir.Val}
      {e : Lower.Expr} {xOff? : Option (String × Nat)} {st st' : BState},
    bigAllowedRhs P (bigFast P cert) r = true →
    (match r with | .ctor c _ => P.known.natSucc != some c.key | _ => true) = true →
    (bigFast P cert).repOf ((cert.fn fid).var y) = repOf P cert (scanFeatures P) ((cert.fn fid).var y) →
    isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn fid).var y)) = true →
    RhsOk P cert (cert.fn fid) r ((cert.fn fid).var y) →
    EnvOk cert dummyEnc (cert.fn fid) ρ →
    NoRawNatSuccEnv P ρ →
    BVarMapBigCore vm →
    BVarMapDom vm ρ →
    BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid vm →
    (bps.stFinal.needBigNat = false → ∀ p ∈ vm, p.2.2 ≠ .bigNat) →
    (∀ p ∈ vm, ∀ d, p.2.2 = .base (.data d) → (bigFast P cert).validDataArr.getD d false = true) →
    TypedForward.NamesBelow (vm.map fun p => p.2.1) st.base.nextLocal →
    BEnvRel P cert plan (bigFast P cert) h vm ρ locals →
    NzRel ρ nz →
    OffsFwdRel ρ locals offs →
    BLoadedRel P cert plan (bigFast P cert) h ρ vm locals loaded →
    BRhsCovered vm locals r →
    bigOverflowFreeCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y r .trap) = true →
    bigNoNarrowCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y r .trap) = true →
    (∀ d, codeUsesObjToData { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] d (.bind y r .trap) = true → usesObjToData P cert plan d = true) →
    (bps.stFinal.needBigNat = false → NoObjBNEnv h locals) →
    tRhsBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm nz offs loaded r (varBigRep P cert plan fid y) st = .ok ((e, xOff?), st') →
    BStateLe st' bps.stFinal →
    (((∀ g as, r ≠ .call g as) ∧ Fir.evalRhs P ρ r = .ok v) ∨
     (∃ g as argVs k', r = .call g as ∧ k' ≤ k ∧ Fir.evalArgs ρ as = some argVs ∧
        Fir.evalCall P k' g argVs = .ok v)) →
    BStateLe st st' ∧
    ValOk cert dummyEnc ((cert.fn fid).var y) v ∧
    NoRawNatSuccVal P v ∧
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' (varBigRep P cert plan fid y) v w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
      (∀ baseNm offD, xOff? = some (baseNm, offD) →
        ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
          locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F)))

/-- Contract of `eval_tCaseBigE_complete`, enabling `SimCode` to compile in parallel with `SimCase`. -/
def TCaseBigEContract : Prop :=
  ∀ {F : Type} [Field F] [DecidableEq F] {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F},
    FieldCompatible64 F →
    BigNatForwardWorld P cert sched lp plan enums world →
    ∀ (bps : BigFwdProgramState P cert sched lp plan),
    BigNatForwardDom P cert plan →
    ∀ {locals : Environment F Nat} {h : Heap F}
      {nx : String} {rx retR : BigRep}
      {altExprs : List (CtorKey × Lower.Expr)} {dExpr : Option Lower.Expr}
      {e selectedE : Lower.Expr} {st st' : BState}
      {vScrut vOut : Fir.Val} {wScrut : SourceValue F} {scrutKey : CtorKey} {scrutFs : List Fir.Val},
    isBigCoreRep rx = true →
    locals.find? (·.1 == nx) = some (nx, wScrut) →
    BigNatWholeProof.BTVRScrut P cert plan (bigFast P cert) h rx vScrut wScrut →
    vScrut.asCtor P.known = some (scrutKey, scrutFs) →
    tCaseBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      nx rx retR altExprs dExpr st = .ok (e, st') →
    BStateLe st' bps.stFinal →
    ((altExprs.find? (·.1 == scrutKey) = some (scrutKey, selectedE)) ∨
     (altExprs.find? (·.1 == scrutKey) = none ∧ dExpr = some selectedE)) →
    (∀ (extra : Environment F Nat) (h1 : Heap F),
      Heap.Extends h h1 →
      (bps.stFinal.needBigNat = false → h1 = h) →
      (∀ p ∈ extra, ∃ k, st.base.nextLocal ≤ k ∧ p.1 = localName k) →
      ∃ dBody wOut h', Heap.Extends h1 h' ∧
        EvalExprN world dBody [] (extra ++ locals) (qualifyExprF F selectedE) h1 wOut h' ∧
        BTVR P cert plan (bigFast P cert) h' retR vOut wOut ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal wOut = true)) →
    ∃ d wOut h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h wOut h' ∧
      BTVR P cert plan (bigFast P cert) h' retR vOut wOut ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal wOut = true)

end Internal


end IxCC.AiurBackend.BigNatForward
