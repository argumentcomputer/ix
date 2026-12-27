import IxCCAiur.BigNatForward.SimDomain

/-! # `BigNatForward` Forward Simulation Shard: `SimCoerce` -/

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

private theorem noObjBNHeap_bytesE_fwd {world : World F} {d : Nat}
    {locals : Environment F Nat} :
    ∀ (bs : List UInt8) (h : Heap F),
      noObjBNHeap h = true →
      ∃ w h', Heap.Extends h h' ∧
        EvalExprN world d [] locals (qualifyExprF F (bytesE bs)) h w h' ∧
        BytesRep bytesQName h' bs w ∧
        noObjBNHeap h' = true ∧ noObjBNVal w = true
  | [], h, hh => by
    have hqB : qualifyName bytesName = bytesQName := by decide
    refine ⟨.construct bytesQName "Nil" [], h, Heap.Extends.refl h, ?_, .nil, hh,
      noObjBNVal_of_nonObjCtor (Or.inr (by decide)) rfl⟩
    simpa [bytesE, Lower.bytesNilE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, instanceName,
      Instance.symbol, hqB] using
      (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
        (name := bytesQName) (typeArgs := some []) (ctor := "Nil") (before := h) .nil)
  | b :: rest, h, hh => by
    have hqB : qualifyName bytesName = bytesQName := by decide
    obtain ⟨wr, h1, ext1, evR, repR, hh1, hwr⟩ := noObjBNHeap_bytesE_fwd rest h hh
    have hhh2 : noObjBNHeap (h1 ++ [wr]) = true := noObjBNHeap_snoc' hh1 hwr
    have hval : noObjBNVal (.construct bytesQName "Cons" [.field (b.toNat : F), .ptr (.enum bytesQName) h1.length]) = true :=
      noObjBNVal_of_nonObjCtor (Or.inr (by decide)) (by simp [noObjBNVals, noObjBNVal])
    have evTail0 : EvalExprN world d [] locals (.store (qualifyExprF F (bytesE rest))) h
        (.ptr wr.type h1.length) (h1 ++ [wr]) := .store evR
    rw [repR.type_eq] at evTail0
    refine ⟨_, h1 ++ [wr], ext1.trans ⟨[wr], rfl⟩, ?_,
      .cons (by simp) (repR.extend ⟨[wr], rfl⟩), hhh2, hval⟩
    have evCons : EvalExprN world d [] locals
        (.construct bytesQName (some []) "Cons" [.literal (b.toNat : F), .store (qualifyExprF F (bytesE rest))])
        h (.construct bytesQName "Cons" [.field (b.toNat : F), .ptr (.enum bytesQName) h1.length])
        (h1 ++ [wr]) :=
      .construct (.cons .literal (.cons evTail0 .nil))
    simpa [bytesE, Lower.bytesConsE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, instanceName,
      Instance.symbol, hqB] using evCons


omit [Field F] in
/-- Generic `selectArm` lemma for constructor-dispatched match arms (`enumToObj`, `objToEnum`,
`bigDataToObj`, `bigObjToData`, and `tCaseBigE`). -/
private theorem selectArm_ctor_list_fwd {world : World F} {h : Heap F}
    {enumNm targetCtor : String} {ws : List (SourceValue F)}
    {bnds : List (String × SourceValue F)} {targetBody : Aiur.Generic.Expr F}
    (arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F))
    (hUnique : ∀ p b, (p, b) ∈ arms →
      ∃ ctor ps, p = .construct (.named enumNm []) ctor ps ∧
        (ctor = targetCtor → world.matchPattern [] h p (.construct enumNm targetCtor ws) = .ok (some bnds) ∧
          b = targetBody))
    (hHit : ∃ p, (p, targetBody) ∈ arms ∧
      ∃ ps, p = .construct (.named enumNm []) targetCtor ps) :
    SourceSemantics.selectArm world [] h (.construct enumNm targetCtor ws) arms =
      .ok (some (bnds, targetBody)) := by
  induction arms with
  | nil => obtain ⟨_, hm, _⟩ := hHit; cases hm
  | cons arm tl ih =>
    rcases arm with ⟨p, b⟩
    obtain ⟨ctor, ps, rfl, hmatch⟩ := hUnique p b List.mem_cons_self
    by_cases hc : ctor = targetCtor
    · subst hc
      obtain ⟨hm, rfl⟩ := hmatch rfl
      simp only [SourceSemantics.selectArm, bind, Except.bind, hm, pure, Except.pure]
    · have hne' : (targetCtor != ctor) = true := bne_iff_ne.mpr (Ne.symm hc)
      have hnone : world.matchPattern [] h (.construct (.named enumNm []) ctor ps)
          (.construct enumNm targetCtor ws) = .ok none := by
        simp only [World.matchPattern]; rw [matchPatternWith]
        simp [constructorName, hne', pure, Except.pure]
      simp only [SourceSemantics.selectArm, bind, Except.bind, hnone]
      apply ih (fun p' b' hm' => hUnique p' b' (List.mem_cons_of_mem _ hm'))
      obtain ⟨p0, hp0, ps0, rfl⟩ := hHit
      rcases List.mem_cons.mp hp0 with heq | htl
      · cases heq; exact absurd rfl hc
      · exact ⟨_, htl, ps0, rfl⟩


private theorem mem_zipIdx_getElem? {α : Type} {xs : List α} {a : α} {i : Nat}
    (h : (a, i) ∈ xs.zipIdx) : xs[i]? = some a := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_zipIdx] at hj
  cases hg : xs[j]? with
  | none => simp [hg] at hj
  | some x =>
    simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    simpa using hg


omit [DecidableEq F] in
private theorem map_qualifyPatF_bind (xs : List String) :
    (xs.map Aiur.Generic.Pattern.bind).map (qualifyPatF F) = xs.map Aiur.Generic.Pattern.bind := by
  induction xs with
  | nil => rfl
  | cons x tl ih => simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, ih]


/-- Helper: `enum → obj` match expression forward evaluation (preserving `noObjBNVal`). -/
private theorem eval_enumToObj_fwd {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} {d : Nat} {locals : Environment F Nat} {h h1 : Heap F}
    {ind : Src.CId} {ks : List CtorKey} {c : CtorInfo} {idx : Nat} {entry : Lam.CtorInfo}
    {e : Lower.Expr} {arms : List (Lower.Pat × Lower.Expr)} {st0 st1 : TState}
    (hkeys : (P.ctors.map (·.key)).Nodup)
    (henum : cert.enum? ind = some ks) (hmem : c.key ∈ ks)
    (atIdx : P.ctors[idx]? = some entry) (keyEq : entry.key = c.key) (har : entry.arity = 0)
    (harms : ks.mapM (m := TLowerM) (fun k => do
      let some (i, en) := (TCx.mk P cert (scanFeatures P) sched).ctorEntry? k |
        StateT.lift (Except.error "coerce enum: missing ctor")
      let nm := ctorNameOf i en.key
      pure ((.construct (.named (enumName ind) []) nm [], mk nm []))) st0 = .ok (arms, st1))
    (evE : EvalExprN world d [] locals (qualifyExprF F e) h
      (.construct (enumQName ind) (ctorNameOf idx c.key) []) h1) :
    EvalExprN world d [] locals (qualifyExprF F (matchE e arms)) h
      (.construct objQName (ctorNameOf idx c.key) []) h1 := by
  have hArmsInv : ∀ (xs : List CtorKey) (s0 s1 : TState) (as : List (Lower.Pat × Lower.Expr)),
      xs.mapM (m := TLowerM) (fun k => do
        let some (i, en) := (TCx.mk P cert (scanFeatures P) sched).ctorEntry? k |
          StateT.lift (Except.error "coerce enum: missing ctor")
        let nm := ctorNameOf i en.key
        pure ((.construct (.named (enumName ind) []) nm [], mk nm []))) s0 = .ok (as, s1) →
      (∀ p b, (p, b) ∈ as → ∃ k ∈ xs, ∃ i en, P.ctors[i]? = some en ∧ en.key = k ∧
        p = .construct (.named (enumName ind) []) (ctorNameOf i en.key) [] ∧
        b = mk (ctorNameOf i en.key) []) ∧
      (∀ k ∈ xs, ∀ i en, P.ctors[i]? = some en → en.key = k →
        (.construct (.named (enumName ind) []) (ctorNameOf i en.key) [], mk (ctorNameOf i en.key) []) ∈ as) := by
    intro xs
    induction xs with
    | nil =>
      intro s0 s1 as hm
      simp only [List.mapM, List.mapM.loop, List.reverse_nil, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, _⟩ := hm; exact ⟨(fun _ _ h0 => nomatch h0), (fun _ h0 => nomatch h0)⟩
    | cons k tl ih =>
      intro s0 s1 as hm
      rw [List.mapM_cons] at hm
      obtain ⟨a0, sa, h1, hm⟩ := TypedForward.tBind_ok_inv hm
      obtain ⟨atl, sb, h2, hm⟩ := TypedForward.tBind_ok_inv hm
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, _⟩ := hm
      cases hce : (TCx.mk P cert (scanFeatures P) sched).ctorEntry? k with
      | none => simp [hce, StateT.lift] at h1
      | some ie =>
        rcases ie with ⟨i0, en0⟩
        simp only [hce, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, _⟩ := h1
        obtain ⟨hi0, hk0⟩ := Lower.ctorEntry?_sound (by simpa [TCx.ctorEntry?] using hce)
        obtain ⟨ih1, ih2⟩ := ih sa sb atl h2
        refine ⟨fun p b hp => ?_, fun k' hk' i' en' hi' hke' => ?_⟩
        · rcases List.mem_cons.mp hp with heq | htl
          · cases heq; exact ⟨k, List.mem_cons_self, i0, en0, hi0, hk0, rfl, rfl⟩
          · obtain ⟨k', hk', rest⟩ := ih1 p b htl; exact ⟨k', List.mem_cons_of_mem _ hk', rest⟩
        · rcases List.mem_cons.mp hk' with hkk | htl
          · subst hkk
            have hce' : Lower.ctorEntry? P k' = some (i', en') := hke' ▸ Lower.ctorEntry?_complete hkeys hi'
            have hce0 : Lower.ctorEntry? P k' = some (i0, en0) := by simpa [TCx.ctorEntry?] using hce
            rw [hce0] at hce'; cases hce'; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih2 k' htl i' en' hi' hke')
  obtain ⟨hAll, hHit⟩ := hArmsInv ks st0 st1 arms harms
  have htarget := hHit c.key hmem idx entry atIdx keyEq
  have _ := henum; have _ := har
  simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
  refine .matchValue (bindings := []) (body := qualifyExprF F (mk (ctorNameOf idx c.key) []))
    (by simpa [qualifyExprF] using evE)
    (by
      rw [TypedForward.map_qualifyArmsF_fwd]
      apply selectArm_ctor_list_fwd
      · intro p b hpb
        obtain ⟨⟨p0, b0⟩, hm0, hEq⟩ := List.mem_map.mp hpb
        cases hEq
        obtain ⟨k', _, i', en', hi', hk', rfl, rfl⟩ := hAll p0 b0 hm0
        refine ⟨ctorNameOf i' en'.key, [], ?_, fun hnm => ?_⟩
        · simp [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, enumQName, qualifyName_enumName]
        · refine ⟨?_, ?_⟩
          · have hmp := matchPattern_ctor_binds (world := world) (h := h1)
              (e := enumQName ind) (c := ctorNameOf idx c.key) [] [] rfl
            simpa [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, enumQName, qualifyName_enumName, hnm] using hmp
          · simp [mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hnm, qualifyName_obj]
      · refine ⟨qualifyPatF F (.construct (.named (enumName ind) []) (ctorNameOf idx c.key) []),
          List.mem_map.mpr ⟨_, htarget, by simp [keyEq]⟩, [], ?_⟩
        simp [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, enumQName, qualifyName_enumName])
    (by
      simpa [mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj, instanceName, Instance.symbol] using
        (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
          (name := objQName) (typeArgs := some []) (ctor := ctorNameOf idx c.key) (before := h1) .nil))


/-- Helper: `obj → enum` match expression forward evaluation. -/
private theorem eval_objToEnum_fwd {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} {d : Nat} {locals : Environment F Nat} {h h1 : Heap F}
    {ind : Src.CId} {ks : List CtorKey} {c : CtorInfo} {idx : Nat} {entry : Lam.CtorInfo}
    {e : Lower.Expr} {arms : List (Lower.Pat × Lower.Expr)} {st0 st1 : TState}
    (hkeys : (P.ctors.map (·.key)).Nodup)
    (hmem : c.key ∈ ks) (atIdx : P.ctors[idx]? = some entry) (keyEq : entry.key = c.key)
    (harms : ks.mapM (m := TLowerM) (fun k => do
      let some (i, en) := (TCx.mk P cert (scanFeatures P) sched).ctorEntry? k |
        StateT.lift (Except.error "coerce obj→enum: missing ctor")
      let nm := ctorNameOf i en.key
      pure ((pC nm [], .construct (enumName ind) (some []) nm []))) st0 = .ok (arms, st1))
    (evE : EvalExprN world d [] locals (qualifyExprF F e) h
      (.construct objQName (ctorNameOf idx c.key) []) h1) :
    EvalExprN world d [] locals (qualifyExprF F (matchE e arms)) h
      (.construct (enumQName ind) (ctorNameOf idx c.key) []) h1 := by
  have hArmsInv : ∀ (xs : List CtorKey) (s0 s1 : TState) (as : List (Lower.Pat × Lower.Expr)),
      xs.mapM (m := TLowerM) (fun k => do
        let some (i, en) := (TCx.mk P cert (scanFeatures P) sched).ctorEntry? k |
          StateT.lift (Except.error "coerce obj→enum: missing ctor")
        let nm := ctorNameOf i en.key
        pure ((pC nm [], .construct (enumName ind) (some []) nm []))) s0 = .ok (as, s1) →
      (∀ p b, (p, b) ∈ as → ∃ k ∈ xs, ∃ i en, P.ctors[i]? = some en ∧ en.key = k ∧
        p = pC (ctorNameOf i en.key) [] ∧
        b = .construct (enumName ind) (some []) (ctorNameOf i en.key) []) ∧
      (∀ k ∈ xs, ∀ i en, P.ctors[i]? = some en → en.key = k →
        (pC (ctorNameOf i en.key) [], .construct (enumName ind) (some []) (ctorNameOf i en.key) []) ∈ as) := by
    intro xs
    induction xs with
    | nil =>
      intro s0 s1 as hm
      simp only [List.mapM, List.mapM.loop, List.reverse_nil, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, _⟩ := hm; exact ⟨(fun _ _ h0 => nomatch h0), (fun _ h0 => nomatch h0)⟩
    | cons k tl ih =>
      intro s0 s1 as hm
      rw [List.mapM_cons] at hm
      obtain ⟨a0, sa, h1, hm⟩ := TypedForward.tBind_ok_inv hm
      obtain ⟨atl, sb, h2, hm⟩ := TypedForward.tBind_ok_inv hm
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, _⟩ := hm
      cases hce : (TCx.mk P cert (scanFeatures P) sched).ctorEntry? k with
      | none => simp [hce, StateT.lift] at h1
      | some ie =>
        rcases ie with ⟨i0, en0⟩
        simp only [hce, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, _⟩ := h1
        obtain ⟨hi0, hk0⟩ := Lower.ctorEntry?_sound (by simpa [TCx.ctorEntry?] using hce)
        obtain ⟨ih1, ih2⟩ := ih sa sb atl h2
        refine ⟨fun p b hp => ?_, fun k' hk' i' en' hi' hke' => ?_⟩
        · rcases List.mem_cons.mp hp with heq | htl
          · cases heq; exact ⟨k, List.mem_cons_self, i0, en0, hi0, hk0, rfl, rfl⟩
          · obtain ⟨k', hk', rest⟩ := ih1 p b htl; exact ⟨k', List.mem_cons_of_mem _ hk', rest⟩
        · rcases List.mem_cons.mp hk' with hkk | htl
          · subst hkk
            have hce' : Lower.ctorEntry? P k' = some (i', en') := hke' ▸ Lower.ctorEntry?_complete hkeys hi'
            have hce0 : Lower.ctorEntry? P k' = some (i0, en0) := by simpa [TCx.ctorEntry?] using hce
            rw [hce0] at hce'; cases hce'; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih2 k' htl i' en' hi' hke')
  obtain ⟨hAll, hHit⟩ := hArmsInv ks st0 st1 arms harms
  have htarget := hHit c.key hmem idx entry atIdx keyEq
  simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
  refine .matchValue (bindings := []) (body := qualifyExprF F (.construct (enumName ind) (some []) (ctorNameOf idx c.key) []))
    (by simpa [qualifyExprF] using evE)
    (by
      rw [TypedForward.map_qualifyArmsF_fwd]
      apply selectArm_ctor_list_fwd
      · intro p b hpb
        obtain ⟨⟨p0, b0⟩, hm0, hEq⟩ := List.mem_map.mp hpb
        cases hEq
        obtain ⟨k', _, i', en', _, _, rfl, rfl⟩ := hAll p0 b0 hm0
        refine ⟨ctorNameOf i' en'.key, [], ?_, fun hnm => ?_⟩
        · simp [pC, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj]
        · refine ⟨?_, ?_⟩
          · have hmp := matchPattern_ctor_binds (world := world) (h := h1)
              (e := objQName) (c := ctorNameOf idx c.key) [] [] rfl
            simpa [pC, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj, hnm] using hmp
          · simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hnm, enumQName, qualifyName_enumName]
      · refine ⟨qualifyPatF F (pC (ctorNameOf idx c.key) []),
          List.mem_map.mpr ⟨_, htarget, by simp [keyEq]⟩, [], ?_⟩
        simp [pC, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj])
    (by
      simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, enumQName, qualifyName_enumName,
        instanceName, Instance.symbol] using
        (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
          (name := enumQName ind) (typeArgs := some []) (ctor := ctorNameOf idx c.key) (before := h1) .nil))


/-- Zero-vacuity forward simulation of `bigDataToObjFn` when `bps.stFinal.needBigNat = false`
(all data fields are `isNatCoreRep`, no `Obj::BN` ever appears, and `noObjBNHeap`/`noObjBNVal`
are preserved). -/
private theorem evalFnN_bigDataToObj_noBN_fwd
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hobj : lp.demand.needObj = true)
    (hdc : lp.demand.needDataCoerce = true)
    (hnoBN : bps.stFinal.needBigNat = false) :
    ∀ (m : Nat) (d : Nat) (v : Fir.Val) (w : SourceValue F) (h : Heap F),
      TypedForward.valDepth v ≤ m →
      (bigFast P cert).validDataArr.getD d false = true →
      noObjBNHeap h = true → noObjBNVal w = true →
      BTVR P cert plan (bigFast P cert) h (.base (.data d)) v w →
      ∃ depth w' h', Heap.Extends h h' ∧
        EvalFnN world depth (qualified (dataToObjFnName d)) [w] h w' h' ∧
        BVR P objQName bytesQName h' v w' ∧
        noObjBNHeap h' = true ∧ noObjBNVal w' = true := by
  intro m
  induction m with
  | zero => intro d v _ _ hm; cases v <;> simp [TypedForward.valDepth] at hm
  | succ m ih =>
    intro d v w h hm hval hh hw hbtvr
    let feat := scanFeatures P
    let fast := bigFast P cert
    let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    have hdcF : bps.stFinal.base.demand.needDataCoerce = true := bps.hDemand ▸ hdc
    have hNode :
        ∃ D ci c fl idx entry fs ws wnode,
          cert.data? d = some D ∧ D.ctors[ci]? = some (c.key, fl) ∧
          P.ctors[idx]? = some entry ∧ entry.key = c.key ∧
          fs.length = entry.arity ∧ fl.length = entry.arity ∧
          v = .ctor c fs ∧ wnode = .construct (dataQName d) (ctorNameOf idx c.key) ws ∧
          BTVRDataFields P cert plan fast h d ci 0 fl fs ws ∧
          noObjBNVals ws = true ∧
          ∀ depth, EvalExprN world depth [] [("x", w)]
            (qualifyExprF F (if cx.isPtrData d then .load (vE "x") else vE "x")) h wnode h := by
      cases hbtvr with
      | dataVal hnp hD hct atIdx keyEq arEq flLen flds =>
        simp only [noObjBNVal, Bool.and_eq_true] at hw
        refine ⟨_, _, _, _, _, _, _, _, _, hD, hct, atIdx, keyEq, arEq, flLen, rfl, rfl, flds, hw.2, fun depth => ?_⟩
        change EvalExprN world depth [] [("x", _)]
          (qualifyExprF F (if fast.isPtrData d then .load (vE "x") else vE "x")) h _ h
        rw [hnp]; simp only [Bool.false_eq_true, ↓reduceIte, qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
        exact .var (by simp)
      | dataPtrVal hp hat hD hct atIdx keyEq arEq flLen flds =>
        rename_i addr
        have hwnb := noObjBNVal_getElem? hh hat
        simp only [noObjBNVal, Bool.and_eq_true] at hwnb
        refine ⟨_, _, _, _, _, _, _, _, _, hD, hct, atIdx, keyEq, arEq, flLen, rfl, rfl, flds, hwnb.2, fun depth => ?_⟩
        change EvalExprN world depth [] [("x", _)]
          (qualifyExprF F (if fast.isPtrData d then .load (vE "x") else vE "x")) h _ h
        rw [hp]; simp only [↓reduceIte, qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
        exact .load (value := .ptr (.enum (dataQName d)) addr) (.var (by simp)) (by simp [loadValue, hat])
    obtain ⟨D, ci, c, fl, idx, entry, fs, ws, wnode, hD, hci, atIdx, keyEq, arEq, flLen,
      rfl, rfl, flds, hwsNB, evScrut⟩ := hNode
    have hct : (c.key, fl) ∈ D.ctors := List.mem_of_getElem? hci
    have hwfW : Generic.wellFormed enums w = true :=
      BTVR.wellFormed_safe fw.enumsOk hbtvr (bigRepDemandOk_of_needObj hobj (.base (.data d))) (Or.inr (Or.inr hw))
    have hprep := bps.providesBigDataToObj fw hdcF hD hval [w]
      (by simp [BTVR.type_eq hbtvr]) (by simp [hwfW])
    simp only [List.map, List.zip, List.zipWith] at hprep
    have hce : cx.fast.ctorEntry? P c.key = some (idx, entry) := by
      rw [(fastRepEnvOk_dataField hfok hD hct).1, ← keyEq]
      exact Lower.ctorEntry?_complete bps.keysNd atIdx
    have hwsLen : ws.length = fl.length := by
      have hl := congrArg List.length (BTVRDataFields.types_eq flds); simpa using hl
    let fvars := (List.range fl.length).map localName
    let bodyLoc : Environment F Nat := fvars.zip ws ++ [("x", w)]
    have hdepFs : ∀ u ∈ fs, TypedForward.valDepth u ≤ m := fun u hu => by
      have hlt := TypedForward.valDepth_lt_ctor (c := c) hu; omega
    have hEvalFields :
        ∀ (k : Nat) (fl' : List Shape) (fs' : List Fir.Val) (ws' : List (SourceValue F)) (h0 : Heap F),
          fl.drop k = fl' → k + fl'.length = fl.length →
          (∀ j < fl'.length, ws[k + j]? = ws'[j]?) →
          (∀ u ∈ fs', TypedForward.valDepth u ≤ m) →
          noObjBNHeap h0 = true → noObjBNVals ws' = true →
          BTVRDataFields P cert plan fast h0 d ci k fl' fs' ws' →
          ∃ depth ps h', Heap.Extends h0 h' ∧
            EvalArgsN world depth [] bodyLoc
              ((((fl'.zip ((List.range fl'.length).map fun j => localName (k + j))).zipIdx k).map
                fun ((sh, fv), fi) =>
                  let fr := cx.dataFieldRep d ci fi sh
                  let raw := if cx.dataFieldNeedsPtr d fr then .load (vE fv) else vE fv
                  Aiur.Generic.Expr.store (bigDataToObjFieldExpr cx false fr raw)).map (qualifyExprF F))
              h0 ps h' ∧
            BVRs P objQName bytesQName h' fs' ps ∧ noObjBNHeap h' = true := by
      intro k fl'
      induction fl' generalizing k with
      | nil =>
        intro fs' ws' h0 _ _ _ _ hh0 _ hf0; cases hf0
        exact ⟨0, [], h0, Heap.Extends.refl h0, .nil, .nil, hh0⟩
      | cons sh fltl ihFl =>
        intro fs' ws' h0 hdrop hkl hwsMatch hdep' hh0 hws0 hf0
        have hkFl : fl[k]? = some sh := by
          have h0' : (fl.drop k)[0]? = some sh := by rw [hdrop]; rfl
          simpa [List.getElem?_drop] using h0'
        have hdrop' : fl.drop (k + 1) = fltl := by rw [← List.tail_drop, hdrop]; rfl
        have hRangeEq : (List.range (fltl.length + 1)).map (fun j => localName (k + j)) =
            localName k :: (List.range fltl.length).map (fun j => localName (k + 1 + j)) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1; apply List.map_congr_left; intro j _; simp [Nat.add_assoc, Nat.add_comm 1 j]
        have hfindK : ∀ w0, ws[k]? = some w0 → bodyLoc.find? (·.1 == localName k) = some (localName k, w0) := by
          intro w0 hg
          have hfv : fvars = (List.range ws.length).map localName := by rw [hwsLen]
          simpa [bodyLoc, hfv] using TypedForward.find?_zip_localName_range (rest := [("x", w)]) hg
        cases fs' with
        | nil => cases hf0
        | cons u fstl =>
          cases ws' with
          | nil => cases hf0
          | cons w0 wstl =>
            simp only [noObjBNVals, Bool.and_eq_true] at hws0
            have hwk : ws[k]? = some w0 := by simpa using hwsMatch 0 (by simp)
            have hHeadRaw :
                ∃ wraw, BTVR P cert plan fast h0 (bigDataFieldRep plan fast d ci k sh) u wraw ∧
                  noObjBNVal wraw = true ∧
                  (∀ depth, EvalExprN world depth [] bodyLoc
                    (qualifyExprF F (if cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci k sh)
                      then .load (vE (localName k)) else vE (localName k))) h0 wraw h0) ∧
                  BTVRDataFields P cert plan fast h0 d ci (k + 1) fltl fstl wstl := by
              cases hf0 with
              | consInline hnp hd tl =>
                refine ⟨w0, hd, hws0.1, fun depth => ?_, tl⟩
                change EvalExprN world depth [] bodyLoc
                  (qualifyExprF F (if bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci k sh)
                    then .load (vE (localName k)) else vE (localName k))) h0 w0 h0
                rw [hnp]; simp only [Bool.false_eq_true, ↓reduceIte, qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
                exact .var (hfindK w0 hwk)
              | consPtr hp hat hd tl =>
                rename_i addr' wraw'
                refine ⟨wraw', hd, noObjBNVal_getElem? hh0 hat, fun depth => ?_, tl⟩
                change EvalExprN world depth [] bodyLoc
                  (qualifyExprF F (if bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci k sh)
                    then .load (vE (localName k)) else vE (localName k))) h0 wraw' h0
                rw [hp]; simp only [↓reduceIte, qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
                exact .load (value := .ptr wraw'.type addr') (.var (hfindK _ hwk)) (by simp [loadValue, hat])
            obtain ⟨wraw, hbtvrU, hwrawNB, evRaw, htl0⟩ := hHeadRaw
            let fr := bigDataFieldRep plan fast d ci k sh
            let rawE : Lower.Expr :=
              if cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci k sh)
              then .load (vE (localName k)) else vE (localName k)
            have hbtvrU' : BTVR P cert plan fast h0 fr u wraw := hbtvrU
            have hHeadObj :
                ∃ dH wobj h1, Heap.Extends h0 h1 ∧
                  EvalExprN world dH [] bodyLoc
                    (qualifyExprF F (bigDataToObjFieldExpr cx false fr rawE)) h0 wobj h1 ∧
                  BVR P objQName bytesQName h1 u wobj ∧
                  noObjBNHeap h1 = true ∧ noObjBNVal wobj = true := by
              cases hfr : fr with
              | bigNat =>
                have hbig := bps.hDatasMarkFinal d D ci c.key fl k sh hD hval hci hkFl hfr
                rw [hnoBN] at hbig; cases hbig
              | base rb =>
                cases rb with
                | w32 => exact False.elim ((bigDataFieldRep_ne_w32_w64_of_fastOk hfok hD hci hkFl).2 hfr)
                | w64 => exact False.elim ((bigDataFieldRep_ne_w32_w64_of_fastOk hfok hD hci hkFl).1 hfr)
                | irr =>
                  rw [hfr] at hbtvrU'; cases hbtvrU'
                  refine ⟨0, .construct objQName "E" [], h0, Heap.Extends.refl h0, ?_, .erased, hh0,
                    noObjBNVal_of_nonObjCtor (Or.inr (by decide)) rfl⟩
                  simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, seqE, erasedE, mk,
                    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
                    qualifyName_obj]
                  exact .letValue (bindings := []) (by simpa [rawE, fr, qualifyExprF] using evRaw 0)
                    (by simp [World.matchPattern, matchPatternWith])
                    (by simpa [instanceName, Instance.symbol] using
                      (EvalExprN.construct (world := world) (d := 0) (types := []) (locals := bodyLoc)
                        (name := objQName) (typeArgs := some []) (ctor := "E") (before := h0) .nil))
                | nat b =>
                  rw [hfr] at hbtvrU'; cases hbtvrU' with
                  | nat hsm =>
                    refine ⟨0, .construct objQName "N" [.field (_ : F)], h0, Heap.Extends.refl h0, ?_,
                      .nat (lt_of_lt_of_le hsm (Nat.min_le_right _ _)), hh0,
                      noObjBNVal_of_nonObjCtor (Or.inr (by decide)) (by simp [noObjBNVals, noObjBNVal])⟩
                    simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, natE, mk,
                      qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj]
                    simpa [rawE, fr, qualifyExprF, instanceName, Instance.symbol] using
                      (EvalExprN.construct (world := world) (d := 0) (types := []) (locals := bodyLoc)
                        (name := objQName) (typeArgs := some []) (ctor := "N") (before := h0) (.cons (evRaw 0) .nil))
                | w8 =>
                  rw [hfr] at hbtvrU'; cases hbtvrU' with
                  | w8 hsm =>
                    refine ⟨0, .construct objQName "N" [.field (_ : F)], h0, Heap.Extends.refl h0, ?_,
                      .nat (lt_trans hsm (by unfold natLimit; omega)), hh0,
                      noObjBNVal_of_nonObjCtor (Or.inr (by decide)) (by simp [noObjBNVals, noObjBNVal])⟩
                    simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, natE, mk,
                      qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj]
                    simpa [rawE, fr, qualifyExprF, instanceName, Instance.symbol] using
                      (EvalExprN.construct (world := world) (d := 0) (types := []) (locals := bodyLoc)
                        (name := objQName) (typeArgs := some []) (ctor := "N") (before := h0) (.cons (evRaw 0) .nil))
                | w16 =>
                  rw [hfr] at hbtvrU'; cases hbtvrU' with
                  | w16 hsm =>
                    refine ⟨0, .construct objQName "N" [.field (_ : F)], h0, Heap.Extends.refl h0, ?_,
                      .nat (lt_trans hsm (by unfold natLimit; omega)), hh0,
                      noObjBNVal_of_nonObjCtor (Or.inr (by decide)) (by simp [noObjBNVals, noObjBNVal])⟩
                    simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, natE, mk,
                      qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj]
                    simpa [rawE, fr, qualifyExprF, instanceName, Instance.symbol] using
                      (EvalExprN.construct (world := world) (d := 0) (types := []) (locals := bodyLoc)
                        (name := objQName) (typeArgs := some []) (ctor := "N") (before := h0) (.cons (evRaw 0) .nil))
                | «enum» ind =>
                  rw [hfr] at hbtvrU'; cases hbtvrU' with
                  | enumVal henum hmemE atIdxE keyEqE harE =>
                    rename_i ksE cE idxE entryE
                    refine ⟨0, .construct objQName (ctorNameOf idxE cE.key) [], h0, Heap.Extends.refl h0, ?_,
                      .ctor atIdxE keyEqE (by simp [harE]) .nil, hh0,
                      noObjBNVal_of_nonObjCtor (Or.inr (BigNatWholeProof.ctorNameOf_ne_BN idxE cE.key)) rfl⟩
                    simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, matchE,
                      qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                    rw [henum]
                    refine .matchValue (bindings := []) (body := qualifyExprF F (mk (ctorNameOf idxE cE.key) []))
                      (by simpa [rawE, fr, qualifyExprF] using evRaw 0)
                      (by
                        rw [TypedForward.map_qualifyArmsF_fwd]
                        apply selectArm_ctor_list_fwd
                        · intro p b hpb
                          obtain ⟨⟨p0, b0⟩, hm0, hEq⟩ := List.mem_map.mp hpb; cases hEq
                          obtain ⟨k', _, hk'm⟩ := List.mem_filterMap.mp hm0
                          cases hce' : cx.base.ctorEntry? k' with
                          | none => simp [hce'] at hk'm
                          | some ie =>
                            rcases ie with ⟨i', en'⟩
                            simp only [hce', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'm
                            obtain ⟨rfl, rfl⟩ := hk'm
                            refine ⟨ctorNameOf i' en'.key, [], ?_, fun hnm => ?_⟩
                            · simp [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, enumQName, qualifyName_enumName]
                            · refine ⟨?_, ?_⟩
                              · have hmp := matchPattern_ctor_binds (world := world) (h := h0)
                                  (e := enumQName ind) (c := ctorNameOf idxE cE.key) [] [] rfl
                                simpa [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, enumQName, qualifyName_enumName, hnm] using hmp
                              · simp [mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hnm, qualifyName_obj]
                        · have hceE : cx.base.ctorEntry? cE.key = some (idxE, entryE) :=
                            keyEqE ▸ Lower.ctorEntry?_complete bps.keysNd atIdxE
                          refine ⟨qualifyPatF F (.construct (.named (enumName ind) []) (ctorNameOf idxE cE.key) []),
                            List.mem_map.mpr ⟨(.construct (.named (enumName ind) []) (ctorNameOf idxE entryE.key) [], mk (ctorNameOf idxE entryE.key) []),
                              List.mem_filterMap.mpr ⟨cE.key, hmemE, by simp [hceE]⟩, by simp [keyEqE]⟩, [], ?_⟩
                          simp [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, enumQName, qualifyName_enumName])
                      (by
                        simpa [mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj, instanceName, Instance.symbol] using
                          (EvalExprN.construct (world := world) (d := 0) (types := []) (locals := bodyLoc)
                            (name := objQName) (typeArgs := some []) (ctor := ctorNameOf idxE cE.key) (before := h0) .nil))
                | data d2 =>
                  rw [hfr] at hbtvrU'
                  have hvd2 : fast.validDataArr.getD d2 false = true := by
                    obtain ⟨hrepSh, _⟩ := (fastRepEnvOk_dataField hfok hD hct).2 sh (List.mem_of_getElem? hkFl)
                    have hr2 : repOf P cert feat sh = .data d2 := by
                      unfold fr bigDataFieldRep at hfr; rw [hrepSh] at hfr
                      cases hrr : repOf P cert feat sh <;> rw [hrr] at hfr <;> simp at hfr
                      · split at hfr <;> cases hfr
                      · cases hfr; rfl
                    exact (fastRepEnvOk_validData hfok d2).trans (TypedForward.repOf_eq_data_valid_fwd hr2)
                  obtain ⟨dSub, wobj, h1, ext01, hfnSub, hbvrSub, hh1, hwobjNB⟩ :=
                    ih d2 u wraw h0 (hdep' u List.mem_cons_self) hvd2 hh0 hwrawNB hbtvrU'
                  refine ⟨dSub + 1, wobj, h1, ext01, ?_, hbvrSub, hh1, hwobjNB⟩
                  simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, callE, qualifyExprF,
                    qualifyExpr, TypedGadgets.qualifyName_dataToObjFnName, Aiur.Generic.Expr.map, List.map]
                  exact mkF_call' hfnSub (.cons (evRaw (dSub + 1)) .nil) (Nat.lt_succ_self _)
                | obj =>
                  rw [hfr] at hbtvrU'; cases hbtvrU' with
                  | obj hbvrU =>
                    exact ⟨0, wraw, h0, Heap.Extends.refl h0, by simpa [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr] using evRaw 0,
                      hbvrU, hh0, hwrawNB⟩
            obtain ⟨dH, wobj, h1, ext01, evObj, hbvrH, hh1, hwobjNB⟩ := hHeadObj
            have ext12 : Heap.Extends h1 (h1 ++ [wobj]) := ⟨[wobj], rfl⟩
            have hh2 : noObjBNHeap (h1 ++ [wobj]) = true := noObjBNHeap_snoc' hh1 hwobjNB
            obtain ⟨dT, pstl, h2, ext23, evTl, hbvrsTl, hh3⟩ :=
              ihFl (k + 1) fstl wstl (h1 ++ [wobj]) hdrop' (by simp at hkl; omega)
                (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hwsMatch (j + 1) (by simp; omega))
                (fun u' hu' => hdep' u' (List.mem_cons_of_mem _ hu')) hh2 hws0.2 (htl0.extend (ext01.trans ext12))
            have hat2 : h2[h1.length]? = some wobj := by
              obtain ⟨suf, rfl⟩ := ext23; simp
            refine ⟨max dH dT, .ptr (.enum objQName) h1.length :: pstl, h2,
              ext01.trans (ext12.trans ext23), ?_,
              .cons hat2 (hbvrH.extend (ext12.trans ext23)) hbvrsTl, hh3⟩
            rw [List.length_cons, hRangeEq, List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.map_cons]
            have evSt0 : EvalExprN world (max dH dT) [] bodyLoc
                (.store (qualifyExprF F (bigDataToObjFieldExpr cx false fr rawE)))
                h0 (.ptr wobj.type h1.length) (h1 ++ [wobj]) :=
              .store (evObj.mono (Nat.le_max_left _ _))
            rw [hbvrH.type_eq] at evSt0
            refine .cons ?_ (evTl.mono (Nat.le_max_right _ _))
            dsimp only
            have hfrEq : fr = cx.dataFieldRep d ci k sh := rfl
            have hrawEq : rawE = (if cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci k sh) = true
                then .load (vE (localName k)) else vE (localName k)) := rfl
            simpa only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hfrEq, hrawEq] using evSt0
    obtain ⟨dFs, ps, h1, ext01, evFs, hbvrs, hh1⟩ :=
      hEvalFields 0 fl fs ws h (by simp) (by simp) (fun j _ => by simp) hdepFs hh hwsNB flds
    have hObjNB : noObjBNVal (.construct objQName (ctorNameOf idx c.key) ps) = true :=
      noObjBNVal_of_nonObjCtor (Or.inr (BigNatWholeProof.ctorNameOf_ne_BN idx c.key)) (noObjBNVals_of_bvrs hbvrs)
    refine ⟨dFs + 1, .construct objQName (ctorNameOf idx c.key) ps, h1, ext01, ?_,
      .ctor atIdx keyEq arEq hbvrs, hh1, hObjNB⟩
    apply EvalFnN.intro hprep
    rw [hnoBN]
    simp only [bigDataToObjFn, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    let armBodyExpr : Lower.Expr := mk (ctorNameOf idx entry.key)
      (((fl.zip fvars).zipIdx 0).map fun ((sh, fv), fi) =>
        let fr := cx.dataFieldRep d ci fi sh
        let raw := if cx.dataFieldNeedsPtr d fr then .load (vE fv) else vE fv
        .store (bigDataToObjFieldExpr cx false fr raw))
    refine .matchValue (bindings := fvars.zip ws) (body := qualifyExprF F armBodyExpr)
      (by simpa [cx, fast, feat, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evScrut (dFs + 1))
      (by
        rw [TypedForward.map_qualifyArmsF_fwd]
        apply selectArm_ctor_list_fwd
        · intro p b hpb
          obtain ⟨⟨p0, b0⟩, hm0, hEq⟩ := List.mem_map.mp hpb; cases hEq
          obtain ⟨⟨⟨k', fl'⟩, ci'⟩, hmem', hk'm⟩ := List.mem_filterMap.mp hm0
          cases hce' : (bigFast P cert).ctorEntry? P k' with
          | none => simp [hce'] at hk'm
          | some ie =>
            rcases ie with ⟨i', en'⟩
            simp only [hce', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'm
            obtain ⟨rfl, rfl⟩ := hk'm
            have hciAt' : D.ctors[ci']? = some (k', fl') := mem_zipIdx_getElem? hmem'
            have hmemD' : (k', fl') ∈ D.ctors := List.mem_of_getElem? hciAt'
            have hceBase' : Lower.ctorEntry? P k' = some (i', en') := by
              rw [← (fastRepEnvOk_dataField hfok hD hmemD').1]; exact hce'
            have ⟨hi', hke'⟩ := Lower.ctorEntry?_sound hceBase'
            refine ⟨ctorNameOf i' en'.key, ((List.range fl'.length).map localName).map .bind, ?_, fun hnm => ?_⟩
            · simp [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, qualifyName_dataName, List.map_map]
            · have hnmEq : ctorNameOf i' en'.key = ctorNameOf idx entry.key := by rw [keyEq]; exact hnm
              have hiEq : i' = idx := (TypedForward.ctorNameOf_inj_of_keys bps.namesNd hi' atIdx hnmEq).1
              subst i'
              rw [hi'] at atIdx; cases atIdx
              have hkEq' : k' = c.key := hke'.symm.trans keyEq
              subst hkEq'
              obtain ⟨hciEq, hflEq⟩ :=
                BigNatWholeProof.dataCtorsNodup_idx_eq (fastRepEnvOk_dataCtorsNodup hfok) hD hciAt' hci
              subst ci'; subst fl'
              refine ⟨?_, rfl⟩
              have hmp := matchPattern_ctor_binds (world := world) (h := h)
                (e := dataQName d) (c := ctorNameOf idx c.key) fvars ws (by simp [fvars, hwsLen])
              have hpat : qualifyPatF F (.construct (.named (dataName d) []) (ctorNameOf idx entry.key) (fvars.map .bind)) =
                  .construct (.named (dataQName d) []) (ctorNameOf idx c.key) (fvars.map .bind) := by
                have hmb := map_qualifyPatF_bind (F := F) fvars
                simp only [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, qualifyName_dataName, keyEq] at hmb ⊢
                rw [List.map_map]; simpa [qualifyPatF, List.map_map, Function.comp] using hmb
              dsimp only
              rw [show List.map localName (List.range fl.length) = fvars from rfl, hpat]
              exact hmp
        · have hmemCi : ((c.key, fl), ci) ∈ D.ctors.zipIdx :=
            List.mem_of_getElem? (i := ci) (by rw [List.getElem?_zipIdx]; simp [hci])
          have hceFast : (bigFast P cert).ctorEntry? P c.key = some (idx, entry) := hce
          refine ⟨qualifyPatF F (.construct (.named (dataName d) []) (ctorNameOf idx entry.key) (fvars.map .bind)),
            List.mem_map.mpr ⟨(.construct (.named (dataName d) []) (ctorNameOf idx entry.key) (fvars.map .bind), armBodyExpr),
              List.mem_filterMap.mpr ⟨_, hmemCi, by simp [hceFast, armBodyExpr, fvars, cx, fast, feat]⟩, rfl⟩,
            fvars.map .bind, ?_⟩
          have hmb := map_qualifyPatF_bind (F := F) fvars
          simp only [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, qualifyName_dataName, keyEq] at hmb ⊢
          rw [List.map_map]; simpa [qualifyPatF, List.map_map, Function.comp] using hmb)
      (by
        simp only [armBodyExpr, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj, keyEq]
        have evFs' : EvalArgsN world (dFs + 1) [] bodyLoc _ h ps h1 := evFs.mono (Nat.le_succ _)
        have hEqArgs :
            List.map (qualifyExprF F)
              (List.map (fun ((sh, fv), fi) =>
                let fr := cx.dataFieldRep d ci fi sh
                let raw := if cx.dataFieldNeedsPtr d fr = true then .load (vE fv) else vE fv
                .store (bigDataToObjFieldExpr cx false fr raw))
                ((fl.zip (List.map (fun j => localName (0 + j)) (List.range fl.length))).zipIdx 0)) =
            List.map (Aiur.Generic.Expr.map Nat.cast)
              (List.map qualifyExpr
                (List.map (fun ((sh, fv), fi) =>
                  let fr := cx.dataFieldRep d ci fi sh
                  let raw := if cx.dataFieldNeedsPtr d fr = true then .load (vE fv) else vE fv
                  .store (bigDataToObjFieldExpr cx false fr raw))
                  ((fl.zip fvars).zipIdx 0))) := by
          simp [fvars, qualifyExprF, List.map_map, Function.comp]
        rw [hEqArgs] at evFs'
        simpa [instanceName, Instance.symbol] using
          (EvalExprN.construct (world := world) (d := dFs + 1) (types := []) (locals := bodyLoc)
            (name := objQName) (typeArgs := some []) (ctor := ctorNameOf idx c.key) (before := h) evFs'))


/-- Zero-vacuity forward simulation of `bigObjToDataFn` when `bps.stFinal.needBigNat = false`
(all data fields are `isNatCoreRep`, no `Obj::BN` ever appears, and `noObjBNHeap`/`noObjBNVal`
are preserved). -/
private theorem evalFnN_bigObjToData_noBN_fwd
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hobj : lp.demand.needObj = true)
    (hdc : lp.demand.needDataCoerce = true)
    (hnoBN : bps.stFinal.needBigNat = false) :
    ∀ (m : Nat) (d : Nat) (v : Fir.Val) (w : SourceValue F) (h : Heap F),
      TypedForward.valDepth v ≤ m →
      (bigFast P cert).validDataArr.getD d false = true →
      noObjBNHeap h = true → noObjBNVal w = true →
      BigValFitsData P cert plan (bigFast P cert) false d v →
      BVR P objQName bytesQName h v w →
      ∃ depth w' h', Heap.Extends h h' ∧
        EvalFnN world depth (qualified (objToDataFnName d)) [w] h w' h' ∧
        BTVR P cert plan (bigFast P cert) h' (.base (.data d)) v w' ∧
        noObjBNHeap h' = true ∧ noObjBNVal w' = true := by
  intro m
  induction m with
  | zero => intro d v _ _ hm; cases v <;> simp [TypedForward.valDepth] at hm
  | succ m ih =>
    intro d v w h hm hval hh hw hfits hbvr
    let feat := scanFeatures P
    let fast := bigFast P cert
    let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    have hdcF : bps.stFinal.base.demand.needDataCoerce = true := bps.hDemand ▸ hdc
    cases hfits with
    | ctor hD hci hflLen hfieldFits hfieldEnum hfieldData =>
      rename_i ci D c fl fs
      cases hbvr with
      | ctor atIdx keyEq arEq hbvrs =>
        rename_i idx entry ps
        have hct : (c.key, fl) ∈ D.ctors := List.mem_of_getElem? hci
        have hflAr : fl.length = entry.arity := by omega
        have hwfW : Generic.wellFormed enums (.construct objQName (ctorNameOf idx c.key) ps) = true :=
          BVR.wellFormed fw.enumsOk hobj (Or.inr hw) (.ctor atIdx keyEq arEq hbvrs)
        have hprep := bps.providesBigObjToData fw hdcF hD hval
          [.construct objQName (ctorNameOf idx c.key) ps]
          (by simp) (by simp [hwfW])
        simp only [List.map, List.zip, List.zipWith] at hprep
        have hce : cx.fast.ctorEntry? P c.key = some (idx, entry) := by
          rw [(fastRepEnvOk_dataField hfok hD hct).1, ← keyEq]
          exact Lower.ctorEntry?_complete bps.keysNd atIdx
        have hpsLen : ps.length = fl.length := by
          have hl := congrArg List.length (BVRs.types_eq hbvrs); rw [hflLen] at hl; simpa using hl
        let fvars := (List.range fl.length).map localName
        let bodyLoc : Environment F Nat := fvars.zip ps ++ [("x", .construct objQName (ctorNameOf idx c.key) ps)]
        have hdepFs : ∀ u ∈ fs, TypedForward.valDepth u ≤ m := fun u hu => by
          have hlt := TypedForward.valDepth_lt_ctor (c := c) hu; omega
        have hEvalFields :
            ∀ (k : Nat) (fl' : List Shape) (fs' : List Fir.Val) (ps' : List (SourceValue F)) (h0 : Heap F),
              fl.drop k = fl' → k + fl'.length = fl.length →
              ∀ (hfsLen' : fs'.length = fl'.length),
              (∀ j < fl'.length, ps[k + j]? = ps'[j]?) →
              (∀ j (hj : j < fl'.length),
                BigValFitsRep false (bigDataFieldRep plan fast d ci (k + j) fl'[j])
                  (fs'[j]'(by omega : j < fs'.length))) →
              (∀ j (hj : j < fl'.length) (ind : Src.CId),
                bigDataFieldRep plan fast d ci (k + j) fl'[j] = .base (.enum ind) →
                ∃ (ks : List CtorKey) (c' : CtorInfo) (idx' : Nat) (en' : Lam.CtorInfo), cert.enum? ind = some ks ∧
                  fs'[j]'(by omega : j < fs'.length) = .ctor c' [] ∧ c'.key ∈ ks ∧
                  P.ctors[idx']? = some en' ∧ en'.key = c'.key ∧ en'.arity = 0) →
              (∀ j (hj : j < fl'.length) (d2 : Nat),
                bigDataFieldRep plan fast d ci (k + j) fl'[j] = .base (.data d2) →
                BigValFitsData P cert plan fast false d2 (fs'[j]'(by omega : j < fs'.length))) →
              (∀ u ∈ fs', TypedForward.valDepth u ≤ m) →
              noObjBNHeap h0 = true →
              BVRs P objQName bytesQName h0 fs' ps' →
              ∃ depth ws' h', Heap.Extends h0 h' ∧
                EvalArgsN world depth [] bodyLoc
                  ((((fl'.zip ((List.range fl'.length).map fun j => localName (k + j))).zipIdx k).map
                    fun ((sh, fv), fi) =>
                      let fr := cx.dataFieldRep d ci fi sh
                      let typed := bigObjToDataFieldExpr cx false fr (.load (vE fv))
                      if cx.dataFieldNeedsPtr d fr then .store typed else typed).map (qualifyExprF F))
                  h0 ws' h' ∧
                BTVRDataFields P cert plan fast h' d ci k fl' fs' ws' ∧
                noObjBNHeap h' = true ∧ noObjBNVals ws' = true := by
          intro k fl'
          induction fl' generalizing k with
          | nil =>
            intro fs' ps' h0 _ _ hlen' _ _ _ _ _ hh0 hbv0
            cases hbv0 with
            | nil => exact ⟨0, [], h0, Heap.Extends.refl h0, .nil, .nil, hh0, rfl⟩
            | cons => simp at hlen'
          | cons sh fltl ihFl =>
            intro fs' ps' h0 hdrop hkl hlen' hpsMatch hff hfe hfd hdep' hh0 hbv0
            have hkFl : fl[k]? = some sh := by
              have h0' : (fl.drop k)[0]? = some sh := by rw [hdrop]; rfl
              simpa [List.getElem?_drop] using h0'
            have hdrop' : fl.drop (k + 1) = fltl := by rw [← List.tail_drop, hdrop]; rfl
            have hRangeEq : (List.range (fltl.length + 1)).map (fun j => localName (k + j)) =
                localName k :: (List.range fltl.length).map (fun j => localName (k + 1 + j)) := by
              rw [List.range_succ_eq_map, List.map_cons, List.map_map]
              congr 1; apply List.map_congr_left; intro j _; simp [Nat.add_assoc, Nat.add_comm 1 j]
            have hfindK : ∀ p0, ps[k]? = some p0 → bodyLoc.find? (·.1 == localName k) = some (localName k, p0) := by
              intro p0 hg
              have hfv : fvars = (List.range ps.length).map localName := by rw [hpsLen]
              simpa [bodyLoc, hfv] using TypedForward.find?_zip_localName_range
                (rest := [("x", .construct objQName (ctorNameOf idx c.key) ps)]) hg
            cases hbv0 with
            | nil => simp at hlen'
            | cons hat0 hbvrU hbvTl =>
              rename_i u fstl addr0 wobj0 pstl
              have hpk : ps[k]? = some (.ptr (.enum objQName) addr0) := by simpa using hpsMatch 0 (by simp)
              have hwobjNB : noObjBNVal wobj0 = true := noObjBNVal_getElem? hh0 hat0
              have evLoad : ∀ depth, EvalExprN world depth [] bodyLoc
                  (qualifyExprF F (.load (vE (localName k)))) h0 wobj0 h0 := fun depth => by
                simp only [qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
                exact .load (value := .ptr (.enum objQName) addr0) (.var (hfindK _ hpk)) (by simp [loadValue, hat0, hbvrU.type_eq])
              let fr := bigDataFieldRep plan fast d ci k sh
              have hfit0 : BigValFitsRep false fr u := hff 0 (by simp)
              have hHeadTyped :
                  ∃ dH wtyped h1, Heap.Extends h0 h1 ∧
                    EvalExprN world dH [] bodyLoc
                      (qualifyExprF F (bigObjToDataFieldExpr cx false fr (.load (vE (localName k)))))
                      h0 wtyped h1 ∧
                    BTVR P cert plan fast h1 fr u wtyped ∧
                    noObjBNHeap h1 = true ∧ noObjBNVal wtyped = true := by
                cases hfr : fr with
                | bigNat =>
                  have hbig := bps.hDatasMarkFinal d D ci c.key fl k sh hD hval hci hkFl hfr
                  rw [hnoBN] at hbig; cases hbig
                | base rb =>
                  cases rb with
                  | w32 => exact False.elim ((bigDataFieldRep_ne_w32_w64_of_fastOk hfok hD hci hkFl).2 hfr)
                  | w64 => exact False.elim ((bigDataFieldRep_ne_w32_w64_of_fastOk hfok hD hci hkFl).1 hfr)
                  | irr =>
                    rw [hfr] at hfit0; cases u with
                    | erased =>
                      cases hbvrU
                      refine ⟨0, .tuple [], h0, Heap.Extends.refl h0, ?_, .irr, hh0, rfl⟩
                      simp only [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr, matchE, pC,
                        qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                      refine .matchValue (bindings := []) (body := .tuple [])
                        (by simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad 0)
                        (by
                          rw [TypedForward.map_qualifyArmsF_fwd]
                          have hmpE : world.matchPattern [] h0 (.construct (.named objQName []) "E" [])
                              (.construct objQName "E" []) = .ok (some []) :=
                            matchPattern_ctor_binds [] [] rfl
                          simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map,
                            qualifyName_obj, SourceSemantics.selectArm, bind, Except.bind, hmpE,
                            pure, Except.pure, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map])
                        (.tuple .nil)
                    | _ => cases hfit0
                  | nat b =>
                    rw [hfr] at hfit0; cases u with
                    | lit l =>
                      cases l with
                      | nat n =>
                        cases hbvrU with
                        | nat _ =>
                          refine ⟨0, .field (n : F), h0, Heap.Extends.refl h0, ?_, .nat hfit0, hh0, rfl⟩
                          simp only [bigObjToDataFieldExpr, Bool.false_eq_true, ↓reduceIte, BigRep.toBaseRep,
                            TypedLower.objToDataFieldExpr, matchE, pN, vE,
                            qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                          refine .matchValue (bindings := [("v", .field (n : F))]) (body := .var "v")
                            (by simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad 0)
                            (by
                              rw [TypedForward.map_qualifyArmsF_fwd]
                              simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map,
                                qualifyName_obj, SourceSemantics.selectArm, bind, Except.bind,
                                matchPattern_objN_or_BN.1, pure, Except.pure, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map])
                            (.var (by simp))
                        | natBig _ => simp [noObjBNVal] at hwobjNB
                      | str _ => cases hfit0
                    | _ => cases hfit0
                  | w8 =>
                    rw [hfr] at hfit0; cases u with
                    | lit l =>
                      cases l with
                      | nat n =>
                        cases hbvrU with
                        | nat _ =>
                          refine ⟨0, .field (n : F), h0, Heap.Extends.refl h0, ?_, .w8 hfit0, hh0, rfl⟩
                          simp only [bigObjToDataFieldExpr, Bool.false_eq_true, ↓reduceIte, BigRep.toBaseRep,
                            TypedLower.objToDataFieldExpr, matchE, pN, vE,
                            qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                          refine .matchValue (bindings := [("v", .field (n : F))]) (body := .var "v")
                            (by simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad 0)
                            (by
                              rw [TypedForward.map_qualifyArmsF_fwd]
                              simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map,
                                qualifyName_obj, SourceSemantics.selectArm, bind, Except.bind,
                                matchPattern_objN_or_BN.1, pure, Except.pure, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map])
                            (.var (by simp))
                        | natBig _ => simp [noObjBNVal] at hwobjNB
                      | str _ => cases hfit0
                    | _ => cases hfit0
                  | w16 =>
                    rw [hfr] at hfit0; cases u with
                    | lit l =>
                      cases l with
                      | nat n =>
                        cases hbvrU with
                        | nat _ =>
                          refine ⟨0, .field (n : F), h0, Heap.Extends.refl h0, ?_, .w16 hfit0, hh0, rfl⟩
                          simp only [bigObjToDataFieldExpr, Bool.false_eq_true, ↓reduceIte, BigRep.toBaseRep,
                            TypedLower.objToDataFieldExpr, matchE, pN, vE,
                            qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                          refine .matchValue (bindings := [("v", .field (n : F))]) (body := .var "v")
                            (by simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad 0)
                            (by
                              rw [TypedForward.map_qualifyArmsF_fwd]
                              simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map,
                                qualifyName_obj, SourceSemantics.selectArm, bind, Except.bind,
                                matchPattern_objN_or_BN.1, pure, Except.pure, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map])
                            (.var (by simp))
                        | natBig _ => simp [noObjBNVal] at hwobjNB
                      | str _ => cases hfit0
                    | _ => cases hfit0
                  | «enum» ind =>
                    obtain ⟨ksE, cE, idxE, entryE, henumE, huEq, hmemE, atIdxE, keyEqE, harE⟩ :=
                      hfe 0 (by simp) ind hfr
                    subst huEq
                    cases hbvrU with
                    | ctor atIdx' keyEq' arEq' hbv0' =>
                      rename_i idx' entry' ps'
                      have hce1 : Lower.ctorEntry? P cE.key = some (idxE, entryE) :=
                        keyEqE ▸ Lower.ctorEntry?_complete bps.keysNd atIdxE
                      have hce2 : Lower.ctorEntry? P cE.key = some (idx', entry') :=
                        keyEq' ▸ Lower.ctorEntry?_complete bps.keysNd atIdx'
                      rw [hce1] at hce2; cases hce2; cases hbv0'
                      refine ⟨0, .construct (enumQName ind) (ctorNameOf idxE cE.key) [], h0, Heap.Extends.refl h0, ?_,
                        .enumVal henumE hmemE atIdxE keyEqE harE, hh0,
                        noObjBNVal_of_nonObjCtor (Or.inr (BigNatWholeProof.ctorNameOf_ne_BN _ _)) rfl⟩
                      simp only [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr, matchE,
                        qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                      refine .matchValue (bindings := [])
                        (body := qualifyExprF F (.construct (enumName ind) (some []) (ctorNameOf idxE cE.key) []))
                        (by simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad 0)
                        (by
                          rw [TypedForward.map_qualifyArmsF_fwd]
                          apply selectArm_ctor_list_fwd
                          · intro p b hpb
                            obtain ⟨⟨p0, b0⟩, hm0, hEq⟩ := List.mem_map.mp hpb; cases hEq
                            obtain ⟨k', _, hk'm⟩ := List.mem_filterMap.mp hm0
                            cases hce' : cx.base.ctorEntry? k' with
                            | none => simp [hce'] at hk'm
                            | some ie =>
                              rcases ie with ⟨i', en'⟩
                              simp only [hce', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'm
                              obtain ⟨rfl, rfl⟩ := hk'm
                              refine ⟨ctorNameOf i' en'.key, [], ?_, fun hnm => ?_⟩
                              · simp [pC, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj]
                              · refine ⟨?_, ?_⟩
                                · have hmp := matchPattern_ctor_binds (world := world) (h := h0)
                                    (e := objQName) (c := ctorNameOf idxE cE.key) [] [] rfl
                                  simpa [pC, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj, hnm] using hmp
                                · simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hnm, enumQName, qualifyName_enumName]
                          · have hceE : cx.base.ctorEntry? cE.key = some (idxE, entryE) := hce1
                            refine ⟨qualifyPatF F (pC (ctorNameOf idxE cE.key) []),
                              List.mem_map.mpr ⟨(pC (ctorNameOf idxE entryE.key) [], .construct (enumName ind) (some []) (ctorNameOf idxE entryE.key) []),
                                List.mem_filterMap.mpr ⟨cE.key, by simpa [cx, henumE] using hmemE, by simp [hceE]⟩, by simp [keyEqE]⟩, [], ?_⟩
                            simp [pC, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj])
                        (by
                          simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, enumQName, qualifyName_enumName,
                            instanceName, Instance.symbol] using
                            (EvalExprN.construct (world := world) (d := 0) (types := []) (locals := bodyLoc)
                              (name := enumQName ind) (typeArgs := some []) (ctor := ctorNameOf idxE cE.key) (before := h0) .nil))
                  | data d2 =>
                    have hvd2 : fast.validDataArr.getD d2 false = true := by
                      obtain ⟨hrepSh, _⟩ := (fastRepEnvOk_dataField hfok hD hct).2 sh (List.mem_of_getElem? hkFl)
                      have hr2 : repOf P cert feat sh = .data d2 := by
                        unfold fr bigDataFieldRep at hfr; rw [hrepSh] at hfr
                        cases hrr : repOf P cert feat sh <;> rw [hrr] at hfr <;> simp at hfr
                        · split at hfr <;> cases hfr
                        · cases hfr; rfl
                      exact (fastRepEnvOk_validData hfok d2).trans (TypedForward.repOf_eq_data_valid_fwd hr2)
                    have hfits2 := hfd 0 (by simp) d2 hfr
                    obtain ⟨dSub, wsub, h1, ext01, hfnSub, hbtvrSub, hh1, hwsubNB⟩ :=
                      ih d2 u wobj0 h0 (hdep' u List.mem_cons_self) hvd2 hh0 hwobjNB hfits2 hbvrU
                    refine ⟨dSub + 1, wsub, h1, ext01, ?_, hbtvrSub, hh1, hwsubNB⟩
                    simp only [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr, callE, qualifyExprF,
                      qualifyExpr, TypedGadgets.qualifyName_objToDataFnName, Aiur.Generic.Expr.map, List.map]
                    exact mkF_call' hfnSub (.cons (by simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad (dSub + 1)) .nil) (Nat.lt_succ_self _)
                  | obj =>
                    exact ⟨0, wobj0, h0, Heap.Extends.refl h0,
                      by simpa [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr] using evLoad 0,
                      .obj hbvrU, hh0, hwobjNB⟩
              obtain ⟨dH, wtyped, h1, ext01, evTyped, hbtvrH, hh1, hwtNB⟩ := hHeadTyped
              have hStepAdd : ∀ j, k + (j + 1) = k + 1 + j := fun j => by omega
              by_cases hpNeed : bigDataFieldNeedsPtr fast d fr = true
              · have ext12 : Heap.Extends h1 (h1 ++ [wtyped]) := ⟨[wtyped], rfl⟩
                have hh2 : noObjBNHeap (h1 ++ [wtyped]) = true := noObjBNHeap_snoc' hh1 hwtNB
                obtain ⟨dT, wstl, h2, ext23, evTl, hfldsTl, hh3, hwstlNB⟩ :=
                  ihFl (k + 1) fstl pstl (h1 ++ [wtyped]) hdrop' (by simp at hkl; omega)
                    (by simp at hlen'; exact hlen')
                    (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hpsMatch (j + 1) (by simp; omega))
                    (fun j hj => by rw [← hStepAdd j]; exact hff (j + 1) (by simp; omega))
                    (fun j hj ind hfr' => by exact hfe (j + 1) (by simp; omega) ind (by rw [hStepAdd j]; exact hfr'))
                    (fun j hj d2 hfr' => by exact hfd (j + 1) (by simp; omega) d2 (by rw [hStepAdd j]; exact hfr'))
                    (fun u' hu' => hdep' u' (List.mem_cons_of_mem _ hu')) hh2 (hbvTl.extend (ext01.trans ext12))
                have hat2 : h2[h1.length]? = some wtyped := by
                  obtain ⟨suf, rfl⟩ := ext23; simp
                refine ⟨max dH dT, .ptr wtyped.type h1.length :: wstl, h2, ext01.trans (ext12.trans ext23), ?_,
                  .consPtr hpNeed hat2 (hbtvrH.extend (ext12.trans ext23)) hfldsTl,
                  hh3, by simp [noObjBNVals, noObjBNVal, hwstlNB]⟩
                rw [List.length_cons, hRangeEq, List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.map_cons]
                have evSt : EvalExprN world (max dH dT) [] bodyLoc
                    (.store (qualifyExprF F (bigObjToDataFieldExpr cx false fr (.load (vE (localName k))))))
                    h0 (.ptr wtyped.type h1.length) (h1 ++ [wtyped]) :=
                  .store (evTyped.mono (Nat.le_max_left _ _))
                have hpCx : cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci k sh) = true := hpNeed
                exact .cons (by simp only [hpCx, ↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact evSt)
                  (evTl.mono (Nat.le_max_right _ _))
              · have hnpNeed : bigDataFieldNeedsPtr fast d fr = false := Bool.eq_false_iff.mpr hpNeed
                obtain ⟨dT, wstl, h2, ext12, evTl, hfldsTl, hh2, hwstlNB⟩ :=
                  ihFl (k + 1) fstl pstl h1 hdrop' (by simp at hkl; omega)
                    (by simp at hlen'; exact hlen')
                    (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hpsMatch (j + 1) (by simp; omega))
                    (fun j hj => by rw [← hStepAdd j]; exact hff (j + 1) (by simp; omega))
                    (fun j hj ind hfr' => by exact hfe (j + 1) (by simp; omega) ind (by rw [hStepAdd j]; exact hfr'))
                    (fun j hj d2 hfr' => by exact hfd (j + 1) (by simp; omega) d2 (by rw [hStepAdd j]; exact hfr'))
                    (fun u' hu' => hdep' u' (List.mem_cons_of_mem _ hu')) hh1 (hbvTl.extend ext01)
                refine ⟨max dH dT, wtyped :: wstl, h2, ext01.trans ext12, ?_,
                  .consInline hnpNeed (hbtvrH.extend ext12) hfldsTl, hh2,
                  by simp [noObjBNVals, hwtNB, hwstlNB]⟩
                rw [List.length_cons, hRangeEq, List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.map_cons]
                have hnpCx : cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci k sh) = false := hnpNeed
                exact .cons (by simp only [hnpCx, Bool.false_eq_true, ↓reduceIte]; exact evTyped.mono (Nat.le_max_left _ _))
                  (evTl.mono (Nat.le_max_right _ _))
        obtain ⟨dFs, ws, h1, ext01, evFs, hflds, hh1, hwsNB⟩ :=
          hEvalFields 0 fl fs ps h (by simp) (by simp) hflLen (fun j _ => by simp)
            (fun j hj => by simpa using hfieldFits j hj)
            (fun j hj ind hfr => by simpa using hfieldEnum j hj ind (by simpa using hfr))
            (fun j hj d2 hfr => by simpa using hfieldData j hj d2 (by simpa using hfr))
            hdepFs hh hbvrs
        have hNodeNB : noObjBNVal (.construct (dataQName d) (ctorNameOf idx c.key) ws) = true :=
          noObjBNVal_of_nonObjCtor (Or.inr (BigNatWholeProof.ctorNameOf_ne_BN _ _)) hwsNB
        have hEvalArmBody :
            ∃ wOut hOut, Heap.Extends h1 hOut ∧
              EvalExprN world (dFs + 1) [] bodyLoc
                (qualifyExprF F (if cx.isPtrData d then
                    .store (.construct (dataName d) (some []) (ctorNameOf idx entry.key)
                      (((fl.zip fvars).zipIdx 0).map fun ((sh, fv), fi) =>
                        let fr := cx.dataFieldRep d ci fi sh
                        let typed := bigObjToDataFieldExpr cx false fr (.load (vE fv))
                        if cx.dataFieldNeedsPtr d fr then .store typed else typed))
                  else .construct (dataName d) (some []) (ctorNameOf idx entry.key)
                      (((fl.zip fvars).zipIdx 0).map fun ((sh, fv), fi) =>
                        let fr := cx.dataFieldRep d ci fi sh
                        let typed := bigObjToDataFieldExpr cx false fr (.load (vE fv))
                        if cx.dataFieldNeedsPtr d fr then .store typed else typed)))
                h wOut hOut ∧
              BTVR P cert plan fast hOut (.base (.data d)) (.ctor c fs) wOut ∧
              noObjBNHeap hOut = true ∧ noObjBNVal wOut = true := by
          have evCtor : EvalExprN world (dFs + 1) [] bodyLoc
              (.construct (dataQName d) (some []) (ctorNameOf idx c.key)
                ((((fl.zip fvars).zipIdx 0).map fun ((sh, fv), fi) =>
                  let fr := cx.dataFieldRep d ci fi sh
                  let typed := bigObjToDataFieldExpr cx false fr (.load (vE fv))
                  if cx.dataFieldNeedsPtr d fr then .store typed else typed).map (qualifyExprF F)))
              h (.construct (dataQName d) (ctorNameOf idx c.key) ws) h1 :=
            .construct (by simpa [fvars] using evFs.mono (Nat.le_succ _))
          by_cases hpD : fast.isPtrData d = true
          · refine ⟨.ptr (.enum (dataQName d)) h1.length, h1 ++ [.construct (dataQName d) (ctorNameOf idx c.key) ws],
              ⟨[.construct (dataQName d) (ctorNameOf idx c.key) ws], rfl⟩, ?_,
              .dataPtrVal hpD (by simp) hD hci atIdx keyEq arEq hflAr (hflds.extend ⟨[_], rfl⟩),
              noObjBNHeap_snoc' hh1 hNodeNB, rfl⟩
            change EvalExprN world (dFs + 1) [] bodyLoc
              (qualifyExprF F (if fast.isPtrData d then _ else _)) h _ _
            rw [hpD]; simp only [↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, keyEq,
              qualifyName_dataName, TypedForward.map_qualifyExprF_fwd]
            simpa [Value.type] using EvalExprN.store evCtor
          · have hnpD : fast.isPtrData d = false := Bool.eq_false_iff.mpr hpD
            refine ⟨.construct (dataQName d) (ctorNameOf idx c.key) ws, h1, Heap.Extends.refl h1, ?_,
              .dataVal hnpD hD hci atIdx keyEq arEq hflAr hflds, hh1, hNodeNB⟩
            change EvalExprN world (dFs + 1) [] bodyLoc
              (qualifyExprF F (if fast.isPtrData d then _ else _)) h _ _
            rw [hnpD]; simp only [Bool.false_eq_true, ↓reduceIte, qualifyExprF, qualifyExpr,
              Aiur.Generic.Expr.map, keyEq, qualifyName_dataName, TypedForward.map_qualifyExprF_fwd]
            exact evCtor
        obtain ⟨wOut, hOut, ext12, evBody, hbtvrOut, hhOut, hwOutNB⟩ := hEvalArmBody
        refine ⟨dFs + 1, wOut, hOut, ext01.trans ext12, ?_, hbtvrOut, hhOut, hwOutNB⟩
        apply EvalFnN.intro hprep
        rw [hnoBN]
        simp only [bigObjToDataFn, matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        refine .matchValue (bindings := fvars.zip ps) (.var (by rfl)) ?_ evBody
        rw [TypedForward.map_qualifyArmsF_fwd]
        apply selectArm_ctor_list_fwd
        · intro p b hpb
          obtain ⟨⟨p0, b0⟩, hm0, hEq⟩ := List.mem_map.mp hpb; cases hEq
          obtain ⟨⟨⟨k', fl'⟩, ci'⟩, hmem', hk'm⟩ := List.mem_filterMap.mp hm0
          cases hce' : (bigFast P cert).ctorEntry? P k' with
          | none => simp [hce'] at hk'm
          | some ie =>
            rcases ie with ⟨i', en'⟩
            simp only [hce', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'm
            obtain ⟨rfl, rfl⟩ := hk'm
            have hciAt' : D.ctors[ci']? = some (k', fl') := mem_zipIdx_getElem? hmem'
            have hmemD' : (k', fl') ∈ D.ctors := List.mem_of_getElem? hciAt'
            have hceBase' : Lower.ctorEntry? P k' = some (i', en') := by
              rw [← (fastRepEnvOk_dataField hfok hD hmemD').1]; exact hce'
            have ⟨hi', hke'⟩ := Lower.ctorEntry?_sound hceBase'
            refine ⟨ctorNameOf i' en'.key, ((List.range fl'.length).map localName).map .bind, ?_, fun hnm => ?_⟩
            · simp [pC, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj, List.map_map]
            · have hnmEq : ctorNameOf i' en'.key = ctorNameOf idx entry.key := by rw [keyEq]; exact hnm
              have hiEq : i' = idx := (TypedForward.ctorNameOf_inj_of_keys bps.namesNd hi' atIdx hnmEq).1
              subst i'; rw [hi'] at atIdx; cases atIdx
              have hkEq' : k' = c.key := hke'.symm.trans keyEq
              subst hkEq'
              obtain ⟨hciEq, hflEq⟩ :=
                BigNatWholeProof.dataCtorsNodup_idx_eq (fastRepEnvOk_dataCtorsNodup hfok) hD hciAt' hci
              subst ci'; subst fl'
              refine ⟨?_, rfl⟩
              have hmp := matchPattern_ctor_binds (world := world) (h := h)
                (e := objQName) (c := ctorNameOf idx c.key) fvars ps (by simp [fvars, hpsLen])
              have hpat : qualifyPatF F (pC (ctorNameOf idx entry.key) (fvars.map .bind)) =
                  .construct (.named objQName []) (ctorNameOf idx c.key) (fvars.map .bind) := by
                have hmb := map_qualifyPatF_bind (F := F) fvars
                simp only [pC, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj, keyEq] at hmb ⊢
                rw [List.map_map]; simpa [qualifyPatF, List.map_map, Function.comp] using hmb
              dsimp only
              rw [show List.map localName (List.range fl.length) = fvars from rfl, hpat]
              exact hmp
        · have hmemCi : ((c.key, fl), ci) ∈ D.ctors.zipIdx :=
            List.mem_of_getElem? (i := ci) (by rw [List.getElem?_zipIdx]; simp [hci])
          have hceFast : (bigFast P cert).ctorEntry? P c.key = some (idx, entry) := hce
          let armBodyObj : Lower.Expr :=
            if cx.isPtrData d then
              .store (.construct (dataName d) (some []) (ctorNameOf idx entry.key)
                (((fl.zip fvars).zipIdx 0).map fun ((sh, fv), fi) =>
                  let fr := cx.dataFieldRep d ci fi sh
                  let typed := bigObjToDataFieldExpr cx false fr (.load (vE fv))
                  if cx.dataFieldNeedsPtr d fr then .store typed else typed))
            else
              .construct (dataName d) (some []) (ctorNameOf idx entry.key)
                (((fl.zip fvars).zipIdx 0).map fun ((sh, fv), fi) =>
                  let fr := cx.dataFieldRep d ci fi sh
                  let typed := bigObjToDataFieldExpr cx false fr (.load (vE fv))
                  if cx.dataFieldNeedsPtr d fr then .store typed else typed)
          refine ⟨qualifyPatF F (pC (ctorNameOf idx entry.key) (fvars.map .bind)),
            List.mem_map.mpr ⟨(pC (ctorNameOf idx entry.key) (fvars.map .bind), armBodyObj),
              List.mem_filterMap.mpr ⟨_, hmemCi, by simp [hceFast, armBodyObj, fvars, cx, fast, feat, vE]⟩,
              by simp [armBodyObj, vE, cx, fast, feat]⟩,
            fvars.map .bind, ?_⟩
          have hmb := map_qualifyPatF_bind (F := F) fvars
          simp only [pC, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map, qualifyName_obj, keyEq] at hmb ⊢
          rw [List.map_map]; simpa [qualifyPatF, List.map_map, Function.comp] using hmb


/-- **Zero-Vacuity Forward Simulation of `BigNatLower.coerceBigE`**:
delegates directly to `BigNatForward.World.eval_coerceBigE_complete` when
`needObj = true ∧ needBigNat = true`, and handles the pure-BigNat (`needObj = false`) and
no-BN (`needBigNat = false`) regimes cleanly with ZERO vacuous hypotheses. -/
theorem eval_coerceBigE_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    {fromR toR : BigRep} {e e' : Lower.Expr} {st st' : BState}
    {d0 : Nat} {locals : Environment F Nat} {h h1 : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hco : coerceBigE (BigCx.mk { P := P, cert := cert, feat := scanFeatures P, sched := sched }
      plan (bigFast P cert)) fromR toR e st = .ok (e', st'))
    (hcoreF : isBigCoreRep fromR = true) (hcoreT : isBigCoreRep toR = true)
    (hsafe : isSafeCoerceBig fromR toR = true)
    (hBLe : BStateLe st' bps.stFinal)
    (hnoBN : bps.stFinal.needBigNat = false → noObjBNHeap h1 = true ∧ noObjBNVal w = true)
    (hlimNoBN : bps.stFinal.needBigNat = false → ValWithinLimit v)
    (htok : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat toR v)
    (evE : EvalExprN world d0 [] locals (qualifyExprF F e) h w h1)
    (hbtvr : BTVR P cert plan (bigFast P cert) h1 fromR v w) :
    ∃ d1 w' h', d0 ≤ d1 ∧ Heap.Extends h1 h' ∧
      EvalExprN world d1 [] locals (qualifyExprF F e') h w' h' ∧
      BTVR P cert plan (bigFast P cert) h' toR v w' ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w' = true) := by
  by_cases hBoth : bps.stFinal.base.demand.needObj = true ∧ bps.stFinal.needBigNat = true
  · -- Regime 1: both `needObj` and `needBigNat` are true → delegate directly to `World.eval_coerceBigE_complete`!
    obtain ⟨d1, w', h', hd, ext', ev', hbtvr'⟩ :=
      eval_coerceBigE_complete fc fw bps hfok
        (Or.inl (bps.hHasObjBN hBoth.1 hBoth.2))
        (fun hF => absurd hBoth.2 (by rw [hF]; decide))
        hco hsafe hBLe
        (fun h32 => by rw [h32] at hcoreF; simp [isBigCoreRep, isNatCoreRep] at hcoreF)
        hlimNoBN htok evE hbtvr
    exact ⟨d1, w', h', hd, ext', ev', hbtvr', fun hF => absurd hBoth.2 (by rw [hF]; decide)⟩
  · -- Regime 2: either `needObj = false` or `needBigNat = false`.
    let cx : BigCx := BigCx.mk { P := P, cert := cert, feat := scanFeatures P, sched := sched } plan (bigFast P cert)
    have mkMarkBig : ∀ {fM : BLowerM Unit} {s0 s1 : BState},
        fM s0 = .ok ((), s1) →
        (∀ s, fM s = .ok ((),
          { s with needBigNat := true, base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
        s1.needBigNat = true := fun hm hd => by
      rw [hd] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); rfl
    by_cases hsame : (fromR == toR) = true
    · have hEq : fromR = toR := beq_iff_eq.mp hsame
      subst hEq
      unfold coerceBigE at hco
      simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, _⟩ := hco
      exact ⟨d0, w, h1, Nat.le_refl _, Heap.Extends.refl h1, evE, hbtvr, hnoBN⟩
    · unfold coerceBigE at hco; simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hco
      unfold isSafeCoerceBig at hsafe; simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hsafe
      cases fromR with
      | bigNat =>
        cases toR with
        | bigNat => simp at hsame
        | base r2 =>
          cases r2 with
          | obj =>
            -- `bMarkKlimbsToObj` sets both `needObj` and `needBigNat`, contradicting `hBoth`.
            obtain ⟨_, s1, h1m, hco⟩ := bBind_ok_inv hco
            have hfl : s1.needBigNat = true ∧ s1.base.demand.needObj = true := by
              have hd : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ s, fM s = .ok ((),
                    { s with needBigNat := true, needKlimbsToObj := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  s1.needBigNat = true ∧ s1.base.demand.needObj = true := fun _ hm hdef => by
                rw [hdef] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact ⟨rfl, rfl⟩
              exact hd _ h1m (fun _ => rfl)
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨_, rfl⟩ := hco
            exact absurd ⟨hBLe.base.demand.needObj hfl.2, hBLe.flags.needBigNat hfl.1⟩ hBoth
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ => simp at hsafe
      | base r1 =>
        cases toR with
        | bigNat =>
          cases r1 with
          | w32 | w64 => simp [isBigCoreRep, isNatCoreRep] at hcoreF
          | irr | «enum» _ | data _ => simp at hsafe
          | obj =>
            obtain ⟨_, s1, h1m, hco⟩ := bBind_ok_inv hco
            have hfl : s1.needBigNat = true ∧ s1.base.demand.needObj = true := by
              have hd : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ s, fM s = .ok ((),
                    { s with needBigNat := true, needObjToKlimbs := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  s1.needBigNat = true ∧ s1.base.demand.needObj = true := fun _ hm hdef => by
                rw [hdef] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact ⟨rfl, rfl⟩
              exact hd _ h1m (fun _ => rfl)
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨_, rfl⟩ := hco
            exact absurd ⟨hBLe.base.demand.needObj hfl.2, hBLe.flags.needBigNat hfl.1⟩ hBoth
          | nat _ =>
            cases hbtvr with
            | nat hsm =>
              rename_i n
              have hnLim : n < natLimit := lt_of_lt_of_le hsm (Nat.min_le_right _ _)
              dsimp only at hco
              obtain ⟨_, s1, h1m, hco⟩ := bBind_ok_inv hco
              have hbn1 : s1.needBigNat = true := mkMarkBig h1m (fun _ => rfl)
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
              obtain ⟨rfl, rfl⟩ := hco
              have hbnF : bps.stFinal.needBigNat = true := hBLe.flags.needBigNat hbn1
              have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbnF
              obtain ⟨dK, pK, h', ext', hfnK, hlimK⟩ := (fw.kprim (Or.inr (Or.inr ht64))).klimbs_of_field_mk n h1 hnLim
              refine ⟨max d0 (dK + 1), pK, h', Nat.le_max_left _ _, ext', ?_,
                .bigNat (repLimbsC_toRepLimbs hlimK), fun hF => absurd hbnF (by rw [hF]; decide)⟩
              simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
              have hq : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
              rw [hq]
              exact mkF_call' hfnK (.cons (evE.mono (Nat.le_max_left _ _)) .nil)
                (Nat.lt_of_lt_of_le (Nat.lt_succ_self dK) (Nat.le_max_right _ _))
          | w8 =>
            cases hbtvr with
            | w8 hsm =>
              rename_i n
              have hnLim : n < natLimit := lt_trans hsm (by unfold natLimit; omega)
              dsimp only at hco
              obtain ⟨_, s1, h1m, hco⟩ := bBind_ok_inv hco
              have hbn1 : s1.needBigNat = true := mkMarkBig h1m (fun _ => rfl)
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
              obtain ⟨rfl, rfl⟩ := hco
              have hbnF : bps.stFinal.needBigNat = true := hBLe.flags.needBigNat hbn1
              have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbnF
              obtain ⟨dK, pK, h', ext', hfnK, hlimK⟩ := (fw.kprim (Or.inr (Or.inr ht64))).klimbs_of_field_mk n h1 hnLim
              refine ⟨max d0 (dK + 1), pK, h', Nat.le_max_left _ _, ext', ?_,
                .bigNat (repLimbsC_toRepLimbs hlimK), fun hF => absurd hbnF (by rw [hF]; decide)⟩
              simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
              have hq : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
              rw [hq]
              exact mkF_call' hfnK (.cons (evE.mono (Nat.le_max_left _ _)) .nil)
                (Nat.lt_of_lt_of_le (Nat.lt_succ_self dK) (Nat.le_max_right _ _))
          | w16 =>
            cases hbtvr with
            | w16 hsm =>
              rename_i n
              have hnLim : n < natLimit := lt_trans hsm (by unfold natLimit; omega)
              dsimp only at hco
              obtain ⟨_, s1, h1m, hco⟩ := bBind_ok_inv hco
              have hbn1 : s1.needBigNat = true := mkMarkBig h1m (fun _ => rfl)
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
              obtain ⟨rfl, rfl⟩ := hco
              have hbnF : bps.stFinal.needBigNat = true := hBLe.flags.needBigNat hbn1
              have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbnF
              obtain ⟨dK, pK, h', ext', hfnK, hlimK⟩ := (fw.kprim (Or.inr (Or.inr ht64))).klimbs_of_field_mk n h1 hnLim
              refine ⟨max d0 (dK + 1), pK, h', Nat.le_max_left _ _, ext', ?_,
                .bigNat (repLimbsC_toRepLimbs hlimK), fun hF => absurd hbnF (by rw [hF]; decide)⟩
              simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
              have hq : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
              rw [hq]
              exact mkF_call' hfnK (.cons (evE.mono (Nat.le_max_left _ _)) .nil)
                (Nat.lt_of_lt_of_le (Nat.lt_succ_self dK) (Nat.le_max_right _ _))
        | base r2 =>
          have hneR : r1 ≠ r2 := fun hEq => hsame (by subst hEq; simp)
          match r1, r2 with
          | .w32, _ | .w64, _ => simp [isBigCoreRep, isNatCoreRep] at hcoreF
          | _, .w32 | _, .w64 => simp [isBigCoreRep, isNatCoreRep] at hcoreT
          | .nat a, .nat b =>
            simp only [decide_eq_true_eq] at hsafe
            dsimp only at hco
            have htc := bLiftBase_ok_inv hco (fun _ _ => rfl)
            unfold TypedLower.coerceE at htc
            simp only [beq_iff_eq, hneR, ↓reduceIte] at htc
            have heq : e' = e := by split at htc <;> (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; exact htc.1.symm)
            subst heq
            cases hbtvr with
            | nat hsm => exact ⟨d0, .field (_ : F), h1, Nat.le_refl _, Heap.Extends.refl h1, evE, .nat (lt_of_lt_of_le hsm hsafe), hnoBN⟩
          | .w8, .nat b =>
            simp only [decide_eq_true_eq] at hsafe
            dsimp only at hco
            have htc := bLiftBase_ok_inv hco (fun _ _ => rfl)
            unfold TypedLower.coerceE at htc; simp only [beq_iff_eq, hneR, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc
            obtain ⟨rfl, _⟩ := htc
            cases hbtvr with
            | w8 hsm => exact ⟨d0, .field (_ : F), h1, Nat.le_refl _, Heap.Extends.refl h1, evE, .nat (lt_of_lt_of_le hsm hsafe), hnoBN⟩
          | .w8, .w16 =>
            dsimp only at hco
            have htc := bLiftBase_ok_inv hco (fun _ _ => rfl)
            unfold TypedLower.coerceE at htc; simp only [beq_iff_eq, hneR, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc
            obtain ⟨rfl, _⟩ := htc
            cases hbtvr with
            | w8 hsm => exact ⟨d0, .field (_ : F), h1, Nat.le_refl _, Heap.Extends.refl h1, evE, .w16 (lt_trans hsm (by decide)), hnoBN⟩
          | .w16, .nat b =>
            simp only [decide_eq_true_eq] at hsafe
            dsimp only at hco
            have htc := bLiftBase_ok_inv hco (fun _ _ => rfl)
            unfold TypedLower.coerceE at htc; simp only [beq_iff_eq, hneR, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc
            obtain ⟨rfl, _⟩ := htc
            cases hbtvr with
            | w16 hsm => exact ⟨d0, .field (_ : F), h1, Nat.le_refl _, Heap.Extends.refl h1, evE, .nat (lt_of_lt_of_le hsm hsafe), hnoBN⟩
          | .nat a, .w8 =>
            simp only [decide_eq_true_eq] at hsafe
            have ha : a ≤ 256 := by unfold natLimit at hsafe; omega
            dsimp only at hco
            have htc := bLiftBase_ok_inv hco (fun _ _ => rfl)
            unfold TypedLower.coerceE at htc
            simp only [beq_iff_eq, hneR, ↓reduceIte, ha, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc
            obtain ⟨rfl, _⟩ := htc
            cases hbtvr with
            | nat hsm => exact ⟨d0, .field (_ : F), h1, Nat.le_refl _, Heap.Extends.refl h1, evE, .w8 (lt_of_lt_of_le hsm hsafe), hnoBN⟩
          | .nat a, .w16 =>
            simp only [decide_eq_true_eq] at hsafe
            have ha : a ≤ 65536 := by unfold natLimit at hsafe; omega
            dsimp only at hco
            have htc := bLiftBase_ok_inv hco (fun _ _ => rfl)
            unfold TypedLower.coerceE at htc
            simp only [beq_iff_eq, hneR, ↓reduceIte, ha, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc
            obtain ⟨rfl, _⟩ := htc
            cases hbtvr with
            | nat hsm => exact ⟨d0, .field (_ : F), h1, Nat.le_refl _, Heap.Extends.refl h1, evE, .w16 (lt_of_lt_of_le hsm hsafe), hnoBN⟩
          | .irr, .obj =>
            dsimp only at hco
            have htc := bLiftBase_ok_inv hco (fun _ _ => rfl)
            unfold TypedLower.coerceE at htc
            simp only [beq_iff_eq, hneR, ↓reduceIte] at htc
            obtain ⟨_, _, _, htc⟩ := TypedForward.tBind_ok_inv htc
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc
            obtain ⟨rfl, _⟩ := htc
            cases hbtvr
            refine ⟨d0, .construct objQName "E" [], h1, Nat.le_refl _, Heap.Extends.refl h1, ?_, .obj .erased,
              fun hF => ⟨(hnoBN hF).1, noObjBNVal_of_nonObjCtor (Or.inr (by decide)) rfl⟩⟩
            simp only [seqE, erasedE, mk, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
              Aiur.Generic.Pattern.map, qualifyName_obj]
            exact .letValue (bindings := []) evE (by simp [World.matchPattern, matchPatternWith])
              (by simpa [instanceName, Instance.symbol] using
                (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
                  (name := objQName) (typeArgs := some []) (ctor := "E") (before := h1) .nil))
          | .nat _, .obj =>
            dsimp only at hco
            have htc := bLiftBase_ok_inv hco (fun _ _ => rfl)
            unfold TypedLower.coerceE at htc
            simp only [beq_iff_eq, hneR, ↓reduceIte] at htc
            obtain ⟨_, _, _, htc⟩ := TypedForward.tBind_ok_inv htc
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc
            obtain ⟨rfl, _⟩ := htc
            cases hbtvr with
            | nat hsm =>
              rename_i n
              refine ⟨d0, .construct objQName "N" [.field (n : F)], h1, Nat.le_refl _, Heap.Extends.refl h1, ?_,
                .obj (.nat (lt_of_lt_of_le hsm (Nat.min_le_right _ _))),
                fun hF => ⟨(hnoBN hF).1, noObjBNVal_of_nonObjCtor (Or.inr (by decide)) (by simp [noObjBNVals, noObjBNVal])⟩⟩
              simp only [natE, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj]
              simpa [qualifyExprF, instanceName, Instance.symbol] using
                (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
                  (name := objQName) (typeArgs := some []) (ctor := "N") (before := h) (.cons evE .nil))
          | .w8, .obj =>
            dsimp only at hco
            have htc := bLiftBase_ok_inv hco (fun _ _ => rfl)
            unfold TypedLower.coerceE at htc
            simp only [beq_iff_eq, hneR, ↓reduceIte] at htc
            obtain ⟨_, _, _, htc⟩ := TypedForward.tBind_ok_inv htc
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc
            obtain ⟨rfl, _⟩ := htc
            cases hbtvr with
            | w8 hsm =>
              rename_i n
              refine ⟨d0, .construct objQName "N" [.field (n : F)], h1, Nat.le_refl _, Heap.Extends.refl h1, ?_,
                .obj (.nat (lt_trans hsm (by unfold natLimit; omega))),
                fun hF => ⟨(hnoBN hF).1, noObjBNVal_of_nonObjCtor (Or.inr (by decide)) (by simp [noObjBNVals, noObjBNVal])⟩⟩
              simp only [natE, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj]
              simpa [qualifyExprF, instanceName, Instance.symbol] using
                (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
                  (name := objQName) (typeArgs := some []) (ctor := "N") (before := h) (.cons evE .nil))
          | .w16, .obj =>
            dsimp only at hco
            have htc := bLiftBase_ok_inv hco (fun _ _ => rfl)
            unfold TypedLower.coerceE at htc
            simp only [beq_iff_eq, hneR, ↓reduceIte] at htc
            obtain ⟨_, _, _, htc⟩ := TypedForward.tBind_ok_inv htc
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc
            obtain ⟨rfl, _⟩ := htc
            cases hbtvr with
            | w16 hsm =>
              rename_i n
              refine ⟨d0, .construct objQName "N" [.field (n : F)], h1, Nat.le_refl _, Heap.Extends.refl h1, ?_,
                .obj (.nat (lt_trans hsm (by unfold natLimit; omega))),
                fun hF => ⟨(hnoBN hF).1, noObjBNVal_of_nonObjCtor (Or.inr (by decide)) (by simp [noObjBNVals, noObjBNVal])⟩⟩
              simp only [natE, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj]
              simpa [qualifyExprF, instanceName, Instance.symbol] using
                (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
                  (name := objQName) (typeArgs := some []) (ctor := "N") (before := h) (.cons evE .nil))
          | .enum ind, .obj =>
            dsimp only at hco
            have htc := bLiftBase_ok_inv hco (fun _ _ => rfl)
            unfold TypedLower.coerceE at htc
            simp only [beq_iff_eq, hneR, ↓reduceIte] at htc
            obtain ⟨_, s1, _, htc⟩ := TypedForward.tBind_ok_inv htc
            cases hbtvr with
            | enumVal henum hmem atIdx keyEq har =>
              simp only [henum] at htc
              obtain ⟨arms, s2, harms, htc⟩ := TypedForward.tBind_ok_inv htc
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc
              obtain ⟨rfl, _⟩ := htc
              refine ⟨d0, .construct objQName (ctorNameOf _ _) [], h1, Nat.le_refl _, Heap.Extends.refl h1,
                eval_enumToObj_fwd bps.keysNd henum hmem atIdx keyEq har harms evE,
                .obj (.ctor atIdx keyEq (by simp [har]) .nil),
                fun hF => ⟨(hnoBN hF).1, noObjBNVal_of_nonObjCtor (Or.inr (BigNatWholeProof.ctorNameOf_ne_BN _ _)) rfl⟩⟩
          | .obj, .irr =>
            dsimp only at hco
            have htc := bLiftBase_ok_inv hco (fun _ _ => rfl)
            unfold TypedLower.coerceE at htc
            simp only [beq_iff_eq, hneR, ↓reduceIte] at htc
            obtain ⟨_, _, _, htc⟩ := TypedForward.tBind_ok_inv htc
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc
            obtain ⟨rfl, _⟩ := htc
            cases hbtvr with
            | obj hbvr =>
              cases v with
              | erased =>
                cases hbvr
                refine ⟨d0, .tuple [], h1, Nat.le_refl _, Heap.Extends.refl h1, ?_, .irr,
                  fun hF => ⟨(hnoBN hF).1, rfl⟩⟩
                simp only [matchE, pC, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                refine .matchValue (bindings := []) (body := .tuple []) (by simpa [qualifyExprF] using evE)
                  (by
                    rw [TypedForward.map_qualifyArmsF_fwd]
                    have hmpE : world.matchPattern [] h1 (.construct (.named objQName []) "E" [])
                        (.construct objQName "E" []) = .ok (some []) :=
                      matchPattern_ctor_binds [] [] rfl
                    simp only [List.map, qualifyPatF, qualifyPat, qualifyTy, objTy, Aiur.Generic.Pattern.map,
                      qualifyName_obj, SourceSemantics.selectArm, bind, Except.bind, hmpE,
                      pure, Except.pure, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map])
                  (.tuple .nil)
              | _ => cases htok
          | .obj, .enum ind =>
            dsimp only at hco
            have htc := bLiftBase_ok_inv hco (fun _ _ => rfl)
            unfold TypedLower.coerceE at htc
            simp only [beq_iff_eq, hneR, ↓reduceIte] at htc
            obtain ⟨_, s1, _, htc⟩ := TypedForward.tBind_ok_inv htc
            cases v with
            | ctor c fs =>
              cases fs with
              | cons _ _ => exact False.elim htok
              | nil =>
                dsimp [BFwdTargetOk] at htok
                obtain ⟨ks, idx, entry, henum, hmem, atIdx, keyEq, har⟩ := htok
                simp only [henum] at htc
                obtain ⟨arms, s2, harms, htc⟩ := TypedForward.tBind_ok_inv htc
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc
                obtain ⟨rfl, _⟩ := htc
                cases hbtvr with
                | obj hbvr =>
                  cases hbvr with
                  | ctor atIdx' keyEq' _ hbv0 =>
                    have hce1 : Lower.ctorEntry? P c.key = some (idx, entry) :=
                      keyEq ▸ Lower.ctorEntry?_complete bps.keysNd atIdx
                    have hce2 : Lower.ctorEntry? P c.key = some (_, _) :=
                      keyEq' ▸ Lower.ctorEntry?_complete bps.keysNd atIdx'
                    rw [hce1] at hce2; cases hce2; cases hbv0
                    refine ⟨d0, .construct (enumQName ind) (ctorNameOf idx c.key) [], h1, Nat.le_refl _, Heap.Extends.refl h1,
                      eval_objToEnum_fwd bps.keysNd hmem atIdx keyEq harms evE,
                      .enumVal henum hmem atIdx keyEq har,
                      fun hF => ⟨(hnoBN hF).1, noObjBNVal_of_nonObjCtor (Or.inr (BigNatWholeProof.ctorNameOf_ne_BN idx c.key)) rfl⟩⟩
            | _ => exact False.elim htok
          | .data d, .obj =>
            dsimp only at hco
            by_cases hvd : (bigFast P cert).validDataArr.getD d false = true
            · simp only [hvd, ↓reduceIte] at hco
              obtain ⟨_, s1, h1m, hco⟩ := bBind_ok_inv hco
              have hfl : s1.base.demand.needObj = true ∧ s1.base.demand.needDataCoerce = true := by
                have hd : ∀ (fM : (Demand → Demand) → BLowerM Unit) (u : Demand → Demand),
                    fM u st = .ok ((), s1) →
                    (∀ u' s, fM u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
                    (u st.base.demand).needObj = true ∧ (u st.base.demand).needDataCoerce = true →
                    s1.base.demand.needObj = true ∧ s1.base.demand.needDataCoerce = true := fun _ _ hm hdef hres => by
                  rw [hdef] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact hres
                exact hd _ _ h1m (fun _ _ => rfl) ⟨rfl, rfl⟩
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
              obtain ⟨rfl, rfl⟩ := hco
              have hobjF : bps.stFinal.base.demand.needObj = true := hBLe.base.demand.needObj hfl.1
              have hobjLp : lp.demand.needObj = true := bps.hDemand.symm ▸ hobjF
              have hdcLp : lp.demand.needDataCoerce = true := bps.hDemand.symm ▸ hBLe.base.demand.needDataCoerce hfl.2
              have hbnF : bps.stFinal.needBigNat = false := by
                cases hb : bps.stFinal.needBigNat with
                | false => rfl
                | true => exact absurd ⟨hobjF, hb⟩ hBoth
              obtain ⟨hh1, hw1⟩ := hnoBN hbnF
              obtain ⟨dFn, w', h', ext', hfn, hbvr', hh', hw'⟩ :=
                evalFnN_bigDataToObj_noBN_fwd fw bps hfok hobjLp hdcLp hbnF
                  (TypedForward.valDepth v) d v w h1 (Nat.le_refl _) hvd hh1 hw1 hbtvr
              refine ⟨max d0 (dFn + 1), w', h', Nat.le_max_left _ _, ext', ?_, .obj hbvr', fun _ => ⟨hh', hw'⟩⟩
              simp only [callE, qualifyExprF, qualifyExpr, TypedGadgets.qualifyName_dataToObjFnName, Aiur.Generic.Expr.map, List.map]
              exact mkF_call' hfn (.cons (evE.mono (Nat.le_max_left _ _)) .nil)
                (Nat.lt_of_lt_of_le (Nat.lt_succ_self dFn) (Nat.le_max_right _ _))
            · simp only [hvd, Bool.false_eq_true, ↓reduceIte] at hco
              exact False.elim (bLift_err_elim hco (fun _ _ => rfl))
          | .obj, .data d =>
            dsimp only at hco
            by_cases hvd : (bigFast P cert).validDataArr.getD d false = true
            · simp only [hvd, ↓reduceIte] at hco
              obtain ⟨_, s1, h1m, hco⟩ := bBind_ok_inv hco
              have hfl : s1.base.demand.needObj = true ∧ s1.base.demand.needDataCoerce = true := by
                have hd : ∀ (fM : (Demand → Demand) → BLowerM Unit) (u : Demand → Demand),
                    fM u st = .ok ((), s1) →
                    (∀ u' s, fM u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
                    (u st.base.demand).needObj = true ∧ (u st.base.demand).needDataCoerce = true →
                    s1.base.demand.needObj = true ∧ s1.base.demand.needDataCoerce = true := fun _ _ hm hdef hres => by
                  rw [hdef] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact hres
                exact hd _ _ h1m (fun _ _ => rfl) ⟨rfl, rfl⟩
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
              obtain ⟨rfl, rfl⟩ := hco
              have hobjF : bps.stFinal.base.demand.needObj = true := hBLe.base.demand.needObj hfl.1
              have hobjLp : lp.demand.needObj = true := bps.hDemand.symm ▸ hobjF
              have hdcLp : lp.demand.needDataCoerce = true := bps.hDemand.symm ▸ hBLe.base.demand.needDataCoerce hfl.2
              have hbnF : bps.stFinal.needBigNat = false := by
                cases hb : bps.stFinal.needBigNat with
                | false => rfl
                | true => exact absurd ⟨hobjF, hb⟩ hBoth
              obtain ⟨hh1, hw1⟩ := hnoBN hbnF
              have hfits : BigValFitsData P cert plan (bigFast P cert) false d v := by
                simpa [BFwdTargetOk, hbnF] using htok
              cases hbtvr with
              | obj hbvr =>
                obtain ⟨dFn, w', h', ext', hfn, hbtvr', hh', hw'⟩ :=
                  evalFnN_bigObjToData_noBN_fwd fw bps hfok hobjLp hdcLp hbnF
                    (TypedForward.valDepth v) d v w h1 (Nat.le_refl _) hvd hh1 hw1 hfits hbvr
                refine ⟨max d0 (dFn + 1), w', h', Nat.le_max_left _ _, ext', ?_, hbtvr', fun _ => ⟨hh', hw'⟩⟩
                simp only [callE, qualifyExprF, qualifyExpr, TypedGadgets.qualifyName_objToDataFnName, Aiur.Generic.Expr.map, List.map]
                exact mkF_call' hfn (.cons (evE.mono (Nat.le_max_left _ _)) .nil)
                  (Nat.lt_of_lt_of_le (Nat.lt_succ_self dFn) (Nat.le_max_right _ _))
            · simp only [hvd, Bool.false_eq_true, ↓reduceIte] at hco
              exact False.elim (bLift_err_elim hco (fun _ _ => rfl))
          | .irr, .irr | .irr, .nat _ | .irr, .w8 | .irr, .w16 | .irr, .enum _ | .irr, .data _
          | .nat _, .irr | .nat _, .enum _ | .nat _, .data _
          | .w8, .irr | .w8, .w8 | .w8, .enum _ | .w8, .data _
          | .w16, .irr | .w16, .w8 | .w16, .w16 | .w16, .enum _ | .w16, .data _
          | .enum _, .irr | .enum _, .nat _ | .enum _, .w8 | .enum _, .w16 | .enum _, .enum _ | .enum _, .data _
          | .data _, .irr | .data _, .nat _ | .data _, .w8 | .data _, .w16 | .data _, .enum _ | .data _, .data _
          | .obj, .nat _ | .obj, .w8 | .obj, .w16 | .obj, .obj =>
            simp at hsafe


/-- Zero-vacuity forward simulation of `tArgBigRaw` (with `noObjBNHeap`/`noObjBNVal` preservation). -/
theorem eval_tArgBigRaw_fwd
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {a : Arg} {v : Fir.Val} {e : Lower.Expr} {r : BigRep} {st st' : BState}
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgCovered vm locals a)
    (hvmCore : BVarMapBigCore vm)
    (harg : tArgBigRaw vm a st = .ok ((e, r), st'))
    (hBLe : BStateLe st' bps.stFinal)
    (heval : a.eval ρ = some v)
    (hnoBN : bps.stFinal.needBigNat = false → NoObjBNEnv h locals) :
    BStateLe st st' ∧ isBigCoreRep r = true ∧
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' r v w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) := by
  have hle : BStateLe st st' := (tArgBigRaw_spec harg).1
  cases a with
  | var x =>
    unfold tArgBigRaw at harg
    cases hl : vm.lookup x with
    | none => simp only [hl] at harg; exact False.elim (bLift_err_elim harg (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := harg
      obtain ⟨w, hloc⟩ := hcov nx rx hl
      obtain ⟨v', hv', hbtvr'⟩ := henv.rel x nx rx w hl hloc
      simp only [Fir.Arg.eval] at heval
      rw [hv', Option.some.injEq] at heval; subst heval
      refine ⟨hle, hvmCore x nx rx hl, 0, w, h, Heap.Extends.refl h, ?_, hbtvr',
        fun hF => ⟨(hnoBN hF).1, (hnoBN hF).2 nx w hloc⟩⟩
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var hloc
  | lit l =>
    cases l with
    | nat n =>
      unfold tArgBigRaw at harg
      by_cases hn : n < natLimit
      · simp only [hn, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := harg
        simp only [Fir.Arg.eval, Option.some.injEq] at heval; subst heval
        refine ⟨hle, rfl, 0, .field (n : F), h, Heap.Extends.refl h, ?_,
          .nat (Nat.lt_min.mpr ⟨by omega, hn⟩), fun hF => ⟨(hnoBN hF).1, rfl⟩⟩
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .literal
      · simp only [hn, ↓reduceIte] at harg
        obtain ⟨_, s1, h1m, harg⟩ := bBind_ok_inv harg
        have hbn1 : s1.needBigNat = true := by
          have hd : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
              (∀ s, fM s = .ok ((),
                { s with needBigNat := true, base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
              s1.needBigNat = true := fun _ hm hdef => by
            rw [hdef] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); rfl
          exact hd _ h1m (fun _ => rfl)
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := harg
        simp only [Fir.Arg.eval, Option.some.injEq] at heval; subst heval
        have hbnF : bps.stFinal.needBigNat = true := hBLe.flags.needBigNat hbn1
        have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbnF
        obtain ⟨dK, pK, h', ext', evK, hlimK⟩ :=
          evalExprN_natToKlimbsExpr_fwd (fw.kprim (Or.inr (Or.inr ht64))) (locals := locals) n h
        exact ⟨hle, rfl, dK, pK, h', ext', evK, .bigNat (repLimbsC_toRepLimbs hlimK),
          fun hF => absurd hbnF (by rw [hF]; decide)⟩
    | str s =>
      unfold tArgBigRaw at harg
      obtain ⟨_, s1, _, harg⟩ := bBind_ok_inv harg
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := harg
      simp only [Fir.Arg.eval, Option.some.injEq] at heval; subst heval
      by_cases hbnF : bps.stFinal.needBigNat = false
      · obtain ⟨wb, h', ext', evB, hrepB, hh', hwbNB⟩ :=
          noObjBNHeap_bytesE_fwd (world := world) (d := 0) (locals := locals) s.toUTF8.toList h (hnoBN hbnF).1
        refine ⟨hle, rfl, 0, .construct objQName "S" [wb], h', ext', ?_, .obj (.str hrepB),
          fun _ => ⟨hh', noObjBNVal_of_nonObjCtor (Or.inr (by decide)) (by simp [noObjBNVals, hwbNB])⟩⟩
        simpa [strE, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj,
          instanceName, Instance.symbol] using
          (EvalExprN.construct (world := world) (d := 0) (types := []) (locals := locals)
            (name := objQName) (typeArgs := some []) (ctor := "S") (before := h) (.cons evB .nil))
      · obtain ⟨wb, h', ext', evB, hrepB⟩ :=
          TypedForward.evalExprN_bytesE_fwd (world := world) (d := 0) (locals := locals) s.toUTF8.toList h
        refine ⟨hle, rfl, 0, .construct objQName "S" [wb], h', ext', ?_, .obj (.str hrepB),
          fun hF => absurd hF hbnF⟩
        simpa [strE, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj,
          instanceName, Instance.symbol] using
          (EvalExprN.construct (world := world) (d := 0) (types := []) (locals := locals)
            (name := objQName) (typeArgs := some []) (ctor := "S") (before := h) (.cons evB .nil))
  | erased =>
    unfold tArgBigRaw at harg
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := harg
    simp only [Fir.Arg.eval, Option.some.injEq] at heval; subst heval
    refine ⟨hle, rfl, 0, .tuple [], h, Heap.Extends.refl h, ?_, .irr, fun hF => ⟨(hnoBN hF).1, rfl⟩⟩
    simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using
      (EvalExprN.tuple (world := world) (d := 0) (types := []) (locals := locals) (before := h) .nil)


/-- **Zero-Vacuity Forward Simulation of `BigNatLower.tArgBigE`**:
calls `BigNatForward.World.eval_tArgBigE_complete` directly when `needObj = true ∧ needBigNat = true`,
and composes `eval_tArgBigRaw_fwd` + `eval_coerceBigE_fwd` otherwise. -/
theorem eval_tArgBigE_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {a : Arg} {target : BigRep} {v : Fir.Val} {e : Lower.Expr} {st st' : BState}
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgCovered vm locals a)
    (hvmCore : BVarMapBigCore vm)
    (htCore : isBigCoreRep target = true)
    (hsafe : BigArgSafe vm a target)
    (harg : tArgBigE (BigCx.mk { P := P, cert := cert, feat := scanFeatures P, sched := sched }
      plan (bigFast P cert)) vm a target st = .ok (e, st'))
    (hBLe : BStateLe st' bps.stFinal)
    (heval : a.eval ρ = some v)
    (hnoBN : bps.stFinal.needBigNat = false → NoObjBNEnv h locals)
    (hlimNoBN : bps.stFinal.needBigNat = false → ValWithinLimit v)
    (htok : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target v) :
    BStateLe st st' ∧
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' target v w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) := by
  by_cases hBoth : bps.stFinal.base.demand.needObj = true ∧ bps.stFinal.needBigNat = true
  · obtain ⟨hle, d, w, h', ext', ev', hbtvr'⟩ :=
      eval_tArgBigE_complete fc fw bps hfok
        (Or.inl (bps.hHasObjBN hBoth.1 hBoth.2))
        (fun hF => absurd hBoth.2 (by rw [hF]; decide))
        henv hcov hsafe
        (fun ⟨x, nx, hl⟩ => by have hc := hvmCore x nx _ hl; simp [isBigCoreRep, isNatCoreRep] at hc)
        harg hBLe heval hlimNoBN htok
    exact ⟨hle, d, w, h', ext', ev', hbtvr', fun hF => absurd hBoth.2 (by rw [hF]; decide)⟩
  · have hle : BStateLe st st' := (BigNatWholeProof.tArgBigE_spec harg).1
    refine ⟨hle, ?_⟩
    have hFallback :
        (tArgBigRaw vm a >>= fun p => coerceBigE
          (BigCx.mk { P := P, cert := cert, feat := scanFeatures P, sched := sched } plan (bigFast P cert))
          p.2 target p.1) st = .ok (e, st') →
        (∀ r0 e0 s1, tArgBigRaw vm a st = .ok ((e0, r0), s1) → isSafeCoerceBig r0 target = true) →
        ∃ d w h', Heap.Extends h h' ∧
          EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
          BTVR P cert plan (bigFast P cert) h' target v w ∧
          (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) := by
      intro hbind hsafeRaw
      obtain ⟨⟨e0, r0⟩, st1, hraw, hco⟩ := bBind_ok_inv hbind
      have hle12 : BStateLe st1 st' := (BigNatWholeProof.coerceBigE_spec hco).1
      obtain ⟨_, hr0Core, d0, w0, h1, ext01, ev0, hbtvr0, hnb1⟩ :=
        eval_tArgBigRaw_fwd fw bps henv hcov hvmCore hraw (hle12.trans hBLe) heval hnoBN
      obtain ⟨d1, w', h', _, ext12, ev', hbtvr', hnb2⟩ :=
        eval_coerceBigE_fwd fc fw bps hfok hco hr0Core htCore (hsafeRaw r0 e0 st1 hraw)
          hBLe hnb1 hlimNoBN htok ev0 hbtvr0
      exact ⟨d1, w', h', ext01.trans ext12, ev', hbtvr', hnb2⟩
    cases a with
    | lit l =>
      cases l with
      | nat n =>
        cases target with
        | bigNat =>
          unfold tArgBigE at harg
          obtain ⟨_, s1, h1m, harg⟩ := bBind_ok_inv harg
          have hbn1 : s1.needBigNat = true := by
            have hd : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                (∀ s, fM s = .ok ((),
                  { s with needBigNat := true, base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
                s1.needBigNat = true := fun _ hm hdef => by
              rw [hdef] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); rfl
            exact hd _ h1m (fun _ => rfl)
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
          obtain ⟨rfl, rfl⟩ := harg
          simp only [Fir.Arg.eval, Option.some.injEq] at heval; subst heval
          have hbnF : bps.stFinal.needBigNat = true := hBLe.flags.needBigNat hbn1
          have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbnF
          obtain ⟨dK, pK, h', ext', evK, hlimK⟩ :=
            evalExprN_natToKlimbsExpr_fwd (fw.kprim (Or.inr (Or.inr ht64))) (locals := locals) n h
          exact ⟨dK, pK, h', ext', evK, .bigNat (repLimbsC_toRepLimbs hlimK),
            fun hF => absurd hbnF (by rw [hF]; decide)⟩
        | base r2 =>
          cases r2 with
          | w64 => simp [isBigCoreRep, isNatCoreRep] at htCore
          | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
            apply hFallback harg
            intro r0 e0 s1 hraw
            unfold tArgBigRaw at hraw
            by_cases hn : n < natLimit
            · simp only [hn, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
              obtain ⟨⟨_, rfl⟩, _⟩ := hraw; simpa [BigArgSafe, hn] using hsafe
            · simp only [hn, ↓reduceIte] at hraw
              obtain ⟨_, _, _, hraw⟩ := bBind_ok_inv hraw
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
              obtain ⟨⟨_, rfl⟩, _⟩ := hraw; simpa [BigArgSafe, hn] using hsafe
      | str s =>
        apply hFallback harg
        intro r0 e0 s1 hraw
        unfold tArgBigRaw at hraw
        obtain ⟨_, _, _, hraw⟩ := bBind_ok_inv hraw
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
        obtain ⟨⟨_, rfl⟩, _⟩ := hraw; exact hsafe
    | var x =>
      apply hFallback harg
      intro r0 e0 s1 hraw
      unfold tArgBigRaw at hraw
      cases hl : vm.lookup x with
      | none => simp only [hl] at hraw; exact False.elim (bLift_err_elim hraw (fun _ _ => rfl))
      | some nr =>
        rcases nr with ⟨nx, rx⟩
        simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
        obtain ⟨⟨_, rfl⟩, _⟩ := hraw; exact hsafe nx rx hl
    | erased =>
      apply hFallback harg
      intro r0 e0 s1 hraw
      unfold tArgBigRaw at hraw
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨_, rfl⟩, _⟩ := hraw; exact hsafe


namespace Internal

theorem bStateLe_mapM_tArgBigE {cx : BigCx} {vm : BVarMap} :
    ∀ {pairs : List (Arg × BigRep)} {es : List Lower.Expr} {st0 st1 : BState},
      pairs.mapM (m := BLowerM) (fun p => tArgBigE cx vm p.1 p.2) st0 = .ok (es, st1) →
      BStateLe st0 st1
  | [], _, _, _, hm => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨_, rfl⟩ := hm; exact BStateLe.refl _
  | (a, r) :: tl, _, _, _, hm => by
    rw [List.mapM_cons] at hm
    obtain ⟨_, sa, h1, hm⟩ := bBind_ok_inv hm
    obtain ⟨_, sb, h2, hm⟩ := bBind_ok_inv hm
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨_, rfl⟩ := hm
    exact (BigNatWholeProof.tArgBigE_spec h1).1.trans (bStateLe_mapM_tArgBigE h2)


end Internal

/-- **Zero-Vacuity Forward Simulation of `tArgBigEs`** (list of BigNat arguments). -/
theorem eval_tArgBigEs_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    (hvmCore : BVarMapBigCore vm) :
    ∀ {as : List Arg} {targets : List BigRep} {vs : List Fir.Val} {es : List Lower.Expr}
      {st st' : BState} {h : Heap F},
      as.length = targets.length →
      (∀ r ∈ targets, isBigCoreRep r = true) →
      BEnvRel P cert plan (bigFast P cert) h vm ρ locals →
      BArgsCovered vm locals as →
      (∀ i (ha : i < as.length) (ht : i < targets.length), BigArgSafe vm as[i] targets[i]) →
      (as.zip targets).mapM (m := BLowerM)
        (fun p => tArgBigE (BigCx.mk { P := P, cert := cert, feat := scanFeatures P, sched := sched }
          plan (bigFast P cert)) vm p.1 p.2) st = .ok (es, st') →
      BStateLe st' bps.stFinal →
      Fir.evalArgs ρ as = some vs →
      (bps.stFinal.needBigNat = false → NoObjBNEnv h locals) →
      (bps.stFinal.needBigNat = false → ∀ v ∈ vs, ValWithinLimit v) →
      (∀ i (hi : i < targets.length) (hvi : i < vs.length),
        BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat targets[i] vs[i]) →
      BStateLe st st' ∧
      ∃ d ws h', Heap.Extends h h' ∧
        EvalArgsN world d [] locals (es.map (qualifyExprF F)) h ws h' ∧
        BTVRs P cert plan (bigFast P cert) h' targets vs ws ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVals ws = true)
  | [], [], vs, es, st, st', h, _, _, _, _, _, hmap, _, heval, hnoBN, _, _ => by
    simp only [List.zip_nil_left, List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    simp only [Fir.evalArgs, Option.some.injEq] at heval; subst heval
    exact ⟨BStateLe.refl _, 0, [], h, Heap.Extends.refl h, .nil, .nil, fun hF => ⟨(hnoBN hF).1, rfl⟩⟩
  | [], _ :: _, _, _, _, _, _, hlen, _, _, _, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen, _, _, _, _, _, _, _, _, _, _ => by simp at hlen
  | a :: atl, r :: rtl, vs, es, st, st', h, hlen, htCores, henv, hcov, hsafes, hmap, hBLe, heval, hnoBN, hlims, htoks => by
    simp only [List.zip_cons_cons, List.mapM_cons] at hmap
    obtain ⟨e0, st1, ha0, hmap⟩ := bBind_ok_inv hmap
    obtain ⟨etl, st2, htl, hmap⟩ := bBind_ok_inv hmap
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    simp only [Fir.evalArgs] at heval
    cases hv0 : a.eval ρ with
    | none => simp [hv0] at heval
    | some v0 =>
      cases hvtl : Fir.evalArgs ρ atl with
      | none => simp [hv0, hvtl] at heval
      | some vtl =>
        simp only [hv0, hvtl, Option.some.injEq] at heval; subst heval
        have hle12 : BStateLe st1 st2 := bStateLe_mapM_tArgBigE htl
        obtain ⟨hle01, d0, w0, h1, ext01, ev0, hbtvr0, hnb1⟩ :=
          eval_tArgBigE_fwd fc fw bps hfok henv (hcov a List.mem_cons_self) hvmCore
            (htCores r List.mem_cons_self) (hsafes 0 (by simp) (by simp))
            ha0 (hle12.trans hBLe) hv0 hnoBN (fun hF => hlims hF v0 List.mem_cons_self)
            (htoks 0 (by simp) (by simp))
        obtain ⟨_, d1, wtl, h2, ext12, evTl, hbtvrsTl, hnb2⟩ :=
          eval_tArgBigEs_fwd fc fw bps hfok hvmCore (by simpa using hlen)
            (fun r' hr' => htCores r' (List.mem_cons_of_mem _ hr'))
            (henv.extend ext01) (fun a' ha' => hcov a' (List.mem_cons_of_mem _ ha'))
            (fun i ha ht => hsafes (i + 1) (by simp; omega) (by simp; omega))
            htl hBLe hvtl (fun hF => (hnoBN hF).extend_heap (hnb1 hF).1)
            (fun hF u hu => hlims hF u (List.mem_cons_of_mem _ hu))
            (fun i hi hvi => htoks (i + 1) (by simp; omega) (by simp; omega))
        refine ⟨hle01.trans hle12, max d0 d1, w0 :: wtl, h2, ext01.trans ext12, ?_,
          .cons (hbtvr0.extend ext12) hbtvrsTl,
          fun hF => ⟨(hnb2 hF).1, by simp [noObjBNVals, (hnb1 hF).2, (hnb2 hF).2]⟩⟩
        simp only [List.map_cons]
        exact .cons (ev0.mono (Nat.le_max_left _ _)) (evTl.mono (Nat.le_max_right _ _))


end


end IxCC.AiurBackend.BigNatForward
