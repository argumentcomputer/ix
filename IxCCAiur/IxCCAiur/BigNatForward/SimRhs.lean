import IxCCAiur.BigNatForward.SimState
import IxCCAiur.BigNatForward.SimCoerce
import IxCCAiur.BigNatForward.SimScope

/-! # `BigNatForward` Forward Simulation Shard: `SimRhs` -/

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

/-- Forward simulation of `BigNatLower.stepDownBigNat` (countdown offset optimization on field-nat
predecessors). -/
private theorem eval_stepDownBigNat_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    {ρ : Env} {locals : Environment F Nat} {offs : OffMap} {h : Heap F}
    {x : Var} {nx : String} {rx target : BigRep} {m : Nat}
    {e : Lower.Expr} {xOff? : Option (String × Nat)} {st st' : BState}
    {fStep : BigCx → OffMap → Var → String → BigRep → BigRep → BLowerM (Lower.Expr × Option (String × Nat))}
    (hfStep : ∀ cx' offs' x' nx' rx' tgt', fStep cx' offs' x' nx' rx' tgt' =
      match offs'.lookup x' with
      | some (baseNm, d) =>
        if d < 256 then do
          let e ← coerceBigE cx' (.base (.nat rx'.fieldBound)) tgt' (subE (vE baseNm) (litE (d + 1)))
          let off? := match tgt' with | .base (.nat _) => some (baseNm, d + 1) | _ => none
          return (e, off?)
        else do
          let e ← coerceBigE cx' (.base (.nat rx'.fieldBound)) tgt' (subE (vE nx') (litE 1))
          let off? := match tgt' with | .base (.nat _) => some (nx', 1) | _ => none
          return (e, off?)
      | none => do
        let e ← coerceBigE cx' (.base (.nat rx'.fieldBound)) tgt' (subE (vE nx') (litE 1))
        let off? := match tgt' with | .base (.nat _) => some (nx', 1) | _ => none
        return (e, off?))
    (hstep : fStep { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      offs x nx rx target st = .ok ((e, xOff?), st'))
    (hBLe : BStateLe st' bps.stFinal)
    (hρ : ρ.get? x = some (.lit (.nat (m + 1))))
    (hloc : locals.find? (·.1 == nx) = some (nx, .field ((m + 1 : Nat) : F)))
    (hmBound : m + 1 < min rx.fieldBound natLimit)
    (hoffs : OffsFwdRel ρ locals offs)
    (htCore : isBigCoreRep target = true)
    (hsafe : isSafeCoerceBig (.base (.nat rx.fieldBound)) target = true)
    (hnoBN : bps.stFinal.needBigNat = false → NoObjBNEnv h locals)
    (htok : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target (.lit (.nat m))) :
    BStateLe st st' ∧
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' target (.lit (.nat m)) w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
      (∀ baseNm offD, xOff? = some (baseNm, offD) →
        m + offD < natLimit ∧
        locals.find? (·.1 == baseNm) = some (baseNm, .field ((m + offD : Nat) : F))) := by
  have hmLtMin : m < min rx.fieldBound natLimit := Nat.lt_trans (Nat.lt_succ_self m) hmBound
  have hmLim : m < natLimit := (Nat.lt_min.mp hmLtMin).2
  have hnLim : m + 1 < natLimit := (Nat.lt_min.mp hmBound).2
  have hSubNx : EvalExprN world 0 [] locals (qualifyExprF F (subE (vE nx) (litE 1))) h (.field (m : F)) h := by
    simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    have hEq : ((m + 1 : Nat) : F) - (1 : F) = (m : F) := by push_cast; ring
    have hlit : EvalExprN world 0 [] locals (.literal (1 : F)) h (.field (1 : F)) h := .literal
    simpa [hEq] using mkF_sub (.var hloc) hlit
  have hFallback : ∀ (hdo : (do
      let e0 ← coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
        (.base (.nat rx.fieldBound)) target (subE (vE nx) (litE 1))
      let off? := match target with | .base (.nat _) => some (nx, 1) | _ => none
      return (e0, off?)) st = .ok ((e, xOff?), st')),
      BStateLe st st' ∧
      ∃ d w h', Heap.Extends h h' ∧
        EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        BTVR P cert plan (bigFast P cert) h' target (.lit (.nat m)) w ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
        (∀ baseNm offD, xOff? = some (baseNm, offD) →
          m + offD < natLimit ∧
          locals.find? (·.1 == baseNm) = some (baseNm, .field ((m + offD : Nat) : F))) := by
    intro hdo
    obtain ⟨e0, s1, hco, hret⟩ := bBind_ok_inv hdo
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
    have hle := (BigNatWholeProof.coerceBigE_spec hco).1
    obtain ⟨d1, w', h', _, ext', ev', hbtvr', hnb'⟩ :=
      eval_coerceBigE_fwd fc fw bps hfok hco rfl htCore hsafe hBLe
        (fun hF => ⟨(hnoBN hF).1, rfl⟩) (fun _ => .nat hmLim) htok hSubNx (.nat hmLtMin)
    refine ⟨hle, d1, w', h', ext', ev', hbtvr', hnb', fun baseNm offD hEq => ?_⟩
    cases target with
    | bigNat => cases hEq
    | base rb =>
      cases rb with
      | nat _ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq; exact ⟨hnLim, hloc⟩
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => cases hEq
  rw [hfStep] at hstep
  cases hl : offs.lookup x with
  | none => rw [hl] at hstep; exact hFallback hstep
  | some bd =>
    rcases bd with ⟨baseNm, d0⟩
    rw [hl] at hstep
    by_cases hd : d0 < 256
    · simp only [hd, ↓reduceIte] at hstep
      obtain ⟨e0, s1, hco, hret⟩ := bBind_ok_inv hstep
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
      obtain ⟨n, hρn, hsum, hlocB⟩ := hoffs x baseNm d0 hl
      rw [hρ, Option.some.injEq] at hρn
      have hnEq : n = m + 1 := by cases hρn; rfl
      subst hnEq
      have hSubBase : EvalExprN world 0 [] locals
          (qualifyExprF F (subE (vE baseNm) (litE (d0 + 1)))) h (.field (m : F)) h := by
        simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        have hEq : ((m + 1 + d0 : Nat) : F) - ((d0 : F) + 1) = (m : F) := by push_cast; ring
        have hlit : EvalExprN world 0 [] locals (.literal ((d0 : F) + 1)) h (.field ((d0 : F) + 1)) h := .literal
        have hsub := mkF_sub (.var hlocB) hlit
        rw [hEq] at hsub
        simpa [Nat.cast_add, Nat.cast_one] using hsub
      have hle := (BigNatWholeProof.coerceBigE_spec hco).1
      obtain ⟨d1, w', h', _, ext', ev', hbtvr', hnb'⟩ :=
        eval_coerceBigE_fwd fc fw bps hfok hco rfl htCore hsafe hBLe
          (fun hF => ⟨(hnoBN hF).1, rfl⟩) (fun _ => .nat hmLim) htok hSubBase (.nat hmLtMin)
      refine ⟨hle, d1, w', h', ext', ev', hbtvr', hnb', fun bn od hEq => ?_⟩
      cases target with
      | bigNat => cases hEq
      | base rb =>
        cases rb with
        | nat _ =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 d0] using hlocB⟩
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => cases hEq
    · simp only [hd, ↓reduceIte] at hstep; exact hFallback hstep


private theorem dataCtorIdx_elim_pub
    {fDCI : DataDecl CtorKey → CtorKey → Option (Nat × List Shape)}
    {fGo : CtorKey → Nat → List (CtorKey × List Shape) → Option (Nat × List Shape)}
    {D : DataDecl CtorKey} {k : CtorKey} {Q : Option (Nat × List Shape) → Prop}
    (h : Q (fDCI D k))
    (hUnfold : ∀ D k, fDCI D k = match D.ctors with
      | [] => none
      | (k', fl) :: rest => if k' == k then some (0, fl) else fGo k 1 rest)
    (hNil : ∀ k i, fGo k i [] = none)
    (hCons : ∀ k i k' fl rest, fGo k i ((k', fl) :: rest) =
      if k' == k then some (i, fl) else fGo k (i + 1) rest) :
    Q (dataCtorIdxPub D k) := by
  have heq : fDCI D k = dataCtorIdxPub D k := by
    rw [hUnfold, dataCtorIdxPub]
    cases hcs : D.ctors with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨k', fl⟩
      simp only [dataCtorIdxPub.go]
      by_cases hk : (k' == k) = true
      · simp [hk]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        have aux : ∀ (xs : List (CtorKey × List Shape)) (i : Nat),
            fGo k i xs = dataCtorIdxPub.go k i xs := by
          intro xs; induction xs with
          | nil => intro i; rw [hNil]; rfl
          | cons hd' tl' ih =>
            rcases hd' with ⟨k'', fl'⟩
            intro i; rw [hCons, dataCtorIdxPub.go]
            by_cases hk' : (k'' == k) = true <;> simp [hk', ih]
        exact aux tl 1
  exact heq ▸ h


private theorem dataCtorIdxPub_of_getElem?_nodup
    {D : DataDecl CtorKey} {ci : Nat} {k : CtorKey} {fl : List Shape}
    (hnd : (D.ctors.map Prod.fst).Nodup) (hget : D.ctors[ci]? = some (k, fl)) :
    dataCtorIdxPub D k = some (ci, fl) := by
  have aux : ∀ (xs : List (CtorKey × List Shape)) (off i : Nat),
      (xs.map Prod.fst).Nodup → xs[i]? = some (k, fl) →
      dataCtorIdxPub.go k off xs = some (off + i, fl) := by
    intro xs; induction xs with
    | nil => intro _ _ _ hg; cases hg
    | cons hd tl ih =>
      rcases hd with ⟨k', fl'⟩
      intro off i hnd' hg
      simp only [List.map_cons, List.nodup_cons] at hnd'
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        simp [dataCtorIdxPub.go]
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hg
        have hne : k' ≠ k := by
          intro heq; subst heq
          have hm : (k', fl) ∈ tl := List.mem_of_getElem? hg
          exact hnd'.1 (List.mem_map.mpr ⟨(k', fl), hm, rfl⟩)
        simp only [dataCtorIdxPub.go, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using ih (off + 1) i' hnd'.2 hg
  simpa [dataCtorIdxPub] using aux D.ctors 0 ci hnd hget


private theorem bMark0_ok_inv {fM : BLowerM Unit} {u : BState → BState} {st st' : BState} {r : Unit}
    (h : fM st = .ok (r, st')) (hf : ∀ s, fM s = .ok ((), u s)) : st' = u st := by
  rw [hf] at h; exact (Prod.mk.inj (Except.ok.inj h)).2.symm


omit [Field F] [DecidableEq F] in
private theorem noObjBNVals_append (xs ys : List (SourceValue F)) :
    noObjBNVals (xs ++ ys) = (noObjBNVals xs && noObjBNVals ys) := by
  induction xs with
  | nil => simp [noObjBNVals]
  | cons x xs ih => simp [noObjBNVals, ih, Bool.and_assoc]


/-- Evaluate a list of constructor fields in `.base (.data d)` for `tRhsBigE`, producing
`EvalArgsN` and `BTVRDataFields`. -/
private theorem eval_ctor_data_fields_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {fid d ci : Nat} {D : DataDecl CtorKey} {cKey : CtorKey} {fl0 : List Shape}
    {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    (hD : cert.data? d = some D) (hci : D.ctors[ci]? = some (cKey, fl0))
    (hvmCore : BVarMapBigCore vm) (hvmDom : BVarMapDom vm ρ)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid vm)
    (hvmNotBig : bps.stFinal.needBigNat = false → ∀ p ∈ vm, p.2.2 ≠ .bigNat)
    (hvmValidData : ∀ p ∈ vm, ∀ d', p.2.2 = .base (.data d') → (bigFast P cert).validDataArr.getD d' false = true) :
    ∀ {fi : Nat} {as : List Arg} {fl : List Shape} {vs : List Fir.Val} {es : List Lower.Expr}
      {st st' : BState} {h : Heap F},
      as.length = fl.length →
      (∀ j (hj : j < fl.length), fl0[fi + j]? = some fl[j]) →
      BEnvRel P cert plan (bigFast P cert) h vm ρ locals →
      BArgsCovered vm locals as →
      ValsOk cert dummyEnc fl vs →
      Fir.evalArgs ρ as = some vs →
      ((as.zip fl).zipIdx fi).all (fun ((a, sh), idx) =>
        isSafeArgCoerceBigPub { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
          fid a (bigDataFieldRep plan (bigFast P cert) d ci idx sh)) = true →
      ((as.zip fl).zipIdx fi).all (fun ((a, sh), idx) =>
        litFitsBigTargetPub a (bigDataFieldRep plan (bigFast P cert) d ci idx sh)) = true →
      (∀ d', ((as.zip fl).zipIdx fi).any (fun ((a, sh), idx) =>
        argUsesObjToData { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
          fid d' a (bigDataFieldRep plan (bigFast P cert) d ci idx sh)) = true →
        usesObjToData P cert plan d' = true) →
      (((as.zip fl).zipIdx fi).mapM (m := BLowerM) fun ((a, sh), idx) => do
        let fr := bigDataFieldRep plan (bigFast P cert) d ci idx sh
        let ae ← tArgBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } vm a fr
        pure (if bigDataFieldNeedsPtr (bigFast P cert) d fr then .store ae else ae)) st = .ok (es, st') →
      BStateLe st' bps.stFinal →
      (bps.stFinal.needBigNat = false → NoObjBNEnv h locals) →
      BStateLe st st' ∧
      ∃ dE ws h', Heap.Extends h h' ∧
        EvalArgsN world dE [] locals (es.map (qualifyExprF F)) h ws h' ∧
        BTVRDataFields P cert plan (bigFast P cert) h' d ci fi fl vs ws ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVals ws = true)
  | fi, [], [], vs, es, st, st', h, _, _, _, _, _, hev, _, _, _, hmap, _, hnoBN => by
    simp only [List.zip_nil_left, List.zipIdx_nil, List.mapM, List.mapM.loop, pure, StateT.pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    simp only [Fir.evalArgs, Option.some.injEq] at hev; subst hev
    exact ⟨BStateLe.refl _, 0, [], h, Heap.Extends.refl h, .nil, .nil, fun hF => ⟨(hnoBN hF).1, rfl⟩⟩
  | _, [], _ :: _, _, _, _, _, _, hlen, _, _, _, _, _, _, _, _, _, _, _ => by cases hlen
  | _, _ :: _, [], _, _, _, _, _, hlen, _, _, _, _, _, _, _, _, _, _, _ => by cases hlen
  | fi, a :: at_, sh :: flt, vs, es, st, st', h, hlen, hidx, henv, hcov, hvsOk, hev, hsafeAll, hfitAll, husesAll, hmap, hBLe, hnoBN => by
    simp only [List.zip_cons_cons, List.zipIdx_cons, List.mapM_cons] at hmap
    obtain ⟨eHd, s1, hhd, hmap⟩ := bBind_ok_inv hmap
    obtain ⟨eTl, s2, htl, hmap⟩ := bBind_ok_inv hmap
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    obtain ⟨ae, s1a, hargA, hretA⟩ := bBind_ok_inv hhd
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hretA
    obtain ⟨rfl, rfl⟩ := hretA
    simp only [Fir.evalArgs] at hev
    cases ha : a.eval ρ with
    | none => simp [ha] at hev
    | some va =>
      simp only [ha] at hev
      cases hvt : Fir.evalArgs ρ at_ with
      | none => simp [hvt] at hev
      | some vt =>
        simp only [hvt, Option.some.injEq] at hev; subst hev
        cases hvsOk with
        | cons hvaOk hvtOk =>
          have hshAt : fl0[fi]? = some sh := by simpa using hidx 0 (Nat.zero_lt_succ _)
          obtain ⟨hrepSh, hcoreSh⟩ := (fastRepEnvOk_dataField dom.fastOk hD (List.mem_of_getElem? hci)).2 sh (List.mem_of_getElem? hshAt)
          set cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
          set fr := bigDataFieldRep plan (bigFast P cert) d ci fi sh
          have hfrCore : isBigCoreRep fr = true := by
            show isBigCoreRep (bigDataFieldRep plan (bigFast P cert) d ci fi sh) = true
            unfold bigDataFieldRep; rw [hrepSh]
            cases hr : repOf P cert (scanFeatures P) sh with
            | nat _ => by_cases hbp : plan.isBigDataField d ci fi = true <;> simp [hbp, isBigCoreRep, isNatCoreRep]
            | _ => rw [hr] at hcoreSh; simpa [isBigCoreRep] using hcoreSh
          have hmapLe : ∀ {xs : List ((Arg × Shape) × Nat)} {ys : List Lower.Expr} {sa sb : BState},
              (xs.mapM (m := BLowerM) fun ((a', sh'), idx') => do
                let fr' := bigDataFieldRep plan (bigFast P cert) d ci idx' sh'
                let ae' ← tArgBigE cx vm a' fr'
                pure (if bigDataFieldNeedsPtr (bigFast P cert) d fr' then .store ae' else ae')) sa = .ok (ys, sb) →
              BStateLe sa sb := by
            intro xs; induction xs with
            | nil =>
              intro ys sa sb hm
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
              obtain ⟨_, rfl⟩ := hm; exact BStateLe.refl _
            | cons p pt ihp =>
              intro ys sa sb hm; rw [List.mapM_cons] at hm
              obtain ⟨_, sA, h1, hm⟩ := bBind_ok_inv hm
              obtain ⟨_, sB, h2, hm⟩ := bBind_ok_inv hm
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
              obtain ⟨_, rfl⟩ := hm
              obtain ⟨_, sA', h1', hr1⟩ := bBind_ok_inv h1
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr1
              obtain ⟨_, rfl⟩ := hr1
              exact (BigNatWholeProof.tArgBigE_spec h1').1.trans (ihp h2)
          have hle12 : BStateLe s1a s2 := hmapLe htl
          simp only [List.zip_cons_cons, List.zipIdx_cons, List.all_cons, Bool.and_eq_true] at hsafeAll hfitAll
          have hsafeA0 : isSafeArgCoerceBigPub cx fid a fr = true := hsafeAll.1
          have hfitA0 : litFitsBigTargetPub a fr = true := hfitAll.1
          have hargA0 : tArgBigE cx vm a fr st = .ok (ae, s1a) := hargA
          have hsafeA : BigArgSafe vm a fr := bigArgSafe_of_static hvmMatch hfrCore hsafeA0
          have hlimNoBN : bps.stFinal.needBigNat = false → ValWithinLimit va := by
            intro hbnF
            cases a with
            | var x =>
              obtain ⟨⟨nx, rx⟩, hlook⟩ := Option.isSome_iff_exists.mp (hvmDom x va ha)
              obtain ⟨wx, hloc⟩ := hcov (.var x) List.mem_cons_self nx rx hlook
              obtain ⟨v', hv', hbtvr⟩ := henv.rel x nx rx wx hlook hloc
              simp only [Arg.eval] at ha; rw [hv', Option.some.injEq] at ha; subst ha
              exact btvr_valWithinLimit_of_noBN dom.fastOk
                (fun d0 D0 ci0 k0 fl0' fi0 sh0 hD0 hvd0 hci0 hfi0 hbig => by
                  have := bps.hDatasMarkFinal d0 D0 ci0 k0 fl0' fi0 sh0 hD0 hvd0 hci0 hfi0 hbig
                  rw [hbnF] at this; cases this)
                (hnoBN hbnF).1 hbtvr (hvmCore x nx rx hlook)
                (hvmNotBig hbnF _ (mem_of_lookup_eq_some_fwd hlook))
                (hvmValidData _ (mem_of_lookup_eq_some_fwd hlook)) ((hnoBN hbnF).2 nx wx hloc)
            | lit l =>
              cases l with
              | str _ => simp only [Arg.eval, Option.some.injEq] at ha; subst ha; exact .str _
              | nat n =>
                simp only [Arg.eval, Option.some.injEq] at ha; subst ha
                have hfit := hfitA0
                cases hfr : fr with
                | bigNat =>
                  have hargA1 := hargA0; rw [hfr] at hargA1; unfold tArgBigE at hargA1
                  obtain ⟨_, sM, h1m, hret'⟩ := bBind_ok_inv hargA1
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret'
                  obtain ⟨_, rfl⟩ := hret'
                  have hbn1 : sM.needBigNat = true := by rw [bMarkBigNat_ok_inv h1m (fun _ => rfl)]
                  have hbnF' := (hle12.trans hBLe).flags.needBigNat hbn1
                  rw [hbnF] at hbnF'; cases hbnF'
                | base rb =>
                  rw [hfr] at hfit hfrCore
                  unfold litFitsBigTargetPub at hfit
                  cases rb with
                  | w64 | w32 => simp [isBigCoreRep, isNatCoreRep] at hfrCore
                  | nat b =>
                    simp only [decide_eq_true_eq] at hfit
                    exact .nat (lt_of_lt_of_le hfit (Nat.min_le_right _ _))
                  | w8 => simp only [decide_eq_true_eq] at hfit; exact .nat (lt_trans hfit (by unfold natLimit; omega))
                  | w16 => simp only [decide_eq_true_eq] at hfit; exact .nat (lt_trans hfit (by unfold natLimit; omega))
                  | obj => simp only [decide_eq_true_eq] at hfit; exact .nat hfit
                  | irr | «enum» _ | data _ =>
                    have hsafe0 := hsafeA0
                    rw [hfr] at hsafe0; unfold isSafeArgCoerceBigPub bigArgRepOfPub isSafeCoerceBig at hsafe0
                    by_cases hn : n < natLimit
                    · exact .nat hn
                    · simp [hn] at hsafe0
            | erased => simp only [Arg.eval, Option.some.injEq] at ha; subst ha; exact .erased
          have htokA : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat fr va := by
            apply bFwdTargetOk_of_valOk_gen dom hvaOk hrepSh
            · cases hr : repOf P cert (scanFeatures P) sh with
              | nat b =>
                by_cases hbp : plan.isBigDataField d ci fi = true
                · exact Or.inr ⟨by simp [fr, bigDataFieldRep, hrepSh, hr, hbp], b, rfl⟩
                · exact Or.inl (by simp [fr, bigDataFieldRep, hrepSh, hr, hbp])
              | _ => exact Or.inl (by simp [fr, bigDataFieldRep, hrepSh, hr])
            · intro d' hfrEq
              by_cases hObjA : bigArgRepOfPub cx fid a = .base .obj
              · left
                refine ⟨husesAll d' ?_, hlimNoBN⟩
                simp only [List.zip_cons_cons, List.zipIdx_cons, List.any_cons, Bool.or_eq_true]
                left
                show argUsesObjToData cx fid d' a fr = true
                simp [argUsesObjToData, hObjA, hfrEq]
              · right
                cases a with
                | var x =>
                  obtain ⟨⟨nx, rx⟩, hlook⟩ := Option.isSome_iff_exists.mp (hvmDom x va ha)
                  obtain ⟨wx, hloc⟩ := hcov (.var x) List.mem_cons_self nx rx hlook
                  obtain ⟨v', hv', hbtvr⟩ := henv.rel x nx rx wx hlook hloc
                  simp only [Arg.eval] at ha; rw [hv', Option.some.injEq] at ha; subst ha
                  have hsafeX := hsafeA nx rx hlook
                  rw [hfrEq] at hsafeX
                  have hrxEq : rx = .base (.data d') := by
                    cases rx with
                    | bigNat => simp [isSafeCoerceBig] at hsafeX
                    | base rb =>
                      cases rb with
                      | data d0 =>
                        unfold isSafeCoerceBig at hsafeX
                        by_cases he : d0 = d'
                        · subst he; rfl
                        · simp [he] at hsafeX
                      | obj =>
                        have hEq := hvmMatch x nx (.base .obj) hlook
                        exact False.elim (hObjA hEq.symm)
                      | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ => simp [isSafeCoerceBig] at hsafeX
                  rw [hrxEq] at hbtvr
                  exact bigValFitsData_of_btvr dom.fastOk bps.stFinal.needBigNat hbtvr
                | lit l =>
                  cases l with
                  | str _ => exact False.elim (hObjA rfl)
                  | nat n =>
                    have hsafe0 := hsafeA0; rw [hfrEq] at hsafe0
                    unfold isSafeArgCoerceBigPub bigArgRepOfPub isSafeCoerceBig at hsafe0
                    by_cases hn : n < natLimit <;> simp [hn] at hsafe0
                | erased =>
                  have hsafe0 := hsafeA0; rw [hfrEq] at hsafe0
                  simp [isSafeArgCoerceBigPub, bigArgRepOfPub, isSafeCoerceBig] at hsafe0
          obtain ⟨hleA, d0, w0, h1, ext01, ev0, hbtvr0, hnb0⟩ :=
            eval_tArgBigE_fwd fc fw bps dom.fastOk henv (hcov a List.mem_cons_self) hvmCore hfrCore
              hsafeA hargA (hle12.trans hBLe) ha hnoBN hlimNoBN htokA
          have hnoBN1 : bps.stFinal.needBigNat = false → NoObjBNEnv h1 locals := fun hF =>
            (hnoBN hF).extend_heap (hnb0 hF).1
          have husesTl : ∀ d', ((at_.zip flt).zipIdx (fi + 1)).any (fun ((a', sh'), idx') =>
              argUsesObjToData cx fid d' a' (bigDataFieldRep plan (bigFast P cert) d ci idx' sh')) = true →
              usesObjToData P cert plan d' = true := fun d' h =>
            husesAll d' (by
              simp only [List.zip_cons_cons, List.zipIdx_cons, List.any_cons, Bool.or_eq_true]
              exact Or.inr h)
          by_cases hptrF : bigDataFieldNeedsPtr (bigFast P cert) d fr = true
          · let addr0 := h1.length
            let h1s : Heap F := h1 ++ [w0]
            have ext1s : Heap.Extends h1 h1s := ⟨[w0], rfl⟩
            have hget0 : h1s[addr0]? = some w0 := by simp [h1s, addr0]
            have hnb1s : bps.stFinal.needBigNat = false → NoObjBNEnv h1s locals := fun hF => by
              refine ⟨?_, (hnoBN hF).2⟩
              have hh1 := (hnb0 hF).1
              have hw0 := (hnb0 hF).2
              unfold noObjBNHeap at hh1 ⊢
              simp only [h1s, noObjBNVals_append, noObjBNVals, hw0, hh1, Bool.and_self]
            obtain ⟨hleTl, dTl, wtl, h2, ext12, evTl, hfieldsTl, hnbTl⟩ :=
              eval_ctor_data_fields_fwd fc fw bps dom hD hci hvmCore hvmDom hvmMatch hvmNotBig hvmValidData
                (Nat.succ.inj hlen)
                (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hidx (j + 1) (Nat.succ_lt_succ hj))
                (henv.extend (ext01.trans ext1s)) (fun x hx => hcov x (List.mem_cons_of_mem _ hx))
                hvtOk hvt hsafeAll.2 hfitAll.2 husesTl htl hBLe hnb1s
            have hget2 : h2[addr0]? = some w0 := by
              obtain ⟨suf, rfl⟩ := ext12
              rw [List.getElem?_append_left (by simp [h1s, addr0])]; exact hget0
            have hStoreEv : EvalExprN world d0 [] locals
                (qualifyExprF F (if bigDataFieldNeedsPtr (bigFast P cert) d fr then .store ae else ae))
                h (.ptr w0.type addr0) h1s := by
              rw [hptrF]; simp only [↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              exact .store ev0
            refine ⟨hleA.trans hleTl, max d0 dTl, .ptr w0.type addr0 :: wtl, h2,
              (ext01.trans ext1s).trans ext12, ?_, .consPtr hptrF hget2 (hbtvr0.extend (ext1s.trans ext12)) hfieldsTl,
              fun hF => ⟨(hnbTl hF).1, by simp [noObjBNVals, noObjBNVal, (hnbTl hF).2]⟩⟩
            simp only [List.map_cons]
            exact .cons (hStoreEv.mono (Nat.le_max_left _ _)) (evTl.mono (Nat.le_max_right _ _))
          · have hptrFF : bigDataFieldNeedsPtr (bigFast P cert) d fr = false := Bool.eq_false_iff.mpr hptrF
            obtain ⟨hleTl, dTl, wtl, h2, ext12, evTl, hfieldsTl, hnbTl⟩ :=
              eval_ctor_data_fields_fwd fc fw bps dom hD hci hvmCore hvmDom hvmMatch hvmNotBig hvmValidData
                (Nat.succ.inj hlen)
                (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hidx (j + 1) (Nat.succ_lt_succ hj))
                (henv.extend ext01) (fun x hx => hcov x (List.mem_cons_of_mem _ hx))
                hvtOk hvt hsafeAll.2 hfitAll.2 husesTl htl hBLe hnoBN1
            have hValEv : EvalExprN world d0 [] locals
                (qualifyExprF F (if bigDataFieldNeedsPtr (bigFast P cert) d fr then .store ae else ae))
                h w0 h1 := by
              rw [hptrFF]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ev0
            refine ⟨hleA.trans hleTl, max d0 dTl, w0 :: wtl, h2, ext01.trans ext12, ?_,
              .consInline hptrFF (hbtvr0.extend ext12) hfieldsTl,
              fun hF => ⟨(hnbTl hF).1, by simp [noObjBNVals, (hnb0 hF).2, (hnbTl hF).2]⟩⟩
            simp only [List.map_cons]
            exact .cons (hValEv.mono (Nat.le_max_left _ _)) (evTl.mono (Nat.le_max_right _ _))


/-- Evaluate a list of `.base .obj` constructor fields (each boxed + stored) for `tRhsBigE`. -/
private theorem eval_ctor_obj_fields_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {fid : FunId} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    (hvmCore : BVarMapBigCore vm) (hvmDom : BVarMapDom vm ρ)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid vm)
    (hvmNotBig : bps.stFinal.needBigNat = false → ∀ p ∈ vm, p.2.2 ≠ .bigNat)
    (hvmValidData : ∀ p ∈ vm, ∀ d', p.2.2 = .base (.data d') → (bigFast P cert).validDataArr.getD d' false = true) :
    ∀ {as : List Arg} {vs : List Fir.Val} {es : List Lower.Expr}
      {st st' : BState} {h : Heap F},
      BEnvRel P cert plan (bigFast P cert) h vm ρ locals →
      BArgsCovered vm locals as →
      Fir.evalArgs ρ as = some vs →
      as.all (isSafeArgCoerceBigPub { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
        fid · (.base .obj)) = true →
      as.all (litFitsBigTargetPub · (.base .obj)) = true →
      (as.mapM (m := BLowerM) fun a => do
        pure (.store (← tArgBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } vm a (.base .obj)))) st = .ok (es, st') →
      BStateLe st' bps.stFinal →
      (bps.stFinal.needBigNat = false → NoObjBNEnv h locals) →
      BStateLe st st' ∧
      ∃ dE ps h', Heap.Extends h h' ∧
        EvalArgsN world dE [] locals (es.map (qualifyExprF F)) h ps h' ∧
        BVRs P objQName bytesQName h' vs ps ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVals ps = true)
  | [], vs, es, st, st', h, _, _, hev, _, _, hmap, _, hnoBN => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    simp only [Fir.evalArgs, Option.some.injEq] at hev; subst hev
    exact ⟨BStateLe.refl _, 0, [], h, Heap.Extends.refl h, .nil, .nil, fun hF => ⟨(hnoBN hF).1, rfl⟩⟩
  | a :: at_, vs, es, st, st', h, henv, hcov, hev, hsafeAll, hfitAll, hmap, hBLe, hnoBN => by
    rw [List.mapM_cons] at hmap
    obtain ⟨eHd, s1, hhd, hmap⟩ := bBind_ok_inv hmap
    obtain ⟨eTl, s2, htl, hmap⟩ := bBind_ok_inv hmap
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    obtain ⟨ae, s1a, hargA, hretA⟩ := bBind_ok_inv hhd
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hretA
    obtain ⟨rfl, rfl⟩ := hretA
    simp only [Fir.evalArgs] at hev
    cases ha : a.eval ρ with
    | none => simp [ha] at hev
    | some va =>
      simp only [ha] at hev
      cases hvt : Fir.evalArgs ρ at_ with
      | none => simp [hvt] at hev
      | some vt =>
        simp only [hvt, Option.some.injEq] at hev; subst hev
        let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
        have hmapLe : ∀ {xs : List Arg} {ys : List Lower.Expr} {sa sb : BState},
            (xs.mapM (m := BLowerM) fun a' => do pure (.store (← tArgBigE cx vm a' (.base .obj)))) sa = .ok (ys, sb) →
            BStateLe sa sb := by
          intro xs; induction xs with
          | nil =>
            intro ys sa sb hm
            simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
            obtain ⟨_, rfl⟩ := hm; exact BStateLe.refl _
          | cons x xt ihx =>
            intro ys sa sb hm; rw [List.mapM_cons] at hm
            obtain ⟨_, sA, h1, hm⟩ := bBind_ok_inv hm
            obtain ⟨_, sB, h2, hm⟩ := bBind_ok_inv hm
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
            obtain ⟨_, rfl⟩ := hm
            obtain ⟨_, sA', h1', hr1⟩ := bBind_ok_inv h1
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr1
            obtain ⟨_, rfl⟩ := hr1
            exact (BigNatWholeProof.tArgBigE_spec h1').1.trans (ihx h2)
        have hle12 : BStateLe s1a s2 := hmapLe htl
        simp only [List.all_cons, Bool.and_eq_true] at hsafeAll hfitAll
        have hsafeA : BigArgSafe vm a (.base .obj) := bigArgSafe_of_static hvmMatch rfl hsafeAll.1
        have hlimNoBN : bps.stFinal.needBigNat = false → ValWithinLimit va := by
          intro hbnF
          cases a with
          | var x =>
            obtain ⟨⟨nx, rx⟩, hlook⟩ := Option.isSome_iff_exists.mp (hvmDom x va ha)
            obtain ⟨wx, hloc⟩ := hcov (.var x) List.mem_cons_self nx rx hlook
            obtain ⟨v', hv', hbtvr⟩ := henv.rel x nx rx wx hlook hloc
            simp only [Arg.eval] at ha; rw [hv', Option.some.injEq] at ha; subst ha
            exact btvr_valWithinLimit_of_noBN dom.fastOk
              (fun d0 D0 ci0 k0 fl0' fi0 sh0 hD0 hvd0 hci0 hfi0 hbig => by
                have := bps.hDatasMarkFinal d0 D0 ci0 k0 fl0' fi0 sh0 hD0 hvd0 hci0 hfi0 hbig
                rw [hbnF] at this; cases this)
              (hnoBN hbnF).1 hbtvr (hvmCore x nx rx hlook)
              (hvmNotBig hbnF _ (mem_of_lookup_eq_some_fwd hlook))
              (hvmValidData _ (mem_of_lookup_eq_some_fwd hlook)) ((hnoBN hbnF).2 nx wx hloc)
          | lit l =>
            cases l with
            | str _ => simp only [Arg.eval, Option.some.injEq] at ha; subst ha; exact .str _
            | nat n =>
              simp only [Arg.eval, Option.some.injEq] at ha; subst ha
              have hfit := hfitAll.1; simp only [litFitsBigTargetPub, decide_eq_true_eq] at hfit
              exact .nat hfit
          | erased => simp only [Arg.eval, Option.some.injEq] at ha; subst ha; exact .erased
        obtain ⟨hleA, d0, w0, h1, ext01, ev0, hbtvr0, hnb0⟩ :=
          eval_tArgBigE_fwd fc fw bps dom.fastOk henv (hcov a List.mem_cons_self) hvmCore rfl
            hsafeA hargA (hle12.trans hBLe) ha hnoBN hlimNoBN trivial
        cases hbtvr0 with
        | obj hvr0 =>
          let addr0 := h1.length
          let h1s : Heap F := h1 ++ [w0]
          have ext1s : Heap.Extends h1 h1s := ⟨[w0], rfl⟩
          have hget0 : h1s[addr0]? = some w0 := by simp [h1s, addr0]
          have hnb1s : bps.stFinal.needBigNat = false → NoObjBNEnv h1s locals := fun hF => by
            refine ⟨?_, (hnoBN hF).2⟩
            have hh1 := (hnb0 hF).1; have hw0 := (hnb0 hF).2
            unfold noObjBNHeap at hh1 ⊢
            simp only [h1s, noObjBNVals_append, noObjBNVals, hw0, hh1, Bool.and_self]
          obtain ⟨hleTl, dTl, ptl, h2, ext12, evTl, hvrsTl, hnbTl⟩ :=
            eval_ctor_obj_fields_fwd fc fw bps dom hvmCore hvmDom hvmMatch hvmNotBig hvmValidData
              (henv.extend (ext01.trans ext1s)) (fun x hx => hcov x (List.mem_cons_of_mem _ hx))
              hvt hsafeAll.2 hfitAll.2 htl hBLe hnb1s
          have hget2 : h2[addr0]? = some w0 := by
            obtain ⟨suf, rfl⟩ := ext12
            rw [List.getElem?_append_left (by simp [h1s, addr0])]; exact hget0
          have hStoreEv : EvalExprN world d0 [] locals (qualifyExprF F (.store ae))
              h (.ptr (.enum objQName) addr0) h1s := by
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
            rw [← BVR.type_eq hvr0]; exact .store ev0
          refine ⟨hleA.trans hleTl, max d0 dTl, .ptr (.enum objQName) addr0 :: ptl, h2,
            (ext01.trans ext1s).trans ext12, ?_, .cons hget2 (hvr0.extend (ext1s.trans ext12)) hvrsTl,
            fun hF => ⟨(hnbTl hF).1, by simp [noObjBNVals, noObjBNVal, (hnbTl hF).2]⟩⟩
          simp only [List.map_cons]
          exact .cons (hStoreEv.mono (Nat.le_max_left _ _)) (evTl.mono (Nat.le_max_right _ _))


private theorem eval_tRhsBigE_arg_arm (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {fid : FunId} {y : Var} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {h : Heap F} {a : Arg} {v : Fir.Val}
    {e : Lower.Expr} {xOff? : Option (String × Nat)} {st st' : BState}
    (hallow : bigAllowedRhs P (bigFast P cert) (Rhs.arg a) = true)
    (_hnoSucc : (match (Rhs.arg a) with | .ctor c _ => P.known.natSucc != some c.key | _ => true) = true)
    (hrepY : (bigFast P cert).repOf ((cert.fn fid).var y) = repOf P cert (scanFeatures P) ((cert.fn fid).var y))
    (hcoreY : isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn fid).var y)) = true)
    (hrhsOk : RhsOk P cert (cert.fn fid) (Rhs.arg a) ((cert.fn fid).var y))
    (henvOk : EnvOk cert dummyEnc (cert.fn fid) ρ)
    (hnoSuccEnv : NoRawNatSuccEnv P ρ)
    (hvmCore : BVarMapBigCore vm)
    (hvmDom : BVarMapDom vm ρ)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid vm)
    (hvmNotBig : bps.stFinal.needBigNat = false → ∀ p ∈ vm, p.2.2 ≠ .bigNat)
    (hvmValidData : ∀ p ∈ vm, ∀ d, p.2.2 = .base (.data d) → (bigFast P cert).validDataArr.getD d false = true)
    (_hfreshVm : TypedForward.NamesBelow (vm.map fun p => p.2.1) st.base.nextLocal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (_hnz : NzRel ρ nz)
    (hoffs : OffsFwdRel ρ locals offs)
    (_hloaded : BLoadedRel P cert plan (bigFast P cert) h ρ vm locals loaded)
    (hcov : BRhsCovered vm locals (Rhs.arg a))
    (hof : bigOverflowFreeCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y (Rhs.arg a) .trap) = true)
    (hnn : bigNoNarrowCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y (Rhs.arg a) .trap) = true)
    (huses : ∀ d, codeUsesObjToData { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] d (.bind y (Rhs.arg a) .trap) = true → usesObjToData P cert plan d = true)
    (hnoBN : bps.stFinal.needBigNat = false → NoObjBNEnv h locals)
    (hrhs : tRhsBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm nz offs loaded (Rhs.arg a) (varBigRep P cert plan fid y) st = .ok ((e, xOff?), st'))
    (hBLe : BStateLe st' bps.stFinal)
    (heval : Fir.evalRhs P ρ (Rhs.arg a) = .ok v) :
    BStateLe st st' ∧
    ValOk cert dummyEnc ((cert.fn fid).var y) v ∧
    NoRawNatSuccVal P v ∧
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' (varBigRep P cert plan fid y) v w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
      (∀ baseNm offD, xOff? = some (baseNm, offD) →
        ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
          locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
  set cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  set target : BigRep := varBigRep P cert plan fid y
  have hcxVar : cx.varRep fid y = target := rfl
  have hle : BStateLe st st' := (tRhsBigE_spec hallow hrhs).1
  have hvOk : ValOk cert dummyEnc ((cert.fn fid).var y) v :=
    Fir.Proof.Shape.rhsSound dom.checked.wf henvOk hrhsOk heval
  have htCore : isBigCoreRep target = true := by
    show isBigCoreRep (varBigRep P cert plan fid y) = true
    unfold varBigRep; change isBigCoreRep (match (bigFast P cert).repOf ((cert.fn fid).var y) with | .nat _ => _ | _ => _) = true
    rw [hrepY]
    cases hr : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
    | nat _ => by_cases hbp : plan.isBigVar fid y = true <;> simp [hbp, isBigCoreRep, isNatCoreRep]
    | _ => rw [hr] at hcoreY; simpa [isBigCoreRep] using hcoreY
  have htTargForm : target = .base ((bigFast P cert).repOf ((cert.fn fid).var y)) ∨
      (target = .bigNat ∧ ∃ b, repOf P cert (scanFeatures P) ((cert.fn fid).var y) = .nat b) := by
    cases hr : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
    | nat b =>
      by_cases hbp : plan.isBigVar fid y = true
      · exact Or.inr ⟨by simp [target, varBigRep, hrepY, hr, hbp], b, rfl⟩
      · exact Or.inl (by simp [target, varBigRep, hrepY, hr, hbp])
    | _ => exact Or.inl (by simp [target, varBigRep, hrepY, hr])
  have hnoBigField : bps.stFinal.needBigNat = false → ∀ d D ci k fl fi sh, cert.data? d = some D →
      (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh ≠ .bigNat := fun hbnF d D ci k fl fi sh hD hvd hci hfi hbig => by
    have := bps.hDatasMarkFinal d D ci k fl fi sh hD hvd hci hfi hbig
    rw [hbnF] at this; cases this
  have hevA : a.eval ρ = some v := Fir.Proof.Shape.ofOption_ok heval
  have hvSucc : NoRawNatSuccVal P v := noRawNatSuccVal_of_arg hnoSuccEnv hevA
  unfold tRhsBigE at hrhs
  obtain ⟨ea, s1, hargA, hret⟩ := bBind_ok_inv hrhs
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
  simp only [bigOverflowFreeCode, bigNoNarrowCode, Bool.and_true, Bool.and_eq_true] at hof hnn
  have hsafeA : BigArgSafe vm a target := bigArgSafe_of_static hvmMatch htCore hnn
  have hlimNoBN : bps.stFinal.needBigNat = false → ValWithinLimit v := by
    intro hbnF
    cases a with
    | var x =>
      obtain ⟨⟨nx, rx⟩, hlook⟩ := Option.isSome_iff_exists.mp (hvmDom x v hevA)
      obtain ⟨wx, hloc⟩ := hcov nx rx hlook
      obtain ⟨v', hv', hbtvr⟩ := henv.rel x nx rx wx hlook hloc
      simp only [Arg.eval] at hevA; rw [hv', Option.some.injEq] at hevA; subst hevA
      exact btvr_valWithinLimit_of_noBN dom.fastOk (hnoBigField hbnF) (hnoBN hbnF).1
        hbtvr (hvmCore x nx rx hlook) (hvmNotBig hbnF _ (mem_of_lookup_eq_some_fwd hlook))
        (hvmValidData _ (mem_of_lookup_eq_some_fwd hlook)) ((hnoBN hbnF).2 nx wx hloc)
    | lit l =>
      cases l with
      | str _ => simp only [Arg.eval, Option.some.injEq] at hevA; subst hevA; exact .str _
      | nat n =>
        simp only [Arg.eval, Option.some.injEq] at hevA; subst hevA
        cases ht : target with
        | bigNat =>
          unfold tArgBigE at hargA; rw [ht] at hargA
          obtain ⟨_, sM, h1m, hret'⟩ := bBind_ok_inv hargA
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret'
          obtain ⟨_, rfl⟩ := hret'
          have hbn1 : sM.needBigNat = true := by rw [bMarkBigNat_ok_inv h1m (fun _ => rfl)]
          have := hBLe.flags.needBigNat hbn1; rw [hbnF] at this; cases this
        | base rb =>
          have hfit := hof.1; rw [hcxVar, ht] at hfit; rw [ht] at htCore; unfold litFitsBigTargetPub at hfit
          cases rb with
          | w64 | w32 => simp [isBigCoreRep, isNatCoreRep] at htCore
          | nat b => simp only [decide_eq_true_eq] at hfit; exact .nat (lt_of_lt_of_le hfit (Nat.min_le_right _ _))
          | w8 => simp only [decide_eq_true_eq] at hfit; exact .nat (lt_trans hfit (by unfold natLimit; omega))
          | w16 => simp only [decide_eq_true_eq] at hfit; exact .nat (lt_trans hfit (by unfold natLimit; omega))
          | obj => simp only [decide_eq_true_eq] at hfit; exact .nat hfit
          | irr | «enum» _ | data _ =>
            have hs0 := hnn; rw [hcxVar, ht] at hs0; unfold isSafeArgCoerceBigPub bigArgRepOfPub isSafeCoerceBig at hs0
            by_cases hn : n < natLimit
            · exact .nat hn
            · simp [hn] at hs0
    | erased => simp only [Arg.eval, Option.some.injEq] at hevA; subst hevA; exact .erased
  have htok : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target v := by
    apply bFwdTargetOk_of_valOk_gen dom hvOk hrepY htTargForm
    intro d' htEq
    by_cases hObjA : bigArgRepOfPub cx fid a = .base .obj
    · left
      refine ⟨huses d' ?_, hlimNoBN⟩
      unfold codeUsesObjToData; dsimp only
      rw [hcxVar, htEq]; simp [argUsesObjToData, hObjA]
    · right
      cases a with
      | var x =>
        obtain ⟨⟨nx, rx⟩, hlook⟩ := Option.isSome_iff_exists.mp (hvmDom x v hevA)
        obtain ⟨wx, hloc⟩ := hcov nx rx hlook
        obtain ⟨v', hv', hbtvr⟩ := henv.rel x nx rx wx hlook hloc
        simp only [Arg.eval] at hevA; rw [hv', Option.some.injEq] at hevA; subst hevA
        have hsafeX := hsafeA nx rx hlook; rw [htEq] at hsafeX
        have hrxEq : rx = .base (.data d') := by
          cases rx with
          | bigNat => simp [isSafeCoerceBig] at hsafeX
          | base rb =>
            cases rb with
            | data d0 =>
              unfold isSafeCoerceBig at hsafeX
              by_cases he : d0 = d'
              · subst he; rfl
              · simp [he] at hsafeX
            | obj =>
              have hEq := hvmMatch x nx (.base .obj) hlook
              exact False.elim (hObjA hEq.symm)
            | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ => simp [isSafeCoerceBig] at hsafeX
        rw [hrxEq] at hbtvr
        exact bigValFitsData_of_btvr dom.fastOk bps.stFinal.needBigNat hbtvr
      | lit l =>
        cases l with
        | str _ => exact False.elim (hObjA rfl)
        | nat n =>
          have hs0 := hnn; rw [hcxVar, htEq] at hs0; unfold isSafeArgCoerceBigPub bigArgRepOfPub isSafeCoerceBig at hs0
          by_cases hn : n < natLimit <;> simp [hn] at hs0
      | erased =>
        have hs0 := hnn; rw [hcxVar, htEq] at hs0; simp [isSafeArgCoerceBigPub, bigArgRepOfPub, isSafeCoerceBig] at hs0
  obtain ⟨_, d0, w0, h1, ext1, ev0, hbtvr0, hnb0⟩ :=
    eval_tArgBigE_fwd fc fw bps dom.fastOk henv hcov hvmCore htCore hsafeA hargA hBLe hevA hnoBN hlimNoBN htok
  refine ⟨hle, hvOk, hvSucc, d0, w0, h1, ext1, ev0, hbtvr0, hnb0, fun baseNm offD hOffEq => ?_⟩
  cases a with
  | var x =>
    cases ht : target with
    | bigNat => rw [ht] at hOffEq; cases hOffEq
    | base rb =>
      rw [ht] at hOffEq
      cases rb with
      | nat b =>
        obtain ⟨n, hρx, hsum, hlocB⟩ := hoffs x baseNm offD hOffEq
        simp only [Arg.eval, hρx, Option.some.injEq] at hevA
        exact ⟨n, hevA.symm, hsum, hlocB⟩
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => cases hOffEq
  | lit _ | erased => cases hOffEq

private theorem eval_tRhsBigE_ctor_arm (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {fid : FunId} {y : Var} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {h : Heap F} {c : CtorInfo} {as : List Arg} {v : Fir.Val}
    {e : Lower.Expr} {xOff? : Option (String × Nat)} {st st' : BState}
    (hallow : bigAllowedRhs P (bigFast P cert) (Rhs.ctor c as) = true)
    (hnoSucc : (match (Rhs.ctor c as) with | .ctor c _ => P.known.natSucc != some c.key | _ => true) = true)
    (hrepY : (bigFast P cert).repOf ((cert.fn fid).var y) = repOf P cert (scanFeatures P) ((cert.fn fid).var y))
    (hcoreY : isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn fid).var y)) = true)
    (hrhsOk : RhsOk P cert (cert.fn fid) (Rhs.ctor c as) ((cert.fn fid).var y))
    (henvOk : EnvOk cert dummyEnc (cert.fn fid) ρ)
    (hnoSuccEnv : NoRawNatSuccEnv P ρ)
    (hvmCore : BVarMapBigCore vm)
    (hvmDom : BVarMapDom vm ρ)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid vm)
    (hvmNotBig : bps.stFinal.needBigNat = false → ∀ p ∈ vm, p.2.2 ≠ .bigNat)
    (hvmValidData : ∀ p ∈ vm, ∀ d, p.2.2 = .base (.data d) → (bigFast P cert).validDataArr.getD d false = true)
    (_hfreshVm : TypedForward.NamesBelow (vm.map fun p => p.2.1) st.base.nextLocal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (_hnz : NzRel ρ nz)
    (_hoffs : OffsFwdRel ρ locals offs)
    (_hloaded : BLoadedRel P cert plan (bigFast P cert) h ρ vm locals loaded)
    (hcov : BRhsCovered vm locals (Rhs.ctor c as))
    (hof : bigOverflowFreeCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y (Rhs.ctor c as) .trap) = true)
    (hnn : bigNoNarrowCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y (Rhs.ctor c as) .trap) = true)
    (huses : ∀ d, codeUsesObjToData { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] d (.bind y (Rhs.ctor c as) .trap) = true → usesObjToData P cert plan d = true)
    (hnoBN : bps.stFinal.needBigNat = false → NoObjBNEnv h locals)
    (hrhs : tRhsBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm nz offs loaded (Rhs.ctor c as) (varBigRep P cert plan fid y) st = .ok ((e, xOff?), st'))
    (hBLe : BStateLe st' bps.stFinal)
    (heval : Fir.evalRhs P ρ (Rhs.ctor c as) = .ok v) :
    BStateLe st st' ∧
    ValOk cert dummyEnc ((cert.fn fid).var y) v ∧
    NoRawNatSuccVal P v ∧
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' (varBigRep P cert plan fid y) v w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
      (∀ baseNm offD, xOff? = some (baseNm, offD) →
        ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
          locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
  set cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  set target : BigRep := varBigRep P cert plan fid y
  have hcxVar : cx.varRep fid y = target := rfl
  have hle : BStateLe st st' := (tRhsBigE_spec hallow hrhs).1
  have hvOk : ValOk cert dummyEnc ((cert.fn fid).var y) v :=
    Fir.Proof.Shape.rhsSound dom.checked.wf henvOk hrhsOk heval
  have htCore : isBigCoreRep target = true := by
    show isBigCoreRep (varBigRep P cert plan fid y) = true
    unfold varBigRep; change isBigCoreRep (match (bigFast P cert).repOf ((cert.fn fid).var y) with | .nat _ => _ | _ => _) = true
    rw [hrepY]
    cases hr : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
    | nat _ => by_cases hbp : plan.isBigVar fid y = true <;> simp [hbp, isBigCoreRep, isNatCoreRep]
    | _ => rw [hr] at hcoreY; simpa [isBigCoreRep] using hcoreY
  have htTargForm : target = .base ((bigFast P cert).repOf ((cert.fn fid).var y)) ∨
      (target = .bigNat ∧ ∃ b, repOf P cert (scanFeatures P) ((cert.fn fid).var y) = .nat b) := by
    cases hr : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
    | nat b =>
      by_cases hbp : plan.isBigVar fid y = true
      · exact Or.inr ⟨by simp [target, varBigRep, hrepY, hr, hbp], b, rfl⟩
      · exact Or.inl (by simp [target, varBigRep, hrepY, hr, hbp])
    | _ => exact Or.inl (by simp [target, varBigRep, hrepY, hr])
  have hnoBigField : bps.stFinal.needBigNat = false → ∀ d D ci k fl fi sh, cert.data? d = some D →
      (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh ≠ .bigNat := fun hbnF d D ci k fl fi sh hD hvd hci hfi hbig => by
    have := bps.hDatasMarkFinal d D ci k fl fi sh hD hvd hci hfi hbig
    rw [hbnF] at this; cases this
  simp only [Fir.evalRhs] at heval
  cases hvsE : Fir.evalArgs ρ as with
  | none => simp [hvsE] at heval
  | some vs =>
    simp only [hvsE] at heval
    by_cases har : vs.length = c.arity
    · simp only [har, ↓reduceIte, IxCC.Sem.Result.ok.injEq] at heval; subst heval
      have hvSucc : NoRawNatSuccVal P (.ctor c vs) := by
        unfold NoRawNatSuccVal
        exact ⟨by simpa using hnoSucc, noRawNatSuccVal_of_args hnoSuccEnv hvsE⟩
      have hlenAs : as.length = vs.length := by
        have aux : ∀ (l : List Arg) (u : List Fir.Val), Fir.evalArgs ρ l = some u → l.length = u.length := by
          intro l; induction l with
          | nil => intro u h0; simp only [Fir.evalArgs, Option.some.injEq] at h0; subst h0; rfl
          | cons a' at_' ih =>
            intro u h0; simp only [Fir.evalArgs] at h0
            cases h1 : a'.eval ρ with
            | none => simp [h1] at h0
            | some _ =>
              simp only [h1] at h0
              cases h2 : Fir.evalArgs ρ at_' with
              | none => simp [h2] at h0
              | some _ => simp only [h2, Option.some.injEq] at h0; subst h0; exact congrArg Nat.succ (ih _ h2)
        exact aux as vs hvsE
      unfold tRhsBigE at hrhs
      cases hce : cx.fast.ctorEntry? P c.key with
      | none => simp only [cx, hce] at hrhs; exact False.elim (bLift_err_elim hrhs (fun _ _ => rfl))
      | some ie =>
        rcases ie with ⟨idx, entry⟩
        simp only [cx, hce] at hrhs
        have hceMatch : Lower.ctorEntry? P c.key = some (idx, entry) := by
          simp only [bigAllowedRhs, beq_iff_eq] at hallow; rw [← hallow]; exact hce
        obtain ⟨atIdx, keyEq⟩ := ctorEntry?_sound hceMatch
        by_cases harOk : (as.length == entry.arity && c.arity == entry.arity) = true
        · simp only [harOk, ↓reduceIte] at hrhs
          simp only [Bool.and_eq_true, beq_iff_eq] at harOk
          simp only [bigOverflowFreeCode, bigNoNarrowCode, Bool.and_true] at hof hnn
          rw [hcxVar] at hof hnn
          cases ht : target with
          | base rb =>
            rw [ht] at hrhs hof hnn htCore
            cases rb with
            | «enum» ind =>
              simp only [pure, StateT.pure, Except.pure, bind, StateT.bind, Except.bind,
                Except.ok.injEq, Prod.mk.injEq] at hrhs
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
              have hasNil : as = [] := by cases as with | nil => rfl | cons _ _ => simp at hnn
              subst hasNil
              have hvsNil : vs = [] := by simp only [Fir.evalArgs, Option.some.injEq] at hvsE; exact hvsE.symm
              subst hvsNil
              have hσEnum : (cert.fn fid).var y = .enum ind := by
                have hEq : repOf P cert (scanFeatures P) ((cert.fn fid).var y) = .enum ind := by
                  have ht' : varBigRep P cert plan fid y = .base (.enum ind) := ht
                  unfold varBigRep at ht'; change (match (bigFast P cert).repOf ((cert.fn fid).var y) with | .nat _ => _ | _ => _) = _ at ht'
                  rw [hrepY] at ht'
                  cases hr0 : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
                  | nat _ => rw [hr0] at ht'; by_cases hbp : plan.isBigVar fid y = true <;> simp [hbp] at ht'
                  | «enum» ind' => rw [hr0] at ht'; cases ht'; rfl
                  | irr | w8 | w16 | w32 | w64 | data _ | obj => rw [hr0] at ht'; cases ht'
                cases hσ : (cert.fn fid).var y with
                | «enum» ind' => rw [hσ] at hEq; simp only [repOf] at hEq; split at hEq <;> cases hEq; rfl
                | nat | irr | any | «fn» | inter _ _ | arr _ _ => rw [hσ] at hEq; simp [repOf] at hEq
                | word w => rw [hσ] at hEq; cases w <;> simp [repOf] at hEq
                | natLt _ =>
                  rw [hσ] at hEq; simp only [repOf] at hEq
                  split at hEq
                  · cases hEq
                  · split at hEq
                    · cases hEq
                    · split at hEq <;> cases hEq
                | data _ => rw [hσ] at hEq; simp only [repOf] at hEq; split at hEq <;> cases hEq
              rw [hσEnum] at hvOk
              cases hvOk with
              | «enum» hE hmem =>
                refine ⟨hle, hσEnum ▸ .enum hE hmem, hvSucc, 0,
                  .construct (enumQName ind) (ctorNameOf idx entry.key) [], h, Heap.Extends.refl h, ?_,
                  keyEq ▸ .enumVal hE hmem atIdx keyEq harOk.1.symm,
                  fun hF => ⟨(hnoBN hF).1, by simp [noObjBNVal, noObjBNVals, ctorNameOf_ne_BN]⟩,
                  fun _ _ hEq => by cases hEq⟩
                simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_enumName,
                  List.map_nil, Option.map_some]
                exact .construct .nil
            | data d =>
              dsimp only at hrhs
              cases hDarr : (bigFast P cert).datasArr[d]? with
              | none =>
                rw [hDarr] at hrhs
                obtain ⟨_, _, h1, _⟩ := bBind_ok_inv hrhs
                exact False.elim (bLift_err_elim h1 (fun _ _ => rfl))
              | some D' =>
                  rw [hDarr] at hrhs
                  dsimp only at hrhs
                  have hStepData : ∀ {fD : DataDecl CtorKey → CtorKey → Option (Nat × List Shape)}
                      {errM : BLowerM (Lower.Expr × Option (String × Nat))}
                      {mkRes : List Lower.Expr → BLowerM (Lower.Expr × Option (String × Nat))},
                      ((do
                        let some (ci, fl) := fD D' c.key | errM
                        let fes ← (as.zip fl).zipIdx.mapM fun ((a, sh), fi) => do
                          let fr := cx.dataFieldRep d ci fi sh
                          let ae ← tArgBigE cx vm a fr
                          pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae else ae)
                        mkRes fes) : BLowerM (Lower.Expr × Option (String × Nat))) st = .ok ((e, xOff?), st') →
                      (∀ D0 k0, fD D0 k0 = dataCtorIdxPub D0 k0) →
                      (∃ msg, errM st = .error msg) →
                      (∀ fes s, mkRes fes s = .ok ((
                        (if cx.isPtrData d then Aiur.Generic.Expr.store (.construct (dataName d) (some []) (ctorNameOf idx entry.key) fes)
                         else .construct (dataName d) (some []) (ctorNameOf idx entry.key) fes), none), s)) →
                      ∃ ci fl fes,
                        dataCtorIdxPub D' c.key = some (ci, fl) ∧
                        ((as.zip fl).zipIdx.mapM (m := BLowerM) fun ((a, sh), fi) => do
                          let fr := cx.dataFieldRep d ci fi sh
                          let ae ← tArgBigE cx vm a fr
                          pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae else ae)) st = .ok (fes, st') ∧
                        e = (if cx.isPtrData d then Aiur.Generic.Expr.store (.construct (dataName d) (some []) (ctorNameOf idx entry.key) fes)
                             else .construct (dataName d) (some []) (ctorNameOf idx entry.key) fes) ∧
                        xOff? = none := by
                    intro fD errM mkRes h0 hfD ⟨msg, herr⟩ hmk
                    rw [hfD] at h0
                    cases hci0 : dataCtorIdxPub D' c.key with
                    | none =>
                      simp only [hci0] at h0
                      rw [herr] at h0; cases h0
                    | some cf =>
                      rcases cf with ⟨ci, fl⟩
                      simp only [hci0] at h0
                      obtain ⟨fes, s2, hmap, h0⟩ := bBind_ok_inv h0
                      rw [hmk] at h0
                      simp only [Except.ok.injEq, Prod.mk.injEq] at h0
                      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
                      exact ⟨ci, fl, fes, rfl, hmap, rfl, rfl⟩
                  obtain ⟨ci, fl, fieldExprs, hci', hmapF, rfl, rfl⟩ := hStepData hrhs
                    (dataCtorIdx_eq_pub _ fun _ _ => ⟨_, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩)
                    ⟨_, rfl⟩ (fun _ _ => rfl)
                  obtain ⟨D, hD, hDctors⟩ := fastRepEnvOk_datasArr_some_inv dom.fastOk hDarr
                  have hciD : D.ctors[ci]? = some (c.key, fl) := by
                    have h1 := dataCtorIdxPub_sound hci'
                    rw [hDctors] at h1; exact h1
                  have hσData : (cert.fn fid).var y = .data d := by
                    have hEq : repOf P cert (scanFeatures P) ((cert.fn fid).var y) = .data d := by
                      have ht' : varBigRep P cert plan fid y = .base (.data d) := ht
                      unfold varBigRep at ht'; change (match (bigFast P cert).repOf ((cert.fn fid).var y) with | .nat _ => _ | _ => _) = _ at ht'
                      rw [hrepY] at ht'
                      cases hr0 : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
                      | nat _ => rw [hr0] at ht'; by_cases hbp : plan.isBigVar fid y = true <;> simp [hbp] at ht'
                      | data d0 => rw [hr0] at ht'; cases ht'; rfl
                      | irr | w8 | w16 | w32 | w64 | «enum» _ | obj => rw [hr0] at ht'; cases ht'
                    exact (validData_of_repOf_eq_data hEq).2
                  have hvsOkFl : ValsOk cert dummyEnc fl vs := by
                    rw [hσData] at hvOk
                    cases hvOk with
                    | data hD0 hmem0 hvo0 =>
                      rename_i fl0
                      rw [hD, Option.some.injEq] at hD0; subst hD0
                      have hci0' : (c.key, fl) ∈ D.ctors := List.mem_of_getElem? hciD
                      have hndC : (D.ctors.map Prod.fst).Nodup := by
                        have hdn := fastRepEnvOk_dataCtorsNodup dom.fastOk
                        unfold BigNatWholeProof.dataCtorsNodup at hdn
                        have := List.all_eq_true.mp hdn D (List.mem_of_getElem? (by simpa [ShapeCert.data?] using hD))
                        exact (Lower.allDistinct_iff_nodup _).mp this
                      have hflEq : fl0 = fl := by
                        have aux : ∀ (l : List (CtorKey × List Shape)) (f1 f2 : List Shape),
                            (l.map Prod.fst).Nodup → (c.key, f1) ∈ l → (c.key, f2) ∈ l → f1 = f2 := by
                          intro l; induction l with
                          | nil => intro _ _ _ h1; cases h1
                          | cons hd tl ih =>
                            intro f1 f2 hnd h1 h2
                            rw [List.map_cons, List.nodup_cons] at hnd
                            rcases List.mem_cons.mp h1 with e1 | t1 <;> rcases List.mem_cons.mp h2 with e2 | t2
                            · rw [← e1] at e2; exact (Prod.mk.inj e2).2.symm
                            · exact False.elim (hnd.1 (List.mem_map.mpr ⟨(c.key, f2), t2, by rw [← e1]⟩))
                            · exact False.elim (hnd.1 (List.mem_map.mpr ⟨(c.key, f1), t1, by rw [← e2]⟩))
                            · exact ih f1 f2 hnd.2 t1 t2
                        exact aux D.ctors fl0 fl hndC hmem0 hci0'
                      rw [← hflEq]; exact hvo0
                  have hsafeAll : ((as.zip fl).zipIdx 0).all (fun ((a, sh), idx) =>
                      isSafeArgCoerceBigPub cx fid a (bigDataFieldRep plan (bigFast P cert) d ci idx sh)) = true := by
                    have hnn' := hnn
                    have hDarrCx : cx.fast.datasArr[d]? = some D' := hDarr
                    simp only [hDarrCx, hci', Bool.and_eq_true] at hnn'
                    exact hnn'.2
                  have hfitAll : ((as.zip fl).zipIdx 0).all (fun ((a, sh), idx) =>
                      litFitsBigTargetPub a (bigDataFieldRep plan (bigFast P cert) d ci idx sh)) = true := by
                    have hof' := hof
                    have hDarrCx : cx.fast.datasArr[d]? = some D' := hDarr
                    simp only [hDarrCx, hci', Bool.and_eq_true] at hof'
                    rw [List.all_eq_true] at hof' ⊢
                    intro x hx
                    have := hof'.2 x hx; simp only [Bool.and_eq_true] at this; exact this.1
                  have husesAll : ∀ d', ((as.zip fl).zipIdx 0).any (fun ((a, sh), idx) =>
                      argUsesObjToData cx fid d' a (bigDataFieldRep plan (bigFast P cert) d ci idx sh)) = true →
                      usesObjToData P cert plan d' = true := fun d' h =>
                    huses d' (by
                      have hDarrCx : cx.fast.datasArr[d]? = some D' := hDarr
                      unfold codeUsesObjToData; dsimp only
                      rw [hcxVar, ht]; dsimp only
                      rw [hDarrCx]; dsimp only
                      rw [hci']; dsimp only
                      exact (Bool.or_eq_true _ _).mpr (Or.inl h))
                  have hflLenAs : as.length = fl.length := by
                    have hnn' := hnn
                    have hDarrCx : cx.fast.datasArr[d]? = some D' := hDarr
                    simp only [hDarrCx, hci', Bool.and_eq_true, beq_iff_eq] at hnn'
                    exact hnn'.1
                  obtain ⟨_, dF, ws, h1, ext1, evArgs, hfields, hnb1⟩ :=
                    eval_ctor_data_fields_fwd fc fw bps dom hD hciD hvmCore hvmDom hvmMatch hvmNotBig hvmValidData
                      hflLenAs (fun j hj => by simp [List.getElem?_eq_getElem hj]) henv hcov hvsOkFl hvsE
                      hsafeAll hfitAll husesAll hmapF hBLe hnoBN
                  have hNodeEv : EvalExprN world dF [] locals
                      (qualifyExprF F (.construct (dataName d) (some []) (ctorNameOf idx entry.key) fieldExprs))
                      h (.construct (dataQName d) (ctorNameOf idx entry.key) ws) h1 := by
                    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_dataName,
                      Option.map_some]
                    rw [TypedForward.map_qualifyExprF_fwd]; exact .construct evArgs
                  have hneDO : (dataQName d == objQName) = false := by
                    simp only [dataQName, objQName, qualified, moduleName, dataName, objName, beq_eq_false_iff_ne]
                    intro h0; have h1 := congrArg String.toList h0; simp at h1
                  by_cases hptrD : (bigFast P cert).isPtrData d = true
                  · let addrD := h1.length
                    let h2 : Heap F := h1 ++ [.construct (dataQName d) (ctorNameOf idx entry.key) ws]
                    have ext12 : Heap.Extends h1 h2 := ⟨[_], rfl⟩
                    have hgetD : h2[addrD]? = some (.construct (dataQName d) (ctorNameOf idx entry.key) ws) := by
                      simp [h2, addrD]
                    have hStoreEv : EvalExprN world dF [] locals
                        (qualifyExprF F (if cx.isPtrData d then .store (.construct (dataName d) (some []) (ctorNameOf idx entry.key) fieldExprs)
                          else .construct (dataName d) (some []) (ctorNameOf idx entry.key) fieldExprs))
                        h (.ptr (.enum (dataQName d)) addrD) h2 := by
                      have hptrCx : cx.isPtrData d = true := hptrD
                      rw [hptrCx]; simp only [↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
                        qualifyName_dataName, Option.map_some, List.map_nil]
                      rw [TypedForward.map_qualifyExprF_fwd]
                      simpa [instanceName, Instance.symbol, Value.type, addrD, h2] using
                        EvalExprN.store (EvalExprN.construct (name := dataQName d) (typeArgs := some []) (ctor := ctorNameOf idx entry.key) evArgs)
                    refine ⟨hle, hvOk, hvSucc, dF, .ptr (.enum (dataQName d)) addrD, h2, ext1.trans ext12, hStoreEv,
                      .dataPtrVal hptrD (keyEq ▸ hgetD) hD hciD atIdx keyEq (by omega) (by omega) (hfields.extend ext12),
                      fun hF => ?_, fun _ _ hEq => by cases hEq⟩
                    have hh1 := (hnb1 hF).1; have hws1 := (hnb1 hF).2
                    refine ⟨?_, rfl⟩
                    unfold noObjBNHeap at hh1 ⊢
                    simp [h2, noObjBNVals_append, noObjBNVals, noObjBNVal, hneDO, hws1, hh1]
                  · have hptrDF : (bigFast P cert).isPtrData d = false := Bool.eq_false_iff.mpr hptrD
                    have hValEv : EvalExprN world dF [] locals
                        (qualifyExprF F (if cx.isPtrData d then .store (.construct (dataName d) (some []) (ctorNameOf idx entry.key) fieldExprs)
                          else .construct (dataName d) (some []) (ctorNameOf idx entry.key) fieldExprs))
                        h (.construct (dataQName d) (ctorNameOf idx entry.key) ws) h1 := by
                      have hptrCx : cx.isPtrData d = false := hptrDF
                      rw [hptrCx]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hNodeEv
                    refine ⟨hle, hvOk, hvSucc, dF, .construct (dataQName d) (ctorNameOf idx entry.key) ws, h1, ext1, hValEv,
                      keyEq ▸ .dataVal hptrDF hD hciD atIdx keyEq (by omega) (by omega) hfields,
                      fun hF => ⟨(hnb1 hF).1, ?_⟩, fun _ _ hEq => by cases hEq⟩
                    simp [noObjBNVal, hneDO, (hnb1 hF).2]
            | obj =>
              obtain ⟨_, s1, hmk, hrhs⟩ := bBind_ok_inv hrhs
              obtain ⟨argEs, s2, hmapO, hrhs⟩ := bBind_ok_inv hrhs
              obtain ⟨eCo, s3, hco, hret⟩ := bBind_ok_inv hrhs
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
              have hle23 : BStateLe s2 s3 := (coerceBigE_spec hco).1
              simp only [Bool.and_eq_true] at hof hnn
              obtain ⟨_, dO, ps, h1, ext1, evArgs, hvrs, hnb1⟩ :=
                eval_ctor_obj_fields_fwd fc fw bps dom hvmCore hvmDom hvmMatch hvmNotBig hvmValidData
                  henv hcov hvsE hnn.1 hof hmapO (hle23.trans hBLe) hnoBN
              have hMkEv : EvalExprN world dO [] locals
                  (qualifyExprF F (mk (ctorNameOf idx entry.key) argEs))
                  h (.construct objQName (ctorNameOf idx entry.key) ps) h1 := by
                simp only [mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj, Option.map_some]
                rw [TypedForward.map_qualifyExprF_fwd]; exact .construct evArgs
              have hnoBNMk : bps.stFinal.needBigNat = false →
                  noObjBNHeap h1 = true ∧ noObjBNVal (.construct objQName (ctorNameOf idx entry.key) ps) = true := by
                intro hF
                refine ⟨(hnb1 hF).1, ?_⟩
                simp only [noObjBNVal, (hnb1 hF).2, Bool.and_true]
                have hne := ctorNameOf_ne_BN idx entry.key
                simp [hne]
              have hlimObj : bps.stFinal.needBigNat = false → ValWithinLimit (.ctor c vs) := by
                intro hF
                have h1nb := hnoBNMk hF
                exact btvr_valWithinLimit_of_noBN dom.fastOk (hnoBigField hF) h1nb.1
                  (BTVR.obj (keyEq ▸ BVR.ctor atIdx keyEq (by omega) hvrs)) rfl (by decide) (fun _ h => by cases h) h1nb.2
              obtain ⟨d1, w', h', _, ext2, ev1, hbtvr1, hnb2⟩ :=
                eval_coerceBigE_fwd fc fw bps dom.fastOk hco rfl rfl hnn.2 hBLe hnoBNMk hlimObj trivial
                  hMkEv (BTVR.obj (keyEq ▸ BVR.ctor atIdx keyEq (by omega) hvrs))
              exact ⟨hle, hvOk, hvSucc, d1, w', h', ext1.trans ext2, ev1, ht ▸ hbtvr1, hnb2,
                fun _ _ hEq => by cases hEq⟩
            | irr =>
              have hσIrr : (cert.fn fid).var y = .irr := by
                have hEq : repOf P cert (scanFeatures P) ((cert.fn fid).var y) = .irr := by
                  have ht' : varBigRep P cert plan fid y = .base .irr := ht
                  unfold varBigRep at ht'; change (match (bigFast P cert).repOf ((cert.fn fid).var y) with | .nat _ => _ | _ => _) = _ at ht'
                  rw [hrepY] at ht'
                  cases hr0 : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
                  | nat _ => rw [hr0] at ht'; by_cases hbp : plan.isBigVar fid y = true <;> simp [hbp] at ht'
                  | irr => rfl
                  | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => rw [hr0] at ht'; cases ht'
                cases hσ : (cert.fn fid).var y with
                | irr => rfl
                | nat | any | «fn» | inter _ _ | arr _ _ => rw [hσ] at hEq; simp [repOf] at hEq
                | word w => rw [hσ] at hEq; cases w <;> simp [repOf] at hEq
                | natLt _ =>
                  rw [hσ] at hEq; simp only [repOf] at hEq
                  split at hEq
                  · cases hEq
                  · split at hEq
                    · cases hEq
                    · split at hEq <;> cases hEq
                | «enum» _ => rw [hσ] at hEq; simp only [repOf] at hEq; split at hEq <;> cases hEq
                | data _ => rw [hσ] at hEq; simp only [repOf] at hEq; split at hEq <;> cases hEq
              rw [hσIrr] at hvOk; cases hvOk
            | nat _ | w8 | w16 =>
              simp [isSafeCoerceBig] at hnn
            | w32 | w64 => simp [isBigCoreRep, isNatCoreRep] at htCore
          | bigNat =>
            rcases htTargForm with h1 | ⟨_, b, hnat⟩
            · rw [ht] at h1; cases h1
            · cases hσ : (cert.fn fid).var y with
              | nat => rw [hσ] at hvOk; cases hvOk
              | natLt _ => rw [hσ] at hvOk; cases hvOk
              | irr | any | «fn» | inter _ _ | arr _ _ => rw [hσ] at hnat; simp [repOf] at hnat
              | word w => rw [hσ] at hnat; cases w <;> simp [repOf] at hnat
              | «enum» _ => rw [hσ] at hnat; simp only [repOf] at hnat; split at hnat <;> cases hnat
              | data _ => rw [hσ] at hnat; simp only [repOf] at hnat; split at hnat <;> cases hnat
        · simp only [harOk, Bool.false_eq_true, ↓reduceIte] at hrhs
          obtain ⟨_, _, htr, _⟩ := bBind_ok_inv hrhs
          exact False.elim (bLift_err_elim htr (fun _ _ => rfl))
    · simp [har] at heval

private theorem eval_tRhsBigE_proj_arm (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {fid : FunId} {y : Var} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {h : Heap F} {x : Var} {c : CtorKey} {i : Nat} {v : Fir.Val}
    {e : Lower.Expr} {xOff? : Option (String × Nat)} {st st' : BState}
    (hallow : bigAllowedRhs P (bigFast P cert) (Rhs.proj x c i) = true)
    (_hnoSucc : (match (Rhs.proj x c i) with | .ctor c _ => P.known.natSucc != some c.key | _ => true) = true)
    (hrepY : (bigFast P cert).repOf ((cert.fn fid).var y) = repOf P cert (scanFeatures P) ((cert.fn fid).var y))
    (hcoreY : isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn fid).var y)) = true)
    (hrhsOk : RhsOk P cert (cert.fn fid) (Rhs.proj x c i) ((cert.fn fid).var y))
    (henvOk : EnvOk cert dummyEnc (cert.fn fid) ρ)
    (hnoSuccEnv : NoRawNatSuccEnv P ρ)
    (hvmCore : BVarMapBigCore vm)
    (_hvmDom : BVarMapDom vm ρ)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid vm)
    (_hvmNotBig : bps.stFinal.needBigNat = false → ∀ p ∈ vm, p.2.2 ≠ .bigNat)
    (hvmValidData : ∀ p ∈ vm, ∀ d, p.2.2 = .base (.data d) → (bigFast P cert).validDataArr.getD d false = true)
    (_hfreshVm : TypedForward.NamesBelow (vm.map fun p => p.2.1) st.base.nextLocal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (_hnz : NzRel ρ nz)
    (hoffs : OffsFwdRel ρ locals offs)
    (hloaded : BLoadedRel P cert plan (bigFast P cert) h ρ vm locals loaded)
    (hcov : BRhsCovered vm locals (Rhs.proj x c i))
    (hof : bigOverflowFreeCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y (Rhs.proj x c i) .trap) = true)
    (hnn : bigNoNarrowCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y (Rhs.proj x c i) .trap) = true)
    (huses : ∀ d, codeUsesObjToData { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] d (.bind y (Rhs.proj x c i) .trap) = true → usesObjToData P cert plan d = true)
    (hnoBN : bps.stFinal.needBigNat = false → NoObjBNEnv h locals)
    (hrhs : tRhsBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm nz offs loaded (Rhs.proj x c i) (varBigRep P cert plan fid y) st = .ok ((e, xOff?), st'))
    (hBLe : BStateLe st' bps.stFinal)
    (heval : Fir.evalRhs P ρ (Rhs.proj x c i) = .ok v) :
    BStateLe st st' ∧
    ValOk cert dummyEnc ((cert.fn fid).var y) v ∧
    NoRawNatSuccVal P v ∧
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' (varBigRep P cert plan fid y) v w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
      (∀ baseNm offD, xOff? = some (baseNm, offD) →
        ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
          locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
  set cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  set target : BigRep := varBigRep P cert plan fid y
  have hcxVar : cx.varRep fid y = target := rfl
  have hle : BStateLe st st' := (tRhsBigE_spec hallow hrhs).1
  have hvOk : ValOk cert dummyEnc ((cert.fn fid).var y) v :=
    Fir.Proof.Shape.rhsSound dom.checked.wf henvOk hrhsOk heval
  have htCore : isBigCoreRep target = true := by
    show isBigCoreRep (varBigRep P cert plan fid y) = true
    unfold varBigRep; change isBigCoreRep (match (bigFast P cert).repOf ((cert.fn fid).var y) with | .nat _ => _ | _ => _) = true
    rw [hrepY]
    cases hr : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
    | nat _ => by_cases hbp : plan.isBigVar fid y = true <;> simp [hbp, isBigCoreRep, isNatCoreRep]
    | _ => rw [hr] at hcoreY; simpa [isBigCoreRep] using hcoreY
  have htTargForm : target = .base ((bigFast P cert).repOf ((cert.fn fid).var y)) ∨
      (target = .bigNat ∧ ∃ b, repOf P cert (scanFeatures P) ((cert.fn fid).var y) = .nat b) := by
    cases hr : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
    | nat b =>
      by_cases hbp : plan.isBigVar fid y = true
      · exact Or.inr ⟨by simp [target, varBigRep, hrepY, hr, hbp], b, rfl⟩
      · exact Or.inl (by simp [target, varBigRep, hrepY, hr, hbp])
    | _ => exact Or.inl (by simp [target, varBigRep, hrepY, hr])
  have hnoBigField : bps.stFinal.needBigNat = false → ∀ d D ci k fl fi sh, cert.data? d = some D →
      (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh ≠ .bigNat := fun hbnF d D ci k fl fi sh hD hvd hci hfi hbig => by
    have := bps.hDatasMarkFinal d D ci k fl fi sh hD hvd hci hfi hbig
    rw [hbnF] at this; cases this
  simp only [Fir.evalRhs] at heval
  cases hρx : ρ.get? x with
  | none => simp [hρx] at heval
  | some vx =>
    simp only [hρx] at heval
    cases has : vx.asCtor P.known with
    | none => simp [has] at heval
    | some cfs =>
      rcases cfs with ⟨c', fs⟩
      simp only [has] at heval
      by_cases hcEq : c' = c
      · subst hcEq
        simp only [↓reduceIte] at heval
        have hfi : fs[i]? = some v := Fir.Proof.Shape.ofOption_ok heval
        have hvSucc : NoRawNatSuccVal P v := by
          have hvxS := hnoSuccEnv x vx hρx
          cases vx with
          | ctor cInfo fs0 =>
            simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at has
            obtain ⟨_, rfl⟩ := has
            unfold NoRawNatSuccVal at hvxS
            exact hvxS.2 v (List.mem_of_getElem? hfi)
          | lit l =>
            cases l with
            | str _ => simp [Fir.Val.asCtor] at has
            | nat n =>
              cases n with
              | zero =>
                simp only [Fir.Val.asCtor] at has
                cases hk : P.known.natZero with
                | none => simp [hk] at has
                | some kz =>
                  simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at has
                  obtain ⟨_, rfl⟩ := has; simp at hfi
              | succ m =>
                simp only [Fir.Val.asCtor] at has
                cases hk : P.known.natSucc with
                | none => simp [hk] at has
                | some ks =>
                  simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at has
                  obtain ⟨_, rfl⟩ := has
                  cases i with
                  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hfi; subst hfi; simp [NoRawNatSuccVal]
                  | succ _ => simp at hfi
          | erased => simp [Fir.Val.asCtor] at has
        unfold tRhsBigE at hrhs
        cases hlook : vm.lookup x with
        | none => simp only [hlook] at hrhs; exact False.elim (bLift_err_elim hrhs (fun _ _ => rfl))
        | some nr =>
          rcases nr with ⟨nx, rx⟩
          simp only [hlook] at hrhs
          obtain ⟨wx, hloc⟩ := hcov nx rx hlook
          obtain ⟨vx', hρx', hbtvrX⟩ := henv.rel x nx rx wx hlook hloc
          rw [hρx, Option.some.injEq] at hρx'; subst hρx'
          have hrxCore := hvmCore x nx rx hlook
          have hrxEq : rx = cx.varRep fid x := hvmMatch x nx rx hlook
          simp only [bigOverflowFreeCode, bigNoNarrowCode, Bool.and_true] at hof hnn
          have hNatSuccOf : ∀ n, vx = .lit (.nat n) →
              ∃ m, n = m + 1 ∧ P.known.natSucc = some c' ∧ i = 0 ∧ v = .lit (.nat m) := by
            intro n hvEq; subst hvEq
            cases n with
            | zero =>
              simp only [Fir.Val.asCtor] at has
              cases hk : P.known.natZero with
              | none => simp [hk] at has
              | some kz =>
                simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at has
                obtain ⟨_, rfl⟩ := has; simp at hfi
            | succ m =>
              simp only [Fir.Val.asCtor] at has
              cases hk : P.known.natSucc with
              | none => simp [hk] at has
              | some ks =>
                simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at has
                obtain ⟨rfl, rfl⟩ := has
                cases i with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hfi
                  exact ⟨m, rfl, rfl, rfl, hfi.symm⟩
                | succ _ => simp at hfi
          cases hrx : rx with
          | bigNat =>
            rw [hrx] at hbtvrX hrhs hrxEq
            cases hbtvrX with
            | @bigNat n _ hlimX =>
              obtain ⟨m, rfl, hns, rfl, rfl⟩ := hNatSuccOf n rfl
              have hnsCx : cx.base.P.known.natSucc = some c' := hns
              simp only [hnsCx, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hrhs
              obtain ⟨_, s1, hmbn, hrhs⟩ := bBind_ok_inv hrhs
              have hbn1 : s1.needBigNat = true := by rw [bMarkBigNat_ok_inv hmbn (fun _ => rfl)]
              have hsafeOut : isSafeCoerceBig .bigNat target = true := by
                have hnn' := hnn; rw [← hrxEq] at hnn'; exact hnn'
              have htokNat : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target (.lit (.nat m)) := by
                apply bFwdTargetOk_of_valOk_gen dom hvOk hrepY htTargForm
                intro d' htEq; rw [htEq] at hsafeOut; simp [isSafeCoerceBig] at hsafeOut
              by_cases hnzX : nz.contains x = true
              · simp only [hnzX, ↓reduceIte] at hrhs
                obtain ⟨eCo, s2, hco, hret⟩ := bBind_ok_inv hrhs
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
                have hle12 := (coerceBigE_spec hco).1
                have hbnF : bps.stFinal.needBigNat = true := (hle12.trans hBLe).flags.needBigNat hbn1
                have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbnF
                obtain ⟨dDec, pDec, h1, ext1, evDec, hlimDec⟩ :=
                  (fw.kprim (Or.inr (Or.inr ht64))).klimbs_dec_mk (m + 1) wx h hlimX
                have hqDec : qualifyName "KernelPrim::klimbs_dec" = "KernelPrim::klimbs_dec" := rfl
                have evCall : EvalExprN world (dDec + 1) [] locals
                    (qualifyExprF F (callE "KernelPrim::klimbs_dec" [vE nx])) h pDec h1 := by
                  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hqDec,
                    Option.map_some, List.map_cons, List.map_nil]
                  exact mkF_call' evDec (.cons (.var hloc) .nil) (Nat.lt_succ_self _)
                obtain ⟨d1, w', h', _, ext2, ev1, hbtvr1, hnb1⟩ :=
                  eval_coerceBigE_fwd fc fw bps dom.fastOk hco rfl htCore hsafeOut hBLe
                    (fun hF => absurd hbnF (by rw [hF]; decide)) (fun hF => absurd hbnF (by rw [hF]; decide))
                    htokNat evCall (.bigNat (by simpa using repLimbsC_toRepLimbs hlimDec))
                exact ⟨hle, hvOk, hvSucc, d1, w', h', ext1.trans ext2, ev1, hbtvr1, hnb1,
                  fun _ _ hEq => by cases hEq⟩
              · simp only [hnzX, Bool.false_eq_true, ↓reduceIte] at hrhs
                obtain ⟨tr, s2, htr, hrhs⟩ := bBind_ok_inv hrhs
                obtain ⟨eCo, s3, hco, hret⟩ := bBind_ok_inv hrhs
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
                have hle12 : BStateLe s1 s2 := bTrapE_bStateLe_direct htr (fun _ _ _ => rfl)
                  (fun fuel _ r0 => by cases fuel <;> cases r0 with | bigNat => rfl | base rb => cases rb <;> rfl)
                  (fun x _ => by cases x <;> rfl) (fun _ => rfl) (fun _ _ => rfl)
                have hle23 := (coerceBigE_spec hco).1
                have hbnF : bps.stFinal.needBigNat = true := ((hle12.trans hle23).trans hBLe).flags.needBigNat hbn1
                have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbnF
                obtain ⟨dIz, h1, ext1, evIz⟩ :=
                  (fw.kprim (Or.inr (Or.inr ht64))).klimbs_is_zero_mk (m + 1) wx h hlimX
                obtain ⟨dDec, pDec, h2, ext2, evDec, hlimDec⟩ :=
                  (fw.kprim (Or.inr (Or.inr ht64))).klimbs_dec_mk (m + 1) wx h1 (repLimbs_mono ext1 hlimX)
                have hqIz : qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" := rfl
                have hqDec : qualifyName "KernelPrim::klimbs_dec" = "KernelPrim::klimbs_dec" := rfl
                have evScrut : EvalExprN world (dIz + 1) [] locals
                    (qualifyExprF F (callE "KernelPrim::klimbs_is_zero" [vE nx])) h (.field (0 : F)) h1 := by
                  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hqIz,
                    Option.map_some, List.map_cons, List.map_nil]
                  exact mkF_call' (by simpa using evIz) (.cons (.var hloc) .nil) (Nat.lt_succ_self _)
                have evDecE : EvalExprN world (dDec + 1) [] locals
                    (qualifyExprF F (callE "KernelPrim::klimbs_dec" [vE nx])) h1 pDec h2 := by
                  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hqDec,
                    Option.map_some, List.map_cons, List.map_nil]
                  exact mkF_call' evDec (.cons (.var hloc) .nil) (Nat.lt_succ_self _)
                have evMatch : EvalExprN world (max (dIz + 1) (dDec + 1)) [] locals
                    (qualifyExprF F (matchE (callE "KernelPrim::klimbs_is_zero" [vE nx])
                      [(.literal 0, callE "KernelPrim::klimbs_dec" [vE nx]), (.wildcard, tr)])) h pDec h2 := by
                  simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
                    List.map_cons, List.map_nil, qualifyPat, Aiur.Generic.Pattern.map, Nat.cast_zero]
                  exact mkF_match_lit_hit (evScrut.mono (Nat.le_max_left _ _)) (evDecE.mono (Nat.le_max_right _ _))
                obtain ⟨d1, w', h', _, ext3, ev1, hbtvr1, hnb1⟩ :=
                  eval_coerceBigE_fwd fc fw bps dom.fastOk hco rfl htCore hsafeOut hBLe
                    (fun hF => absurd hbnF (by rw [hF]; decide)) (fun hF => absurd hbnF (by rw [hF]; decide))
                    htokNat evMatch (.bigNat (by simpa using repLimbsC_toRepLimbs hlimDec))
                exact ⟨hle, hvOk, hvSucc, d1, w', h', (ext1.trans ext2).trans ext3, ev1, hbtvr1, hnb1,
                  fun _ _ hEq => by cases hEq⟩
          | base rb =>
            rw [hrx] at hbtvrX hrhs hrxEq hrxCore
            have hFieldNatProj : ∀ (rb0 : Rep) (n : Nat),
                vx = .lit (.nat n) → wx = .field (n : F) →
                n < min (BigRep.base rb0).fieldBound natLimit →
                isSafeCoerceBig (.base (.nat (BigRep.base rb0).fieldBound)) target = true →
                (∀ {fStep : BigCx → OffMap → Var → String → BigRep → BigRep → BLowerM (Lower.Expr × Option (String × Nat))}
                   {fTrap : BigCx → BigRep → String → BLowerM Lower.Expr},
                  (∀ c0 o0 x0 n0 r0 t0, fStep c0 o0 x0 n0 r0 t0 =
                    match o0.lookup x0 with
                    | some (baseNm, d) =>
                      if d < 256 then do
                        let e0 ← coerceBigE c0 (.base (.nat r0.fieldBound)) t0 (subE (vE baseNm) (litE (d + 1)))
                        pure (e0, match t0 with | .base (.nat _) => some (baseNm, d + 1) | _ => none)
                      else do
                        let e0 ← coerceBigE c0 (.base (.nat r0.fieldBound)) t0 (subE (vE n0) (litE 1))
                        pure (e0, match t0 with | .base (.nat _) => some (n0, 1) | _ => none)
                    | none => do
                      let e0 ← coerceBigE c0 (.base (.nat r0.fieldBound)) t0 (subE (vE n0) (litE 1))
                      pure (e0, match t0 with | .base (.nat _) => some (n0, 1) | _ => none)) →
                  (if (cx.base.P.known.natSucc == some c' && i == 0) = true then
                    if nz.contains x = true then fStep cx offs x nx (.base rb0) target
                    else do
                      let tr ← fTrap cx (.base (.nat (BigRep.base rb0).fieldBound)) "Nat.zero has no field"
                      let e0 ← coerceBigE cx (.base (.nat (BigRep.base rb0).fieldBound)) target
                        (matchE (vE nx) [(.literal 0, tr), (.wildcard, subE (vE nx) (litE 1))])
                      pure (e0, none)
                  else do
                    let tr ← fTrap cx target "projection of non-Nat.succ on Nat"
                    pure (tr, none)) st = .ok ((e, xOff?), st') →
                  BStateLe st st' ∧ ValOk cert dummyEnc ((cert.fn fid).var y) v ∧ NoRawNatSuccVal P v ∧
                  ∃ d w h', Heap.Extends h h' ∧
                    EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
                    BTVR P cert plan (bigFast P cert) h' target v w ∧
                    (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
                    (∀ baseNm offD, xOff? = some (baseNm, offD) →
                      ∃ n', v = .lit (.nat n') ∧ n' + offD < natLimit ∧
                        locals.find? (·.1 == baseNm) = some (baseNm, .field ((n' + offD : Nat) : F)))) := by
              intro rb0 n hvxEq hwxEq hnBound hsafeOut fStep fTrap hfStep hDo
              obtain ⟨m, rfl, hns, rfl, rfl⟩ := hNatSuccOf n hvxEq
              have htokNat : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target (.lit (.nat m)) := by
                apply bFwdTargetOk_of_valOk_gen dom hvOk hrepY htTargForm
                intro d' htEq; rw [htEq] at hsafeOut; simp [isSafeCoerceBig] at hsafeOut
              have hnsCx : cx.base.P.known.natSucc = some c' := hns
              simp only [hnsCx, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hDo
              by_cases hnzX : nz.contains x = true
              · simp only [hnzX, ↓reduceIte] at hDo
                obtain ⟨_, d1, w', h', ext', ev', hbtvr', hnb', hOff'⟩ :=
                  eval_stepDownBigNat_fwd fc fw bps dom.fastOk hfStep
                    hDo hBLe (hvxEq ▸ hρx) (hwxEq ▸ hloc) hnBound hoffs htCore hsafeOut hnoBN htokNat
                exact ⟨hle, hvOk, hvSucc, d1, w', h', ext', ev', hbtvr', hnb',
                  fun bn od hEq => let ⟨hsum, hlb⟩ := hOff' bn od hEq; ⟨m, rfl, hsum, hlb⟩⟩
              · simp only [hnzX, Bool.false_eq_true, ↓reduceIte] at hDo
                obtain ⟨tr, s1, _, hDo⟩ := bBind_ok_inv hDo
                obtain ⟨eCo, s2, hco, hret⟩ := bBind_ok_inv hDo
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
                have hmLtMin : m < min (BigRep.base rb0).fieldBound natLimit := Nat.lt_trans (Nat.lt_succ_self m) hnBound
                have hmLim : m < natLimit := (Nat.lt_min.mp hmLtMin).2
                have hnLim : m + 1 < natLimit := (Nat.lt_min.mp hnBound).2
                have hne0 : ((m + 1 : Nat) : F) ≠ 0 := fc.ne_zero_of_pos56 (Nat.succ_pos m) hnLim
                have evSub : EvalExprN world 0 [] locals (qualifyExprF F (subE (vE nx) (litE 1))) h (.field (m : F)) h := by
                  simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Nat.cast_one]
                  have hEq : ((m + 1 : Nat) : F) - (1 : F) = (m : F) := by push_cast; ring
                  have hlit : EvalExprN world 0 [] locals (.literal (1 : F)) h (.field (1 : F)) h := .literal
                  have hsub := mkF_sub (.var (hwxEq ▸ hloc)) hlit
                  rw [hEq] at hsub; exact hsub
                have evMatch : EvalExprN world 0 [] locals
                    (qualifyExprF F (matchE (vE nx) [(.literal 0, tr), (.wildcard, subE (vE nx) (litE 1))]))
                    h (.field (m : F)) h := by
                  simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
                    List.map_cons, List.map_nil, qualifyPat, Aiur.Generic.Pattern.map, Nat.cast_zero]
                  exact mkF_match_lit_miss hne0 (.var (hwxEq ▸ hloc))
                    (by simpa [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evSub)
                obtain ⟨d1, w', h', _, ext', ev', hbtvr', hnb'⟩ :=
                  eval_coerceBigE_fwd fc fw bps dom.fastOk hco rfl htCore hsafeOut hBLe
                    (fun hF => ⟨(hnoBN hF).1, rfl⟩) (fun _ => .nat hmLim) htokNat evMatch (.nat hmLtMin)
                exact ⟨hle, hvOk, hvSucc, d1, w', h', ext', ev', hbtvr', hnb',
                  fun _ _ hEq => by cases hEq⟩
            cases rb with
            | nat b0 =>
              dsimp only at hrhs
              cases hbtvrX with
              | nat hmin =>
                have hsafeOut : isSafeCoerceBig (.base (.nat (BigRep.base (.nat b0)).fieldBound)) target = true := by
                  have hnn' := hnn; rw [← hrxEq] at hnn'; simpa [BigRep.fieldBound, Rep.fieldBound, hcxVar] using hnn'
                exact hFieldNatProj (.nat b0) _ rfl rfl (by simpa [BigRep.fieldBound, Rep.fieldBound] using hmin) hsafeOut (fun _ _ _ _ _ _ => rfl) hrhs
            | w8 =>
              dsimp only at hrhs
              cases hbtvrX with
              | w8 h256 =>
                have hsafeOut : isSafeCoerceBig (.base (.nat (BigRep.base .w8).fieldBound)) target = true := by
                  have hnn' := hnn; rw [← hrxEq] at hnn'; simpa [BigRep.fieldBound, Rep.fieldBound, hcxVar] using hnn'
                exact hFieldNatProj .w8 _ rfl rfl (Nat.lt_min.mpr ⟨h256, lt_trans h256 (by unfold natLimit; omega)⟩) hsafeOut (fun _ _ _ _ _ _ => rfl) hrhs
            | w16 =>
              dsimp only at hrhs
              cases hbtvrX with
              | w16 h65 =>
                have hsafeOut : isSafeCoerceBig (.base (.nat (BigRep.base .w16).fieldBound)) target = true := by
                  have hnn' := hnn; rw [← hrxEq] at hnn'; simpa [BigRep.fieldBound, Rep.fieldBound, hcxVar] using hnn'
                exact hFieldNatProj .w16 _ rfl rfl (Nat.lt_min.mpr ⟨h65, lt_trans h65 (by unfold natLimit; omega)⟩) hsafeOut (fun _ _ _ _ _ _ => rfl) hrhs
            | data d =>
              cases hDarr : cx.fast.datasArr[d]? with
              | none => simp only [hDarr] at hrhs; exact False.elim (bLift_err_elim hrhs (fun _ _ => rfl))
              | some D' =>
                simp only [hDarr] at hrhs
                obtain ⟨D, hD, hDctors⟩ := fastRepEnvOk_datasArr_some_inv dom.fastOk hDarr
                have hnodeInfo : ∃ node,
                    (∀ dScrut, EvalExprN world dScrut [] locals
                      (qualifyExprF F (if cx.isPtrData d then
                        match lookupLoaded loaded x d with | some vxNm => vE vxNm | none => .load (vE nx)
                      else vE nx)) h node h) ∧
                    BigNatWholeProof.BTVRDataNode P cert plan (bigFast P cert) h d vx node ∧
                    (bps.stFinal.needBigNat = false → noObjBNVal node = true) := by
                  rcases BigNatWholeProof.BTVR_data_unbox hbtvrX with ⟨hnp, hnode⟩ | ⟨hptr, addr, wNode, rfl, haddr, hnode⟩
                  · refine ⟨wx, fun dScrut => ?_, hnode, fun hF => (hnoBN hF).2 nx wx hloc⟩
                    have hnpCx : cx.isPtrData d = false := hnp
                    rw [hnpCx]; simp only [Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                    exact .var hloc
                  · have hptrCx : cx.isPtrData d = true := hptr
                    cases hld : lookupLoaded loaded x d with
                    | some vxNm =>
                      have hll : loaded.lookup x = some (vxNm, d) := by
                        unfold lookupLoaded at hld
                        cases hl0 : loaded.lookup x with
                        | none => simp [hl0] at hld
                        | some p =>
                          rcases p with ⟨v1, d1⟩
                          rw [hl0] at hld; dsimp only at hld
                          by_cases hdEq : (d1 == d) = true
                          · simp only [hdEq, ↓reduceIte, Option.some.injEq] at hld
                            subst hld; have hd1 : d1 = d := beq_iff_eq.mp hdEq; subst hd1; rfl
                          · simp [hdEq] at hld
                      obtain ⟨nx0, v0, node0, hvm0, _, hρ0, hloc0, hnode0⟩ := hloaded x vxNm d hll
                      rw [hρx, Option.some.injEq] at hρ0; subst hρ0
                      refine ⟨node0, fun dScrut => ?_, hnode0, fun hF => (hnoBN hF).2 vxNm node0 hloc0⟩
                      rw [hptrCx]; simp only [↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                      exact .var hloc0
                    | none =>
                      refine ⟨wNode, fun dScrut => ?_, hnode, fun hF => noObjBNVals_mem (hnoBN hF).1 (List.mem_of_getElem? haddr)⟩
                      rw [hptrCx]; simp only [↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwNodeEq⟩ := hnode
                      exact .load (value := .ptr (.enum (dataQName d)) addr) (.var hloc)
                        (by simp [loadValue, haddr, hwNodeEq, bind, Except.bind, pure, Except.pure])
                obtain ⟨wNode, evScrutFn, hnode, hnoBNNode⟩ := hnodeInfo
                obtain ⟨ci, D0, cInfo, fl, idx, entry, fs0, ws, hD0, hci0, atIdx, keyEq, arEq, hflLen, hfields, hvxEq, hwNodeEq⟩ := hnode
                subst hvxEq; subst hwNodeEq
                rw [hD, Option.some.injEq] at hD0; subst hD0
                simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at has
                obtain ⟨rfl, rfl⟩ := has
                have hciD' : D'.ctors[ci]? = some (cInfo.key, fl) := by rw [hDctors]; exact hci0
                have hndC : (D'.ctors.map Prod.fst).Nodup := by
                  rw [hDctors]
                  have hdn := fastRepEnvOk_dataCtorsNodup dom.fastOk
                  unfold BigNatWholeProof.dataCtorsNodup at hdn
                  exact (Lower.allDistinct_iff_nodup _).mp (List.all_eq_true.mp hdn D (List.mem_of_getElem? (by simpa [ShapeCert.data?] using hD)))
                have hdciEq : dataCtorIdxPub D' cInfo.key = some (ci, fl) :=
                  dataCtorIdxPub_of_getElem?_nodup hndC hciD'
                have hceF : cx.fast.ctorEntry? P cInfo.key = some (idx, entry) := by
                  simp only [bigAllowedRhs, beq_iff_eq] at hallow
                  rw [hallow]; exact keyEq ▸ ctorEntry?_complete bps.keysNd atIdx
                have hiLt : i < fl.length := by
                  have : i < fs0.length := (List.getElem?_eq_some_iff.mp hfi).1; omega
                have hflGet : fl[i]? = some fl[i] := List.getElem?_eq_getElem hiLt
                have hwsLen : ws.length = entry.arity := by
                  have := BigNatWholeProof.BTVRDataFields.length_eq hfields; omega
                have hwsGet : ws[i]? = some (ws[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
                obtain ⟨v0, hv0, hfieldCase⟩ := BigNatWholeProof.BTVRDataFields.getElem?_some hfields hflGet hwsGet
                rw [hfi, Option.some.injEq] at hv0; subst hv0
                let sh := fl[i]
                let fr := bigDataFieldRep plan (bigFast P cert) d ci i sh
                obtain ⟨hrepSh, hcoreSh⟩ := (fastRepEnvOk_dataField dom.fastOk hD (List.mem_of_getElem? hci0)).2 sh (List.getElem_mem hiLt)
                have hfrCore : isBigCoreRep fr = true := by
                  unfold fr bigDataFieldRep; rw [hrepSh]
                  cases hr0 : repOf P cert (scanFeatures P) sh with
                  | nat _ => by_cases hbp : plan.isBigDataField d ci i = true <;> simp [hbp, isBigCoreRep, isNatCoreRep]
                  | _ => rw [hr0] at hcoreSh; simpa [isBigCoreRep] using hcoreSh
                have hsafeOut : isSafeCoerceBig fr target = true := by
                  have hnn' := hnn
                  simp only [← hrxEq, hDarr, hdciEq, hflGet] at hnn'
                  exact hnn'
                have hrhs' :
                    (match dataCtorIdxPub D' cInfo.key with
                     | some (ci0, fl0) =>
                       match cx.fast.ctorEntry? cx.base.P cInfo.key, fl0[i]? with
                       | some (idx0, entry0), some sh0 => do
                         let nm := ctorNameOf idx0 entry0.key
                         let fr0 := cx.dataFieldRep d ci0 i sh0
                         let q ← (fun s : BState => Except.ok (localName s.base.nextLocal, { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } }) : BLowerM String)
                         let raw := if cx.dataFieldNeedsPtr d fr0 then Aiur.Generic.Expr.load (vE q) else vE q
                         let body ← coerceBigE cx fr0 target raw
                         let scrut := if cx.isPtrData d then
                             match lookupLoaded loaded x d with | some vx0 => vE vx0 | none => Aiur.Generic.Expr.load (vE nx)
                           else vE nx
                         let pats := (List.range entry0.arity).map fun j => if j = i then Aiur.Generic.Pattern.bind q else Aiur.Generic.Pattern.wildcard
                         return (matchE scrut [(Aiur.Generic.Pattern.construct (Aiur.Generic.Ty.named (dataName d) []) nm pats, body)], none)
                       | _, _ => (throw "" : BLowerM (Lower.Expr × Option (String × Nat)))
                     | none => (throw "" : BLowerM (Lower.Expr × Option (String × Nat)))) st = .ok ((e, xOff?), st') := by
                  have hDataProj :
                      ∀ (fD : DataDecl CtorKey → CtorKey → Option (Nat × List Shape))
                        (fF : BLowerM String)
                        (err1 err2 : BLowerM Lower.Expr),
                      (match fD D' cInfo.key with
                       | some (ci0, fl0) =>
                         match cx.fast.ctorEntry? cx.base.P cInfo.key, fl0[i]? with
                         | some (idx0, entry0), some sh0 => do
                           let nm := ctorNameOf idx0 entry0.key
                           let fr0 := cx.dataFieldRep d ci0 i sh0
                           let q ← fF
                           let raw := if cx.dataFieldNeedsPtr d fr0 then Aiur.Generic.Expr.load (vE q) else vE q
                           let body ← coerceBigE cx fr0 target raw
                           let scrut := if cx.isPtrData d then
                               match lookupLoaded loaded x d with | some vx0 => vE vx0 | none => Aiur.Generic.Expr.load (vE nx)
                             else vE nx
                           let pats := (List.range entry0.arity).map fun j => if j = i then Aiur.Generic.Pattern.bind q else Aiur.Generic.Pattern.wildcard
                           return (matchE scrut [(Aiur.Generic.Pattern.construct (Aiur.Generic.Ty.named (dataName d) []) nm pats, body)], none)
                         | _, _ => do return (← err1, none)
                       | none => do return (← err2, none)) st = .ok ((e, xOff?), st') →
                      (fD D' cInfo.key = dataCtorIdxPub D' cInfo.key) →
                      (∀ s, fF s = Except.ok (localName s.base.nextLocal, { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })) →
                      (match dataCtorIdxPub D' cInfo.key with
                       | some (ci0, fl0) =>
                         match cx.fast.ctorEntry? cx.base.P cInfo.key, fl0[i]? with
                         | some (idx0, entry0), some sh0 => do
                           let nm := ctorNameOf idx0 entry0.key
                           let fr0 := cx.dataFieldRep d ci0 i sh0
                           let q ← (fun s : BState => Except.ok (localName s.base.nextLocal, { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } }) : BLowerM String)
                           let raw := if cx.dataFieldNeedsPtr d fr0 then Aiur.Generic.Expr.load (vE q) else vE q
                           let body ← coerceBigE cx fr0 target raw
                           let scrut := if cx.isPtrData d then
                               match lookupLoaded loaded x d with | some vx0 => vE vx0 | none => Aiur.Generic.Expr.load (vE nx)
                             else vE nx
                           let pats := (List.range entry0.arity).map fun j => if j = i then Aiur.Generic.Pattern.bind q else Aiur.Generic.Pattern.wildcard
                           return (matchE scrut [(Aiur.Generic.Pattern.construct (Aiur.Generic.Ty.named (dataName d) []) nm pats, body)], none)
                         | _, _ => (throw "" : BLowerM (Lower.Expr × Option (String × Nat)))
                       | none => (throw "" : BLowerM (Lower.Expr × Option (String × Nat)))) st = .ok ((e, xOff?), st') := by
                    intro fD fF err1 err2 h0 hfD hfF
                    have hceCx : cx.fast.ctorEntry? cx.base.P cInfo.key = some (idx, entry) := hceF
                    rw [hfD] at h0
                    rw [hdciEq] at h0 ⊢
                    simp only [hceCx, hflGet] at h0 ⊢
                    have hfFEq : fF = (fun s : BState => Except.ok (localName s.base.nextLocal, { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })) :=
                      funext hfF
                    simpa only [hfFEq] using h0
                  refine hDataProj _ _ _ _ hrhs ?_ (fun _ => rfl)
                  exact dataCtorIdx_elim_pub (D := D') (k := cInfo.key) (Q := fun r => _ = r) rfl
                    (fun D1 _ => by rcases D1 with ⟨_, _, cs, _, _⟩; cases cs with | nil => rfl | cons hd tl => cases hd; rfl)
                    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
                have hceCx : cx.fast.ctorEntry? cx.base.P cInfo.key = some (idx, entry) := hceF
                simp only [hdciEq, hceCx, hflGet] at hrhs'
                obtain ⟨q, s1, hqF, hrhs'⟩ := bBind_ok_inv hrhs'
                obtain ⟨body, s2, hco, hret⟩ := bBind_ok_inv hrhs'
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
                simp only [Except.ok.injEq, Prod.mk.injEq] at hqF
                obtain ⟨rfl, rfl⟩ := hqF
                have hleCo := (coerceBigE_spec hco).1
                have hmpNode : world.matchPattern [] h
                    (qualifyPatF F (.construct (.named (dataName d) []) (ctorNameOf idx entry.key)
                      ((List.range entry.arity).map fun j => if j = i then .bind (localName st.base.nextLocal) else .wildcard)))
                    (.construct (dataQName d) (ctorNameOf idx cInfo.key) ws) =
                    .ok (some [(localName st.base.nextLocal, ws[i]'(by omega))]) := by
                  have hmapP :
                      ((List.range entry.arity).map fun x =>
                        (qualifyPat (if x = i then Aiur.Generic.Pattern.bind (localName st.base.nextLocal) else .wildcard)).map (Nat.cast : Nat → F)) =
                      ((List.range entry.arity).map fun j => if 0 + j = 0 + i then Aiur.Generic.Pattern.bind (localName st.base.nextLocal) else .wildcard) := by
                    simp only [Nat.zero_add]
                    congr 1; funext j; split <;> simp [qualifyPat, Aiur.Generic.Pattern.map]
                  simp only [qualifyPatF, qualifyPat, qualifyTy, qualifyName_dataName,
                    Aiur.Generic.Pattern.map, List.map_map, Function.comp_def, List.map_nil]
                  rw [hmapP, keyEq]
                  simp only [World.matchPattern, matchPatternWith, constructorName, Aiur.Generic.Ty.subst,
                    Aiur.Generic.Ty.toCore, List.map_nil, Instance.symbol, List.isEmpty_nil,
                    List.length_map, List.length_range, hwsLen, bne_self_eq_false, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
                  rw [matchListWith_attach_eq_big]
                  exact matchListWith_projPats_big 0 entry.arity i ws (ws[i]'(by omega)) hwsLen (by omega) hwsGet
                have hshEq : sh = fl[i]'(by omega) :=
                  Option.some.inj (hflGet.symm.trans (List.getElem?_eq_getElem _))
                have hBody0 : ∃ wf,
                    EvalExprN world 0 [] ((localName st.base.nextLocal, ws[i]'(by omega)) :: locals)
                      (qualifyExprF F (if cx.dataFieldNeedsPtr d fr then .load (vE (localName st.base.nextLocal)) else vE (localName st.base.nextLocal)))
                      h wf h ∧
                    BTVR P cert plan (bigFast P cert) h fr v wf ∧
                    (bps.stFinal.needBigNat = false → noObjBNHeap h = true ∧ noObjBNVal wf = true) := by
                  rcases hfieldCase with ⟨hnpF, hbf⟩ | ⟨hptrF, addrF, wf, hwsEq, haddrF, hbf⟩
                  · have hnpFCx : cx.dataFieldNeedsPtr d fr = false := by
                      dsimp only [cx, BigCx.dataFieldNeedsPtr, fr]
                      unfold bigDataFieldNeedsPtr at hnpF
                      simp only [Nat.zero_add] at hnpF
                      rw [hshEq]; convert hnpF
                    refine ⟨ws[i]'(by omega), ?_, by simpa [fr, hshEq] using hbf, fun hF => ?_⟩
                    · rw [hnpFCx]; simp only [Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                      exact .var (by simp)
                    · have hnwN := hnoBNNode hF
                      simp only [noObjBNVal, Bool.and_eq_true] at hnwN
                      exact ⟨(hnoBN hF).1, noObjBNVals_mem hnwN.2 (List.getElem_mem _)⟩
                  · have hptrFCx : cx.dataFieldNeedsPtr d fr = true := by
                      dsimp only [cx, BigCx.dataFieldNeedsPtr, fr]
                      unfold bigDataFieldNeedsPtr at hptrF
                      simp only [Nat.zero_add] at hptrF
                      rw [hshEq]; convert hptrF
                    refine ⟨wf, ?_, by simpa [fr, hshEq] using hbf, fun hF => ⟨(hnoBN hF).1, noObjBNVals_mem (hnoBN hF).1 (List.mem_of_getElem? haddrF)⟩⟩
                    rw [hptrFCx]; simp only [↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                    exact .load (value := .ptr wf.type addrF) (.var (by simp [hwsEq]))
                      (by simp [loadValue, haddrF, bind, Except.bind, pure, Except.pure])
                obtain ⟨wf, evBody0, hbtvrF, hnbF⟩ := hBody0
                have hlimNoBNF : bps.stFinal.needBigNat = false → ValWithinLimit v := by
                  intro hF
                  have hfrNotBig : fr ≠ .bigNat := hnoBigField hF d D ci cInfo.key fl i sh hD
                    (hvmValidData _ (mem_of_lookup_eq_some_fwd hlook) d hrx) hci0 hflGet
                  have hfrVd : ∀ d', fr = .base (.data d') → (bigFast P cert).validDataArr.getD d' false = true := by
                    intro d' hEq
                    have hrEq : repOf P cert (scanFeatures P) sh = .data d' := by
                      unfold fr bigDataFieldRep at hEq; rw [hrepSh] at hEq
                      cases hr0 : repOf P cert (scanFeatures P) sh with
                      | nat _ => rw [hr0] at hEq; by_cases hbp : plan.isBigDataField d ci i = true <;> simp [hbp] at hEq
                      | data _ => rw [hr0] at hEq; cases hEq; rfl
                      | irr | w8 | w16 | w32 | w64 | «enum» _ | obj => rw [hr0] at hEq; cases hEq
                    rw [fastRepEnvOk_validData dom.fastOk]; exact (validData_of_repOf_eq_data hrEq).1
                  exact btvr_valWithinLimit_of_noBN dom.fastOk (hnoBigField hF) (hnbF hF).1 hbtvrF hfrCore hfrNotBig hfrVd (hnbF hF).2
                have htokF : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target v := by
                  apply bFwdTargetOk_of_valOk_gen dom hvOk hrepY htTargForm
                  intro d' htEq
                  cases hfr0 : fr with
                  | bigNat => rw [hfr0, htEq] at hsafeOut; simp [isSafeCoerceBig] at hsafeOut
                  | base rbf =>
                    cases rbf with
                    | obj =>
                      left
                      refine ⟨huses d' ?_, hlimNoBNF⟩
                      have hfrCx : cx.dataFieldRep d ci i sh = .base .obj := hfr0
                      have htCx : cx.varRep fid y = .base (.data d') := htEq
                      simp only [codeUsesObjToData, ← hrxEq, hDarr, hdciEq, hflGet, ← hshEq, hfrCx, htCx,
                        beq_self_eq_true, Bool.and_self, Bool.true_or]
                    | data d0 =>
                      right
                      rw [hfr0, htEq] at hsafeOut; unfold isSafeCoerceBig at hsafeOut
                      have hdEq : d0 = d' := by
                        by_cases he : d0 = d'
                        · exact he
                        · simp [he] at hsafeOut
                      subst hdEq
                      exact bigValFitsData_of_btvr dom.fastOk bps.stFinal.needBigNat (hfr0 ▸ hbtvrF)
                    | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ =>
                      rw [hfr0, htEq] at hsafeOut; simp [isSafeCoerceBig] at hsafeOut
                obtain ⟨d1, w', h', _, ext', evBody, hbtvr', hnb'⟩ :=
                  eval_coerceBigE_fwd fc fw bps dom.fastOk hco hfrCore htCore hsafeOut hBLe hnbF hlimNoBNF htokF evBody0 hbtvrF
                refine ⟨hle, hvOk, hvSucc, d1, w', h', ext', ?_, hbtvr', hnb', fun _ _ hEq => by cases hEq⟩
                simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                rw [TypedForward.map_qualifyArmsF_fwd]
                have hselArm : SourceSemantics.selectArm world [] h
                    (Value.construct (dataQName d) (ctorNameOf idx cInfo.key) ws)
                    (([(Aiur.Generic.Pattern.construct (Aiur.Generic.Ty.named (dataName d) []) (ctorNameOf idx entry.key)
                      (List.map (fun j => if j = i then Aiur.Generic.Pattern.bind (localName st.base.nextLocal) else Aiur.Generic.Pattern.wildcard)
                        (List.range entry.arity)), body)]).map fun (p, a) => (qualifyPatF F p, qualifyExprF F a)) =
                    .ok (some ([(localName st.base.nextLocal, ws[i]'(by omega))], qualifyExprF F body)) := by
                  simp only [List.map_cons, List.map_nil, SourceSemantics.selectArm, bind, Except.bind, hmpNode]
                  rfl
                exact .matchValue (evScrutFn d1) hselArm evBody
            | obj =>
              cases hbtvrX with
              | obj hvrX =>
                obtain ⟨_, s1, hmkO, hrhs⟩ := bBind_ok_inv hrhs
                have hsafeOut : isSafeCoerceBig (.base .obj) target = true := by
                  simpa [← hrxEq, hcxVar] using hnn
                by_cases hns : (cx.base.P.known.natSucc == some c' && i == 0) = true
                · simp only [hns, ↓reduceIte] at hrhs
                  simp only [Bool.and_eq_true, beq_iff_eq] at hns
                  obtain ⟨_, s2, hmkK, hrhs⟩ := bBind_ok_inv hrhs
                  obtain ⟨qn, s3, hqn, hrhs⟩ := bBind_ok_inv hrhs
                  obtain ⟨qbn, s4, hqbn, hrhs⟩ := bBind_ok_inv hrhs
                  obtain ⟨tr, s5, htr, hrhs⟩ := bBind_ok_inv hrhs
                  obtain ⟨eCo, s6, hco, hret⟩ := bBind_ok_inv hrhs
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
                  obtain ⟨rfl, hs3⟩ := bFreshLocal_ok_inv hqn (fun _ => rfl)
                  obtain ⟨rfl, hs4⟩ := bFreshLocal_ok_inv hqbn (fun _ => rfl)
                  have hle23 : BStateLe s2 s3 := by rw [hs3]; exact ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase s2 _⟩
                  have hle34 : BStateLe s3 s4 := by rw [hs4]; exact ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase s3 _⟩
                  subst hs3 hs4
                  have hle45 : BStateLe _ s5 := bTrapE_bStateLe_direct htr (fun _ _ _ => rfl)
                    (fun fuel _ r0 => by cases fuel <;> cases r0 with | bigNat => rfl | base rb => cases rb <;> rfl)
                    (fun x _ => by cases x <;> rfl) (fun _ => rfl) (fun _ _ => rfl)
                  have hle56 := (coerceBigE_spec hco).1
                  have hs2Eq : s2 = { s1 with base := { s1.base with demand := { s1.base.demand with needObj := true, needU64Bitwise := true } }, needBigNat := true, needKlimbsToObj := true } :=
                    bMark0_ok_inv hmkK (fun _ => rfl)
                  have hle2F : BStateLe s2 bps.stFinal := (((hle23.trans hle34).trans hle45).trans hle56).trans hBLe
                  have hbnF : bps.stFinal.needBigNat = true := hle2F.flags.needBigNat (by rw [hs2Eq])
                  have hktoF : bps.stFinal.needKlimbsToObj = true := hle2F.flags.needKlimbsToObj (by rw [hs2Eq])
                  have hobjF : bps.stFinal.base.demand.needObj = true := hle2F.base.demand.needObj (by rw [hs2Eq])
                  have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbnF
                  have hRawEv : ∃ d0 w0 h1, Heap.Extends h h1 ∧
                      EvalExprN world d0 [] locals
                        (qualifyExprF F (matchE (vE nx)
                          [(pN (.bind (localName s2.base.nextLocal)),
                              matchE (vE (localName s2.base.nextLocal))
                                [(.literal 0, tr), (.wildcard, natE (subE (vE (localName s2.base.nextLocal)) (litE 1)))]),
                           (pC "BN" [.bind (localName (s2.base.nextLocal + 1))],
                              matchE (callE "KernelPrim::klimbs_is_zero" [vE (localName (s2.base.nextLocal + 1))])
                                [(.literal 0, callE "klimbs_to_obj" [callE "KernelPrim::klimbs_dec" [vE (localName (s2.base.nextLocal + 1))]]),
                                 (.wildcard, tr)]),
                           (.wildcard, tr)]))
                        h w0 h1 ∧
                      BTVR P cert plan (bigFast P cert) h1 (.base .obj) v w0 := by
                    cases hvrX with
                    | erased => simp [Fir.Val.asCtor] at has
                    | str _ => simp [Fir.Val.asCtor] at has
                    | @ctor cInfo _ _ _ _ _ _ _ _ =>
                      simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at has
                      obtain ⟨rfl, rfl⟩ := has
                      have hvxS := hnoSuccEnv x _ hρx; unfold NoRawNatSuccVal at hvxS
                      exact False.elim (hvxS.1 hns.1)
                    | @nat n hnLim =>
                      obtain ⟨m, rfl, _, _, rfl⟩ := hNatSuccOf n rfl
                      have hne0 : ((m + 1 : Nat) : F) ≠ 0 := fc.ne_zero_of_pos56 (Nat.succ_pos m) hnLim
                      have hmpN : world.matchPattern [] h (qualifyPatF F (pN (.bind (localName s2.base.nextLocal))))
                          (.construct objQName "N" [.field ((m + 1 : Nat) : F)]) =
                          .ok (some [(localName s2.base.nextLocal, .field ((m + 1 : Nat) : F))]) := by
                        simp [qualifyPatF, qualifyPat, pN, objTy, qualifyTy, qualifyName_obj,
                          Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName,
                          Aiur.Generic.Ty.toCore, Instance.symbol,
                          matchListWith, bind, Except.bind, pure, Except.pure]
                      have evArm : EvalExprN world 0 [] ([(localName s2.base.nextLocal, .field ((m + 1 : Nat) : F))] ++ locals)
                          (qualifyExprF F (matchE (vE (localName s2.base.nextLocal))
                            [(.literal 0, tr), (.wildcard, natE (subE (vE (localName s2.base.nextLocal)) (litE 1)))]))
                          h (.construct objQName "N" [.field (m : F)]) h := by
                        simp only [matchE, vE, natE, mk, subE, litE, qualifyExprF, qualifyExpr,
                          Aiur.Generic.Expr.map, List.map_cons, List.map_nil, qualifyPat,
                          Aiur.Generic.Pattern.map, Nat.cast_zero, Nat.cast_one, qualifyName_obj, Option.map_some]
                        have evQ : EvalExprN world 0 [] ([(localName s2.base.nextLocal, .field ((m + 1 : Nat) : F))] ++ locals)
                            (.var (localName s2.base.nextLocal)) h (.field ((m + 1 : Nat) : F)) h := .var (by simp)
                        refine mkF_match_lit_miss hne0 evQ (.construct (.cons ?_ .nil))
                        have hEq : ((m + 1 : Nat) : F) - (1 : F) = (m : F) := by push_cast; ring
                        have hlit : EvalExprN world 0 [] ([(localName s2.base.nextLocal, .field ((m + 1 : Nat) : F))] ++ locals)
                            (.literal (1 : F)) h (.field (1 : F)) h := .literal
                        have hsub := mkF_sub evQ hlit
                        rw [hEq] at hsub; exact hsub
                      refine ⟨0, .construct objQName "N" [.field (m : F)], h, Heap.Extends.refl h, ?_,
                        .obj (.nat (Nat.lt_trans (Nat.lt_succ_self m) hnLim))⟩
                      simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                      refine .matchValue (.var hloc) ?_ evArm
                      rw [TypedForward.map_qualifyArmsF_fwd]
                      simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, hmpN]; rfl
                    | @natBig n p hlimX =>
                      obtain ⟨m, rfl, _, _, rfl⟩ := hNatSuccOf n rfl
                      have hmpNMiss : world.matchPattern [] h (qualifyPatF F (pN (.bind (localName s2.base.nextLocal))))
                          (.construct objQName "BN" [p]) = .ok none := by
                        simp [qualifyPatF, qualifyPat, pN, objTy, qualifyTy, qualifyName_obj,
                          Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName,
                          Aiur.Generic.Ty.toCore, Instance.symbol, pure, Except.pure]
                      have hmpBN : world.matchPattern [] h (qualifyPatF F (pC "BN" [.bind (localName (s2.base.nextLocal + 1))]))
                          (.construct objQName "BN" [p]) =
                          .ok (some [(localName (s2.base.nextLocal + 1), p)]) := by
                        simp [qualifyPatF, qualifyPat, pC, objTy, qualifyTy, qualifyName_obj,
                          Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName,
                          Aiur.Generic.Ty.toCore, Instance.symbol,
                          matchListWith, bind, Except.bind, pure, Except.pure]
                      obtain ⟨dIz, h1, ext1, evIz⟩ := (fw.kprim (Or.inr (Or.inr ht64))).klimbs_is_zero_mk (m + 1) p h hlimX
                      obtain ⟨dDec, pDec, h2, ext2, evDec, hlimDec⟩ :=
                        (fw.kprim (Or.inr (Or.inr ht64))).klimbs_dec_mk (m + 1) p h1 (repLimbs_mono ext1 hlimX)
                      obtain ⟨dObj, wObj, h3, ext3, evObj, hvrObj⟩ :=
                        evalFnN_klimbsToObj_fwd fc (fw.u8u64 ht64) (fw.kprim (Or.inr (Or.inr ht64)))
                          (bps.providesKlimbsSingleToObj fw (Or.inl hktoF))
                          (bps.providesKlimbsToObj fw (Or.inl hktoF))
                          (by simpa using repLimbsC_toRepLimbs hlimDec)
                      let locArm := (localName (s2.base.nextLocal + 1), p) :: locals
                      have hqIz : qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" := rfl
                      have hqDec : qualifyName "KernelPrim::klimbs_dec" = "KernelPrim::klimbs_dec" := rfl
                      have evScrutIz : EvalExprN world (dIz + 1) [] locArm
                          (qualifyExprF F (callE "KernelPrim::klimbs_is_zero" [vE (localName (s2.base.nextLocal + 1))]))
                          h (.field (0 : F)) h1 := by
                        simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hqIz,
                          Option.map_some, List.map_cons, List.map_nil]
                        exact mkF_call' (by simpa using evIz) (.cons (.var (by simp [locArm])) .nil) (Nat.lt_succ_self _)
                      have evDecCall : EvalExprN world (dDec + 1) [] locArm
                          (qualifyExprF F (callE "KernelPrim::klimbs_dec" [vE (localName (s2.base.nextLocal + 1))]))
                          h1 pDec h2 := by
                        simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hqDec,
                          Option.map_some, List.map_cons, List.map_nil]
                        exact mkF_call' evDec (.cons (.var (by simp [locArm])) .nil) (Nat.lt_succ_self _)
                      have evKtoCall : EvalExprN world (max (dDec + 1) (dObj + 1)) [] locArm
                          (qualifyExprF F (callE "klimbs_to_obj" [callE "KernelPrim::klimbs_dec" [vE (localName (s2.base.nextLocal + 1))]]))
                          h1 wObj h3 := by
                        have hqKto : qualifyName "klimbs_to_obj" = qualified "klimbs_to_obj" := by
                          simp [qualifyName, Lower.hasDoubleColon, qualified, moduleName]
                        have evDecCall' : EvalExprN world (dDec + 1) [] locArm
                            (.call "KernelPrim::klimbs_dec" (some []) [.var (localName (s2.base.nextLocal + 1))]) h1 pDec h2 := by
                          simpa [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hqDec] using evDecCall
                        simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hqKto, hqDec,
                          Option.map_some, List.map_cons, List.map_nil]
                        exact mkF_call' evObj
                          (.cons (evDecCall'.mono (Nat.le_max_left _ _)) .nil)
                          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
                      have evArm : EvalExprN world (max (dIz + 1) (max (dDec + 1) (dObj + 1))) [] locArm
                          (qualifyExprF F (matchE (callE "KernelPrim::klimbs_is_zero" [vE (localName (s2.base.nextLocal + 1))])
                            [(.literal 0, callE "klimbs_to_obj" [callE "KernelPrim::klimbs_dec" [vE (localName (s2.base.nextLocal + 1))]]),
                             (.wildcard, tr)])) h wObj h3 := by
                        simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
                          List.map_cons, List.map_nil, qualifyPat, Aiur.Generic.Pattern.map, Nat.cast_zero]
                        exact mkF_match_lit_hit (evScrutIz.mono (Nat.le_max_left _ _)) (evKtoCall.mono (Nat.le_max_right _ _))
                      refine ⟨max (dIz + 1) (max (dDec + 1) (dObj + 1)), wObj, h3, (ext1.trans ext2).trans ext3, ?_, .obj hvrObj⟩
                      simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                      rw [TypedForward.map_qualifyArmsF_fwd]
                      have hselOuter : SourceSemantics.selectArm world [] h (.construct objQName "BN" [p])
                          ([(pN (.bind (localName s2.base.nextLocal)),
                              matchE (vE (localName s2.base.nextLocal))
                                [(.literal 0, tr), (.wildcard, natE (subE (vE (localName s2.base.nextLocal)) (litE 1)))]),
                            (pC "BN" [.bind (localName (s2.base.nextLocal + 1))],
                              matchE (callE "KernelPrim::klimbs_is_zero" [vE (localName (s2.base.nextLocal + 1))])
                                [(.literal 0, callE "klimbs_to_obj" [callE "KernelPrim::klimbs_dec" [vE (localName (s2.base.nextLocal + 1))]]),
                                 (.wildcard, tr)]),
                            (.wildcard, tr)].map fun (p0, a0) => (qualifyPatF F p0, qualifyExprF F a0)) =
                          .ok (some ([(localName (s2.base.nextLocal + 1), p)],
                            qualifyExprF F (matchE (callE "KernelPrim::klimbs_is_zero" [vE (localName (s2.base.nextLocal + 1))])
                              [(.literal 0, callE "klimbs_to_obj" [callE "KernelPrim::klimbs_dec" [vE (localName (s2.base.nextLocal + 1))]]),
                               (.wildcard, tr)]))) := by
                        simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, hmpNMiss, hmpBN]; rfl
                      exact .matchValue (.var hloc) hselOuter evArm
                  obtain ⟨d0, w0, h1, ext1, evRaw, hbtvr0⟩ := hRawEv
                  have htokOut : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target v := by
                    apply bFwdTargetOk_of_valOk_gen dom hvOk hrepY htTargForm
                    intro d' htEq
                    refine Or.inl ⟨huses d' ?_, fun hF => absurd hbnF (by rw [hF]; decide)⟩
                    unfold codeUsesObjToData; dsimp only
                    rw [← hrxEq, hcxVar, htEq]; simp
                  obtain ⟨d1, w', h', _, ext2, ev1, hbtvr1, hnb1⟩ :=
                    eval_coerceBigE_fwd fc fw bps dom.fastOk hco rfl htCore hsafeOut hBLe
                      (fun hF => absurd hbnF (by rw [hF]; decide)) (fun hF => absurd hbnF (by rw [hF]; decide))
                      htokOut evRaw hbtvr0
                  exact ⟨hle, hvOk, hvSucc, d1, w', h', ext1.trans ext2, ev1, hbtvr1, hnb1,
                    fun _ _ hEq => by cases hEq⟩
                · simp only [hns, Bool.false_eq_true, ↓reduceIte] at hrhs
                  obtain ⟨eCo, s2, hco, hret⟩ := bBind_ok_inv hrhs
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
                  have hCtorX : ∃ cInfo, vx = .ctor cInfo fs ∧ cInfo.key = c' := by
                    cases vx with
                    | ctor cInfo fs0 =>
                      simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at has
                      exact ⟨cInfo, by rw [has.2], has.1⟩
                    | lit l =>
                      cases l with
                      | str _ => simp [Fir.Val.asCtor] at has
                      | nat n =>
                        obtain ⟨_, _, hnsEq, hi0, _⟩ := hNatSuccOf n rfl
                        have hnsCx : cx.base.P.known.natSucc = some c' := hnsEq
                        exact False.elim (hns (by simp [hnsCx, hi0]))
                    | erased => simp [Fir.Val.asCtor] at has
                  obtain ⟨cInfo, rfl, hcInfoEq⟩ := hCtorX
                  obtain ⟨wf, evProj, hvrF, hnbF⟩ :=
                    eval_projE_big_ctor_fwd (d := 0) bps.keysNd hloc hvrX hcInfoEq hfi
                  have hnoBNF : bps.stFinal.needBigNat = false → noObjBNHeap h = true ∧ noObjBNVal wf = true :=
                    fun hF => ⟨(hnoBN hF).1, hnbF (hnoBN hF).1⟩
                  have hlimNoBNF : bps.stFinal.needBigNat = false → ValWithinLimit v := fun hF =>
                    btvr_valWithinLimit_of_noBN dom.fastOk (hnoBigField hF) (hnoBN hF).1 (.obj hvrF) rfl (by decide)
                      (fun _ h => by cases h) (hnbF (hnoBN hF).1)
                  have htokOut : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target v := by
                    apply bFwdTargetOk_of_valOk_gen dom hvOk hrepY htTargForm
                    intro d' htEq
                    refine Or.inl ⟨huses d' ?_, hlimNoBNF⟩
                    unfold codeUsesObjToData; dsimp only
                    rw [hcxVar, htEq, ← hrxEq]; simp
                  obtain ⟨d1, w', h', _, ext', ev1, hbtvr1, hnb1⟩ :=
                    eval_coerceBigE_fwd fc fw bps dom.fastOk hco rfl htCore hsafeOut hBLe hnoBNF hlimNoBNF htokOut evProj (.obj hvrF)
                  exact ⟨hle, hvOk, hvSucc, d1, w', h', ext', ev1, hbtvr1, hnb1,
                    fun _ _ hEq => by cases hEq⟩
            | irr => cases hbtvrX; simp [Fir.Val.asCtor] at has
            | «enum» _ =>
              cases hbtvrX; simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at has
              obtain ⟨_, rfl⟩ := has; simp at hfi
            | w32 | w64 => simp [isBigCoreRep, isNatCoreRep] at hrxCore
      · simp [hcEq] at heval

private theorem eval_tRhsBigE_prim_arm (hPrim : TPrimBigEContract) (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (dom : BigNatForwardDom P cert plan)
    {fid : FunId} {y : Var} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {h : Heap F} {op : Prim} {as : List Arg} {v : Fir.Val}
    {e : Lower.Expr} {xOff? : Option (String × Nat)} {st st' : BState}
    (hallow : bigAllowedRhs P (bigFast P cert) (Rhs.prim op as) = true)
    (_hnoSucc : (match (Rhs.prim op as) with | .ctor c _ => P.known.natSucc != some c.key | _ => true) = true)
    (hrepY : (bigFast P cert).repOf ((cert.fn fid).var y) = repOf P cert (scanFeatures P) ((cert.fn fid).var y))
    (hcoreY : isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn fid).var y)) = true)
    (hrhsOk : RhsOk P cert (cert.fn fid) (Rhs.prim op as) ((cert.fn fid).var y))
    (henvOk : EnvOk cert dummyEnc (cert.fn fid) ρ)
    (_hnoSuccEnv : NoRawNatSuccEnv P ρ)
    (hvmCore : BVarMapBigCore vm)
    (hvmDom : BVarMapDom vm ρ)
    (hvmMatch : BVarMapMatches { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } fid vm)
    (_hvmNotBig : bps.stFinal.needBigNat = false → ∀ p ∈ vm, p.2.2 ≠ .bigNat)
    (_hvmValidData : ∀ p ∈ vm, ∀ d, p.2.2 = .base (.data d) → (bigFast P cert).validDataArr.getD d false = true)
    (hfreshVm : TypedForward.NamesBelow (vm.map fun p => p.2.1) st.base.nextLocal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hnz : NzRel ρ nz)
    (hoffs : OffsFwdRel ρ locals offs)
    (_hloaded : BLoadedRel P cert plan (bigFast P cert) h ρ vm locals loaded)
    (hcov : BRhsCovered vm locals (Rhs.prim op as))
    (hof : bigOverflowFreeCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y (Rhs.prim op as) .trap) = true)
    (hnn : bigNoNarrowCode { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] (.bind y (Rhs.prim op as) .trap) = true)
    (_huses : ∀ d, codeUsesObjToData { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fid (retBigRep P cert plan fid) [] d (.bind y (Rhs.prim op as) .trap) = true → usesObjToData P cert plan d = true)
    (hnoBN : bps.stFinal.needBigNat = false → NoObjBNEnv h locals)
    (hrhs : tRhsBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm nz offs loaded (Rhs.prim op as) (varBigRep P cert plan fid y) st = .ok ((e, xOff?), st'))
    (hBLe : BStateLe st' bps.stFinal)
    (heval : Fir.evalRhs P ρ (Rhs.prim op as) = .ok v) :
    BStateLe st st' ∧
    ValOk cert dummyEnc ((cert.fn fid).var y) v ∧
    NoRawNatSuccVal P v ∧
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' (varBigRep P cert plan fid y) v w ∧
      (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
      (∀ baseNm offD, xOff? = some (baseNm, offD) →
        ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
          locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
  set cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  set target : BigRep := varBigRep P cert plan fid y
  have hcxVar : cx.varRep fid y = target := rfl
  have hle : BStateLe st st' := (tRhsBigE_spec hallow hrhs).1
  have hvOk : ValOk cert dummyEnc ((cert.fn fid).var y) v :=
    Fir.Proof.Shape.rhsSound dom.checked.wf henvOk hrhsOk heval
  have htCore : isBigCoreRep target = true := by
    show isBigCoreRep (varBigRep P cert plan fid y) = true
    unfold varBigRep; change isBigCoreRep (match (bigFast P cert).repOf ((cert.fn fid).var y) with | .nat _ => _ | _ => _) = true
    rw [hrepY]
    cases hr : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
    | nat _ => by_cases hbp : plan.isBigVar fid y = true <;> simp [hbp, isBigCoreRep, isNatCoreRep]
    | _ => rw [hr] at hcoreY; simpa [isBigCoreRep] using hcoreY
  have htTargForm : target = .base ((bigFast P cert).repOf ((cert.fn fid).var y)) ∨
      (target = .bigNat ∧ ∃ b, repOf P cert (scanFeatures P) ((cert.fn fid).var y) = .nat b) := by
    cases hr : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
    | nat b =>
      by_cases hbp : plan.isBigVar fid y = true
      · exact Or.inr ⟨by simp [target, varBigRep, hrepY, hr, hbp], b, rfl⟩
      · exact Or.inl (by simp [target, varBigRep, hrepY, hr, hbp])
    | _ => exact Or.inl (by simp [target, varBigRep, hrepY, hr])
  have hnoBigField : bps.stFinal.needBigNat = false → ∀ d D ci k fl fi sh, cert.data? d = some D →
      (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh ≠ .bigNat := fun hbnF d D ci k fl fi sh hD hvd hci hfi hbig => by
    have := bps.hDatasMarkFinal d D ci k fl fi sh hD hvd hci hfi hbig
    rw [hbnF] at this; cases this
  have hallowP : bigAllowedPrim op = true := by
    cases op with
    | word w wop =>
      cases w with
      | w8 => cases wop <;> first | rfl | exact hallow
      | _ => exact hallow
    | _ => exact hallow
  have hvSucc : NoRawNatSuccVal P v := by
    simp only [Fir.evalRhs] at heval
    cases hargs : Fir.evalArgs ρ as with
    | none => simp [hargs] at heval
    | some vs => rw [hargs] at heval; exact noRawNatSuccVal_primResult dom.noRawNatSucc hallowP heval
  simp only [bigOverflowFreeCode, bigNoNarrowCode, Bool.and_true] at hof hnn
  have hPrimFallback :
      (do return (← tPrimBigE cx vm op as target, none)) st = .ok ((e, xOff?), st') →
      BStateLe st st' ∧
      ValOk cert dummyEnc ((cert.fn fid).var y) v ∧
      NoRawNatSuccVal P v ∧
      ∃ d w h', Heap.Extends h h' ∧
        EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        BTVR P cert plan (bigFast P cert) h' target v w ∧
        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
        (∀ baseNm offD, xOff? = some (baseNm, offD) →
          ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
            locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
    intro hdo
    obtain ⟨eP, s1, hprim, hret⟩ := bBind_ok_inv hdo
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
    have htokP : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target v := by
      apply bFwdTargetOk_of_valOk_gen dom hvOk hrepY htTargForm
      intro d' htEq
      exfalso
      -- `target = .base (.data d')` forces `(cert.fn fid).var y = .data d'`, so `v = .ctor _ _`;
      -- meanwhile every nat-arithmetic prim produces `.lit (.nat _)`, and bool/word prims fail `bigNoNarrowPrim`!
      have hrepData : repOf P cert (scanFeatures P) ((cert.fn fid).var y) = .data d' := by
        rcases htTargForm with h1 | ⟨h2, _⟩
        · rw [htEq, BigRep.base.injEq, hrepY] at h1; exact h1.symm
        · rw [htEq] at h2; cases h2
      have hnotNat : ∀ n, v ≠ .lit (.nat n) := by
        intro n hvEq; subst hvEq
        cases hσ : (cert.fn fid).var y with
        | data d0 => rw [hσ] at hvOk; cases hvOk
        | nat | irr | any | «fn» | inter _ _ | arr _ _ => rw [hσ] at hrepData; simp [repOf] at hrepData
        | natLt _ =>
          rw [hσ] at hrepData; simp only [repOf] at hrepData
          split at hrepData
          · cases hrepData
          · split at hrepData
            · cases hrepData
            · split at hrepData <;> cases hrepData
        | word w => rw [hσ] at hrepData; cases w <;> simp [repOf] at hrepData
        | «enum» _ => rw [hσ] at hrepData; simp only [repOf] at hrepData; split at hrepData <;> cases hrepData
      have hnn' := hnn; rw [hcxVar, htEq] at hnn'
      have hEvalNatRes : ∀ (hnp : op = .natPred ∨ op = .natAdd ∨ op = .natSub ∨ op = .natMul ∨
          op = .natDiv ∨ op = .natMod ∨ op = .natPow ∨ op = .natGcd ∨
          op = .natLand ∨ op = .natLor ∨ op = .natXor ∨ op = .natShl ∨ op = .natShr), False := by
        intro hnp
        simp only [Fir.evalRhs] at heval
        cases hargs : Fir.evalArgs ρ as with
        | none => simp [hargs] at heval
        | some vs =>
          rw [hargs] at heval
          rcases hnp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · cases vs with
            | cons v1 tl =>
              cases tl with
              | nil => obtain ⟨_, rfl, rfl⟩ := prim_natOp1_inv rfl heval; exact hnotNat _ rfl
              | cons v2 tl2 =>
                simp only [primResult, Fir.arrResult] at heval
                cases hna : natArgs (v1 :: v2 :: tl2) with
                | none => simp [hna] at heval
                | some ns =>
                  have hnsLen : ns.length = (v1 :: v2 :: tl2).length := by
                    clear heval
                    have aux : ∀ (l : List Fir.Val) (ns0 : List Nat), natArgs l = some ns0 → ns0.length = l.length := by
                      intro l; induction l with
                      | nil => intro ns0 h0; simp [natArgs] at h0; subst h0; rfl
                      | cons a t ih =>
                        intro ns0 h0; cases a with
                        | lit l0 =>
                          cases l0 with
                          | nat k =>
                            simp only [natArgs] at h0
                            cases h1 : natArgs t with
                            | none => simp [h1] at h0
                            | some nt => simp [h1] at h0; subst h0; exact congrArg Nat.succ (ih nt h1)
                          | str _ => simp [natArgs] at h0
                        | ctor _ _ | erased => simp [natArgs] at h0
                    exact aux _ _ hna
                  cases ns with
                  | nil => simp at hnsLen
                  | cons n1 ntl =>
                    cases ntl with
                    | nil => simp at hnsLen
                    | cons n2 ntl2 => simp [hna, Prim.sem] at heval
            | nil => simp [primResult, natArgs, Prim.sem, Fir.arrResult] at heval
          all_goals
            (cases vs with
             | cons v1 tl1 =>
               cases tl1 with
               | cons v2 tl2 =>
                 cases tl2 with
                 | nil =>
                   obtain ⟨_, _, rfl, rfl, hsem⟩ := prim_natOp2_inv rfl heval
                   simp only [Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
                   exact hnotNat _ hsem
                 | cons v3 tl3 =>
                   simp only [primResult, Fir.arrResult] at heval
                   cases hna : natArgs (v1 :: v2 :: v3 :: tl3) with
                   | none => simp [hna] at heval
                   | some ns =>
                     have hnsLen : ns.length ≥ 3 := by
                       clear heval
                       have aux : ∀ (l : List Fir.Val) (ns0 : List Nat), natArgs l = some ns0 → ns0.length = l.length := by
                         intro l; induction l with
                         | nil => intro ns0 h0; simp [natArgs] at h0; subst h0; rfl
                         | cons a t ih =>
                           intro ns0 h0; cases a with
                           | lit l0 =>
                             cases l0 with
                             | nat k =>
                               simp only [natArgs] at h0
                               cases h1 : natArgs t with
                               | none => simp [h1] at h0
                               | some nt => simp [h1] at h0; subst h0; exact congrArg Nat.succ (ih nt h1)
                             | str _ => simp [natArgs] at h0
                           | ctor _ _ | erased => simp [natArgs] at h0
                       have := aux _ _ hna; simp at this; omega
                     cases ns with
                     | nil => simp at hnsLen
                     | cons _ t1 =>
                       cases t1 with
                       | nil => simp at hnsLen
                       | cons _ t2 =>
                         cases t2 with
                         | nil => simp at hnsLen
                         | cons _ _ => simp [hna, Prim.sem] at heval
               | nil =>
                 simp only [primResult, Fir.arrResult] at heval
                 cases v1 with
                 | lit l1 => cases l1 <;> simp [natArgs, Prim.sem] at heval
                 | ctor _ _ | erased => simp [natArgs] at heval
             | nil => simp [primResult, natArgs, Prim.sem, Fir.arrResult] at heval)
      cases op with
      | natPred => exact hEvalNatRes (Or.inl rfl)
      | natAdd => exact hEvalNatRes (Or.inr (Or.inl rfl))
      | natSub => exact hEvalNatRes (Or.inr (Or.inr (Or.inl rfl)))
      | natMul => exact hEvalNatRes (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | natDiv => exact hEvalNatRes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | natMod => exact hEvalNatRes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      | natPow => exact hEvalNatRes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      | natGcd => exact hEvalNatRes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      | natLand => exact hEvalNatRes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      | natLor => exact hEvalNatRes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      | natXor => exact hEvalNatRes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      | natShl => exact hEvalNatRes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      | natShr => exact hEvalNatRes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))
      | natBeq | natBle | natBlt =>
        unfold bigNoNarrowPrim bigNoNarrowPrimOf isBoolTargetBigPub at hnn'
        dsimp only at hnn'
        split at hnn'
        · simp at hnn'
        · split at hnn'
          · simp at hnn'
          · split at hnn' <;> simp at hnn'
      | word w wop =>
        have hwrNotData : ∀ w0 : IxCC.Src.Width, isSafeCoerceBig (.base (bigWordRepOf w0)) (.base (.data d')) = false := by
          intro w0; cases w0 <;> rfl
        unfold bigNoNarrowPrim bigNoNarrowPrimOf at hnn'
        dsimp only at hnn'
        split at hnn'
        · rw [hwrNotData] at hnn'; cases hnn'
        · rw [hwrNotData, Bool.and_false] at hnn'; cases hnn'
        · rw [hwrNotData, Bool.and_false] at hnn'; cases hnn'
        · cases hdec : wop.isDecision <;> simp [hdec, isBoolTargetBigPub, hwrNotData] at hnn'
      | arr _ => simp [bigAllowedPrim] at hallowP
    obtain ⟨d0, w0, h', ext', ev', hbtvr', hnb'⟩ :=
      hPrim fc fw bps dom.fastOk hfreshVm henv hcov hvmCore hvmDom hvmMatch
        htCore hallowP hprim hBLe heval hof hnn hnoBN htokP
    exact ⟨hle, hvOk, hvSucc, d0, w0, h', ext', ev', hbtvr', hnb', fun _ _ hEq => by cases hEq⟩
  -- Check the 3 fastpaths in `tRhsBigE` for `.prim op as`!
  unfold tRhsBigE at hrhs; dsimp only at hrhs
  cases op with
  | natPred =>
    cases as with
    | cons a1 tl1 =>
      cases a1 with
      | var x =>
        cases tl1 with
        | nil =>
          cases ht : target with
          | bigNat => rw [ht] at hrhs; dsimp only at hrhs; rw [← ht] at hrhs; have hres := hPrimFallback hrhs; rw [ht] at hres; exact hres
          | base rb =>
            rw [ht] at hrhs
            cases rb with
            | nat b =>
              dsimp only at hrhs
              by_cases hnzX : nz.contains x = true
              · simp only [hnzX, ↓reduceIte] at hrhs
                cases hlook : vm.lookup x with
                | none => simp only [hlook] at hrhs; rw [← ht] at hrhs; have hres := hPrimFallback hrhs; rw [ht] at hres; exact hres
                | some nr =>
                  rcases nr with ⟨nx, rx⟩
                  simp only [hlook] at hrhs
                  by_cases hfn : rx.isFieldNat = true
                  · simp only [hfn, ↓reduceIte] at hrhs
                    obtain ⟨wx, hloc⟩ := hcov (.var x) List.mem_cons_self nx rx hlook
                    obtain ⟨vx, hρx, hbtvrX⟩ := henv.rel x nx rx wx hlook hloc
                    have hrxEq := hvmMatch x nx rx hlook
                    have hField : ∃ n, vx = .lit (.nat n) ∧ wx = .field (n : F) ∧ n < min rx.fieldBound natLimit := by
                      cases rx with
                      | bigNat => simp [BigRep.isFieldNat] at hfn
                      | base rbx =>
                        cases rbx with
                        | nat _ => cases hbtvrX with | nat hm => exact ⟨_, rfl, rfl, by simpa [BigRep.fieldBound, Rep.fieldBound] using hm⟩
                        | w8 => cases hbtvrX with | w8 h256 => exact ⟨_, rfl, rfl, Nat.lt_min.mpr ⟨h256, lt_trans h256 (by unfold natLimit; omega)⟩⟩
                        | w16 => cases hbtvrX with | w16 h65 => exact ⟨_, rfl, rfl, Nat.lt_min.mpr ⟨h65, lt_trans h65 (by unfold natLimit; omega)⟩⟩
                        | irr | w32 | w64 | «enum» _ | data _ | obj => simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn
                    obtain ⟨n, rfl, rfl, hnBound⟩ := hField
                    have hnNe0 : n ≠ 0 := by
                      have := hnz x (by simpa [List.contains_iff_mem] using hnzX)
                      obtain ⟨n', hρ', hne⟩ := this
                      rw [hρx, Option.some.injEq] at hρ'; cases hρ'; exact Nat.ne_of_gt hne
                    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
                    have hvEq : v = .lit (.nat m) := by
                      simp only [Fir.evalRhs, Fir.evalArgs, Arg.eval, hρx, primResult, natArgs,
                        Option.map_some, Prim.sem, Src.PrimOp.eval2, IxCC.Sem.Result.ok.injEq] at heval
                      simpa using heval.symm
                    subst hvEq
                    have hsafeOut : isSafeCoerceBig (.base (.nat rx.fieldBound)) (.base (.nat b)) = true := by
                      have hnn' := hnn; rw [hcxVar, ht] at hnn'
                      unfold bigNoNarrowPrim bigNoNarrowPrimOf at hnn'
                      have hnotB : bigArgRepOfPub cx fid (.var x) ≠ .bigNat := by
                        rw [bigArgRepOfPub, ← hrxEq]; intro h0; rw [h0] at hfn; simp [BigRep.isFieldNat] at hfn
                      have hnotW : bigArgRepOfPub cx fid (.var x) ≠ .base .w64 := by
                        rw [bigArgRepOfPub, ← hrxEq]; intro h0; rw [h0] at hfn; simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn
                      have hnotO : bigArgRepOfPub cx fid (.var x) ≠ .base .obj := by
                        rw [bigArgRepOfPub, ← hrxEq]; intro h0; rw [h0] at hfn; simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn
                      simp only [show (BigRep.base (.nat b) == .bigNat) = false from rfl,
                        List.any_cons, List.any_nil, Bool.or_false, beq_false_of_ne hnotB,
                        beq_false_of_ne hnotW, beq_false_of_ne hnotO, Bool.false_or,
                        Bool.false_eq_true, and_false, ↓reduceIte, Bool.and_eq_true] at hnn'
                      simpa [bigArgRepOfPub, ← hrxEq] using hnn'.2
                    obtain ⟨_, d1, w', h', ext', ev', hbtvr', hnb', hOff'⟩ :=
                      eval_stepDownBigNat_fwd fc fw bps dom.fastOk (fun _ _ _ _ _ _ => rfl)
                        hrhs hBLe hρx hloc hnBound hoffs (ht ▸ htCore) hsafeOut hnoBN trivial
                    exact ⟨hle, hvOk, hvSucc, d1, w', h', ext', ev', hbtvr', hnb',
                      fun bn od hEq => let ⟨hsum, hlb⟩ := hOff' bn od hEq; ⟨m, rfl, hsum, hlb⟩⟩
                  · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hrhs; rw [← ht] at hrhs; have hres := hPrimFallback hrhs; rw [ht] at hres; exact hres
              · simp only [hnzX, Bool.false_eq_true, ↓reduceIte] at hrhs; rw [← ht] at hrhs; have hres := hPrimFallback hrhs; rw [ht] at hres; exact hres
            | _ => dsimp only at hrhs; rw [← ht] at hrhs; have hres := hPrimFallback hrhs; rw [ht] at hres; exact hres
        | cons _ _ => exact hPrimFallback hrhs
      | lit _ | erased => exact hPrimFallback hrhs
    | nil => exact hPrimFallback hrhs
  | natSub =>
    cases as with
    | cons a1 tl1 =>
      cases a1 with
      | var x =>
        cases tl1 with
        | cons a2 tl2 =>
          cases a2 with
          | lit l2 =>
            cases l2 with
            | nat k2 =>
              by_cases hk1 : k2 = 1
              · subst hk1
                cases tl2 with
                | nil =>
                  have hFbSub : (do return (← tPrimBigE cx vm .natSub [.var x, .lit (.nat 1)] target, none)) st = .ok ((e, xOff?), st') →
                      BStateLe st st' ∧ ValOk cert dummyEnc ((cert.fn fid).var y) v ∧ NoRawNatSuccVal P v ∧
                      ∃ d w h', Heap.Extends h h' ∧
                        EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
                        BTVR P cert plan (bigFast P cert) h' target v w ∧
                        (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
                        (∀ baseNm offD, xOff? = some (baseNm, offD) →
                          ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
                            locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) :=
                    fun h0 => hPrimFallback h0
                  cases ht : target with
                  | bigNat =>
                    have hres := hFbSub (by rw [ht]; rw [ht] at hrhs; exact hrhs)
                    rw [ht] at hres; exact hres
                  | base rb =>
                    rw [ht] at hrhs
                    cases rb with
                    | nat b =>
                      by_cases hnzX : nz.contains x = true
                      · simp only [hnzX, ↓reduceIte] at hrhs
                        cases hlook : vm.lookup x with
                        | none =>
                          simp only [hlook] at hrhs
                          have hres := hFbSub (by rw [ht]; exact hrhs)
                          rw [ht] at hres; exact hres
                        | some nr =>
                          rcases nr with ⟨nx, rx⟩
                          simp only [hlook] at hrhs
                          by_cases hfn : rx.isFieldNat = true
                          · simp only [hfn, ↓reduceIte] at hrhs
                            obtain ⟨wx, hloc⟩ := hcov (.var x) List.mem_cons_self nx rx hlook
                            obtain ⟨vx, hρx, hbtvrX⟩ := henv.rel x nx rx wx hlook hloc
                            have hrxEq := hvmMatch x nx rx hlook
                            have hField : ∃ n, vx = .lit (.nat n) ∧ wx = .field (n : F) ∧ n < min rx.fieldBound natLimit := by
                              cases rx with
                              | bigNat => simp [BigRep.isFieldNat] at hfn
                              | base rbx =>
                                cases rbx with
                                | nat _ => cases hbtvrX with | nat hm => exact ⟨_, rfl, rfl, by simpa [BigRep.fieldBound, Rep.fieldBound] using hm⟩
                                | w8 => cases hbtvrX with | w8 h256 => exact ⟨_, rfl, rfl, Nat.lt_min.mpr ⟨h256, lt_trans h256 (by unfold natLimit; omega)⟩⟩
                                | w16 => cases hbtvrX with | w16 h65 => exact ⟨_, rfl, rfl, Nat.lt_min.mpr ⟨h65, lt_trans h65 (by unfold natLimit; omega)⟩⟩
                                | irr | w32 | w64 | «enum» _ | data _ | obj => simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn
                            obtain ⟨n, rfl, rfl, hnBound⟩ := hField
                            have hnNe0 : n ≠ 0 := by
                              obtain ⟨n', hρ', hne⟩ := hnz x (by simpa [List.contains_iff_mem] using hnzX)
                              rw [hρx, Option.some.injEq] at hρ'; cases hρ'; exact Nat.ne_of_gt hne
                            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
                            have hvEq : v = .lit (.nat m) := by
                              simp only [Fir.evalRhs, Fir.evalArgs, Arg.eval, hρx, primResult, natArgs,
                                Option.map_some, Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, IxCC.Sem.Result.ok.injEq] at heval
                              simpa using heval.symm
                            subst hvEq
                            have hsafeOut : isSafeCoerceBig (.base (.nat rx.fieldBound)) (.base (.nat b)) = true := by
                              have hnn' := hnn; rw [hcxVar, ht] at hnn'
                              unfold bigNoNarrowPrim bigNoNarrowPrimOf at hnn'
                              have hnotB : cx.varRep fid x ≠ .bigNat := by
                                rw [← hrxEq]; intro h0; rw [h0] at hfn; simp [BigRep.isFieldNat] at hfn
                              have hnotW : cx.varRep fid x ≠ .base .w64 := by
                                rw [← hrxEq]; intro h0; rw [h0] at hfn; simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn
                              have hnotO : cx.varRep fid x ≠ .base .obj := by
                                rw [← hrxEq]; intro h0; rw [h0] at hfn; simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn
                              have hlit1 : (1 : Nat) < natLimit := by unfold natLimit; omega
                              have h1B : (BigRep.base (.nat 2) == .bigNat) = false := rfl
                              have h1W : (BigRep.base (.nat 2) == .base .w64) = false := rfl
                              have h1O : (BigRep.base (.nat 2) == .base .obj) = false := rfl
                              have h1P : (Prim.natSub == Prim.natPow || Prim.natSub == Prim.natShl) = false := rfl
                              simp only [show (BigRep.base (.nat b) == .bigNat) = false from rfl,
                                List.any_cons, List.any_nil, Bool.or_false, bigArgRepOfPub,
                                beq_false_of_ne hnotB, beq_false_of_ne hnotW, beq_false_of_ne hnotO,
                                hlit1, ↓reduceIte, h1B, h1W, h1O, h1P, Bool.false_and,
                                Bool.false_eq_true, Bool.and_eq_true] at hnn'
                              simpa [← hrxEq] using hnn'.2
                            obtain ⟨_, d1, w', h', ext', ev', hbtvr', hnb', hOff'⟩ :=
                              eval_stepDownBigNat_fwd fc fw bps dom.fastOk (fun _ _ _ _ _ _ => rfl)
                                hrhs hBLe hρx hloc hnBound hoffs (ht ▸ htCore) hsafeOut hnoBN trivial
                            exact ⟨hle, hvOk, hvSucc, d1, w', h', ext', ev', hbtvr', hnb',
                              fun bn od hEq => let ⟨hsum, hlb⟩ := hOff' bn od hEq; ⟨m, rfl, hsum, hlb⟩⟩
                          · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hrhs
                            have hres := hFbSub (by rw [ht]; exact hrhs)
                            rw [ht] at hres; exact hres
                      · simp only [hnzX, Bool.false_eq_true, ↓reduceIte] at hrhs
                        have hres := hFbSub (by rw [ht]; exact hrhs)
                        rw [ht] at hres; exact hres
                    | _ =>
                      have hres := hFbSub (by rw [ht]; exact hrhs)
                      rw [ht] at hres; exact hres
                | cons _ _ => exact hPrimFallback hrhs
              · cases k2 with
                | zero => exact hPrimFallback hrhs
                | succ k2' =>
                  cases k2' with
                  | zero => exact absurd rfl hk1
                  | succ _ => exact hPrimFallback hrhs
            | str _ => exact hPrimFallback hrhs
          | var _ | erased => exact hPrimFallback hrhs
        | nil => exact hPrimFallback hrhs
      | lit _ | erased => exact hPrimFallback hrhs
    | nil => exact hPrimFallback hrhs
  | natAdd =>
    have hOffAdd : ∀ (x : Var) (k : Nat) (b : Nat), target = .base (.nat b) →
        (∀ n, ρ.get? x = some (.lit (.nat n)) → v = .lit (.nat (n + k))) →
        (match offs.lookup x with
         | some (baseNm, d) =>
           if k ≤ d then
             if k == d then pure (vE baseNm, some (baseNm, 0))
             else pure (subE (vE baseNm) (litE (d - k)), some (baseNm, d - k))
           else do return (← tPrimBigE cx vm .natAdd as (.base (.nat b)), none)
         | none => do return (← tPrimBigE cx vm .natAdd as (.base (.nat b)), none)) st = .ok ((e, xOff?), st') →
        BStateLe st st' ∧
        ValOk cert dummyEnc ((cert.fn fid).var y) v ∧
        NoRawNatSuccVal P v ∧
        ∃ d w h', Heap.Extends h h' ∧
          EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
          BTVR P cert plan (bigFast P cert) h' target v w ∧
          (bps.stFinal.needBigNat = false → noObjBNHeap h' = true ∧ noObjBNVal w = true) ∧
          (∀ baseNm offD, xOff? = some (baseNm, offD) →
            ∃ n, v = .lit (.nat n) ∧ n + offD < natLimit ∧
              locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
      intro x k b htEq hvAdd hdo
      cases hl : offs.lookup x with
      | none => rw [hl] at hdo; exact hPrimFallback (by simpa [htEq] using hdo)
      | some bd =>
        rcases bd with ⟨baseNm, d0⟩
        rw [hl] at hdo
        by_cases hkd : k ≤ d0
        · simp only [hkd, ↓reduceIte] at hdo
          obtain ⟨n, hρx, hsum, hlocB⟩ := hoffs x baseNm d0 hl
          have hvEq : v = .lit (.nat (n + k)) := hvAdd n hρx
          subst hvEq
          have hnkLim : n + k < natLimit := by omega
          have hnkMin : n + k < min b natLimit := by
            have hrepEq : repOf P cert (scanFeatures P) ((cert.fn fid).var y) = .nat b := by
              have ht' : varBigRep P cert plan fid y = .base (.nat b) := htEq
              unfold varBigRep at ht'; change (match (bigFast P cert).repOf ((cert.fn fid).var y) with | .nat _ => _ | _ => _) = _ at ht'
              rw [hrepY] at ht'
              cases hr0 : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
              | nat b' =>
                rw [hr0] at ht'
                by_cases hbp : plan.isBigVar fid y = true
                · simp [hbp] at ht'
                · simp only [hbp, Bool.false_eq_true, ↓reduceIte, BigRep.base.injEq, Rep.nat.injEq] at ht'; rw [ht']
              | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => rw [hr0] at ht'; cases ht'
            cases hσ : (cert.fn fid).var y with
            | nat =>
              rw [hσ] at hrepEq; simp only [repOf, Rep.nat.injEq] at hrepEq
              rw [← hrepEq]; exact Nat.lt_min.mpr ⟨hnkLim, hnkLim⟩
            | natLt b' =>
              rw [hσ] at hvOk hrepEq
              cases hvOk with
              | natLt hlt =>
                simp only [repOf] at hrepEq
                split at hrepEq
                · cases hrepEq
                · split at hrepEq
                  · cases hrepEq
                  · split at hrepEq
                    · cases hrepEq; exact Nat.lt_min.mpr ⟨hlt, hnkLim⟩
                    · cases hrepEq; exact Nat.lt_min.mpr ⟨hnkLim, hnkLim⟩
            | irr | any | «fn» | inter _ _ | arr _ _ => rw [hσ] at hrepEq; simp [repOf] at hrepEq
            | word w => rw [hσ] at hrepEq; cases w <;> simp [repOf] at hrepEq
            | «enum» _ => rw [hσ] at hrepEq; simp only [repOf] at hrepEq; split at hrepEq <;> cases hrepEq
            | data _ => rw [hσ] at hrepEq; simp only [repOf] at hrepEq; split at hrepEq <;> cases hrepEq
          by_cases hkeq : k = d0
          · subst hkeq
            simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at hdo
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hdo
            refine ⟨hle, hvOk, hvSucc, 0, .field ((n + k : Nat) : F), h, Heap.Extends.refl h, ?_,
              htEq ▸ .nat hnkMin, fun hF => ⟨(hnoBN hF).1, rfl⟩, fun bn od hEq => ?_⟩
            · simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var hlocB
            · simp only [Option.some.injEq, Prod.mk.injEq] at hEq
              obtain ⟨rfl, rfl⟩ := hEq; exact ⟨n + k, rfl, by omega, by simpa using hlocB⟩
          · simp only [beq_false_of_ne hkeq, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure,
              Except.pure, Except.ok.injEq, Prod.mk.injEq] at hdo
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hdo
            have evSub : EvalExprN world 0 [] locals
                (qualifyExprF F (subE (vE baseNm) (litE (d0 - k)))) h (.field ((n + k : Nat) : F)) h := by
              simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              have hdSplit : (n + d0 : Nat) = (n + k) + (d0 - k) := by omega
              have hEq : ((n + d0 : Nat) : F) - ((d0 - k : Nat) : F) = ((n + k : Nat) : F) := by
                rw [hdSplit]; push_cast; ring
              have hlit : EvalExprN world 0 [] locals (.literal ((d0 - k : Nat) : F)) h (.field ((d0 - k : Nat) : F)) h := .literal
              have hsub := mkF_sub (.var hlocB) hlit
              rw [hEq] at hsub; exact hsub
            refine ⟨hle, hvOk, hvSucc, 0, .field ((n + k : Nat) : F), h, Heap.Extends.refl h, evSub,
              htEq ▸ .nat hnkMin, fun hF => ⟨(hnoBN hF).1, rfl⟩, fun bn od hEq => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hEq
            obtain ⟨rfl, rfl⟩ := hEq
            exact ⟨n + k, rfl, by omega, by simpa [show n + k + (d0 - k) = n + d0 by omega] using hlocB⟩
        · simp only [hkd, ↓reduceIte] at hdo
          exact hPrimFallback (by simpa [htEq] using hdo)
    cases as with
    | cons a1 tl1 =>
      cases tl1 with
      | cons a2 tl2 =>
        cases tl2 with
        | nil =>
          cases a1 with
          | var x =>
            cases a2 with
            | lit l2 =>
              cases l2 with
              | nat k =>
                cases ht : target with
                | bigNat => rw [ht] at hrhs; dsimp only at hrhs; rw [← ht] at hrhs; have hres := hPrimFallback hrhs; rw [ht] at hres; exact hres
                | base rb =>
                  rw [ht] at hrhs
                  cases rb with
                  | nat b =>
                    dsimp only at hrhs
                    have hres := hOffAdd x k b ht (fun n hρx => by
                      simp only [Fir.evalRhs, Fir.evalArgs, Arg.eval, hρx, primResult, natArgs,
                        Option.map_some, Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, IxCC.Sem.Result.ok.injEq] at heval
                      exact heval.symm) hrhs
                    rw [ht] at hres; exact hres
                  | _ => dsimp only at hrhs; rw [← ht] at hrhs; have hres := hPrimFallback hrhs; rw [ht] at hres; exact hres
              | str _ => exact hPrimFallback hrhs
            | var _ | erased => exact hPrimFallback hrhs
          | lit l1 =>
            cases l1 with
            | nat k =>
              cases a2 with
              | var x =>
                cases ht : target with
                | bigNat => rw [ht] at hrhs; dsimp only at hrhs; rw [← ht] at hrhs; have hres := hPrimFallback hrhs; rw [ht] at hres; exact hres
                | base rb =>
                  rw [ht] at hrhs
                  cases rb with
                  | nat b =>
                    dsimp only at hrhs
                    have hres := hOffAdd x k b ht (fun n hρx => by
                      simp only [Fir.evalRhs, Fir.evalArgs, Arg.eval, hρx, primResult, natArgs,
                        Option.map_some, Prim.sem, Prim.sem.srcOp, Src.PrimOp.eval2, IxCC.Sem.Result.ok.injEq] at heval
                      rw [Nat.add_comm] at heval; exact heval.symm) hrhs
                    rw [ht] at hres; exact hres
                  | _ => dsimp only at hrhs; rw [← ht] at hrhs; have hres := hPrimFallback hrhs; rw [ht] at hres; exact hres
              | lit _ | erased => exact hPrimFallback hrhs
            | str _ => exact hPrimFallback hrhs
          | erased => exact hPrimFallback hrhs
        | cons _ _ =>
          cases a1 with
          | var _ =>
            cases a2 with
            | lit l2 => cases l2 <;> exact hPrimFallback hrhs
            | var _ | erased => exact hPrimFallback hrhs
          | lit l1 =>
            cases l1 with
            | nat _ => cases a2 <;> exact hPrimFallback hrhs
            | str _ => exact hPrimFallback hrhs
          | erased => exact hPrimFallback hrhs
      | nil =>
        cases a1 with
        | lit l1 => cases l1 <;> exact hPrimFallback hrhs
        | var _ | erased => exact hPrimFallback hrhs
    | nil => exact hPrimFallback hrhs
  | natMul | natDiv | natMod | natPow | natGcd | natLand | natLor | natXor
  | natShl | natShr | natBeq | natBle | natBlt | word _ _ | arr _ =>
    exact hPrimFallback hrhs



/-- **Constructive Forward Simulation of `BigNatLower.tRhsBigE`** (all non-`.call` right-hand sides),
simultaneously proving `ValOk`, `NoRawNatSuccVal`, `OffsFwdRel` preservation for `xOff?`,
and `noObjBN` preservation when `needBigNat = false`. -/
theorem eval_tRhsBigE_noncall_complete_of (hPrim : TPrimBigEContract) (fc : FieldCompatible64 F)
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
          locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
  cases r with
  | call _ _ => simp [Fir.evalRhs] at heval
  | arg a =>
    exact eval_tRhsBigE_arg_arm fc fw bps dom hallow hnoSucc hrepY hcoreY hrhsOk henvOk
      hnoSuccEnv hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hfreshVm henv hnz hoffs
      hloaded hcov hof hnn huses hnoBN hrhs hBLe heval
  | ctor c as =>
    exact eval_tRhsBigE_ctor_arm fc fw bps dom hallow hnoSucc hrepY hcoreY hrhsOk henvOk
      hnoSuccEnv hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hfreshVm henv hnz hoffs
      hloaded hcov hof hnn huses hnoBN hrhs hBLe heval
  | proj x c i =>
    exact eval_tRhsBigE_proj_arm fc fw bps dom hallow hnoSucc hrepY hcoreY hrhsOk henvOk
      hnoSuccEnv hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hfreshVm henv hnz hoffs
      hloaded hcov hof hnn huses hnoBN hrhs hBLe heval
  | prim op as =>
    exact eval_tRhsBigE_prim_arm hPrim fc fw bps dom hallow hnoSucc hrepY hcoreY hrhsOk henvOk
      hnoSuccEnv hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hfreshVm henv hnz hoffs
      hloaded hcov hof hnn huses hnoBN hrhs hBLe heval


/-- **Complete Forward Simulation of `BigNatLower.tRhsBigE`** (covering BOTH non-`.call` RHSs
via `eval_tRhsBigE_noncall_complete` and `.call g as` via `BFunFwdAt`). -/
theorem eval_tRhsBigE_complete_of (hPrim : TPrimBigEContract) (fc : FieldCompatible64 F)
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
          locals.find? (·.1 == baseNm) = some (baseNm, .field ((n + offD : Nat) : F))) := by
  rcases hstep with ⟨_, hev⟩ | ⟨g, as, argVs, k', rfl, hk', hargs, hcall⟩
  · exact eval_tRhsBigE_noncall_complete_of hPrim fc fw bps dom hallow hnoSucc hrepY hcoreY hrhsOk henvOk
      hnoSuccEnv hvmCore hvmDom hvmMatch hvmNotBig hvmValidData hfreshVm henv hnz hoffs hloaded hcov
      hof hnn huses hnoBN hrhs hBLe hev
  · set cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
    set target : BigRep := varBigRep P cert plan fid y
    have hcxVar : cx.varRep fid y = target := rfl
    have hle : BStateLe st st' := (tRhsBigE_spec hallow hrhs).1
    obtain ⟨hargsOk, hretImp⟩ := Fir.Proof.Shape.rhsOk_call_inv dummyEnc hrhsOk
    · have hargVsOk : ValsOk cert dummyEnc (cert.fn g).params argVs :=
        Fir.Proof.Shape.argsSound henvOk as (cert.fn g).params argVs hargsOk hargs
      unfold tRhsBigE at hrhs
      cases hfunG : cx.base.P.fun? g with
      | none => simp only [hfunG] at hrhs; exact False.elim (bLift_err_elim hrhs (fun _ _ => rfl))
      | some gfd =>
        simp only [hfunG] at hrhs
        by_cases hszG : g < cx.base.P.size
        · simp only [hszG, ↓reduceIte] at hrhs
          have hvRetOk : ValOk cert dummyEnc (cert.fn g).ret v :=
            Fir.Proof.Shape.checkSound P cert dom.checked g k' argVs v hszG hargVsOk hcall
          have hvOk : ValOk cert dummyEnc ((cert.fn fid).var y) v := hretImp v hvRetOk
          by_cases hlenG : as.length = gfd.params.length
          · simp only [hlenG, beq_self_eq_true, ↓reduceIte] at hrhs
            obtain ⟨argEs, s1, hmapA, hrhs⟩ := bBind_ok_inv hrhs
            obtain ⟨eCo, s2, hco, hret⟩ := bBind_ok_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
            have hle12 := (coerceBigE_spec hco).1
            obtain ⟨_, _, hparamInfoG, hrepRetG, hcoreRetG, _⟩ :=
              BigNatWholeProof.bigCoreProgram_funInfo dom.core hfunG hszG
            obtain ⟨hpsOkG, _⟩ := dom.checked.funs g gfd hfunG
            have hparamsEqG : (cert.fn g).params = (gfd.params.map Prod.fst).map (cert.fn g).var := by
              have aux : ∀ {ps : List Var} {σs : List Shape},
                  ParamsOk (cert.fn g) ps σs → σs = ps.map (cert.fn g).var := by
                intro ps σs hpo; induction hpo with
                | nil => rfl
                | cons _ ih => simp [ih]
              exact aux hpsOkG
            have hzipMem : ∀ {α β : Type} (l1 : List α) (l2 : List β) (i : Nat)
                (h1 : i < l1.length) (h2 : i < l2.length), (l1[i], l2[i]) ∈ l1.zip l2 := by
              intro α β l1; induction l1 with
              | nil => intro _ _ h1 _; cases h1
              | cons a t1 ih =>
                intro l2 i h1 h2; cases l2 with
                | nil => cases h2
                | cons b t2 =>
                  cases i with
                  | zero => exact List.mem_cons_self
                  | succ i' => exact List.mem_cons_of_mem _ (ih t2 i' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2))
            let paramReps := (gfd.params.map Prod.fst).map (varBigRep P cert plan g)
            have hcxVarG : ∀ x0, cx.varRep g x0 = varBigRep P cert plan g x0 := fun _ => rfl
            have hpCore : ∀ r ∈ paramReps, isBigCoreRep r = true := by
              intro r hr
              obtain ⟨gp, hgp, rfl⟩ := List.mem_map.mp hr
              obtain ⟨hrepGp, hcoreGp⟩ := hparamInfoG gp hgp
              unfold varBigRep; change isBigCoreRep (match (bigFast P cert).repOf ((cert.fn g).var gp) with | .nat _ => _ | _ => _) = true
              rw [hrepGp]
              cases hr0 : repOf P cert (scanFeatures P) ((cert.fn g).var gp) with
              | nat _ => by_cases hbp : plan.isBigVar g gp = true <;> simp [hbp, isBigCoreRep, isNatCoreRep]
              | _ => rw [hr0] at hcoreGp; simpa [isBigCoreRep] using hcoreGp
            simp only [bigOverflowFreeCode, bigNoNarrowCode, Bool.and_true, hfunG, Bool.and_eq_true] at hof hnn
            have hsafeArgs : ∀ i (ha : i < as.length) (ht : i < paramReps.length), BigArgSafe vm as[i] paramReps[i] := by
              intro i ha ht
              have hgpMem := hzipMem (gfd.params.map Prod.fst) as i (by simp [← hlenG, ha]) ha
              have hs1 := List.all_eq_true.mp hnn.1.2 _ hgpMem
              exact bigArgSafe_of_static hvmMatch (hpCore _ (List.getElem_mem ht))
                (by simpa [hcxVarG, paramReps, List.getElem_map] using hs1)
            have hnoBigField : bps.stFinal.needBigNat = false → ∀ d D ci k fl fi sh, cert.data? d = some D →
                (bigFast P cert).validDataArr.getD d false = true →
                D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
                bigDataFieldRep plan (bigFast P cert) d ci fi sh ≠ .bigNat := fun hbnF d D ci k fl fi sh hD hvd hci hfi hbig => by
              have := bps.hDatasMarkFinal d D ci k fl fi sh hD hvd hci hfi hbig
              rw [hbnF] at this; cases this
            have hargVsLen : argVs.length = as.length := by
              have aux : ∀ (l : List Arg) (u : List Fir.Val), Fir.evalArgs ρ l = some u → u.length = l.length := by
                intro l; induction l with
                | nil => intro u h0; simp only [Fir.evalArgs, Option.some.injEq] at h0; subst h0; rfl
                | cons a' at' ih =>
                  intro u h0; simp only [Fir.evalArgs] at h0
                  cases h1 : a'.eval ρ with
                  | none => simp [h1] at h0
                  | some _ =>
                    simp only [h1] at h0
                    cases h2 : Fir.evalArgs ρ at' with
                    | none => simp [h2] at h0
                    | some _ => simp only [h2, Option.some.injEq] at h0; subst h0; exact congrArg Nat.succ (ih _ h2)
              exact aux as argVs hargs
            have hEvalAt : ∀ i (hi : i < as.length), as[i].eval ρ = some (argVs[i]'(by omega)) := by
              have aux : ∀ (l : List Arg) (u : List Fir.Val), Fir.evalArgs ρ l = some u →
                  ∀ j (hj1 : j < l.length) (hj2 : j < u.length), l[j].eval ρ = some u[j] := by
                intro l; induction l with
                | nil => intro _ _ _ hj1; cases hj1
                | cons a' at' ih =>
                  intro u h0 j hj1 hj2; simp only [Fir.evalArgs] at h0
                  cases h1 : a'.eval ρ with
                  | none => simp [h1] at h0
                  | some va =>
                    simp only [h1] at h0
                    cases h2 : Fir.evalArgs ρ at' with
                    | none => simp [h2] at h0
                    | some vt =>
                      simp only [h2, Option.some.injEq] at h0; subst h0
                      cases j with
                      | zero => exact h1
                      | succ j' => exact ih vt h2 j' (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)
              intro i hi; exact aux as argVs hargs i hi (by omega)
            have hlimArgAt : bps.stFinal.needBigNat = false → ∀ i (hi : i < as.length), ValWithinLimit (argVs[i]'(by omega)) := by
              intro hbnF i hi
              have hEvI := hEvalAt i hi
              have hgpMem := hzipMem (gfd.params.map Prod.fst) as i (by simp [← hlenG, hi]) hi
              have hfitI := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hof.1.2 _ hgpMem)).1
              have hsafeI := List.all_eq_true.mp hnn.1.2 _ hgpMem
              cases ha : as[i] with
              | var x =>
                rw [ha] at hEvI
                obtain ⟨⟨nx, rx⟩, hlook⟩ := Option.isSome_iff_exists.mp (hvmDom x _ hEvI)
                obtain ⟨wx, hloc⟩ := hcov (.var x) (ha ▸ List.getElem_mem hi) nx rx hlook
                obtain ⟨v', hv', hbtvr⟩ := henv.rel x nx rx wx hlook hloc
                simp only [Arg.eval] at hEvI; rw [hv', Option.some.injEq] at hEvI; rw [← hEvI]
                exact btvr_valWithinLimit_of_noBN dom.fastOk (hnoBigField hbnF) (hnoBN hbnF).1
                  hbtvr (hvmCore x nx rx hlook) (hvmNotBig hbnF _ (mem_of_lookup_eq_some_fwd hlook))
                  (hvmValidData _ (mem_of_lookup_eq_some_fwd hlook)) ((hnoBN hbnF).2 nx wx hloc)
              | lit l =>
                rw [ha] at hEvI hfitI hsafeI
                cases l with
                | str _ => simp only [Arg.eval, Option.some.injEq] at hEvI; rw [← hEvI]; exact .str _
                | nat n =>
                  simp only [Arg.eval, Option.some.injEq] at hEvI; rw [← hEvI]
                  cases hpr : cx.varRep g ((gfd.params.map Prod.fst)[i]'(by simp [← hlenG, hi])) with
                  | bigNat =>
                    have hmemPair : (.lit (.nat n), BigRep.bigNat) ∈ as.zip paramReps := by
                      have hp' : paramReps[i]'(by simp [paramReps, ← hlenG, hi]) = .bigNat := by
                        simpa [paramReps, List.getElem_map, hcxVarG] using hpr
                      have hz := hzipMem as paramReps i hi (by simp [paramReps, ← hlenG, hi])
                      rwa [ha, hp'] at hz
                    have hbnMap : ∀ (ps' : List (Arg × BigRep)) sa ys sb,
                        ps'.mapM (m := BLowerM) (fun p => tArgBigE cx vm p.1 p.2) sa = .ok (ys, sb) →
                        (.lit (.nat n), BigRep.bigNat) ∈ ps' → sb.needBigNat = true := by
                      intro ps'; induction ps' with
                      | nil => intro _ _ _ _ hm; cases hm
                      | cons hd tl ih =>
                        intro sa ys sb hm hmem
                        rw [List.mapM_cons] at hm
                        obtain ⟨_, sA, h1, hm⟩ := bBind_ok_inv hm
                        obtain ⟨_, sB, h2, hm⟩ := bBind_ok_inv hm
                        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                        obtain ⟨_, rfl⟩ := hm
                        rcases List.mem_cons.mp hmem with rfl | htl
                        · unfold tArgBigE at h1
                          obtain ⟨_, sM, h1m, hret'⟩ := bBind_ok_inv h1
                          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret'
                          obtain ⟨_, rfl⟩ := hret'
                          have hbn1 : sM.needBigNat = true := by rw [bMarkBigNat_ok_inv h1m (fun _ => rfl)]
                          exact (bStateLe_mapM_tArgBigE h2).flags.needBigNat hbn1
                        · exact ih sA _ sB h2 htl
                    have hbn1 := hbnMap _ st argEs s1 hmapA hmemPair
                    have hbnF' := (hle12.trans hBLe).flags.needBigNat hbn1
                    rw [hbnF] at hbnF'; cases hbnF'
                  | base rb =>
                    have hpr' : paramReps[i]'(by simp [paramReps, ← hlenG, hi]) = .base rb := by
                      simpa [paramReps, List.getElem_map, hcxVarG] using hpr
                    have hprCore := hpCore (.base rb) (hpr' ▸ List.getElem_mem _)
                    rw [hpr] at hfitI hsafeI; unfold litFitsBigTargetPub at hfitI
                    cases rb with
                    | w64 | w32 => simp [isBigCoreRep, isNatCoreRep] at hprCore
                    | nat b => simp only [decide_eq_true_eq] at hfitI; exact .nat (lt_of_lt_of_le hfitI (Nat.min_le_right _ _))
                    | w8 => simp only [decide_eq_true_eq] at hfitI; exact .nat (lt_trans hfitI (by unfold natLimit; omega))
                    | w16 => simp only [decide_eq_true_eq] at hfitI; exact .nat (lt_trans hfitI (by unfold natLimit; omega))
                    | obj => simp only [decide_eq_true_eq] at hfitI; exact .nat hfitI
                    | irr | «enum» _ | data _ =>
                      unfold isSafeArgCoerceBigPub bigArgRepOfPub isSafeCoerceBig at hsafeI
                      by_cases hn : n < natLimit
                      · exact .nat hn
                      · simp [hn] at hsafeI
              | erased => rw [ha] at hEvI; simp only [Arg.eval, Option.some.injEq] at hEvI; rw [← hEvI]; exact .erased
            have hlimArgs : bps.stFinal.needBigNat = false → ∀ u ∈ argVs, ValWithinLimit u := by
              intro hbnF u hu
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
              exact hlimArgAt hbnF i (by omega)
            have htokArgs : ∀ i (hi : i < paramReps.length) (hvi : i < argVs.length),
                BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat paramReps[i] argVs[i] := by
              intro i hi hvi
              have hgpMem : (gfd.params.map Prod.fst)[i]'(by simpa [paramReps] using hi) ∈ gfd.params.map Prod.fst := List.getElem_mem _
              obtain ⟨hrepGp, hcoreGp⟩ := hparamInfoG _ hgpMem
              have hvOkI : ValOk cert dummyEnc ((cert.fn g).var ((gfd.params.map Prod.fst)[i]'(by simpa [paramReps] using hi))) argVs[i] := by
                have aux : ∀ (σs : List Shape) (us : List Fir.Val), ValsOk cert dummyEnc σs us →
                    ∀ j (hj1 : j < σs.length) (hj2 : j < us.length), ValOk cert dummyEnc σs[j] us[j] := by
                  intro σs; induction σs with
                  | nil => intro _ _ _ hj1; cases hj1
                  | cons σ σtl ih =>
                    intro us hvo j hj1 hj2
                    cases hvo with
                    | cons hd tl =>
                      cases j with
                      | zero => exact hd
                      | succ j' => exact ih _ tl j' (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)
                have h1 := aux _ _ hargVsOk i (by rw [hparamsEqG]; simp [paramReps] at hi ⊢; exact hi) hvi
                simpa [hparamsEqG, List.getElem_map] using h1
              apply bFwdTargetOk_of_valOk_gen dom hvOkI hrepGp
              · let gpi := (gfd.params.map Prod.fst)[i]'(by simpa [paramReps] using hi)
                have hrepGpi : (bigFast P cert).repOf ((cert.fn g).var gpi) = repOf P cert (scanFeatures P) ((cert.fn g).var gpi) := hrepGp
                have hpiEq : paramReps[i] = varBigRep P cert plan g gpi := by
                  simp [paramReps, gpi, List.getElem_map]
                rw [hpiEq]
                cases hr0 : repOf P cert (scanFeatures P) ((cert.fn g).var gpi) with
                | nat b =>
                  by_cases hbp : plan.isBigVar g gpi = true
                  · exact Or.inr ⟨by dsimp only [varBigRep]; rw [show buildFastRepEnv P cert (scanFeatures P) = bigFast P cert from rfl, hrepGpi, hr0]; simp [hbp], b, rfl⟩
                  · exact Or.inl (by dsimp only [varBigRep]; rw [show buildFastRepEnv P cert (scanFeatures P) = bigFast P cert from rfl, hrepGpi, hr0]; simp [hbp])
                | _ => exact Or.inl (by dsimp only [varBigRep]; rw [show buildFastRepEnv P cert (scanFeatures P) = bigFast P cert from rfl, hrepGpi, hr0])
              · intro d' hprEq
                have hiAs : i < as.length := by simp [paramReps] at hi; omega
                by_cases hObjA : bigArgRepOfPub cx fid as[i] = .base .obj
                · left
                  refine ⟨huses d' ?_, fun hbnF => hlimArgAt hbnF i hiAs⟩
                  simp only [codeUsesObjToData, hfunG, Bool.or_eq_true]
                  left; left
                  rw [List.any_eq_true]
                  refine ⟨((gfd.params.map Prod.fst)[i]'(by simpa [paramReps] using hi), as[i]),
                    hzipMem (gfd.params.map Prod.fst) as i (by simpa [paramReps] using hi) hiAs, ?_⟩
                  simp only [argUsesObjToData, hObjA, beq_self_eq_true, Bool.true_and]
                  simpa [hcxVarG, paramReps, List.getElem_map] using hprEq
                · right
                  have hsafeI := hsafeArgs i hiAs hi
                  have hEvI := hEvalAt i hiAs
                  cases ha : as[i] with
                  | var x =>
                    rw [ha] at hEvI hsafeI hObjA
                    obtain ⟨⟨nx, rx⟩, hlook⟩ := Option.isSome_iff_exists.mp (hvmDom x _ hEvI)
                    obtain ⟨wx, hloc⟩ := hcov (.var x) (ha ▸ List.getElem_mem hiAs) nx rx hlook
                    obtain ⟨v', hv', hbtvr⟩ := henv.rel x nx rx wx hlook hloc
                    simp only [Arg.eval] at hEvI; rw [hv', Option.some.injEq] at hEvI; rw [← hEvI]
                    have hsafeX := hsafeI nx rx hlook; rw [hprEq] at hsafeX
                    have hrxEq : rx = .base (.data d') := by
                      cases rx with
                      | bigNat => simp [isSafeCoerceBig] at hsafeX
                      | base rb =>
                        cases rb with
                        | data d0 =>
                          unfold isSafeCoerceBig at hsafeX
                          by_cases he : d0 = d'
                          · subst he; rfl
                          · simp [he] at hsafeX
                        | obj =>
                          have hEq := hvmMatch x nx (.base .obj) hlook
                          exact False.elim (hObjA hEq.symm)
                        | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ => simp [isSafeCoerceBig] at hsafeX
                    exact bigValFitsData_of_btvr dom.fastOk bps.stFinal.needBigNat (hrxEq ▸ hbtvr)
                  | lit l =>
                    rw [ha] at hObjA hsafeI
                    cases l with
                    | str _ => exact False.elim (hObjA rfl)
                    | nat n =>
                      rw [hprEq] at hsafeI; unfold BigArgSafe isSafeCoerceBig at hsafeI
                      by_cases hn : n < natLimit <;> simp [hn] at hsafeI
                  | erased => rw [ha, hprEq] at hsafeI; simp [BigArgSafe, isSafeCoerceBig] at hsafeI
            obtain ⟨_, dArgs, argWs, h1, ext1, evArgs, hbtvrsArgs, hnb1⟩ :=
              eval_tArgBigEs_fwd fc fw bps dom.fastOk hvmCore (by simp [paramReps, hlenG]) hpCore henv hcov
                hsafeArgs hmapA (hle12.trans hBLe) hargs hnoBN hlimArgs htokArgs
            have hparamRepsEq : paramReps = paramBigReps cert plan (bigFast P cert) g gfd := rfl
            obtain ⟨dFn, wRet, h2, ext2, evFn, hbtvrRet, hnb2, hretNeBig, hvSucc⟩ :=
              hFunFwd k' hk' g gfd hfunG hszG argVs argWs h1 v (hparamRepsEq ▸ hbtvrsArgs) hargVsOk
                (noRawNatSuccVal_of_args hnoSuccEnv hargs) hnb1 hcall
            have hRetCore : isBigCoreRep (retBigRep P cert plan g) = true := by
              unfold retBigRep; change isBigCoreRep (match (bigFast P cert).repOf (cert.fn g).ret with | .nat _ => _ | _ => _) = true
              rw [hrepRetG]
              cases hr0 : repOf P cert (scanFeatures P) (cert.fn g).ret with
              | nat _ => by_cases hbp : plan.isBigRet g = true <;> simp [hbp, isBigCoreRep, isNatCoreRep]
              | _ => rw [hr0] at hcoreRetG; simpa [isBigCoreRep] using hcoreRetG
            have hTargetCore : isBigCoreRep target = true := by
              show isBigCoreRep (varBigRep P cert plan fid y) = true
              unfold varBigRep; change isBigCoreRep (match (bigFast P cert).repOf ((cert.fn fid).var y) with | .nat _ => _ | _ => _) = true
              rw [hrepY]
              cases hr0 : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
              | nat _ => by_cases hbp : plan.isBigVar fid y = true <;> simp [hbp, isBigCoreRep, isNatCoreRep]
              | _ => rw [hr0] at hcoreY; simpa [isBigCoreRep] using hcoreY
            have hTargetForm : target = .base ((bigFast P cert).repOf ((cert.fn fid).var y)) ∨
                (target = .bigNat ∧ ∃ b, repOf P cert (scanFeatures P) ((cert.fn fid).var y) = .nat b) := by
              cases hr0 : repOf P cert (scanFeatures P) ((cert.fn fid).var y) with
              | nat b =>
                by_cases hbp : plan.isBigVar fid y = true
                · exact Or.inr ⟨by simp [target, varBigRep, hrepY, hr0, hbp], b, rfl⟩
                · exact Or.inl (by simp [target, varBigRep, hrepY, hr0, hbp])
              | _ => exact Or.inl (by simp [target, varBigRep, hrepY, hr0])
            have hsafeOut : isSafeCoerceBig (retBigRep P cert plan g) target = true := hnn.2
            have evCallE : EvalExprN world (max dArgs (dFn + 1)) [] locals
                (qualifyExprF F (callE (funName g) argEs)) h wRet h2 := by
              simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
                qualifyName_funName, Option.map_some]
              rw [TypedForward.map_qualifyExprF_fwd]
              exact mkF_call' evFn (evArgs.mono (Nat.le_max_left _ _))
                (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
            have htokOut : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target v := by
              apply bFwdTargetOk_of_valOk_gen dom hvOk hrepY hTargetForm
              intro d' htEq
              cases hgr : retBigRep P cert plan g with
              | bigNat => rw [hgr, htEq] at hsafeOut; simp [isSafeCoerceBig] at hsafeOut
              | base rgb =>
                cases rgb with
                | obj =>
                  left
                  refine ⟨huses d' ?_, fun hbnF => ?_⟩
                  · unfold codeUsesObjToData; dsimp only
                    rw [hfunG, hcxVar, htEq]
                    simp [show cx.retRep g = .base .obj from hgr]
                  · exact btvr_valWithinLimit_of_noBN dom.fastOk (hnoBigField hbnF) (hnb2 hbnF).1
                      (hgr ▸ hbtvrRet) rfl (by decide) (fun _ h => by cases h) (hnb2 hbnF).2
                | data d0 =>
                  right
                  rw [hgr, htEq] at hsafeOut; unfold isSafeCoerceBig at hsafeOut
                  have hdEq : d0 = d' := by
                    by_cases he : d0 = d'
                    · exact he
                    · simp [he] at hsafeOut
                  subst hdEq
                  exact bigValFitsData_of_btvr dom.fastOk bps.stFinal.needBigNat (hgr ▸ hbtvrRet)
                | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ =>
                  rw [hgr, htEq] at hsafeOut; simp [isSafeCoerceBig] at hsafeOut
            have hlimCo : bps.stFinal.needBigNat = false → ValWithinLimit v := by
              intro hbnF
              cases hgr : retBigRep P cert plan g with
              | bigNat => exact False.elim (hretNeBig hbnF hgr)
              | base rgb =>
                have hgrVd : ∀ d0, BigRep.base rgb = .base (.data d0) → (bigFast P cert).validDataArr.getD d0 false = true := by
                  intro d0 hEq; cases hEq
                  have hrEq : repOf P cert (scanFeatures P) (cert.fn g).ret = .data d0 := by
                    have h1 : retBigRep P cert plan g = .base (.data d0) := hgr
                    unfold retBigRep at h1; change (match (bigFast P cert).repOf (cert.fn g).ret with | .nat _ => _ | _ => _) = _ at h1
                    rw [hrepRetG] at h1
                    cases hr0 : repOf P cert (scanFeatures P) (cert.fn g).ret with
                    | nat _ => rw [hr0] at h1; by_cases hbp : plan.isBigRet g = true <;> simp [hbp] at h1
                    | data _ => rw [hr0] at h1; cases h1; rfl
                    | irr | w8 | w16 | w32 | w64 | «enum» _ | obj => rw [hr0] at h1; cases h1
                  rw [fastRepEnvOk_validData dom.fastOk]; exact (validData_of_repOf_eq_data hrEq).1
                exact btvr_valWithinLimit_of_noBN dom.fastOk (hnoBigField hbnF) (hnb2 hbnF).1
                  (hgr ▸ hbtvrRet) (hgr ▸ hRetCore) (fun h => by cases h) hgrVd (hnb2 hbnF).2
            obtain ⟨d1, w', h', _, ext3, ev1, hbtvr1, hnb3⟩ :=
              eval_coerceBigE_fwd fc fw bps dom.fastOk hco hRetCore hTargetCore hsafeOut hBLe hnb2 hlimCo htokOut evCallE hbtvrRet
            exact ⟨hle, hvOk, hvSucc, d1, w', h', (ext1.trans ext2).trans ext3, ev1, hbtvr1, hnb3,
              fun _ _ hEq => by cases hEq⟩
          · have hlenF : (as.length == gfd.params.length) = false := beq_false_of_ne hlenG
            simp only [hlenF, Bool.false_eq_true, ↓reduceIte] at hrhs
            obtain ⟨_, _, h1, _⟩ := bBind_ok_inv hrhs
            exact False.elim (bLift_err_elim h1 (fun _ _ => rfl))
        · simp only [hszG, ↓reduceIte] at hrhs
          obtain ⟨_, _, h1, _⟩ := bBind_ok_inv hrhs
          exact False.elim (bLift_err_elim h1 (fun _ _ => rfl))


end


end IxCC.AiurBackend.BigNatForward
