import IxCCAiur.TypedForward.Coerce
import IxCCAiur.BigNatWholeEnv
import IxCCAiur.BigNatProofCore
import IxCCAiur.BigNatLower
import IxCCAiur.KernelPrimCore

set_option linter.unusedTactic false

/-! # Typed Forward World, `KernelPrim::klimbs_*` Forward Contracts, `BTVR` Properties & Coercions (`IxCCAiur.BigNatForward.World`)

Modular forward-simulation foundation for `IxCC.AiurBackend.BigNatLower` (covering both
`lowerProgramWithBigNat` and `lowerProgramWithBigNatPlanLimbEntry` / `tEntryBigLimbE`):

1. **Section 1 — Core Types, `BigEnumsMatchLowered` & `BTVR` Lemmas**:
   * `limbsCoreTy`, `bigRepCoreTy`, `bigTyToCore` extending `TypedForward.tyToCore` with
     `Lists::List<UInt64::U64> = &Lists::Node<[Field; 8]>`.
   * `BigEnumsMatchLowered`, `checkBigTypedEnums`, and `bigEnumsMatchLowered_of_check`
     (including `Obj::BN(limbsCoreTy)` and per-`(d, ci, fi)` `BigNat` data fields).
   * `BTVR.extend`, `BTVR.type_eq`, `BTVR.wellFormed`, `BVR.wellFormed`, `btvr_of_tvr`,
     and `btvr_to_tvr`.

2. **Section 2 — `KernelPrimFwdContracts`, `BigNatForwardWorld` & Executable Check Discharge**:
   * `KernelPrimFwdContracts`: constructive typed `EvalFnN` forward contracts for all
     `KernelPrim::klimbs_*` chips matching `KernelPrimSpec.RepLimbs` / `RepLimbsC`.
   * `U32CoreFwdContracts`: constructive typed `EvalFnN` forward contracts for
     `UInt32::{compact, compact_field, from_fields}` (discharged directly from `checkTables` +
     `checkFnTyped`, with zero unused `Prog::` helper demands).
   * `BigNatForwardWorld`: typed `SourceFunction.prepare`-compatible, zero-vacuity forward world
     generalizing `TypedForward.TypedForwardWorld` to both standard and limb-entry `BigNat`
     lowering, with `bigNatForwardWorld_of_check`, `ofTypedForwardWorld`, and `toTypedForwardWorld`.

3. **Section 3 — Constructive Forward Simulation of `Obj::BN`, Limb Literals & Data Coercions**:
   * `evalExprN_u64LitExpr_fwd`, `evalExprN_natToKlimbsExpr_fwd`.
   * `evalFnN_u32OfField_fwd`, `evalFnN_klimbsSingleToObj_fwd`, `evalFnN_klimbsToObj_fwd`,
     `evalFnN_u64ToObj_fwd`, `evalFnN_objToKlimbs_fwd`, `evalFnN_objToField_fwd`,
     `evalFnN_objToU32_fwd`, `evalFnN_objToU64_fwd`.
   * Mutually recursive `evalFnN_bigDataToObj_fwd` and `evalFnN_bigObjToData_fwd`.

4. **Section 4 — Constructive Coercion & Operand Completeness (`eval_coerceBigE_complete`,
   `eval_tArgBigRaw_complete`, `eval_tArgBigE_complete`, `eval_tArgBigEs_complete`)**:
   * Complete constructive forward simulation for `BigNatLower.coerceBigE` under
     `BigNatLower.isSafeCoerceBig` (the per-site predicate enforced by `noNarrowingCoerceBig`),
     and for `tArgBigRaw`, `tArgBigE`, and argument-list lowering `tArgBigEs`.
   * Axiom fences (`#guard_msgs in #print axioms`) pinning strictly to
     `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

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
   localName_inj entryParamName_inj qualifyName_funName qualifyName_jpFunName qualifyName_entryName)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.World
open IxCC.AiurBackend.Backward
  (BytesRep VR VRs EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN EvalCapArgs)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
  (TCx Demand TState TLowerM TVarMap OffMap LoadedMap LoweredProgram
   dataToObjFnName objToDataFnName demandedHelpers u32OfFieldFn u64LitExpr)
open IxCC.AiurBackend.TypedWorld
  (U32LibraryContracts isU32Word checkU8ByteTable u8ToFieldExpr u8FromFieldsExpr)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldBound64 isU32Val)
open IxCC.AiurBackend.TypedBackward
  (TVR TVRDataFields TVRs DemandLe isNatCoreRep datasNatCoreReps
   typedLowerProgram_inv dummyEnc CoerceTargetOk coerceE_spec
   qualifyName_enumName qualifyName_dataName)
open IxCC.AiurBackend.InlineFuseProof
  (isEnumFreeCoreTy wellFormed_of_enumFreeCoreTy WorldProvidesFnTyped)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (u32CoreTy checkFnTyped worldProvidesFnTyped_of_checkFnTyped
   prepare_u8_range_pair_source evalFnN_u8_range_pair_source)
open IxCC.AiurBackend.TypedForward
  (WorldProvidesFnWellFormed worldProvidesFnWellFormed_of_checkFnTyped
   u64CoreTy repCoreTy tyToCore tyToCore_aiurTyOf
   BytesRep_type_eq BytesRep.wellFormed EnumsMatchLowered
   HintTypesOk hintTypesOk_of_source ByteCheckFwd
   byteCheckFwd_false_of_check byteCheckFwd_true_of_check
   byteAt byteAt_lt byteAt_eq_zero u64WordOfNat isU64Val_u64WordOfNat
   mkF_add mkF_sub mkF_mul mkF_let_bind mkF_let_wild mkF_match_lit_hit mkF_match_lit_miss mkF_call
   U8U64FwdContracts checkU8U64LibFwd u8u64FwdContracts_of_check
   TypedForwardWorld checkTypedEnums enumsMatchLowered_of_check
   U32LibFwdContracts ValWithinLimit valDepth valDepth_lt_ctor
   evalExprN_strE_fwd ctorNameOf_inj_of_keys find?_zip_localName_range)
open IxCC.AiurBackend.KernelPrimSpec
  (limbListEnum limbsVal CanonLimbs LRep RepLimbs RepLimbsC repLimbs_mono repLimbsC_mono
   lrep_mono repU64_iff_isU64Val u64Mk u64Mk_toNat u64_toNat_lt_base isU64Val_to_repU64
   limbsVal_nil limbsVal_cons limbsVal_natToLimbs canonLimbs_natToLimbs
   u64FromFieldsBody)
open IxCC.AiurBackend.BigNatLower
  (limbsTy BigRep BigNatPlan FastRepEnv buildFastRepEnv BigCx BState BLowerM BVarMap
   objEnumDeclWithBigNat klimbsSingleToObjFn klimbsToObjFn u64ToObjFn
   objToKlimbsFn objToFieldFn objToU32Fn objToU64Fn
   bigDataToObjFieldExpr bigObjToDataFieldExpr bigDataToObjFn bigObjToDataFn
   bigDemandedDataCoerceFns coerceBigE tArgBigRaw tArgBigE
   tFunBigE tEntryBigE tEntryBigLimbE bigDataDecls
   lowerProgramWithBigNat lowerProgramWithBigNatPlanLimbEntry
   natToLimbs limbsToKlimbsExpr natToKlimbsExpr
   isSafeCoerceBig overflowFree noNarrowingCoerceBig forwardLowerable)
open IxCC.AiurBackend.BigNatWholeProof
  (ctorNameOf_ne_BN bigDataFieldRep bigDataFieldNeedsPtr paramBigReps bigFast
   BVR BVRs BTVR BTVRDataFields BTVRs
   BFlagsLe BStateLe objUnboxHelpersOf BigProgramState bigLowerProgram_inv
   isBigCoreRep fastRepEnvOk fastPtrMatch
   fastRepEnvOk_dataCtorsNodup fastRepEnvOk_validData fastRepEnvOk_datasArr_some
   fastRepEnvOk_datasArr_some_inv fastRepEnvOk_dataField fastRepEnvOk_enumCtor
   fastRepEnvOk_datasNatCoreReps fastPtrMatch_isPtrData fastPtrMatch_dataField
   BEnvRel BCoerceTargetOk noObjBNVal noObjBNHeap
   coerceBigE_spec tArgBigRaw_spec tArgBigE_spec)

/-! ## Section 1: Core Types, `BigEnumsMatchLowered` & `BTVR` Lemmas -/

section CoreTypesAndBTVR

variable {F : Type} [Field F]

/-- Core Aiur type of `Lists::List<UInt64::U64> = &Lists::Node<[Field; 8]>`. -/
def limbsCoreTy : Aiur.Ty := .ptr (.enum limbListEnum)

/-- Core Aiur type corresponding to a lowered `BigRep` under `fast : FastRepEnv`. -/
def bigRepCoreTy (fast : FastRepEnv) : BigRep → Aiur.Ty
  | .bigNat => limbsCoreTy
  | .base .irr => .tuple []
  | .base (.nat _) | .base .w8 | .base .w16 => .field
  | .base .w32 => u32CoreTy
  | .base .w64 => u64CoreTy
  | .base (.enum ind) => .enum (enumQName ind)
  | .base (.data d) =>
    if fast.isPtrData d then .ptr (.enum (dataQName d))
    else .enum (dataQName d)
  | .base .obj => .enum objQName

/-- Core Aiur type corresponding to a lowered `Lower.Ty`, expanding `UInt8::U8`, `UInt32::U32`,
`UInt64::U64`, and `Lists::List<UInt64::U64>` (`limbsTy ↦ &Lists::Node<[Field; 8]>`) and
qualifying `Prog::` names. -/
def bigTyToCore : Lower.Ty → Aiur.Ty
  | .field => .field
  | .tuple ts => .tuple (ts.map bigTyToCore)
  | .array t n => .tuple (List.replicate n (bigTyToCore t))
  | .ptr t => .ptr (bigTyToCore t)
  | .param nm => .enum ("$param:" ++ nm)
  | .named nm args =>
    if nm == "UInt8::U8" && args.isEmpty then .field
    else if nm == "UInt32::U32" && args.isEmpty then u32CoreTy
    else if nm == "UInt64::U64" && args.isEmpty then u64CoreTy
    else if nm == "Lists::List" && args == [u64Ty] then limbsCoreTy
    else .enum (Instance.symbol ⟨qualifyName nm, args.map qualifyTy⟩)
termination_by t => sizeOf t

theorem bigTyToCore_limbsTy : bigTyToCore limbsTy = limbsCoreTy := by
  simp [bigTyToCore, limbsTy]

private theorem bigTyToCore_enumName (ind : IxCC.Src.CId) :
    bigTyToCore (.named (enumName ind) []) = .enum (enumQName ind) := by
  have h1 : enumName ind ≠ "UInt8::U8" := by
    intro h; have := congrArg (fun s => s.toList.head?) h; simp [enumName] at this
  have h2 : enumName ind ≠ "UInt32::U32" := by
    intro h; have := congrArg (fun s => s.toList.head?) h; simp [enumName] at this
  have h3 : enumName ind ≠ "UInt64::U64" := by
    intro h; have := congrArg (fun s => s.toList.head?) h; simp [enumName] at this
  have hq : qualifyName (enumName ind) = enumQName ind := qualifyName_enumName ind
  simp [bigTyToCore, h1, h2, h3, hq, Instance.symbol]

private theorem bigTyToCore_dataName (d : Nat) :
    bigTyToCore (.named (dataName d) []) = .enum (dataQName d) := by
  have h1 : dataName d ≠ "UInt8::U8" := by
    intro h; have := congrArg (fun s => s.toList.head?) h; simp [dataName] at this
  have h2 : dataName d ≠ "UInt32::U32" := by
    intro h; have := congrArg (fun s => s.toList.head?) h; simp [dataName] at this
  have h3 : dataName d ≠ "UInt64::U64" := by
    intro h; have := congrArg (fun s => s.toList.head?) h; simp [dataName] at this
  have hq : qualifyName (dataName d) = dataQName d := qualifyName_dataName d
  simp [bigTyToCore, h1, h2, h3, hq, Instance.symbol]

theorem bigTyToCore_objTy : bigTyToCore objTy = .enum objQName := by
  simp [bigTyToCore, objTy, objName, objQName, qualifyName, qualified, moduleName,
    Instance.symbol, Lower.hasDoubleColon]

theorem bigTyToCore_u64Ty : bigTyToCore u64Ty = u64CoreTy := by
  simp [bigTyToCore, u64Ty]

theorem bigTyToCore_u32Ty : bigTyToCore u32Ty = u32CoreTy := by
  simp [bigTyToCore, u32Ty]

theorem bigTyToCore_cxAiurTy (cx : BigCx) (br : BigRep) :
    bigTyToCore (cx.aiurTy br) = bigRepCoreTy cx.fast br := by
  cases br with
  | bigNat => simp [BigCx.aiurTy, bigRepCoreTy, bigTyToCore_limbsTy]
  | base r =>
    cases r with
    | irr => simp [BigCx.aiurTy, Rep.aiurTy, bigTyToCore, bigRepCoreTy]
    | nat _ | w8 | w16 => simp [BigCx.aiurTy, Rep.aiurTy, bigTyToCore, bigRepCoreTy]
    | w32 => simp [BigCx.aiurTy, Rep.aiurTy, bigTyToCore_u32Ty, bigRepCoreTy]
    | w64 => simp [BigCx.aiurTy, Rep.aiurTy, bigTyToCore_u64Ty, bigRepCoreTy]
    | «enum» ind =>
      simpa [BigCx.aiurTy, Rep.aiurTy, bigRepCoreTy] using bigTyToCore_enumName ind
    | data d =>
      simp only [BigCx.aiurTy, BigCx.isPtrData, bigRepCoreTy]
      by_cases hptr : cx.fast.isPtrData d = true
      · simp only [hptr, ↓reduceIte, bigTyToCore, bigTyToCore_dataName]
      · have hptrF : cx.fast.isPtrData d = false := Bool.eq_false_iff.mpr hptr
        simp only [hptrF, Bool.false_eq_true, ↓reduceIte, bigTyToCore_dataName]
    | obj =>
      simpa [BigCx.aiurTy, Rep.aiurTy, bigRepCoreTy] using bigTyToCore_objTy

theorem bigTyToCore_eq_tyToCore_aiurTyOf (P : Program) (cert : ShapeCert) (feat : Features) (r : Rep) :
    bigTyToCore (r.aiurTyOf P cert feat) = tyToCore (r.aiurTyOf P cert feat) := by
  rw [tyToCore_aiurTyOf]
  cases r with
  | irr => simp [Rep.aiurTyOf, Rep.aiurTy, bigTyToCore, repCoreTy]
  | nat _ | w8 | w16 => simp [Rep.aiurTyOf, Rep.aiurTy, bigTyToCore, repCoreTy]
  | w32 => simp [Rep.aiurTyOf, Rep.aiurTy, bigTyToCore_u32Ty, repCoreTy]
  | w64 => simp [Rep.aiurTyOf, Rep.aiurTy, bigTyToCore_u64Ty, repCoreTy]
  | «enum» ind => simpa [Rep.aiurTyOf, Rep.aiurTy, repCoreTy] using bigTyToCore_enumName ind
  | data d =>
    simp only [Rep.aiurTyOf, repCoreTy]
    split
    · simp only [bigTyToCore, bigTyToCore_dataName]
    · exact bigTyToCore_dataName d
  | obj => simpa [Rep.aiurTyOf, Rep.aiurTy, repCoreTy] using bigTyToCore_objTy

/-! ### `LRep` / `RepLimbs` Type & Well-Formedness -/

theorem lrep_isPtr {h : Heap F} {ls : List UInt64} {p : SourceValue F}
    (hl : LRep h ls p) : ∃ addr : Nat, p = .ptr (.enum limbListEnum) addr := by
  cases hl with
  | nil _ => exact ⟨_, rfl⟩
  | cons _ _ _ => exact ⟨_, rfl⟩

theorem lrep_type_eq {h : Heap F} {ls : List UInt64} {p : SourceValue F}
    (hl : LRep h ls p) : p.type = limbsCoreTy := by
  obtain ⟨addr, rfl⟩ := lrep_isPtr hl
  simp [Value.type, limbsCoreTy]

theorem lrep_wellFormed {enums : String → Option Aiur.EnumDecl}
    {h : Heap F} {ls : List UInt64} {p : SourceValue F}
    (hl : LRep h ls p) : Generic.wellFormed enums p = true := by
  obtain ⟨addr, rfl⟩ := lrep_isPtr hl
  simp [Generic.wellFormed]

theorem repLimbs_type_eq {h : Heap F} {n : Nat} {p : SourceValue F}
    (hp : RepLimbs h n p) : p.type = limbsCoreTy := by
  obtain ⟨ls, hls, _⟩ := hp
  exact lrep_type_eq hls

theorem repLimbs_wellFormed {enums : String → Option Aiur.EnumDecl}
    {h : Heap F} {n : Nat} {p : SourceValue F}
    (hp : RepLimbs h n p) : Generic.wellFormed enums p = true := by
  obtain ⟨ls, hls, _⟩ := hp
  exact lrep_wellFormed hls

/-! ### `BTVR.extend`, `BTVR.type_eq`, `BTVR.wellFormed` & `TVR ↔ BTVR` Conversions -/

/-- Heap monotonicity for `BTVR` (re-exported in `BigNatForward`). -/
theorem BTVR.extend {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h h' : Heap F} (ext : Heap.Extends h h')
    {r : BigRep} {v : Fir.Val} {w : SourceValue F}
    (hb : BTVR P cert plan fast h r v w) :
    BTVR P cert plan fast h' r v w :=
  BigNatWholeProof.BTVR.extend ext hb

theorem BTVRDataFields.extend {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h h' : Heap F} (ext : Heap.Extends h h')
    {owner ci fi : Nat} {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)}
    (hf : BTVRDataFields P cert plan fast h owner ci fi fl vs ws) :
    BTVRDataFields P cert plan fast h' owner ci fi fl vs ws :=
  BigNatWholeProof.BTVRDataFields.extend ext hf

theorem BTVRs.extend {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h h' : Heap F} (ext : Heap.Extends h h')
    {rs : List BigRep} {vs : List Fir.Val} {ws : List (SourceValue F)}
    (hb : BTVRs P cert plan fast h rs vs ws) :
    BTVRs P cert plan fast h' rs vs ws :=
  BigNatWholeProof.BTVRs.extend ext hb

/-- Every `BTVR`-related Aiur runtime value has exact core type `bigRepCoreTy fast r`. -/
theorem BTVR.type_eq {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {r : BigRep} {v : Fir.Val} {w : SourceValue F}
    (hb : BTVR P cert plan fast h r v w) :
    w.type = bigRepCoreTy fast r := by
  cases hb with
  | bigNat hp => exact repLimbs_type_eq hp
  | irr => simp [bigRepCoreTy]
  | nat _ => simp [Value.type, bigRepCoreTy]
  | w8 _ => simp [Value.type, bigRepCoreTy]
  | w16 _ => simp [Value.type, bigRepCoreTy]
  | w32 hw =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hw
    simp [Value.type, bigRepCoreTy, u32CoreTy]
  | w64 hw =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hw
    simp [Value.type, bigRepCoreTy, u64CoreTy]
  | enumVal _ _ _ _ _ => simp [bigRepCoreTy]
  | dataVal hnp _ _ _ _ _ _ _ => simp [bigRepCoreTy, hnp]
  | dataPtrVal hp _ _ _ _ _ _ _ _ => simp [Value.type, bigRepCoreTy, hp]
  | obj hbvr => exact hbvr.type_eq

theorem BTVRDataFields.types_eq {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} {owner ci : Nat} :
    ∀ {fi : Nat} {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)},
      BTVRDataFields P cert plan fast h owner ci fi fl vs ws →
      ws.map Value.type = (fl.zipIdx fi).map (fun (sh, idx) =>
        let fr := bigDataFieldRep plan fast owner ci idx sh
        if bigDataFieldNeedsPtr fast owner fr then .ptr (bigRepCoreTy fast fr)
        else bigRepCoreTy fast fr)
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .consInline hnp hd tl => by
    simp only [List.zipIdx_cons, List.map_cons, hnp, Bool.false_eq_true, ↓reduceIte,
      BTVR.type_eq hd, BTVRDataFields.types_eq tl]
  | _, _, _, _, .consPtr hp _ hd tl => by
    simp only [List.zipIdx_cons, List.map_cons, Value.type, hp, ↓reduceIte,
      BTVR.type_eq hd, BTVRDataFields.types_eq tl]

theorem BTVRs.types_eq {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} :
    ∀ {rs : List BigRep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      BTVRs P cert plan fast h rs vs ws →
      ws.map Value.type = rs.map (bigRepCoreTy fast)
  | _, _, _, .nil => rfl
  | _, _, _, .cons hd tl => by
    simp only [List.map_cons, BTVR.type_eq hd, BTVRs.types_eq tl]

theorem BVRs.types_eq {P : Program} {e be : String} {h : Heap F} :
    ∀ {vs : List Fir.Val} {ps : List (SourceValue F)},
      BVRs P e be h vs ps →
      ps.map Value.type = List.replicate vs.length (.ptr (.enum e))
  | _, _, .nil => rfl
  | _, _, .cons _ _ tl => by
    simp only [List.map_cons, List.length_cons, List.replicate_succ, Value.type, BVRs.types_eq tl]

/-- Computable flag indicating whether `lp.program.enums` emits `Obj` with the `BN` constructor. -/
def lpHasObjBN (lp : LoweredProgram) : Bool :=
  lp.program.enums.any fun e =>
    e.name == objName && e.constructors.any (fun c => c.name == "BN")

/-- Semantic enum-table correspondence for `Generic.wellFormed` on `BigNatLower`-lowered
programs: extends `TypedForward.EnumsMatchLowered` with per-`(d, ci, fi)` `BigRep` data fields
and `Obj::BN(limbsCoreTy)` whenever `hasObjBN = true`. -/
structure BigEnumsMatchLowered (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (fast : FastRepEnv) (d : Demand) (hasObjBN : Bool)
    (enums : String → Option Aiur.EnumDecl) : Prop where
  enumOk : ∀ (ind : IxCC.Src.CId) (ks : List CtorKey) (k : CtorKey) (idx : Nat) (entry : Lam.CtorInfo),
    cert.enum? ind = some ks → k ∈ ks → P.ctors[idx]? = some entry →
    entry.key = k → entry.arity = 0 →
    ∃ decl ctor, enums (enumQName ind) = some decl ∧
      decl.constructors.find? (·.name == ctorNameOf idx k) = some ctor ∧
      ctor.fields = []
  dataOk : ∀ (did ci : Nat) (D : DataDecl CtorKey) (k : CtorKey) (fl : List Shape)
      (idx : Nat) (entry : Lam.CtorInfo),
    cert.data? did = some D → D.ctors[ci]? = some (k, fl) → P.ctors[idx]? = some entry →
    entry.key = k → fl.length = entry.arity →
    ∃ decl ctor, enums (dataQName did) = some decl ∧
      decl.constructors.find? (·.name == ctorNameOf idx k) = some ctor ∧
      ctor.fields = fl.zipIdx.map (fun (sh, fi) =>
        let fr := bigDataFieldRep plan fast did ci fi sh
        if bigDataFieldNeedsPtr fast did fr then .ptr (bigRepCoreTy fast fr)
        else bigRepCoreTy fast fr)
  bytesOk : d.needBytes = true ∨ d.needObj = true →
    ∃ decl ctorNil ctorCons, enums bytesQName = some decl ∧
      decl.constructors.find? (·.name == "Nil") = some ctorNil ∧ ctorNil.fields = [] ∧
      decl.constructors.find? (·.name == "Cons") = some ctorCons ∧
      ctorCons.fields = [.field, .ptr (.enum bytesQName)]
  objOk : d.needObj = true →
    ∃ decl ctorN ctorE ctorS, enums objQName = some decl ∧
      decl.constructors.find? (·.name == "N") = some ctorN ∧ ctorN.fields = [.field] ∧
      decl.constructors.find? (·.name == "E") = some ctorE ∧ ctorE.fields = [] ∧
      decl.constructors.find? (·.name == "S") = some ctorS ∧ ctorS.fields = [.enum bytesQName] ∧
      (hasObjBN = true →
        ∃ ctorBN, decl.constructors.find? (·.name == "BN") = some ctorBN ∧
          ctorBN.fields = [limbsCoreTy]) ∧
      ∀ (idx : Nat) (entry : Lam.CtorInfo), P.ctors[idx]? = some entry →
        ∃ ctorC, decl.constructors.find? (·.name == ctorNameOf idx entry.key) = some ctorC ∧
          ctorC.fields = List.replicate entry.arity (.ptr (.enum objQName))

theorem BigEnumsMatchLowered.bytesRep_wellFormed {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {fast : FastRepEnv} {d : Demand} {hasObjBN : Bool}
    {enums : String → Option Aiur.EnumDecl}
    (he : BigEnumsMatchLowered P cert plan fast d hasObjBN enums)
    (hb : d.needBytes = true ∨ d.needObj = true) {h : Heap F} :
    ∀ {bs : List UInt8} {w : SourceValue F},
      BytesRep bytesQName h bs w → Generic.wellFormed enums w = true
  | _, _, .nil => by
    obtain ⟨decl, cNil, _, hdecl, hNil, hNilF, _, _⟩ := he.bytesOk hb
    simp [Generic.wellFormed, hdecl, hNil, hNilF]
  | _, _, .cons _ _ => by
    obtain ⟨decl, _, cCons, hdecl, _, _, hCons, hConsF⟩ := he.bytesOk hb
    simp [Generic.wellFormed, hdecl, hCons, hConsF, Value.type]

private theorem BVRs_wellFormed_ptrs {P : Program} {e be : String}
    {enums : String → Option Aiur.EnumDecl} {h : Heap F} :
    ∀ {vs : List Fir.Val} {ps : List (SourceValue F)},
      BVRs P e be h vs ps → ∀ p ∈ ps, Generic.wellFormed enums p = true
  | _, _, .nil, _, hp => by cases hp
  | _, _, .cons _ _ tl, p, hp => by
    rcases List.mem_cons.mp hp with rfl | htl
    · simp [Generic.wellFormed]
    · exact BVRs_wellFormed_ptrs tl p htl

/-- Every `BVR`-related `Obj` value (including `Obj::BN` whenever `hasObjBN = true`, or any
non-`BN` value regardless of `hasObjBN`) satisfies `Generic.wellFormed enums w = true`. -/
theorem BVR.wellFormed {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {d : Demand} {hasObjBN : Bool} {enums : String → Option Aiur.EnumDecl}
    (he : BigEnumsMatchLowered P cert plan fast d hasObjBN enums)
    (hobj : d.needObj = true) {h : Heap F} :
    ∀ {v : Fir.Val} {w : SourceValue F},
      (hasObjBN = true ∨ noObjBNVal w = true) →
      BVR P objQName bytesQName h v w → Generic.wellFormed enums w = true
  | _, _, _, .nat _ => by
    obtain ⟨decl, cN, _, _, hdecl, hN, hNF, _⟩ := he.objOk hobj
    simp [Generic.wellFormed, hdecl, hN, hNF, Value.type]
  | _, _, hbn, .natBig hp => by
    have hbnT : hasObjBN = true := by
      rcases hbn with h1 | h2
      · exact h1
      · simp [noObjBNVal] at h2
    obtain ⟨decl, _, _, _, hdecl, _, _, _, _, _, _, hBN, _⟩ := he.objOk hobj
    obtain ⟨cBN, hBNf, hBNfields⟩ := hBN hbnT
    have hpt : _ = limbsCoreTy := repLimbs_type_eq hp
    have hpwf : Generic.wellFormed enums _ = true := repLimbs_wellFormed hp
    simp [Generic.wellFormed, hdecl, hBNf, hBNfields, hpt, hpwf]
  | _, _, _, .erased => by
    obtain ⟨decl, _, cE, _, hdecl, _, _, hE, hEF, _⟩ := he.objOk hobj
    simp [Generic.wellFormed, hdecl, hE, hEF]
  | _, _, _, .str hbytes => by
    obtain ⟨decl, _, _, cS, hdecl, _, _, _, _, hS, hSF, _⟩ := he.objOk hobj
    have hbt := BytesRep_type_eq hbytes
    have hbwf := he.bytesRep_wellFormed (Or.inr hobj) hbytes
    simp [Generic.wellFormed, hdecl, hS, hSF, hbt, hbwf]
  | _, _, _, .ctor (ps := ps) atIdx keyEq arityEq fields => by
    obtain ⟨decl, _, _, _, hdecl, _, _, _, _, _, _, _, hctors⟩ := he.objOk hobj
    obtain ⟨cC, hC, hCF⟩ := hctors _ _ atIdx
    rw [keyEq] at hC
    have hts := BVRs.types_eq fields
    rw [arityEq] at hts
    have hwfPs := BVRs_wellFormed_ptrs (enums := enums) fields
    simp only [Generic.wellFormed, hdecl, bind, Option.bind, hC, hCF, hts, decide_true,
      Bool.true_and, List.all_eq_true, List.mem_map]
    rintro _ ⟨p, hp, rfl⟩
    exact hwfPs p hp

/-- Whether a `BigRep` does not use `.base .obj` unless `d.needObj = true` (holds for every
lowered function/join-point parameter and every `validData` field). -/
def BigRepDemandOk (_P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (fast : FastRepEnv) (d : Demand) : BigRep → Prop
  | .base .obj => d.needObj = true
  | .base (.data _) =>
    ∀ did D ci k fl fi sh, cert.data? did = some D → D.ctors[ci]? = some (k, fl) →
      fl[fi]? = some sh → bigDataFieldRep plan fast did ci fi sh = .base .obj →
      d.needObj = true
  | _ => True

mutual

/-- Every `BTVR`-related Aiur runtime value satisfies `Generic.wellFormed enums w = true`
under `BigEnumsMatchLowered` (including `.bigNat`, `Obj::BN`, and per-field `BigNat` data). -/
theorem BTVR.wellFormed {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {d : Demand} {hasObjBN : Bool} {enums : String → Option Aiur.EnumDecl}
    (he : BigEnumsMatchLowered P cert plan fast d hasObjBN enums)
    (hbnOk : hasObjBN = true ∨ ∀ {v : Fir.Val} {w : SourceValue F} {h : Heap F},
      BVR P objQName bytesQName h v w → noObjBNVal w = true) :
    ∀ {h : Heap F} {r : BigRep} {v : Fir.Val} {w : SourceValue F},
      BigRepDemandOk P cert plan fast d r →
      BTVR P cert plan fast h r v w → Generic.wellFormed enums w = true
  | _, _, _, _, _, .bigNat hp => repLimbs_wellFormed hp
  | _, _, _, _, _, .irr => by simp [Generic.wellFormed]
  | _, _, _, _, _, .nat _ => by simp [Generic.wellFormed]
  | _, _, _, _, _, .w8 _ => by simp [Generic.wellFormed]
  | _, _, _, _, _, .w16 _ => by simp [Generic.wellFormed]
  | _, _, _, _, _, .w32 hw => by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hw
    simp [Generic.wellFormed]
  | _, _, _, _, _, .w64 hw => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hw
    simp [Generic.wellFormed]
  | _, _, _, _, _, .enumVal henum hmem atIdx keyEq harity => by
    obtain ⟨decl, ctor, hdecl, hctor, hfields⟩ := he.enumOk _ _ _ _ _ henum hmem atIdx keyEq harity
    simp [Generic.wellFormed, hdecl, hctor, hfields]
  | _, _, _, _, _, .dataPtrVal _ _ _ _ _ _ _ _ _ => by simp [Generic.wellFormed]
  | _, _, _, _, hok, .obj hbvr => by
    have hbn : hasObjBN = true ∨ noObjBNVal _ = true :=
      hbnOk.elim Or.inl (fun h => Or.inr (h hbvr))
    exact BVR.wellFormed he hok hbn hbvr
  | _, .base (.data did), _, _, hok, .dataVal (ci := ci) (D := D) (c := c) (fl := fl)
      _ hdata hctor atIdx keyEq _ flLen flds => by
    obtain ⟨decl, ctor, hdecl, hcf, hfields⟩ := he.dataOk did ci D c.key fl _ _ hdata hctor atIdx keyEq flLen
    have hts := BTVRDataFields.types_eq flds
    have hwfF := BTVRDataFields.wellFormed he hbnOk hok hdata hctor (fi := 0) (by simp) flds
    simp only [Generic.wellFormed, hdecl, bind, Option.bind, hcf, hfields, hts,
      decide_true, Bool.true_and, List.all_eq_true, List.mem_map]
    rintro _ ⟨w', hw', rfl⟩
    exact hwfF w' hw'

theorem BTVRDataFields.wellFormed {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {d : Demand} {hasObjBN : Bool} {enums : String → Option Aiur.EnumDecl}
    (he : BigEnumsMatchLowered P cert plan fast d hasObjBN enums)
    (hbnOk : hasObjBN = true ∨ ∀ {v : Fir.Val} {w : SourceValue F} {h : Heap F},
      BVR P objQName bytesQName h v w → noObjBNVal w = true)
    (hdataObj : ∀ did D ci k fl fi sh, cert.data? did = some D → D.ctors[ci]? = some (k, fl) →
      fl[fi]? = some sh → bigDataFieldRep plan fast did ci fi sh = .base .obj →
      d.needObj = true)
    {h : Heap F} {owner ci : Nat} {D : DataDecl CtorKey} {k : CtorKey} {flAll : List Shape}
    (hD : cert.data? owner = some D) (hci : D.ctors[ci]? = some (k, flAll)) :
    ∀ {fi : Nat} {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)},
      flAll.drop fi = fl →
      BTVRDataFields P cert plan fast h owner ci fi fl vs ws →
      ∀ w ∈ ws, Generic.wellFormed enums w = true
  | _, _, _, _, _, .nil, _, hw => by cases hw
  | fi, sh :: sht, _, _, hdrop, .consInline _ hd tl, w, hw => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
    rcases List.mem_cons.mp hw with rfl | htl
    · have hok : BigRepDemandOk P cert plan fast d (bigDataFieldRep plan fast owner ci fi sh) := by
        cases hfr : bigDataFieldRep plan fast owner ci fi sh with
        | bigNat => trivial
        | base r =>
          cases r with
          | obj => exact hdataObj owner D ci k flAll fi sh hD hci hfi hfr
          | data _ => exact hdataObj
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ => trivial
      exact BTVR.wellFormed he hbnOk hok hd
    · exact BTVRDataFields.wellFormed he hbnOk hdataObj hD hci hdrop' tl w htl
  | fi, sh :: sht, _, _, hdrop, .consPtr _ _ _ tl, w, hw => by
    have hdrop' : flAll.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
    rcases List.mem_cons.mp hw with rfl | htl
    · simp [Generic.wellFormed]
    · exact BTVRDataFields.wellFormed he hbnOk hdataObj hD hci hdrop' tl w htl

end

theorem BTVRs.wellFormed {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {d : Demand} {hasObjBN : Bool} {enums : String → Option Aiur.EnumDecl}
    (he : BigEnumsMatchLowered P cert plan fast d hasObjBN enums)
    (hbnOk : hasObjBN = true ∨ ∀ {v : Fir.Val} {w : SourceValue F} {h : Heap F},
      BVR P objQName bytesQName h v w → noObjBNVal w = true)
    {h : Heap F} :
    ∀ {rs : List BigRep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      (∀ r ∈ rs, BigRepDemandOk P cert plan fast d r) →
      BTVRs P cert plan fast h rs vs ws →
      (ws.map (Generic.wellFormed enums)).all id = true
  | _, _, _, _, .nil => rfl
  | _, _, _, hok, .cons hd tl => by
    simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true]
    exact ⟨BTVR.wellFormed he hbnOk (hok _ (.head _)) hd,
      BTVRs.wellFormed he hbnOk (fun r hr => hok r (.tail _ hr)) tl⟩

/-- Computable enum-table checker verifying `BigEnumsMatchLowered` on any real `Generic.Source F`. -/
def checkBigTypedEnums [DecidableEq F] (s : Generic.Source F) (P : Program) (cert : ShapeCert)
    (plan : BigNatPlan) (lp : LoweredProgram) : Bool :=
  let fast := bigFast P cert
  let hasBN := lpHasObjBN lp
  let enumsOk := cert.enums.all fun (ind, ks) =>
    if cert.enum? ind == some ks then
      ks.all fun k =>
        match Lower.ctorEntry? P k with
        | some (idx, entry) =>
          if entry.arity == 0 then
            match s.program.enum? (enumQName ind) with
            | some decl =>
              match decl.constructors.find? (·.name == ctorNameOf idx k) with
              | some ctor => decide (ctor.fields = [])
              | none => false
            | none => false
          else true
        | none => true
    else true
  let datasOk := cert.datas.zipIdx.all fun (D, did) =>
    D.ctors.zipIdx.all fun ((k, fl), ci) =>
      match Lower.ctorEntry? P k with
      | some (idx, entry) =>
        if fl.length == entry.arity then
          match s.program.enum? (dataQName did) with
          | some decl =>
            match decl.constructors.find? (·.name == ctorNameOf idx k) with
            | some ctor =>
              decide (ctor.fields = fl.zipIdx.map (fun (sh, fi) =>
                let fr := bigDataFieldRep plan fast did ci fi sh
                if bigDataFieldNeedsPtr fast did fr then .ptr (bigRepCoreTy fast fr)
                else bigRepCoreTy fast fr))
            | none => false
          | none => false
        else true
      | none => true
  let bytesOk :=
    if lp.demand.needBytes || lp.demand.needObj then
      match s.program.enum? bytesQName with
      | some decl =>
        (match decl.constructors.find? (·.name == "Nil") with
         | some c => decide (c.fields = []) | none => false) &&
        (match decl.constructors.find? (·.name == "Cons") with
         | some c => decide (c.fields = [.field, .ptr (.enum bytesQName)]) | none => false)
      | none => false
    else true
  let objOk :=
    if lp.demand.needObj then
      match s.program.enum? objQName with
      | some decl =>
        (match decl.constructors.find? (·.name == "N") with
         | some c => decide (c.fields = [.field]) | none => false) &&
        (match decl.constructors.find? (·.name == "E") with
         | some c => decide (c.fields = []) | none => false) &&
        (match decl.constructors.find? (·.name == "S") with
         | some c => decide (c.fields = [.enum bytesQName]) | none => false) &&
        (if hasBN then
          match decl.constructors.find? (·.name == "BN") with
          | some c => decide (c.fields = [limbsCoreTy]) | none => false
         else true) &&
        P.ctors.zipIdx.all fun (entry, idx) =>
          match decl.constructors.find? (·.name == ctorNameOf idx entry.key) with
          | some c => decide (c.fields = List.replicate entry.arity (.ptr (.enum objQName)))
          | none => false
      | none => false
    else true
  enumsOk && datasOk && bytesOk && objOk

omit [Field F] in
theorem bigEnumsMatchLowered_of_check [DecidableEq F] {s : Generic.Source F}
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {lp : LoweredProgram}
    (hkeys : (P.ctors.map (·.key)).Nodup)
    (h : checkBigTypedEnums s P cert plan lp = true) :
    BigEnumsMatchLowered P cert plan (bigFast P cert) lp.demand (lpHasObjBN lp) s.program.enum? := by
  unfold checkBigTypedEnums at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨he, hd⟩, hb⟩, ho⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ind ks k idx entry henum hmem atIdx keyEq harity
    have hfind : cert.enums.find? (·.1 == ind) = some (ind, ks) := by
      unfold ShapeCert.enum? at henum
      cases hf : cert.enums.find? (·.1 == ind) with
      | none => simp [hf] at henum
      | some p =>
        rw [hf] at henum
        simp only [Option.map_some, Option.some.injEq] at henum
        have h1 : p.1 = ind := by simpa using List.find?_some hf
        cases p; simp_all
    have hpMem : (ind, ks) ∈ cert.enums := List.mem_of_find?_eq_some hfind
    have h1 := List.all_eq_true.mp he (ind, ks) hpMem
    simp only [henum, beq_self_eq_true, ↓reduceIte] at h1
    have h2 := List.all_eq_true.mp h1 k hmem
    have hce : Lower.ctorEntry? P k = some (idx, entry) := by
      rw [← keyEq]; exact ctorEntry?_complete hkeys atIdx
    simp only [hce, harity, beq_self_eq_true, ↓reduceIte] at h2
    cases hde : s.program.enum? (enumQName ind) with
    | none => simp [hde] at h2
    | some decl =>
      simp only [hde] at h2
      cases hcf : decl.constructors.find? (·.name == ctorNameOf idx k) with
      | none => simp [hcf] at h2
      | some ctor =>
        simp only [hcf, decide_eq_true_eq] at h2
        exact ⟨decl, ctor, rfl, hcf, h2⟩
  · intro did ci D k fl idx entry hdata hctor atIdx keyEq flLen
    have hmemZip : (D, did) ∈ cert.datas.zipIdx := by
      have hget : cert.datas.zipIdx[did]? = some (D, did) := by
        rw [List.getElem?_zipIdx]
        have h' : cert.datas[did]? = some D := by simpa [ShapeCert.data?] using hdata
        simp [h']
      exact List.mem_of_getElem? hget
    have h1 := List.all_eq_true.mp hd (D, did) hmemZip
    have hmemCi : ((k, fl), ci) ∈ D.ctors.zipIdx := by
      have hget : D.ctors.zipIdx[ci]? = some ((k, fl), ci) := by
        rw [List.getElem?_zipIdx]; simp [hctor]
      exact List.mem_of_getElem? hget
    have h2 := List.all_eq_true.mp h1 ((k, fl), ci) hmemCi
    have hce : Lower.ctorEntry? P k = some (idx, entry) := by
      rw [← keyEq]; exact ctorEntry?_complete hkeys atIdx
    simp only [hce, flLen, beq_self_eq_true, ↓reduceIte] at h2
    cases hde : s.program.enum? (dataQName did) with
    | none => simp [hde] at h2
    | some decl =>
      simp only [hde] at h2
      cases hcf : decl.constructors.find? (·.name == ctorNameOf idx k) with
      | none => simp [hcf] at h2
      | some ctor =>
        simp only [hcf, decide_eq_true_eq] at h2
        exact ⟨decl, ctor, rfl, hcf, h2⟩
  · intro hbo
    have hbo' : (lp.demand.needBytes || lp.demand.needObj) = true := by
      rcases hbo with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [hbo', ↓reduceIte] at hb
    cases hde : s.program.enum? bytesQName with
    | none => simp [hde] at hb
    | some decl =>
      simp only [hde, Bool.and_eq_true] at hb
      obtain ⟨hNil, hCons⟩ := hb
      cases hfNil : decl.constructors.find? (·.name == "Nil") with
      | none => simp [hfNil] at hNil
      | some cNil =>
        simp only [hfNil, decide_eq_true_eq] at hNil
        cases hfCons : decl.constructors.find? (·.name == "Cons") with
        | none => simp [hfCons] at hCons
        | some cCons =>
          simp only [hfCons, decide_eq_true_eq] at hCons
          exact ⟨decl, cNil, cCons, rfl, hfNil, hNil, hfCons, hCons⟩
  · intro hobj
    simp only [hobj, ↓reduceIte] at ho
    cases hde : s.program.enum? objQName with
    | none => simp [hde] at ho
    | some decl =>
      simp only [hde, Bool.and_eq_true] at ho
      obtain ⟨⟨⟨⟨hN, hE⟩, hS⟩, hBN⟩, hCs⟩ := ho
      cases hfN : decl.constructors.find? (·.name == "N") with
      | none => simp [hfN] at hN
      | some cN =>
        simp only [hfN, decide_eq_true_eq] at hN
        cases hfE : decl.constructors.find? (·.name == "E") with
        | none => simp [hfE] at hE
        | some cE =>
          simp only [hfE, decide_eq_true_eq] at hE
          cases hfS : decl.constructors.find? (·.name == "S") with
          | none => simp [hfS] at hS
          | some cS =>
            simp only [hfS, decide_eq_true_eq] at hS
            refine ⟨decl, cN, cE, cS, rfl, hfN, hN, hfE, hE, hfS, hS, ?_, ?_⟩
            · intro hhasBN
              simp only [hhasBN, ↓reduceIte] at hBN
              cases hfBN : decl.constructors.find? (·.name == "BN") with
              | none => simp [hfBN] at hBN
              | some cBN =>
                simp only [hfBN, decide_eq_true_eq] at hBN
                exact ⟨cBN, rfl, hBN⟩
            · intro idx entry atIdx
              have hmemZip : (entry, idx) ∈ P.ctors.zipIdx := by
                have hget : P.ctors.zipIdx[idx]? = some (entry, idx) := by
                  rw [List.getElem?_zipIdx]; simp [atIdx]
                exact List.mem_of_getElem? hget
              have hc := List.all_eq_true.mp hCs (entry, idx) hmemZip
              cases hfC : decl.constructors.find? (·.name == ctorNameOf idx entry.key) with
              | none => simp [hfC] at hc
              | some cC =>
                simp only [hfC, decide_eq_true_eq] at hc
                exact ⟨cC, rfl, hc⟩

/-- Convert `TypedBackward.TVR` to `BigNatWholeProof.BTVR` on `.base r` under `fastRepEnvOk`
and `fastPtrMatch`. -/
theorem btvr_of_tvr {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hfok : fastRepEnvOk P cert feat fast = true)
    (hpm : fastPtrMatch P cert feat plan fast = true)
    {r : Rep} {v : Fir.Val} {w : SourceValue F}
    (htvr : TVR P cert feat h r v w) :
    BTVR P cert plan fast h (.base r) v w :=
  BigNatWholeProof.BTVR.ofTVR hfok hpm htvr

/-- Unconditional conversion `TVR → BTVR` on any non-`.data` base representation (zero
`fastRepEnvOk` / `fastPtrMatch` side-conditions required!). -/
theorem btvr_of_tvr_nonData {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    {r : Rep} {v : Fir.Val} {w : SourceValue F}
    (hnd : ∀ d, r ≠ .data d)
    (htvr : TVR P cert feat h r v w) :
    BTVR P cert plan fast h (.base r) v w := by
  cases htvr with
  | irr => exact .irr
  | nat hs => exact .nat hs
  | w8 hs => exact .w8 hs
  | w16 hs => exact .w16 hs
  | w32 hw => exact .w32 hw
  | w64 hw => exact .w64 hw
  | enumVal he hm hi hk ha => exact .enumVal he hm hi hk ha
  | dataVal => exact False.elim (hnd _ rfl)
  | dataPtrVal => exact False.elim (hnd _ rfl)
  | obj hvr => exact .obj (BigNatWholeProof.BVR.ofVR hvr)

/-- Convert `BTVR` back to `TVR` on `.base r` when `noObjBNHeap` holds and `fastPtrMatch`
guarantees no `BigNat` data-field upgrades. -/
theorem btvr_to_tvr {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hfok : fastRepEnvOk P cert feat fast = true)
    (hpm : fastPtrMatch P cert feat plan fast = true)
    (hh : noObjBNHeap h = true)
    {r : Rep} {v : Fir.Val} {w : SourceValue F}
    (hnoBN : noObjBNVal w = true)
    (hb : BTVR P cert plan fast h (.base r) v w) :
    TVR P cert feat h r v w :=
  BigNatWholeProof.BTVR.toTVR hfok hpm hh hnoBN hb

end CoreTypesAndBTVR

/-! ## Section 2: `KernelPrimFwdContracts`, `U32CoreFwdContracts` & `BigNatForwardWorld` -/

section ForwardWorldDef

variable {F : Type} [Field F] [DecidableEq F]

/-- Constructive typed `EvalFnN` forward contracts for all `KernelPrim::klimbs_*` multi-limb
arbitrary-precision natural-number chips (plus `UInt64::from_fields` for `u64LitExpr`),
matching `KernelPrimSpec.RepLimbs` / `RepLimbsC` / `LRep`. -/
structure KernelPrimFwdContracts (world : World F) : Prop where
  u64_from_fields_mk : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (h : Heap F),
    b0 < 256 → b1 < 256 → b2 < 256 → b3 < 256 →
    b4 < 256 → b5 < 256 → b6 < 256 → b7 < 256 →
    ∃ d, EvalFnN world d "UInt64::from_fields"
      [.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
               .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)]] h
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
               .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)]) h
  klimbs_nil_mk : ∀ (h : Heap F),
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_nil" [] h p h' ∧ LRep h' [] p
  klimbs_cons_mk : ∀ (l : UInt64) (ls : List UInt64) (vw vp : SourceValue F) (h : Heap F),
    RepU64 h l vw → LRep h ls vp →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_cons" [vw, vp] h p h' ∧ LRep h' (l :: ls) p
  klimbs_step_mk : ∀ (ls : List UInt64) (p : SourceValue F) (h : Heap F),
    LRep h ls p →
    ∃ d r h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_step" [p] h r h' ∧
      ((ls = [] ∧ ∃ wz, RepU64 h' 0 wz ∧ r = .tuple [.field 0, wz, p]) ∨
       (∃ l rest vl vr, ls = l :: rest ∧ RepU64 h' l vl ∧ LRep h' rest vr ∧
         r = .tuple [.field 1, vl, vr]))
  klimbs_is_zero_mk : ∀ (n : Nat) (p : SourceValue F) (h : Heap F),
    RepLimbs h n p →
    ∃ d h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_is_zero" [p] h (.field (if n = 0 then 1 else 0)) h'
  klimbs_normalize_mk : ∀ (n : Nat) (p : SourceValue F) (h : Heap F),
    RepLimbs h n p →
    ∃ d p' h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_normalize" [p] h p' h' ∧ RepLimbsC h' n p'
  klimbs_succ_mk : ∀ (n : Nat) (p : SourceValue F) (h : Heap F),
    RepLimbs h n p →
    ∃ d p' h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_succ" [p] h p' h' ∧ RepLimbs h' (n + 1) p'
  klimbs_dec_mk : ∀ (n : Nat) (p : SourceValue F) (h : Heap F),
    RepLimbs h n p →
    ∃ d p' h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_dec" [p] h p' h' ∧ RepLimbsC h' (n - 1) p'
  klimbs_of_field_mk : ∀ (n : Nat) (h : Heap F),
    n < natLimit →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_of_field" [.field (n : F)] h p h' ∧ RepLimbsC h' n p
  klimbs_of_u64_mk : ∀ (n : Nat) (w : SourceValue F) (h : Heap F),
    isU64Val n w →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_of_u64" [w] h p h' ∧ RepLimbsC h' n p
  klimbs_of_u32_mk : ∀ (n : Nat) (w : SourceValue F) (h : Heap F),
    isU32Word n w →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_of_u32" [w] h p h' ∧ RepLimbsC h' n p
  klimbs_add_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_add" [pa, pb] h p h' ∧ RepLimbs h' (a + b) p
  klimbs_sub_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_sub" [pa, pb] h p h' ∧ RepLimbsC h' (a - b) p
  klimbs_mul_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_mul" [pa, pb] h p h' ∧ RepLimbs h' (a * b) p
  klimbs_div_mod_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d vq vr h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_div_mod" [pa, pb] h (.tuple [vq, vr]) h' ∧
      RepLimbsC h' (a / b) vq ∧ RepLimbsC h' (a % b) vr
  klimbs_div_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_div" [pa, pb] h p h' ∧ RepLimbsC h' (a / b) p
  klimbs_mod_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_mod" [pa, pb] h p h' ∧ RepLimbsC h' (a % b) p
  klimbs_lt_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_lt" [pa, pb] h (.field (if a < b then 1 else 0)) h'
  klimbs_le_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_le" [pa, pb] h (.field (if a ≤ b then 1 else 0)) h'
  klimbs_beq_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_beq" [pa, pb] h (.field (if a = b then 1 else 0)) h'
  klimbs_land_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_land" [pa, pb] h p h' ∧ RepLimbs h' (Nat.land a b) p
  klimbs_lor_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_lor" [pa, pb] h p h' ∧ RepLimbs h' (Nat.lor a b) p
  klimbs_xor_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_xor" [pa, pb] h p h' ∧ RepLimbs h' (Nat.xor a b) p
  klimbs_shl_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_shl" [pa, pb] h p h' ∧ RepLimbs h' (Nat.shiftLeft a b) p
  klimbs_shr_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_shr" [pa, pb] h p h' ∧ RepLimbsC h' (Nat.shiftRight a b) p
  klimbs_pow_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_pow" [pa, pb] h p h' ∧ RepLimbs h' (a ^ b) p
  klimbs_gcd_mk : ∀ (a b : Nat) (pa pb : SourceValue F) (h : Heap F),
    RepLimbs h a pa → RepLimbs h b pb →
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_gcd" [pa, pb] h p h' ∧ RepLimbs h' (Nat.gcd a b) p
  klimbs_to_field_mk : ∀ (n : Nat) (p : SourceValue F) (h : Heap F),
    RepLimbs h n p → n < natLimit →
    ∃ d h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_to_field" [p] h (.field (n : F)) h'
  klimbs_to_u64_mk : ∀ (n : Nat) (p : SourceValue F) (h : Heap F),
    RepLimbs h n p → n < U64.base →
    ∃ d w h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_to_u64" [p] h w h' ∧ isU64Val n w
  klimbs_to_u32_mk : ∀ (n : Nat) (p : SourceValue F) (h : Heap F),
    RepLimbs h n p → n < U32.base →
    ∃ d w h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_to_u32" [p] h w h' ∧ isU32Word n w
  klimbs_low_u64_mk : ∀ (n : Nat) (p : SourceValue F) (h : Heap F),
    RepLimbs h n p →
    ∃ d w h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_low_u64" [p] h w h' ∧ isU64Val (n % U64.base) w
  klimbs_low_u32_mk : ∀ (n : Nat) (p : SourceValue F) (h : Heap F),
    RepLimbs h n p →
    ∃ d w h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_low_u32" [p] h w h' ∧ isU32Word (n % U32.base) w
  klimbs_low_u16_mk : ∀ (n : Nat) (p : SourceValue F) (h : Heap F),
    RepLimbs h n p →
    ∃ d h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_low_u16" [p] h (.field ((n % 65536 : Nat) : F)) h'
  klimbs_low_u8_mk : ∀ (n : Nat) (p : SourceValue F) (h : Heap F),
    RepLimbs h n p →
    ∃ d h', Heap.Extends h h' ∧
      EvalFnN world d "KernelPrim::klimbs_low_u8" [p] h (.field ((n % 256 : Nat) : F)) h'

/-- Alias matching `klimbs_divmod` naming convention. -/
abbrev KernelPrimFwdContracts.klimbs_divmod_mk {world : World F}
    (kp : KernelPrimFwdContracts world) := kp.klimbs_div_mod_mk

/-- Alias matching `klimbs_eq` naming convention. -/
abbrev KernelPrimFwdContracts.klimbs_eq_mk {world : World F}
    (kp : KernelPrimFwdContracts world) := kp.klimbs_beq_mk

/-- Minimal library-only `UInt32` forward contracts (`compact`, `compact_field`, `from_fields`)
needed by `u32ToFieldE` and `u32OfFieldFn` — requiring ZERO unused `Prog::` helpers! -/
structure U32CoreFwdContracts (world : World F) : Prop where
  compact_field_mk : ∀ (x : F) (h : Heap F),
    ∃ d, EvalFnN world d "UInt32::compact_field" [.field x] h (.field x) h
  compact_mk : ∀ (n : Nat) (w : SourceValue F) (h : Heap F),
    isU32Val n w → ∃ d, EvalFnN world d "UInt32::compact" [w] h (.field (n : F)) h
  from_fields_mk : ∀ (n : Nat) (w : SourceValue F) (h : Heap F),
    isU32Val n w → ∃ d, EvalFnN world d "UInt32::from_fields" [w] h w h

theorem U32CoreFwdContracts.ofU32Lib {world : World F} {u32D : Nat}
    (h : U32LibFwdContracts world u32D) : U32CoreFwdContracts world where
  compact_field_mk x hm := ⟨u32D, h.compact_field_mk_N x hm⟩
  compact_mk n w hm hw := ⟨u32D, h.compact_mk_N n w hm hw⟩
  from_fields_mk n w hm hw := ⟨u32D, h.from_fields_mk_N n w hm hw⟩

/-- Lowering provenance supported uniformly by `BigNatForwardWorld`:
either standard `lowerProgramWithBigNat` (covering both empty and non-empty plans) or
structured limb-entry `lowerProgramWithBigNatPlanLimbEntry` (`tEntryBigLimbE`). -/
inductive BigLoweringSource (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan) : Prop where
  | standard (h : lowerProgramWithBigNat P cert sched = .ok (lp, plan))
  | limbEntry (h : lowerProgramWithBigNatPlanLimbEntry P cert plan sched = .ok (lp, plan))

/-- Typed, zero-vacuity forward world for `BigNatLower`-lowered programs (both standard
`lowerProgramWithBigNat` and limb-entry `lowerProgramWithBigNatPlanLimbEntry`):
every function preparation clause matches `SourceFunction.prepare` verbatim
(`WorldProvidesFnWellFormed` with `bigTyToCore`), extending `TypedForwardWorld` with
`Obj::BN` / per-field `BigNat` enum matching, `U32CoreFwdContracts`, and
`KernelPrimFwdContracts`. -/
structure BigNatForwardWorld (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan)
    (enums : String → Option Aiur.EnumDecl) (world : World F) : Prop where
  lowered : BigLoweringSource P cert sched lp plan
  enumsOk : BigEnumsMatchLowered P cert plan (bigFast P cert) lp.demand (lpHasObjBN lp) enums
  hints : HintTypesOk world
  byteCheck : lp.tier ≠ .none → ByteCheckFwd world (lp.tier == .u32 || lp.tier == .u64)
  u8u64 : lp.tier = .u64 → U8U64FwdContracts world
  u32Core : (lp.demand.needU32OfField = true ∨ (bigFast P cert).datasHasW32 = true ∨
      lp.tier = .u32 ∨ lp.tier = .u64) → U32CoreFwdContracts world
  kprim : (plan.isEmpty = false ∨ lpHasObjBN lp = true ∨ lp.tier = .u64) →
    KernelPrimFwdContracts world
  providesFn : ∀ g ∈ lp.program.functions,
    WorldProvidesFnWellFormed enums world (qualified g.name)
      (g.params.map fun (nm, ty) => (nm, bigTyToCore ty))
      (qualifyExprF F g.body)

/-- Executable typed check that every function in `prog` is present in `s.program` with exact
`bigTyToCore` parameter types and qualified body. -/
def checkBigFunctionsTyped (s : Generic.Source F) (prog : Aiur.Generic.Program Nat) : Bool :=
  prog.functions.all fun g =>
    checkFnTyped s (qualified g.name)
      (g.params.map fun (nm, ty) => (nm, bigTyToCore ty))
      (qualifyExprF F g.body)

/-- Executable check for the 3 core `UInt32` library functions used by `u32ToFieldE` /
`u32OfFieldFn`. -/
def checkU32CoreLibFwd (s : Generic.Source F) : Bool :=
  checkFnTyped s "UInt8::to_field" [("byte", .field)] u8ToFieldExpr &&
  checkFnTyped s "UInt8::from_fields" [("a", .field), ("b", .field)] u8FromFieldsExpr &&
  checkFnTyped s "UInt32::compact_field" [("value", .field)]
    (.var "value") &&
  checkFnTyped s "UInt32::compact" [("word", u32CoreTy)]
    TypedWorld.u32CompactBody &&
  checkFnTyped s "UInt32::from_fields" [("raw", u32CoreTy)]
    TypedWorld.u32FromFieldsBody

/-- Constructively build `U32CoreFwdContracts s.world` directly from `checkTables s = true` and
`checkU32CoreLibFwd s = true`. -/
theorem u32CoreFwdContracts_of_check {s : Generic.Source F}
    (ht : checkTables s = true) (hf : checkU32CoreLibFwd s = true) :
    U32CoreFwdContracts s.world := by
  unfold checkU32CoreLibFwd at hf
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨cToF, cFromF⟩, cCF⟩, cC⟩, cFF⟩ := hf
  have pToF := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) cToF
  have pFromF := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) cFromF
  have pCF := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) cCF
  have pC := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) cC
  have pFF := worldProvidesFnTyped_of_checkFnTyped (by decide) (by decide) cFF
  have hbc : ByteCheckFwd s.world true := byteCheckFwd_true_of_check ht cFromF
  have hToF : ∀ (x : F) (h : Heap F), EvalFnN s.world 0 "UInt8::to_field" [.field x] h (.field x) h :=
    fun x hm => .intro (pToF [.field x] (by simp [Value.type])) (.var (by simp))
  have hFromF : ∀ {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F),
      EvalFnN s.world 1 "UInt8::from_fields" [.field (a : F), .field (b : F)] h
        (.tuple [.field (a : F), .field (b : F)]) h := by
    intro a b ha hb hm
    exact hbc a b ha hb hm
  refine ⟨?_, ?_, ?_⟩
  · intro x hm
    exact ⟨0, .intro (pCF [.field x] (by simp [Value.type])) (.var (by simp))⟩
  · intro n w hm hw
    obtain ⟨b0, b1, b2, b3, _, _, _, _, rfl, rfl⟩ := hw
    refine ⟨1, .intro (pC _ (by simp [Value.type, u32CoreTy])) ?_⟩
    let tup : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
    have hvar : EvalExprN s.world 1 [] [("word", tup)] (.var "word") hm tup hm := .var (by simp)
    have mkB : ∀ (idx bi : Nat),
        ([.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] :
          List (SourceValue F))[idx]? = some (.field (bi : F)) →
        EvalExprN s.world 1 [] [("word", tup)]
          (.call "UInt8::to_field" (some []) [.index (.var "word") idx]) hm (.field (bi : F)) hm := by
      intro idx bi hget
      exact mkF_call (hToF (bi : F) hm)
        (.cons (.index hvar (by simp [tup, projectValue, hget])) .nil) (by omega)
    refine .binary (.binary (.binary (mkB 0 b0 (by simp))
      (.binary .literal (mkB 1 b1 (by simp)) rfl) rfl)
      (.binary .literal (mkB 2 b2 (by simp)) rfl) rfl)
      (.binary .literal (mkB 3 b3 (by simp)) rfl) ?_
    simp only [evalBinOp, U32.pack, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  · intro n w hm hw
    obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩ := hw
    refine ⟨2, .intro (pFF _ (by simp [Value.type, u32CoreTy])) ?_⟩
    let tup : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
    have hraw0 : EvalExprN s.world 2 [] [("raw", tup)] (.var "raw") hm tup hm := .var (by simp)
    have hmp : ∀ (x y : String) (vx vy : SourceValue F),
        s.world.matchPattern [] hm (.tuple [.bind x, .bind y]) (.tuple [vx, vy]) =
          .ok (some [(x, vx), (y, vy)]) := by
      intro x y vx vy
      simp only [World.matchPattern]; rw [matchPatternWith]
      simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        matchListWith, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, bind, Except.bind,
        pure, Except.pure]
      rw [matchPatternWith]; simp only [pure, Except.pure]
      rw [matchPatternWith]; simp only [pure, Except.pure, List.cons_append, List.nil_append]
    refine .letValue
      (mkF_call (hFromF h0 h1 hm)
        (.cons (.index hraw0 (by simp [tup, projectValue]))
          (.cons (.index hraw0 (by simp [tup, projectValue])) .nil)) (by omega))
      (hmp "b0" "b1" _ _) ?_
    have hraw1 : EvalExprN s.world 2 []
        ([("b0", .field (b0 : F)), ("b1", .field (b1 : F))] ++ [("raw", tup)])
        (.var "raw") hm tup hm := .var (by simp)
    refine .letValue
      (mkF_call (hFromF h2 h3 hm)
        (.cons (.index hraw1 (by simp [tup, projectValue]))
          (.cons (.index hraw1 (by simp [tup, projectValue])) .nil)) (by omega))
      (hmp "b2" "b3" _ _) ?_
    exact .array (.cons (.var (by simp)) (.cons (.var (by simp))
      (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))

/-- Complete executable forward-world check for `BigNatForwardWorld` on any real
`Generic.Source F`. -/
def checkBigNatForwardWorld (s : Generic.Source F) (P : Program) (cert : ShapeCert)
    (plan : BigNatPlan) (lp : LoweredProgram) : Bool :=
  let tablesOk := match lp.tier with
    | .none => true
    | .byte256 => checkU8ByteTable s
    | .u32 => checkTables s && checkU32CoreLibFwd s
    | .u64 => checkTables s && checkU8U64LibFwd s && checkU32CoreLibFwd s
  let u32ExtraOk :=
    if lp.demand.needU32OfField || (bigFast P cert).datasHasW32 then
      checkTables s && checkU32CoreLibFwd s
    else true
  tablesOk && u32ExtraOk && checkBigTypedEnums s P cert plan lp && checkBigFunctionsTyped s lp.program

/-- Constructively discharge `BigNatForwardWorld P cert sched lp plan s.program.enum? s.world`
directly from `checkBigNatForwardWorld s P cert plan lp = true` on any real `Generic.Source F`
(together with `KernelPrimFwdContracts s.world` when `BigNat` / tier `.u64` is active). -/
theorem bigNatForwardWorld_of_check (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (hlow : BigLoweringSource P cert sched lp plan)
    (hkeys : (P.ctors.map (·.key)).Nodup)
    (s : Generic.Source F)
    (hchk : checkBigNatForwardWorld s P cert plan lp = true)
    (hkp : (plan.isEmpty = false ∨ lpHasObjBN lp = true ∨ lp.tier = .u64) →
      KernelPrimFwdContracts s.world) :
    BigNatForwardWorld P cert sched lp plan s.program.enum? s.world := by
  unfold checkBigNatForwardWorld at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨htables, hu32Extra⟩, henums⟩, hfuncs⟩ := hchk
  refine
    { lowered := hlow
      enumsOk := bigEnumsMatchLowered_of_check hkeys henums
      hints := hintTypesOk_of_source s
      byteCheck := ?_
      u8u64 := ?_
      u32Core := ?_
      kprim := hkp
      providesFn := ?_ }
  · intro hne
    cases ht : lp.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htables
      exact byteCheckFwd_false_of_check htables
    | u32 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      have hff : checkFnTyped s "UInt8::from_fields" [("a", .field), ("b", .field)] u8FromFieldsExpr = true := by
        unfold checkU32CoreLibFwd at htables
        simp only [Bool.and_eq_true] at htables
        exact htables.2.1.1.1.2
      exact byteCheckFwd_true_of_check htables.1 hff
    | u64 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      have hff : checkFnTyped s "UInt8::from_fields" [("a", .field), ("b", .field)] u8FromFieldsExpr = true := by
        unfold checkU32CoreLibFwd at htables
        simp only [Bool.and_eq_true] at htables
        exact htables.2.1.1.1.2
      exact byteCheckFwd_true_of_check htables.1.1 hff
  · intro hu64
    rw [hu64] at htables
    simp only [Bool.and_eq_true] at htables
    exact u8u64FwdContracts_of_check fc htables.1.1 htables.1.2
  · intro hneed
    rcases hneed with hu | hd | ht32 | ht64
    · simp only [hu, Bool.true_or, ↓reduceIte, Bool.and_eq_true] at hu32Extra
      exact u32CoreFwdContracts_of_check hu32Extra.1 hu32Extra.2
    · simp only [hd, Bool.or_true, ↓reduceIte, Bool.and_eq_true] at hu32Extra
      exact u32CoreFwdContracts_of_check hu32Extra.1 hu32Extra.2
    · rw [ht32] at htables
      simp only [Bool.and_eq_true] at htables
      exact u32CoreFwdContracts_of_check htables.1 htables.2
    · rw [ht64] at htables
      simp only [Bool.and_eq_true] at htables
      exact u32CoreFwdContracts_of_check htables.1.1 htables.2
  · intro g hg
    have h1 := List.all_eq_true.mp hfuncs g hg
    have hnoDollar : (qualified g.name).toList.head? ≠ some '$' := by
      simp [qualified, moduleName]
    exact worldProvidesFnWellFormed_of_checkFnTyped hnoDollar h1

/-! ### `BigFwdProgramState`, Empty-Plan Bridge (`TypedForwardWorld ↔ BigNatForwardWorld`) & Helper Accessors -/

/-- Unified final lowering state shared by both `lowerProgramWithBigNat` (non-empty plan)
and `lowerProgramWithBigNatPlanLimbEntry` (`tEntryBigLimbE`). -/
structure BigFwdProgramState (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan) where
  stDatas : BState
  stFuns : BState
  stFinal : BState
  fnGroups : List (List Lower.Fn)
  entryFns : List Lower.Fn
  keysNd : (P.ctors.map (·.key)).Nodup
  namesNd : (objCtorNames P).Nodup
  liftedDatas : stDatas.base.lifted = []
  hDatasMarkBig :
    ∀ d D ci k fl fi sh, cert.data? d = some D → (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh = .bigNat →
      stDatas.needBigNat = true
  hDatasMarkFinal :
    (∀ d D ci k fl fi sh, cert.data? d = some D → (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh = .bigNat →
      stFinal.needBigNat = true)
  hDatasMarkW64 :
    ∀ d D ci k fl fi sh, cert.data? d = some D → (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh = .base .w64 →
      stFinal.base.demand.needU64Bitwise = true
  hDatasMarkW32 :
    ∀ d D ci k fl fi sh, cert.data? d = some D → (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh = .base .w32 →
      (bigFast P cert).datasHasW32 = true
  hFuns :
    let feat := scanFeatures P
    let fast := bigFast P cert
    let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    let ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
    let repDataId : Shape → Option Nat := fun s => match fast.repOf s with | .data d => some d | _ => none
    let repEnumId : Shape → Option Src.CId := fun s => match fast.repOf s with | .enum ind => some ind | _ => none
    let ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands
    P.funList.mapM (m := BLowerM)
      (fun (f, fd) => tFunBigE cx f fd (ptrEqWraps.find? (·.fid == f))) stDatas = .ok (fnGroups, stFuns)
  hDemand : lp.demand = stFinal.base.demand
  hCert : lp.cert = cert
  hHasObjBN : stFinal.base.demand.needObj = true → stFinal.needBigNat = true → lpHasObjBN lp = true
  hTier :
    let d := stFinal.base.demand
    let usesRangeCheck :=
      d.needCheckU56 || d.needCheckU16 || d.needCheckU24 || d.needSubBorrow56 ||
      d.needMul56 || d.needDivMod56
    lp.tier =
      (if !sched.demandLink then .u64
       else if d.needU64Bitwise || stFinal.needBigNat then .u64
       else tableTier (scanFeatures P) sched usesRangeCheck)
  hFuncs :
    let feat := scanFeatures P
    let fast := bigFast P cert
    let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    lp.program.functions =
      entryFns ++
      fnGroups.flatten.map Peephole.rewriteFn ++
      (demandedHelpers stFinal.base.demand (lp.tier == .u32 || lp.tier == .u64) ++
        objUnboxHelpersOf stFinal ++
        bigDemandedDataCoerceFns cx stFinal.needBigNat stFinal.base.demand)

theorem lpHasObjBN_of_objEnumDeclWithBigNat {P : Program} {lp : LoweredProgram}
    (hmem : objEnumDeclWithBigNat P ∈ lp.program.enums) :
    lpHasObjBN lp = true := by
  unfold lpHasObjBN
  rw [List.any_eq_true]
  refine ⟨objEnumDeclWithBigNat P, hmem, ?_⟩
  simp only [objEnumDeclWithBigNat, Lower.objEnumDecl, beq_self_eq_true, Bool.true_and,
    List.any_eq_true]
  exact ⟨{ name := "BN", fields := [limbsTy] }, List.mem_append_right _ List.mem_cons_self, by simp⟩

/-- Extract `BigFwdProgramState` from `BigNatWholeProof.BigProgramState` + `lpHasObjBN`.
The forward state is stated for the profile-free lowering, so the backward state must be the one
of the empty profile (`hProf`). -/
def BigFwdProgramState.ofBigProgramState {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (bps : BigProgramState P cert sched lp plan)
    (hProf : bps.profileRows = {})
    (hHasBN : bps.stFinal.base.demand.needObj = true → bps.stFinal.needBigNat = true →
      lpHasObjBN lp = true)
    (hFinalBig : ∀ d D ci k fl fi sh, cert.data? d = some D →
      (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh = .bigNat →
      bps.stFinal.needBigNat = true)
    (hFinalW64 : ∀ d D ci k fl fi sh, cert.data? d = some D →
      (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh = .base .w64 →
      bps.stFinal.base.demand.needU64Bitwise = true)
    (hFinalW32 : ∀ d D ci k fl fi sh, cert.data? d = some D →
      (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh = .base .w32 →
      (bigFast P cert).datasHasW32 = true) :
    BigFwdProgramState P cert sched lp plan where
  stDatas := bps.stDatas
  stFuns := bps.stFuns
  stFinal := bps.stFinal
  fnGroups := bps.fnGroups
  entryFns := bps.entries.map Prod.fst
  keysNd := bps.keysNd
  namesNd := bps.namesNd
  liftedDatas := bps.liftedDatas
  hDatasMarkBig := bps.hDatasMarkBig
  hDatasMarkFinal := hFinalBig
  hDatasMarkW64 := hFinalW64
  hDatasMarkW32 := hFinalW32
  hFuns := by
    have h := bps.hFuns
    rw [hProf] at h
    exact h
  hDemand := bps.hDemand
  hCert := bps.hCert
  hHasObjBN := hHasBN
  hTier := bps.hTier
  hFuncs := bps.hFuncs

/-- On `BigFwdProgramState`, `needBigNat = true` or `needU64Bitwise = true` implies `lp.tier = .u64`. -/
theorem BigFwdProgramState.tier_eq_u64_of_needBigNat {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.needBigNat = true) : lp.tier = .u64 := by
  have ht := bps.hTier
  dsimp only at ht
  rw [h, Bool.or_true] at ht
  cases hdl : sched.demandLink <;> simp [hdl] at ht <;> exact ht

theorem BigFwdProgramState.tier_eq_u64_of_needU64 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needU64Bitwise = true) : lp.tier = .u64 := by
  have ht := bps.hTier
  dsimp only at ht
  rw [h, Bool.true_or] at ht
  cases hdl : sched.demandLink <;> simp [hdl] at ht <;> exact ht

theorem BigFwdProgramState.tier_ne_none_of_usesRangeCheck {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (bps : BigFwdProgramState P cert sched lp plan)
    (hrc : (bps.stFinal.base.demand.needCheckU56 || bps.stFinal.base.demand.needCheckU16 ||
            bps.stFinal.base.demand.needCheckU24 || bps.stFinal.base.demand.needSubBorrow56 ||
            bps.stFinal.base.demand.needMul56 || bps.stFinal.base.demand.needDivMod56) = true) :
    lp.tier ≠ .none := by
  have ht := bps.hTier
  dsimp only at ht
  rw [hrc] at ht
  intro hnone
  rw [hnone] at ht
  by_cases hdl : sched.demandLink = false
  · simp [hdl] at ht
  · have hdlT : sched.demandLink = true := Bool.eq_true_of_not_eq_false hdl
    by_cases hu : (bps.stFinal.base.demand.needU64Bitwise || bps.stFinal.needBigNat) = true
    · simp [hdlT, hu] at ht
    · have huF : (bps.stFinal.base.demand.needU64Bitwise || bps.stFinal.needBigNat) = false :=
        Bool.eq_false_iff.mpr hu
      simp only [hdlT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, huF] at ht
      unfold tableTier at ht
      split at ht
      · cases ht
      · split at ht
        · cases ht
        · simp only [Bool.or_true, ↓reduceIte] at ht
          cases hrcM : sched.rangeCheck <;> rw [hrcM] at ht <;> cases ht

theorem BigFwdProgramState.tier_u32_or_u64_of_usesW32 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (bps : BigFwdProgramState P cert sched lp plan)
    (hw32 : (scanFeatures P).usesW32 = true) :
    lp.tier = .u32 ∨ lp.tier = .u64 := by
  have ht := bps.hTier
  by_cases hdl : sched.demandLink = false
  · exact Or.inr (by simpa [hdl] using ht)
  · have hdlT : sched.demandLink = true := Bool.eq_true_of_not_eq_false hdl
    by_cases hu : (bps.stFinal.base.demand.needU64Bitwise || bps.stFinal.needBigNat) = true
    · exact Or.inr (by simpa [hdlT, hu] using ht)
    · have huF : (bps.stFinal.base.demand.needU64Bitwise || bps.stFinal.needBigNat) = false :=
        Bool.eq_false_iff.mpr hu
      simp only [hdlT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, huF, tableTier, hw32] at ht
      by_cases h64 : ((scanFeatures P).usesW64 || (scanFeatures P).usesBitwiseNat) = true
      · exact Or.inr (by simpa [h64] using ht)
      · exact Or.inl (by simpa [h64] using ht)

theorem BigFwdProgramState.providesHelper {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (g : Fn)
    (hmem : g ∈ demandedHelpers bps.stFinal.base.demand (lp.tier == .u32 || lp.tier == .u64)) :
    WorldProvidesFnWellFormed enums world (qualified g.name)
      (g.params.map fun (nm, ty) => (nm, bigTyToCore ty))
      (qualifyExprF F g.body) := by
  apply fw.providesFn g
  rw [bps.hFuncs]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hmem))

theorem BigFwdProgramState.providesObjHelper {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (g : Fn) (hmem : g ∈ objUnboxHelpersOf bps.stFinal) :
    WorldProvidesFnWellFormed enums world (qualified g.name)
      (g.params.map fun (nm, ty) => (nm, bigTyToCore ty))
      (qualifyExprF F g.body) := by
  apply fw.providesFn g
  rw [bps.hFuncs]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hmem))

theorem BigFwdProgramState.providesU32OfField {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needU32OfField = true) :
    WorldProvidesFnTyped world (qualified "u32_of_field") [("x", .field)]
      (qualifyExprF F u32OfFieldFn.body) := by
  have hmem : u32OfFieldFn ∈ demandedHelpers bps.stFinal.base.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers
    simp only [h, ↓reduceIte, List.mem_append, List.mem_cons]
    tauto
  have hwf := bps.providesHelper fw u32OfFieldFn hmem
  have hwf' : WorldProvidesFnWellFormed enums world (qualified "u32_of_field") [("x", .field)]
      (qualifyExprF F u32OfFieldFn.body) := by
    simpa [u32OfFieldFn, bigTyToCore] using hwf
  exact hwf'.toTyped (by simp [isEnumFreeCoreTy])

theorem BigFwdProgramState.providesCheckU8 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needCheckU56 = true) :
    WorldProvidesFnTyped world (qualified "check_u8") [("x", .field)]
      (qualifyExprF F (TypedLower.checkU8Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hmem : TypedLower.checkU8Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers bps.stFinal.base.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers
    simp only [h, List.mem_append]
    tauto
  have hwf := bps.providesHelper fw _ hmem
  have hwf' : WorldProvidesFnWellFormed enums world (qualified "check_u8") [("x", .field)]
      (qualifyExprF F (TypedLower.checkU8Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
    simpa [TypedLower.checkU8Fn, bigTyToCore] using hwf
  exact hwf'.toTyped (by simp [isEnumFreeCoreTy])

theorem BigFwdProgramState.providesCheckU16 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.base.demand.needCheckU16 = true) :
    WorldProvidesFnTyped world (qualified "check_u16") [("x", .field)]
      (qualifyExprF F (TypedLower.checkU16Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
  have hmem : TypedLower.checkU16Fn (lp.tier == .u32 || lp.tier == .u64) ∈
      demandedHelpers bps.stFinal.base.demand (lp.tier == .u32 || lp.tier == .u64) := by
    unfold demandedHelpers
    simp only [h, ↓reduceIte, List.mem_append, List.mem_cons]
    tauto
  have hwf := bps.providesHelper fw _ hmem
  have hwf' : WorldProvidesFnWellFormed enums world (qualified "check_u16") [("x", .field)]
      (qualifyExprF F (TypedLower.checkU16Fn (lp.tier == .u32 || lp.tier == .u64)).body) := by
    simpa [TypedLower.checkU16Fn, bigTyToCore] using hwf
  exact hwf'.toTyped (by simp [isEnumFreeCoreTy])

theorem BigFwdProgramState.providesKlimbsSingleToObj {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.needKlimbsToObj = true ∨
         (bps.stFinal.base.demand.needDataCoerce = true ∧ bps.stFinal.needBigNat = true)) :
    WorldProvidesFnWellFormed enums world (qualified "klimbs_single_to_obj")
      [("lo", u64CoreTy), ("p", limbsCoreTy)]
      (qualifyExprF F klimbsSingleToObjFn.body) := by
  have hcond : (bps.stFinal.needKlimbsToObj ||
      (bps.stFinal.base.demand.needDataCoerce && bps.stFinal.needBigNat)) = true := by
    rcases h with h1 | ⟨h1, h2⟩ <;> simp [*]
  have hmem : klimbsSingleToObjFn ∈ objUnboxHelpersOf bps.stFinal := by
    unfold objUnboxHelpersOf
    simp only [hcond, ↓reduceIte, List.mem_append, List.mem_cons]
    tauto
  simpa [klimbsSingleToObjFn, bigTyToCore_u64Ty, bigTyToCore_limbsTy] using
    bps.providesObjHelper fw klimbsSingleToObjFn hmem

theorem BigFwdProgramState.providesKlimbsToObj {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.needKlimbsToObj = true ∨
         (bps.stFinal.base.demand.needDataCoerce = true ∧ bps.stFinal.needBigNat = true)) :
    WorldProvidesFnWellFormed enums world (qualified "klimbs_to_obj")
      [("p", limbsCoreTy)]
      (qualifyExprF F klimbsToObjFn.body) := by
  have hcond : (bps.stFinal.needKlimbsToObj ||
      (bps.stFinal.base.demand.needDataCoerce && bps.stFinal.needBigNat)) = true := by
    rcases h with h1 | ⟨h1, h2⟩ <;> simp [*]
  have hmem : klimbsToObjFn ∈ objUnboxHelpersOf bps.stFinal := by
    unfold objUnboxHelpersOf
    simp only [hcond, ↓reduceIte, List.mem_append, List.mem_cons]
    tauto
  simpa [klimbsToObjFn, bigTyToCore_limbsTy] using
    bps.providesObjHelper fw klimbsToObjFn hmem

theorem BigFwdProgramState.providesU64ToObj {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.needU64ToObj = true ∨
         (bps.stFinal.base.demand.needDataCoerce = true ∧ bps.stFinal.needBigNat = true)) :
    WorldProvidesFnWellFormed enums world (qualified "u64_to_obj")
      [("u", u64CoreTy)]
      (qualifyExprF F u64ToObjFn.body) := by
  have hcond : (bps.stFinal.needU64ToObj ||
      (bps.stFinal.base.demand.needDataCoerce && bps.stFinal.needBigNat)) = true := by
    rcases h with h1 | ⟨h1, h2⟩ <;> simp [*]
  have hmem : u64ToObjFn ∈ objUnboxHelpersOf bps.stFinal := by
    unfold objUnboxHelpersOf
    simp only [hcond, ↓reduceIte, List.mem_append, List.mem_cons]
    tauto
  simpa [u64ToObjFn, bigTyToCore_u64Ty] using
    bps.providesObjHelper fw u64ToObjFn hmem

theorem BigFwdProgramState.providesObjToKlimbs {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.needObjToKlimbs = true ∨
         (bps.stFinal.base.demand.needDataCoerce = true ∧ bps.stFinal.needBigNat = true)) :
    WorldProvidesFnWellFormed enums world (qualified "obj_to_klimbs")
      [("x", .enum objQName)]
      (qualifyExprF F objToKlimbsFn.body) := by
  have hcond : (bps.stFinal.needObjToKlimbs ||
      (bps.stFinal.base.demand.needDataCoerce && bps.stFinal.needBigNat)) = true := by
    rcases h with h1 | ⟨h1, h2⟩ <;> simp [*]
  have hmem : objToKlimbsFn ∈ objUnboxHelpersOf bps.stFinal := by
    unfold objUnboxHelpersOf
    simp only [hcond, ↓reduceIte, List.mem_append, List.mem_cons]
    tauto
  simpa [objToKlimbsFn, bigTyToCore_objTy] using
    bps.providesObjHelper fw objToKlimbsFn hmem

theorem BigFwdProgramState.providesObjToField {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.needObjToField = true ∨
         (bps.stFinal.base.demand.needDataCoerce = true ∧ bps.stFinal.needBigNat = true)) :
    WorldProvidesFnWellFormed enums world (qualified "obj_to_field")
      [("x", .enum objQName)]
      (qualifyExprF F objToFieldFn.body) := by
  have hcond : (bps.stFinal.needObjToField ||
      (bps.stFinal.base.demand.needDataCoerce && bps.stFinal.needBigNat)) = true := by
    rcases h with h1 | ⟨h1, h2⟩ <;> simp [*]
  have hmem : objToFieldFn ∈ objUnboxHelpersOf bps.stFinal := by
    unfold objUnboxHelpersOf
    simp only [hcond, ↓reduceIte, List.mem_append, List.mem_cons]
    tauto
  simpa [objToFieldFn, bigTyToCore_objTy] using
    bps.providesObjHelper fw objToFieldFn hmem

theorem BigFwdProgramState.providesObjToU32 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.needObjToU32 = true ∨
         (bps.stFinal.base.demand.needDataCoerce = true ∧ bps.stFinal.needBigNat = true ∧
          bps.stFinal.base.demand.needU32OfField = true)) :
    WorldProvidesFnWellFormed enums world (qualified "obj_to_u32")
      [("x", .enum objQName)]
      (qualifyExprF F objToU32Fn.body) := by
  have hcond : (bps.stFinal.needObjToU32 ||
      (bps.stFinal.base.demand.needDataCoerce && bps.stFinal.needBigNat &&
       bps.stFinal.base.demand.needU32OfField)) = true := by
    rcases h with h1 | ⟨h1, h2, h3⟩ <;> simp [*]
  have hmem : objToU32Fn ∈ objUnboxHelpersOf bps.stFinal := by
    unfold objUnboxHelpersOf
    simp only [hcond, ↓reduceIte, List.mem_append, List.mem_cons]
    tauto
  simpa [objToU32Fn, bigTyToCore_objTy] using
    bps.providesObjHelper fw objToU32Fn hmem

theorem BigFwdProgramState.providesObjToU64 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (h : bps.stFinal.needObjToU64 = true ∨
         (bps.stFinal.base.demand.needDataCoerce = true ∧ bps.stFinal.needBigNat = true)) :
    WorldProvidesFnWellFormed enums world (qualified "obj_to_u64")
      [("x", .enum objQName)]
      (qualifyExprF F objToU64Fn.body) := by
  have hcond : (bps.stFinal.needObjToU64 ||
      (bps.stFinal.base.demand.needDataCoerce && bps.stFinal.needBigNat)) = true := by
    rcases h with h1 | ⟨h1, h2⟩ <;> simp [*]
  have hmem : objToU64Fn ∈ objUnboxHelpersOf bps.stFinal := by
    unfold objUnboxHelpersOf
    simp only [hcond, ↓reduceIte, List.mem_append, List.mem_cons]
    tauto
  simpa [objToU64Fn, bigTyToCore_objTy] using
    bps.providesObjHelper fw objToU64Fn hmem

theorem BigFwdProgramState.providesBigDataToObj {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    {d : Nat} {D : DataDecl CtorKey}
    (hdc : bps.stFinal.base.demand.needDataCoerce = true)
    (hD : cert.data? d = some D)
    (hval : (bigFast P cert).validDataArr.getD d false = true) :
    let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
    WorldProvidesFnWellFormed enums world (qualified (dataToObjFnName d))
      [("x", bigRepCoreTy (bigFast P cert) (.base (.data d)))]
      (qualifyExprF F (bigDataToObjFn cx bps.stFinal.needBigNat d D).body) := by
  let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  have hmem : bigDataToObjFn cx bps.stFinal.needBigNat d D ∈
      bigDemandedDataCoerceFns cx bps.stFinal.needBigNat bps.stFinal.base.demand := by
    unfold bigDemandedDataCoerceFns
    simp only [hdc, ↓reduceIte, List.mem_flatten, List.mem_filterMap]
    refine ⟨[bigDataToObjFn cx bps.stFinal.needBigNat d D, bigObjToDataFn cx bps.stFinal.needBigNat d D], ?_, List.mem_cons_self⟩
    refine ⟨(D, d), ?_, ?_⟩
    · have hget : cert.datas.zipIdx[d]? = some (D, d) := by
        rw [List.getElem?_zipIdx]
        have h' : cert.datas[d]? = some D := by simpa [ShapeCert.data?] using hD
        simp [h']
      exact List.mem_of_getElem? hget
    · simp [cx, hval]
  have hIn : bigDataToObjFn cx bps.stFinal.needBigNat d D ∈ lp.program.functions := by
    rw [bps.hFuncs]
    exact List.mem_append_right _ (List.mem_append_right _ hmem)
  have hwf := fw.providesFn _ hIn
  simpa [bigDataToObjFn, bigTyToCore_cxAiurTy cx (.base (.data d))] using hwf

theorem BigFwdProgramState.providesBigObjToData {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    {d : Nat} {D : DataDecl CtorKey}
    (hdc : bps.stFinal.base.demand.needDataCoerce = true)
    (hD : cert.data? d = some D)
    (hval : (bigFast P cert).validDataArr.getD d false = true) :
    let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
    WorldProvidesFnWellFormed enums world (qualified (objToDataFnName d))
      [("x", .enum objQName)]
      (qualifyExprF F (bigObjToDataFn cx bps.stFinal.needBigNat d D).body) := by
  let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  have hmem : bigObjToDataFn cx bps.stFinal.needBigNat d D ∈
      bigDemandedDataCoerceFns cx bps.stFinal.needBigNat bps.stFinal.base.demand := by
    unfold bigDemandedDataCoerceFns
    simp only [hdc, ↓reduceIte, List.mem_flatten, List.mem_filterMap]
    refine ⟨[bigDataToObjFn cx bps.stFinal.needBigNat d D, bigObjToDataFn cx bps.stFinal.needBigNat d D], ?_,
      List.mem_cons_of_mem _ List.mem_cons_self⟩
    refine ⟨(D, d), ?_, ?_⟩
    · have hget : cert.datas.zipIdx[d]? = some (D, d) := by
        rw [List.getElem?_zipIdx]
        have h' : cert.datas[d]? = some D := by simpa [ShapeCert.data?] using hD
        simp [h']
      exact List.mem_of_getElem? hget
    · simp [cx, hval]
  have hIn : bigObjToDataFn cx bps.stFinal.needBigNat d D ∈ lp.program.functions := by
    rw [bps.hFuncs]
    exact List.mem_append_right _ (List.mem_append_right _ hmem)
  have hwf := fw.providesFn _ hIn
  simpa [bigObjToDataFn, bigTyToCore_objTy] using hwf

/-- Empty-plan projection: when `lowerProgramWithBigNat` takes the empty-plan fast path,
a `BigNatForwardWorld` projects directly to `TypedForward.TypedForwardWorld` (assuming
`fastRepEnvOk` + `fastPtrMatch` so `bigRepCoreTy` matches `repCoreTy` on `D<d>` fields,
and no `Lists::List` parameters occur on the empty-plan fast path). -/
theorem BigNatForwardWorld.toTypedForwardWorld {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (hstd : lowerProgramWithBigNat P cert sched = .ok (lp, plan))
    (hEmpty : plan.isEmpty = true)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hpm : fastPtrMatch P cert (scanFeatures P) plan (bigFast P cert) = true)
    (htyEq : ∀ g ∈ lp.program.functions,
      (g.params.map fun (nm, ty) => (nm, bigTyToCore ty)) =
      (g.params.map fun (nm, ty) => (nm, tyToCore ty))) :
    TypedForwardWorld P cert sched lp enums world where
  lowered := BigNatProof.lowerProgramWithBigNat_lowered_of_planEmpty hstd hEmpty
  enumsOk := by
    refine ⟨fw.enumsOk.enumOk, ?_, fw.enumsOk.bytesOk, ?_⟩
    · intro did D k fl idx entry hdata hct atIdx keyEq flLen
      obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
      obtain ⟨decl, ctor, hdecl, hcf, hfields⟩ :=
        fw.enumsOk.dataOk did ci D k fl idx entry hdata hci atIdx keyEq flLen
      refine ⟨decl, ctor, hdecl, hcf, ?_⟩
      rw [hfields]
      have hzip : fl.zipIdx.map (fun (sh, fi) =>
          let fr := bigDataFieldRep plan (bigFast P cert) did ci fi sh
          if bigDataFieldNeedsPtr (bigFast P cert) did fr then .ptr (bigRepCoreTy (bigFast P cert) fr)
          else bigRepCoreTy (bigFast P cert) fr) =
        fl.map (fun sh =>
          let fr := repOf P cert (scanFeatures P) sh
          if dataFieldNeedsPtr P cert (scanFeatures P) did fr then .ptr (repCoreTy P cert (scanFeatures P) fr)
          else repCoreTy P cert (scanFeatures P) fr) := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
        have hiFl : i < fl.length := by simpa using hi2
        have hfi : fl[i]? = some (fl[i]'hiFl) := List.getElem?_eq_getElem hiFl
        have hshMem : (fl[i]'hiFl) ∈ fl := List.getElem_mem hiFl
        have hrep := ((fastRepEnvOk_dataField hfok hdata hct).2 (fl[i]'hiFl) hshMem).1
        obtain ⟨hnotBig, hneeds⟩ := fastPtrMatch_dataField hpm hdata hci hfi
        have hbr : bigDataFieldRep plan (bigFast P cert) did ci i (fl[i]'hiFl) =
            .base (repOf P cert (scanFeatures P) (fl[i]'hiFl)) := by
          unfold bigDataFieldRep; rw [hrep]
          cases repOf P cert (scanFeatures P) (fl[i]'hiFl) <;> simp [hnotBig]
        have hnpEq : bigDataFieldNeedsPtr (bigFast P cert) did
            (bigDataFieldRep plan (bigFast P cert) did ci i (fl[i]'hiFl)) =
            dataFieldNeedsPtr P cert (scanFeatures P) did (repOf P cert (scanFeatures P) (fl[i]'hiFl)) := by
          rw [hbr]
          change (bigFast P cert).dataFieldNeedsPtr did (repOf P cert (scanFeatures P) (fl[i]'hiFl)) = _
          simpa [hrep] using hneeds
        have hcoreEq : bigRepCoreTy (bigFast P cert) (.base (repOf P cert (scanFeatures P) (fl[i]'hiFl))) =
            repCoreTy P cert (scanFeatures P) (repOf P cert (scanFeatures P) (fl[i]'hiFl)) := by
          cases hr : repOf P cert (scanFeatures P) (fl[i]'hiFl) with
          | data d' =>
            have hvd : validData P cert d' = true := TypedForward.repOf_eq_data_valid_fwd hr
            cases hD'eq : cert.data? d' with
            | none => simp [validData, hD'eq] at hvd
            | some D' =>
              have hpEq := fastPtrMatch_isPtrData hpm hD'eq
              simp [bigRepCoreTy, repCoreTy, hpEq]
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
            simp [bigRepCoreTy, repCoreTy]
        rw [hnpEq, hbr, hcoreEq]
      exact hzip
    · intro hobj
      obtain ⟨decl, cN, cE, cS, hdecl, hN, hNF, hE, hEF, hS, hSF, _, hCs⟩ := fw.enumsOk.objOk hobj
      exact ⟨decl, cN, cE, cS, hdecl, hN, hNF, hE, hEF, hS, hSF, hCs⟩
  hints := fw.hints
  byteCheck := fw.byteCheck
  u8u64 := fw.u8u64
  providesFn := fun g hg => by
    rw [← htyEq g hg]
    exact fw.providesFn g hg

/-- Zero-vacuity lift: any `TypedForwardWorld` on an empty `BigNatPlan` yields a
`BigNatForwardWorld` (discharging `BigNatForwardWorld` directly on real Goldilocks witnesses!). -/
theorem BigNatForwardWorld.ofTypedForwardWorld {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hstd : lowerProgramWithBigNat P cert sched = .ok (lp, .empty))
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hpm : fastPtrMatch P cert (scanFeatures P) .empty (bigFast P cert) = true)
    (hnoBN : lpHasObjBN lp = false)
    (hu32 : (lp.demand.needU32OfField = true ∨ (bigFast P cert).datasHasW32 = true ∨
      lp.tier = .u32 ∨ lp.tier = .u64) → U32CoreFwdContracts world)
    (hkp : lp.tier = .u64 → KernelPrimFwdContracts world)
    (htyEq : ∀ g ∈ lp.program.functions,
      (g.params.map fun (nm, ty) => (nm, bigTyToCore ty)) =
      (g.params.map fun (nm, ty) => (nm, tyToCore ty))) :
    BigNatForwardWorld P cert sched lp .empty enums world where
  lowered := .standard hstd
  enumsOk := by
    rw [hnoBN]
    refine ⟨fw.enumsOk.enumOk, ?_, fw.enumsOk.bytesOk, ?_⟩
    · intro did ci D k fl idx entry hdata hci atIdx keyEq flLen
      have hct : (k, fl) ∈ D.ctors := List.mem_of_getElem? hci
      obtain ⟨decl, ctor, hdecl, hcf, hfields⟩ :=
        fw.enumsOk.dataOk did D k fl idx entry hdata hct atIdx keyEq flLen
      refine ⟨decl, ctor, hdecl, hcf, ?_⟩
      rw [hfields]
      symm
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      have hiFl : i < fl.length := by simpa using hi2
      have hfi : fl[i]? = some (fl[i]'hiFl) := List.getElem?_eq_getElem hiFl
      have hshMem : (fl[i]'hiFl) ∈ fl := List.getElem_mem hiFl
      have hrep := ((fastRepEnvOk_dataField hfok hdata hct).2 (fl[i]'hiFl) hshMem).1
      obtain ⟨hnotBig, hneeds⟩ := fastPtrMatch_dataField hpm hdata hci hfi
      have hbr : bigDataFieldRep .empty (bigFast P cert) did ci i (fl[i]'hiFl) =
          .base (repOf P cert (scanFeatures P) (fl[i]'hiFl)) := by
        unfold bigDataFieldRep; rw [hrep]
        cases repOf P cert (scanFeatures P) (fl[i]'hiFl) <;> simp [hnotBig]
      have hnpEq : bigDataFieldNeedsPtr (bigFast P cert) did
          (bigDataFieldRep .empty (bigFast P cert) did ci i (fl[i]'hiFl)) =
          dataFieldNeedsPtr P cert (scanFeatures P) did (repOf P cert (scanFeatures P) (fl[i]'hiFl)) := by
        rw [hbr]
        change (bigFast P cert).dataFieldNeedsPtr did (repOf P cert (scanFeatures P) (fl[i]'hiFl)) = _
        simpa [hrep] using hneeds
      have hcoreEq : bigRepCoreTy (bigFast P cert) (.base (repOf P cert (scanFeatures P) (fl[i]'hiFl))) =
          repCoreTy P cert (scanFeatures P) (repOf P cert (scanFeatures P) (fl[i]'hiFl)) := by
        cases hr : repOf P cert (scanFeatures P) (fl[i]'hiFl) with
        | data d' =>
          have hvd : validData P cert d' = true := TypedForward.repOf_eq_data_valid_fwd hr
          cases hD'eq : cert.data? d' with
          | none => simp [validData, hD'eq] at hvd
          | some D' =>
            have hpEq := fastPtrMatch_isPtrData hpm hD'eq
            simp [bigRepCoreTy, repCoreTy, hpEq]
        | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
          simp [bigRepCoreTy, repCoreTy]
      rw [hnpEq, hbr, hcoreEq]
    · intro hobj
      obtain ⟨decl, cN, cE, cS, hdecl, hN, hNF, hE, hEF, hS, hSF, hCs⟩ := fw.enumsOk.objOk hobj
      exact ⟨decl, cN, cE, cS, hdecl, hN, hNF, hE, hEF, hS, hSF,
        fun hF => Bool.noConfusion hF, hCs⟩
  hints := fw.hints
  byteCheck := fw.byteCheck
  u8u64 := fw.u8u64
  u32Core := hu32
  kprim := fun h => by
    rcases h with hne | hbn | ht64
    · simp [BigNatPlan.empty, BigNatPlan.isEmpty] at hne
    · rw [hnoBN] at hbn; cases hbn
    · exact hkp ht64
  providesFn := fun g hg => by
    rw [htyEq g hg]
    exact fw.providesFn g hg

end ForwardWorldDef

/-! ## Section 3: Constructive Forward Simulation of `Obj::BN`, Limb Literals & Data Coercions -/

section BigHelpersFwd

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Pattern-Matching & Qualification Helpers -/

omit [Field F] [DecidableEq F] in
private theorem matchListWith_map_eq {α β : Type} {f : α → β} {m : β → SourceValue F → Except EvalError (Option (Environment F Nat))}
    {xs : List α} {vs : List (SourceValue F)} :
    matchListWith (fun x v => m (f x) v) xs vs = matchListWith m (xs.map f) vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> rfl
  | cons x xt ih =>
    cases vs with
    | nil => rfl
    | cons v vt =>
      simp only [List.map_cons, matchListWith, bind, Except.bind]
      cases m (f x) v with
      | error _ => rfl
      | ok o => cases o with | none => rfl | some _ => rw [ih]

omit [Field F] in
private theorem matchListWith_attach_eq {world : World F} {h : Heap F} :
    ∀ (pats : List (Aiur.Generic.Pattern F)) (vals : List (SourceValue F)),
      matchListWith (fun (p : { p // p ∈ pats }) v =>
          matchPatternWith world.constant world.constDepth [] h p.val v)
        pats.attach vals =
      matchListWith (World.matchPattern world [] h) pats vals
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, v :: vs => by
    simp only [List.attach_cons, matchListWith, World.matchPattern, bind, Except.bind]
    cases matchPatternWith world.constant world.constDepth [] h p v with
    | error _ => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some _ =>
        rw [matchListWith_map_eq]
        have hsub : List.map Subtype.val (List.map (fun x : { x // x ∈ ps } => (⟨x.val, List.mem_cons_of_mem p x.property⟩ : { x // x ∈ p :: ps })) ps.attach) = ps := by
          simp [List.map_map, Function.comp_def]
        rw [hsub]

omit [Field F] in
private theorem matchPat_construct_binds {world : World F} {h : Heap F}
    {enumNm ctorNm : String} {vars : List String} {ws : List (SourceValue F)}
    (hlen : vars.length = ws.length) :
    world.matchPattern [] h (.construct (.named enumNm []) ctorNm (vars.map .bind))
      (.construct enumNm ctorNm ws) = .ok (some (vars.zip ws)) := by
  have hlist : ∀ (xs : List String) (ys : List (SourceValue F)), xs.length = ys.length →
      matchListWith (World.matchPattern world [] h) (xs.map Generic.Pattern.bind) ys =
        .ok (some (xs.zip ys)) := by
    intro xs
    induction xs with
    | nil => intro ys hl; cases ys with | nil => rfl | cons _ _ => simp at hl
    | cons x xtl ih =>
      intro ys hl
      cases ys with
      | nil => simp at hl
      | cons y ytl =>
        simp only [List.map_cons, matchListWith, bind, Except.bind, pure, Except.pure]
        have h1 : World.matchPattern world [] h (.bind x) y = .ok (some [(x, y)]) := by
          simp [World.matchPattern, matchPatternWith, pure, Except.pure]
        rw [h1, ih ytl (by simpa using hl)]; rfl
  simp only [World.matchPattern]; rw [matchPatternWith]
  have hcn : constructorName [] (Generic.Ty.named enumNm []) = enumNm := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  simp only [hcn, List.length_map, hlen, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rw [matchListWith_attach_eq]
  exact hlist vars ws hlen

omit [Field F] in
private theorem matchPat_construct_ne {world : World F} {h : Heap F}
    {enumNm c1 c2 : String} {ps : List (Aiur.Generic.Pattern F)} {ws : List (SourceValue F)}
    (hne : c1 ≠ c2) :
    world.matchPattern [] h (.construct (.named enumNm []) c1 ps) (.construct enumNm c2 ws) =
      .ok none := by
  simp only [World.matchPattern]; rw [matchPatternWith]
  have hcn : constructorName [] (Generic.Ty.named enumNm []) = enumNm := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  simp [hcn, hne.symm, pure, Except.pure]

omit [Field F] in
private theorem selectArm_ctor_nodup {world : World F} {h : Heap F}
    {enumNm cTarget : String} {vars : List String} {ws : List (SourceValue F)}
    {bodyT : Aiur.Generic.Expr F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    (hlen : vars.length = ws.length)
    (hmem : (.construct (.named enumNm []) cTarget (vars.map .bind), bodyT) ∈ arms)
    (hbefore : ∀ p b, (p, b) ∈ arms →
      ∃ c vs, p = .construct (.named enumNm []) c (vs.map .bind) ∧
        (c = cTarget → vs = vars ∧ b = bodyT)) :
    SourceSemantics.selectArm world [] h (.construct enumNm cTarget ws) arms =
      .ok (some (vars.zip ws, bodyT)) := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    obtain ⟨c, vs, rfl, hEq⟩ := hbefore p b List.mem_cons_self
    simp only [SourceSemantics.selectArm, bind, Except.bind]
    by_cases hc : c = cTarget
    · subst hc; obtain ⟨rfl, rfl⟩ := hEq rfl
      rw [matchPat_construct_binds hlen]; rfl
    · rw [matchPat_construct_ne hc]
      rcases List.mem_cons.mp hmem with hhd | htl
      · obtain ⟨h1, _⟩ := Prod.mk.inj hhd
        injection h1 with _ h2 _; exact absurd h2.symm hc
      · exact ih htl (fun p' b' hm' => hbefore p' b' (List.mem_cons_of_mem _ hm'))

omit [Field F] in
private theorem matchPat_tuple3 {world : World F} {h : Heap F}
    (x y z : String) (vx vy vz : SourceValue F) :
    world.matchPattern [] h (.tuple [.bind x, .bind y, .bind z]) (.tuple [vx, vy, vz]) =
      .ok (some [(x, vx), (y, vy), (z, vz)]) := by
  simp only [World.matchPattern]; rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, bind, Except.bind,
    pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure, List.cons_append, List.nil_append]

omit [Field F] in
private theorem matchPat_tuple3_bww {world : World F} {h : Heap F}
    (x : String) (vx vy vz : SourceValue F) :
    world.matchPattern [] h (.tuple [.bind x, .wildcard, .wildcard]) (.tuple [vx, vy, vz]) =
      .ok (some [(x, vx)]) := by
  simp only [World.matchPattern]; rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, bind, Except.bind,
    pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure, List.append_nil]

omit [Field F] in
private theorem matchPat_array8 {world : World F} {h : Heap F}
    (n0 n1 n2 n3 n4 n5 n6 n7 : String) (v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F) :
    world.matchPattern [] h
      (.array [.bind n0, .bind n1, .bind n2, .bind n3, .bind n4, .bind n5, .bind n6, .bind n7])
      (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) =
      .ok (some [(n0, v0), (n1, v1), (n2, v2), (n3, v3), (n4, v4), (n5, v5), (n6, v6), (n7, v7)]) := by
  simp only [World.matchPattern]; rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, bind, Except.bind,
    pure, Except.pure]
  repeat (rw [matchPatternWith]; simp only [pure, Except.pure])
  simp only [List.cons_append, List.nil_append]

omit [DecidableEq F] in
private theorem u64WordOfNat_eq_bytes (n : Nat) :
    u64WordOfNat F n =
      .tuple [.field ((n % 256 : Nat) : F), .field (((n / 256) % 256 : Nat) : F),
              .field (((n / 65536) % 256 : Nat) : F), .field (((n / 16777216) % 256 : Nat) : F),
              .field (((n / 4294967296) % 256 : Nat) : F), .field (((n / 1099511627776) % 256 : Nat) : F),
              .field (((n / 281474976710656) % 256 : Nat) : F),
              .field (((n / 72057594037927936) % 256 : Nat) : F)] := by
  simp [u64WordOfNat, byteAt]

/-! ### Constructive Forward Simulation of `u64LitExpr` & `natToKlimbsExpr` -/

/-- Constructive forward simulation of `TypedLower.u64LitExpr n` for any `n < 2^64`. -/
theorem evalExprN_u64LitExpr_fwd {world : World F} (kp : KernelPrimFwdContracts world)
    {locals : Environment F Nat} {h : Heap F} {n : Nat} (hn : n < U64.base) :
    ∃ d, EvalExprN world d [] locals (qualifyExprF F (u64LitExpr n)) h (u64WordOfNat F n) h := by
  have hm : n % (2 ^ 64) = n := Nat.mod_eq_of_lt hn
  obtain ⟨d, hfn⟩ := kp.u64_from_fields_mk (n % 256) ((n / 256) % 256) ((n / 65536) % 256)
    ((n / 16777216) % 256) ((n / 4294967296) % 256) ((n / 1099511627776) % 256)
    ((n / 281474976710656) % 256) ((n / 72057594037927936) % 256) h
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  refine ⟨d + 1, ?_⟩
  rw [u64WordOfNat_eq_bytes]
  simp only [u64LitExpr, hm, callE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
  have hq : qualifyName "UInt64::from_fields" = "UInt64::from_fields" := rfl
  rw [hq]
  exact mkF_call hfn (.cons (.array (.cons .literal (.cons .literal (.cons .literal (.cons .literal
    (.cons .literal (.cons .literal (.cons .literal (.cons .literal .nil))))))))) .nil) (by omega)

/-- Constructive forward simulation of `BigNatLower.limbsToKlimbsExpr ls` for any `ls : List UInt64`. -/
theorem evalExprN_limbsToKlimbsExpr_fwd {world : World F} (kp : KernelPrimFwdContracts world)
    {locals : Environment F Nat} :
    ∀ (ls : List UInt64) (h : Heap F),
      ∃ d p h', Heap.Extends h h' ∧
        EvalExprN world d [] locals (qualifyExprF F (limbsToKlimbsExpr ls)) h p h' ∧
        LRep h' ls p
  | [], h => by
    obtain ⟨d, p, h', ext, hfn, hrep⟩ := kp.klimbs_nil_mk h
    refine ⟨d + 1, p, h', ext, ?_, hrep⟩
    simp only [limbsToKlimbsExpr, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
    have hq : qualifyName "KernelPrim::klimbs_nil" = "KernelPrim::klimbs_nil" := rfl
    rw [hq]
    exact mkF_call hfn .nil (by omega)
  | w :: rest, h => by
    obtain ⟨dW, evW⟩ := evalExprN_u64LitExpr_fwd kp (locals := locals) (h := h) (u64_toNat_lt_base w)
    obtain ⟨dR, pR, h1, ext1, evR, hrepR⟩ := evalExprN_limbsToKlimbsExpr_fwd kp rest h
    have hU64 : isU64Val w.toNat (u64WordOfNat F w.toNat) := isU64Val_u64WordOfNat (u64_toNat_lt_base w)
    have hRepW : RepU64 h1 w (u64WordOfNat F w.toNat) := (repU64_iff_isU64Val h1 w _).mpr hU64
    obtain ⟨dC, pC, h2, ext2, hfnC, hrepC⟩ := kp.klimbs_cons_mk w rest _ pR h1 hRepW hrepR
    let d := max (max dW dR) (dC + 1)
    refine ⟨d, pC, h2, ext1.trans ext2, ?_, hrepC⟩
    simp only [limbsToKlimbsExpr, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
    have hq : qualifyName "KernelPrim::klimbs_cons" = "KernelPrim::klimbs_cons" := rfl
    rw [hq]
    exact mkF_call hfnC
      (.cons (evW.mono (by omega)) (.cons (evR.mono (by omega)) .nil)) (by omega)

/-- Constructive forward simulation of `BigNatLower.natToKlimbsExpr n` for ANY `n : Nat`
(arbitrary precision, zero 56-bit cap!). -/
theorem evalExprN_natToKlimbsExpr_fwd {world : World F} (kp : KernelPrimFwdContracts world)
    {locals : Environment F Nat} (n : Nat) (h : Heap F) :
    ∃ d p h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F (natToKlimbsExpr n)) h p h' ∧
      RepLimbsC h' n p := by
  obtain ⟨d, p, h', ext, ev, hrep⟩ := evalExprN_limbsToKlimbsExpr_fwd kp (locals := locals) (natToLimbs n) h
  have heq : natToLimbs n = KernelPrimSpec.natToLimbs n := BigNatProof.natToLimbs_eq n
  refine ⟨d, p, h', ext, ev, natToLimbs n, hrep, ?_, ?_⟩
  · rw [heq]; exact limbsVal_natToLimbs n
  · rw [heq]; exact canonLimbs_natToLimbs n

/-! ### Constructive Forward Simulation of `u32_of_field` & `Obj::BN` Boxing/Unboxing Helpers -/

/-- Constructive forward simulation of `Prog::u32_of_field(n)` for any `n < 2^32`. -/
theorem evalFnN_u32OfField_fwd {world : World F}
    (hh : HintTypesOk world) (hu32 : U32CoreFwdContracts world)
    (hp : WorldProvidesFnTyped world (qualified "u32_of_field") [("x", .field)]
      (qualifyExprF F u32OfFieldFn.body))
    {n : Nat} (hn : n < U32.base) (h : Heap F) :
    ∃ d w, isU32Val n w ∧
      EvalFnN world d (qualified "u32_of_field") [.field (n : F)] h w h := by
  let b0 := byteAt n 0; let b1 := byteAt n 1; let b2 := byteAt n 2; let b3 := byteAt n 3
  let w : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
  let z4 : SourceValue F := .tuple [.field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F)]
  have hw : isU32Val n w := by
    refine ⟨b0, b1, b2, b3, byteAt_lt n 0, byteAt_lt n 1, byteAt_lt n 2, byteAt_lt n 3, ?_, rfl⟩
    unfold b0 b1 b2 b3 byteAt U32.pack U32.base at *; omega
  have hz4 : isU32Val 0 z4 :=
    ⟨0, 0, 0, 0, by omega, by omega, by omega, by omega, by simp [U32.pack], by simp [z4]⟩
  obtain ⟨dFFlo, hFFlo⟩ := hu32.from_fields_mk n w h hw
  obtain ⟨dFFhi, hFFhi⟩ := hu32.from_fields_mk 0 z4 h hz4
  obtain ⟨dClo, hClo⟩ := hu32.compact_mk n w h hw
  obtain ⟨dChi, hChi⟩ := hu32.compact_mk 0 z4 h hz4
  obtain ⟨dCFlo, hCFlo⟩ := hu32.compact_field_mk (n : F) h
  obtain ⟨dCFhi, hCFhi⟩ := hu32.compact_field_mk (0 : F) h
  let d := max (max dFFlo dFFhi) (max (max dClo dChi) (max dCFlo dCFhi)) + 2
  have hprep := hp [.field (n : F)] (by simp [Value.type])
  simp only [List.map, List.zip, List.zipWith] at hprep
  refine ⟨d, w, hw, .intro hprep ?_⟩
  let hConst : Aiur.Constant F :=
    .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
            .field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F)]
  have hHintTy : world.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore hConst = true :=
    hh.typed_arr8 _ _ _ _ _ _ _ _
  have hRaw : u32OfFieldFn.body =
      .letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                         .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue (.bind "lo")
          (.call "UInt32::from_fields" (some []) [.array [.var "h0", .var "h1", .var "h2", .var "h3"]])
          (.letValue (.bind "hi")
            (.call "UInt32::from_fields" (some []) [.array [.var "h4", .var "h5", .var "h6", .var "h7"]])
            (.letValue .wildcard
              (.builtin (.assertEq (assertion "u32_of_field: top byte zero")) [.var "h7", .literal (0 : Nat)])
              (.letValue .wildcard
                (.builtin (.assertEq (assertion "u32_of_field: recomposition"))
                  [.binary .add
                    (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "lo"]])
                    (.binary .mul (.literal (2 ^ 32 : Nat))
                      (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "hi"]])),
                   .var "x"])
                (.var "lo"))))) := rfl
  have hBody : qualifyExprF F u32OfFieldFn.body =
      .letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                         .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue (.bind "lo")
          (.call "UInt32::from_fields" (some []) [.array [.var "h0", .var "h1", .var "h2", .var "h3"]])
          (.letValue (.bind "hi")
            (.call "UInt32::from_fields" (some []) [.array [.var "h4", .var "h5", .var "h6", .var "h7"]])
            (.letValue .wildcard
              (.builtin (.assertEq (assertion "u32_of_field: top byte zero")) [.var "h7", .literal ((0 : Nat) : F)])
              (.letValue .wildcard
                (.builtin (.assertEq (assertion "u32_of_field: recomposition"))
                  [.binary .add
                    (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "lo"]])
                    (.binary .mul (.literal ((2 ^ 32 : Nat) : F))
                      (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "hi"]])),
                   .var "x"])
                (.var "lo"))))) := by
    rw [hRaw]
    simp [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, qualifyName, Lower.hasDoubleColon,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
  rw [hBody]
  have evHint : EvalExprN world d [] [("x", .field (n : F))]
      (.hint (.array .field 8) (.var "x") "bytes_le") h
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
               .field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F)]) h := by
    have htv : (hConst.toValue : SourceValue F) =
        .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
                .field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F)] := by
      simp [hConst, Constant.toValue, Value.mapAddress]
    rw [← htv]
    exact EvalExprN.hint (input := .field (n : F)) (.var (by simp)) hHintTy
  refine .letValue evHint
    (matchPat_array8 "h0" "h1" "h2" "h3" "h4" "h5" "h6" "h7" _ _ _ _ _ _ _ _) ?_
  refine mkF_let_bind (mkF_call hFFlo
    (.cons (.array (.cons (.var (by simp)) (.cons (.var (by simp))
      (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))) .nil) (by omega)) ?_
  refine mkF_let_bind (mkF_call hFFhi
    (.cons (.array (.cons (.var (by simp)) (.cons (.var (by simp))
      (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))) .nil) (by omega)) ?_
  have h0cast : ((0 : Nat) : F) = (0 : F) := Nat.cast_zero
  rw [h0cast] at hChi ⊢
  have mkAeq : ∀ {loc : Environment F Nat} {a : Aiur.Assertion} {e1 e2 : Aiur.Generic.Expr F} {x y : F},
      EvalExprN world d [] loc e1 h (.field x) h →
      EvalExprN world d [] loc e2 h (.field y) h → x = y →
      EvalExprN world d [] loc (.builtin (.assertEq a) [e1, e2]) h (.tuple []) h :=
    fun h1 h2 heq => .builtin (.cons h1 (.cons h2 .nil))
      (by subst heq; simp [Builtin.apply, evalAssertEq, Value.pointerFree])
  refine mkF_let_wild (mkAeq (.var (by simp)) .literal rfl) ?_
  have hRecomp : (n : F) + ((2 ^ 32 : Nat) : F) * (0 : F) = (n : F) := by simp
  refine mkF_let_wild (mkAeq
    (by
      rw [← hRecomp]
      exact mkF_add
        (mkF_call hCFlo (.cons (mkF_call hClo (.cons (.var (by simp)) .nil) (by omega)) .nil) (by omega))
        (mkF_mul .literal
          (mkF_call hCFhi (.cons (mkF_call hChi (.cons (.var (by simp)) .nil) (by omega)) .nil) (by omega))))
    (.var (by simp)) rfl) ?_
  exact .var (by simp)

/-- Constructive forward simulation of `Prog::klimbs_single_to_obj(lo, p)`. -/
theorem evalFnN_klimbsSingleToObj_fwd (fc : FieldCompatible64 F) {P : Program}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (hu64 : U8U64FwdContracts world)
    (hp : WorldProvidesFnWellFormed enums world (qualified "klimbs_single_to_obj")
      [("lo", u64CoreTy), ("p", limbsCoreTy)]
      (qualifyExprF F klimbsSingleToObjFn.body))
    {n : Nat} {wlo p : SourceValue F} {h : Heap F}
    (hlo : isU64Val n wlo) (hlim : RepLimbs h n p) :
    ∃ d r, EvalFnN world d (qualified "klimbs_single_to_obj") [wlo, p] h r h ∧
      BVR P objQName bytesQName h (.lit (.nat n)) r := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, hpack, rfl⟩ := hlo
  have hty : [Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
      .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)], p].map Value.type =
      [u64CoreTy, limbsCoreTy] := by
    simp [Value.type, u64CoreTy, repLimbs_type_eq hlim]
  have hwf : ([Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
      .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)], p].map
      (Generic.wellFormed enums)).all id = true := by
    simp [Generic.wellFormed, repLimbs_wellFormed hlim]
  let tup : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
      .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)]
  have hprep := hp [tup, p] hty hwf
  simp only [List.map, List.zip, List.zipWith] at hprep
  have hBody : qualifyExprF F klimbsSingleToObjFn.body =
      .matchValue (.call "UInt8::to_field" (some []) [.index (.var "lo") 7])
        [(.literal (0 : F), .construct objQName (some []) "N" [.call "UInt64::to_field" (some []) [.var "lo"]]),
         (.wildcard, .construct objQName (some []) "BN" [.var "p"])] := by
    simp [klimbsSingleToObjFn, matchE, natE, mk, callE, vE, qualifyExprF, qualifyExpr,
      qualifyPat, qualifyName, Lower.hasDoubleColon, objName, objQName, qualified, moduleName,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
  have hloVar : EvalExprN world 2 [] [("lo", tup), ("p", p)] (.var "lo") h tup h := .var (by simp)
  by_cases hb7 : b7 = 0
  · have hnSmall : n < natLimit := by
      subst hpack; subst hb7; unfold U64.pack natLimit; omega
    have hlo' : isU64Val n tup :=
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, hpack, rfl⟩
    refine ⟨2, .construct objQName "N" [.field (n : F)], .intro hprep ?_, .nat hnSmall⟩
    rw [hBody]
    refine mkF_match_lit_hit (c := (0 : F))
      (by
        have heq0 : (b7 : F) = (0 : F) := by simp [hb7]
        rw [← heq0]
        exact mkF_call (hu64.u8_to_field_mk b7 h)
          (.cons (.index hloVar (by simp [tup, projectValue])) .nil) (by omega)) ?_
    simpa [instanceName, Instance.symbol] using
      (EvalExprN.construct (world := world) (d := 2) (types := [])
        (locals := [("lo", tup), ("p", p)]) (name := objQName) (typeArgs := some []) (ctor := "N")
        (.cons (mkF_call (hu64.u64_to_field_mk n tup h hlo' hnSmall) (.cons hloVar .nil) (by omega)) .nil))
  · have hneF : (b7 : F) ≠ (0 : F) := by
      intro heq
      have h0eq : b7 = 0 := fc.natCast_inj56 (lt_trans h7 (by unfold natLimit; omega)) (by unfold natLimit; omega) (by simpa using heq)
      exact hb7 h0eq
    refine ⟨2, .construct objQName "BN" [p], .intro hprep ?_, .natBig hlim⟩
    rw [hBody]
    refine mkF_match_lit_miss (c := (0 : F)) hneF
      (mkF_call (hu64.u8_to_field_mk b7 h)
        (.cons (.index hloVar (by simp [tup, projectValue])) .nil) (by omega)) ?_
    simpa [instanceName, Instance.symbol] using
      (EvalExprN.construct (world := world) (d := 2) (types := [])
        (locals := [("lo", tup), ("p", p)]) (name := objQName) (typeArgs := some []) (ctor := "BN")
        (.cons (.var (by simp)) .nil))

/-- Constructive forward simulation of `Prog::klimbs_to_obj(p)` for ANY `RepLimbs h n p`
(zero 56-bit cap!). -/
theorem evalFnN_klimbsToObj_fwd (fc : FieldCompatible64 F) {P : Program}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (hu64 : U8U64FwdContracts world) (kp : KernelPrimFwdContracts world)
    (hpSingle : WorldProvidesFnWellFormed enums world (qualified "klimbs_single_to_obj")
      [("lo", u64CoreTy), ("p", limbsCoreTy)]
      (qualifyExprF F klimbsSingleToObjFn.body))
    (hp : WorldProvidesFnWellFormed enums world (qualified "klimbs_to_obj")
      [("p", limbsCoreTy)]
      (qualifyExprF F klimbsToObjFn.body))
    {n : Nat} {p : SourceValue F} {h : Heap F}
    (hlim : RepLimbs h n p) :
    ∃ d r h', Heap.Extends h h' ∧
      EvalFnN world d (qualified "klimbs_to_obj") [p] h r h' ∧
      BVR P objQName bytesQName h' (.lit (.nat n)) r := by
  obtain ⟨ls, hls, hval⟩ := hlim
  have hprep := hp [p] (by simp [lrep_type_eq hls])
    (by simp [lrep_wellFormed hls])
  simp only [List.map, List.zip, List.zipWith] at hprep
  obtain ⟨d0, r0, h1, ext1, hfn0, hst0⟩ := kp.klimbs_step_mk ls p h hls
  have hBody : qualifyExprF F klimbsToObjFn.body =
      .letValue (.tuple [.bind "t0", .bind "lo", .bind "rest"])
        (.call "KernelPrim::klimbs_step" (some []) [.var "p"])
        (.matchValue (.var "t0")
          [(.literal (0 : F), .construct objQName (some []) "N" [.literal (0 : F)]),
           (.wildcard,
             .letValue (.tuple [.bind "t1", .wildcard, .wildcard])
               (.call "KernelPrim::klimbs_step" (some []) [.var "rest"])
               (.matchValue (.var "t1")
                 [(.literal (0 : F), .call (qualified "klimbs_single_to_obj") (some []) [.var "lo", .var "p"]),
                  (.wildcard, .construct objQName (some []) "BN" [.var "p"])]))]) := by
    simp [klimbsToObjFn, matchE, natE, mk, callE, vE, litE, qualifyExprF, qualifyExpr,
      qualifyPat, qualifyName, Lower.hasDoubleColon, objName, objQName, qualified, moduleName,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
  rcases hst0 with ⟨rfl, wz, _, rfl⟩ | ⟨l, rest, vl, vr, rfl, hU64l, hRest, rfl⟩
  · have hn0 : n = 0 := by rw [← hval, limbsVal_nil]
    subst hn0
    refine ⟨d0 + 1, .construct objQName "N" [.field ((0 : Nat) : F)], h1, ext1, .intro hprep ?_,
      .nat (n := 0) (by unfold natLimit; omega)⟩
    rw [hBody]
    refine .letValue (mkF_call hfn0 (.cons (.var (by simp)) .nil) (by omega))
      (matchPat_tuple3 "t0" "lo" "rest" _ _ _) ?_
    refine mkF_match_lit_hit (c := (0 : F)) (.var (by simp)) ?_
    simpa [instanceName, Instance.symbol] using
      (EvalExprN.construct (world := world) (d := d0 + 1) (types := [])
        (locals := [("t0", .field 0), ("lo", wz), ("rest", p), ("p", p)])
        (name := objQName) (typeArgs := some []) (ctor := "N") (.cons .literal .nil))
  · obtain ⟨d1, r1, h2, ext2, hfn1, hst1⟩ := kp.klimbs_step_mk rest vr h1 hRest
    rcases hst1 with ⟨rfl, wz1, _, rfl⟩ | ⟨l2, rest2, vl2, vr2, rfl, _, _, rfl⟩
    · have hnEq : n = l.toNat := by rw [← hval, limbsVal_cons, limbsVal_nil]; omega
      have hlo : isU64Val n vl := hnEq ▸ (repU64_iff_isU64Val h2 l vl).mp (repU64_heapMono₂ ext2 hU64l)
      have hlim2 : RepLimbs h2 n p := ⟨[l], lrep_mono (ext1.trans ext2) hls, hval⟩
      obtain ⟨dS, rS, hfnS, hbvrS⟩ := evalFnN_klimbsSingleToObj_fwd fc hu64 hpSingle hlo hlim2
      let d := max (max d0 d1) dS + 1
      refine ⟨d, rS, h2, ext1.trans ext2, .intro hprep ?_, hbvrS⟩
      rw [hBody]
      refine .letValue (mkF_call hfn0 (.cons (.var (by simp)) .nil) (by omega))
        (matchPat_tuple3 "t0" "lo" "rest" _ _ _) ?_
      refine mkF_match_lit_miss (x := (1 : F)) (c := (0 : F)) one_ne_zero (.var (by simp)) ?_
      refine .letValue (mkF_call hfn1 (.cons (.var (by simp)) .nil) (by omega))
        (matchPat_tuple3_bww "t1" _ _ _) ?_
      refine mkF_match_lit_hit (c := (0 : F)) (.var (by simp)) ?_
      exact mkF_call hfnS (.cons (.var (by simp)) (.cons (.var (by simp)) .nil)) (by omega)
    · have hlim2 : RepLimbs h2 n p := ⟨l :: l2 :: rest2, lrep_mono (ext1.trans ext2) hls, hval⟩
      let d := max d0 d1 + 1
      refine ⟨d, .construct objQName "BN" [p], h2, ext1.trans ext2, .intro hprep ?_, .natBig hlim2⟩
      rw [hBody]
      refine .letValue (mkF_call hfn0 (.cons (.var (by simp)) .nil) (by omega))
        (matchPat_tuple3 "t0" "lo" "rest" _ _ _) ?_
      refine mkF_match_lit_miss (x := (1 : F)) (c := (0 : F)) one_ne_zero (.var (by simp)) ?_
      refine .letValue (mkF_call hfn1 (.cons (.var (by simp)) .nil) (by omega))
        (matchPat_tuple3_bww "t1" _ _ _) ?_
      refine mkF_match_lit_miss (x := (1 : F)) (c := (0 : F)) one_ne_zero (.var (by simp)) ?_
      simpa [instanceName, Instance.symbol] using
        (EvalExprN.construct (world := world) (d := d) (types := [])
          (locals := [("t1", .field 1), ("t0", .field 1), ("lo", vl), ("rest", vr), ("p", p)])
          (name := objQName) (typeArgs := some []) (ctor := "BN") (.cons (.var (by simp)) .nil))

/-- Constructive forward simulation of `Prog::u64_to_obj(u)` for ANY `isU64Val n w`
(automatically emits `Obj::N` when `n < 2^56` and `Obj::BN` when `2^56 ≤ n < 2^64`). -/
theorem evalFnN_u64ToObj_fwd (fc : FieldCompatible64 F) {P : Program}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (hu64 : U8U64FwdContracts world) (kp : KernelPrimFwdContracts world)
    (hp : WorldProvidesFnWellFormed enums world (qualified "u64_to_obj")
      [("u", u64CoreTy)]
      (qualifyExprF F u64ToObjFn.body))
    {n : Nat} {w : SourceValue F} {h : Heap F}
    (hw : isU64Val n w) :
    ∃ d r h', Heap.Extends h h' ∧
      EvalFnN world d (qualified "u64_to_obj") [w] h r h' ∧
      BVR P objQName bytesQName h' (.lit (.nat n)) r := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, hpack, rfl⟩ := hw
  let tup : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
      .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)]
  have hw' : isU64Val n tup :=
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, hpack, rfl⟩
  have hprep := hp [tup] (by simp [tup, Value.type, u64CoreTy]) (by simp [tup, Generic.wellFormed])
  simp only [List.map, List.zip, List.zipWith] at hprep
  have hBody : qualifyExprF F u64ToObjFn.body =
      .matchValue (.call "UInt8::to_field" (some []) [.index (.var "u") 7])
        [(.literal (0 : F), .construct objQName (some []) "N" [.call "UInt64::to_field" (some []) [.var "u"]]),
         (.wildcard, .construct objQName (some []) "BN" [.call "KernelPrim::klimbs_of_u64" (some []) [.var "u"]])] := by
    simp [u64ToObjFn, matchE, natE, mk, callE, vE, qualifyExprF, qualifyExpr,
      qualifyPat, qualifyName, Lower.hasDoubleColon, objName, objQName, qualified, moduleName,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
  by_cases hb7 : b7 = 0
  · have hnSmall : n < natLimit := by
      subst hpack; subst hb7; unfold U64.pack natLimit; omega
    have huVar : EvalExprN world 2 [] [("u", tup)] (.var "u") h tup h := .var (by simp)
    refine ⟨2, .construct objQName "N" [.field (n : F)], h, Heap.Extends.refl h, .intro hprep ?_, .nat hnSmall⟩
    rw [hBody]
    refine mkF_match_lit_hit (c := (0 : F))
      (by
        have heq0 : (b7 : F) = (0 : F) := by simp [hb7]
        rw [← heq0]
        exact mkF_call (hu64.u8_to_field_mk b7 h)
          (.cons (.index huVar (by simp [tup, projectValue])) .nil) (by omega)) ?_
    simpa [instanceName, Instance.symbol] using
      (EvalExprN.construct (world := world) (d := 2) (types := [])
        (locals := [("u", tup)]) (name := objQName) (typeArgs := some []) (ctor := "N")
        (.cons (mkF_call (hu64.u64_to_field_mk n tup h hw' hnSmall) (.cons huVar .nil) (by omega)) .nil))
  · have hneF : (b7 : F) ≠ (0 : F) := by
      intro heq
      have h0eq : b7 = 0 := fc.natCast_inj56 (lt_trans h7 (by unfold natLimit; omega)) (by unfold natLimit; omega) (by simpa using heq)
      exact hb7 h0eq
    obtain ⟨dK, pK, h', ext', hfnK, hrepK⟩ := kp.klimbs_of_u64_mk n tup h hw'
    let d := max dK 1 + 1
    have huVar : EvalExprN world d [] [("u", tup)] (.var "u") h tup h := .var (by simp)
    refine ⟨d, .construct objQName "BN" [pK], h', ext', .intro hprep ?_, .natBig hrepK.toRepLimbs⟩
    rw [hBody]
    refine mkF_match_lit_miss (c := (0 : F)) hneF
      (mkF_call (hu64.u8_to_field_mk b7 h)
        (.cons (.index huVar (by simp [tup, projectValue])) .nil) (by omega)) ?_
    simpa [instanceName, Instance.symbol] using
      (EvalExprN.construct (world := world) (d := d) (types := [])
        (locals := [("u", tup)]) (name := objQName) (typeArgs := some []) (ctor := "BN")
        (.cons (mkF_call hfnK (.cons huVar .nil) (by omega)) .nil))

/-- Constructive forward simulation of `Prog::obj_to_klimbs(x)` on ANY `BVR` `Nat`
(both `Obj::N` and `Obj::BN`). -/
theorem evalFnN_objToKlimbs_fwd {P : Program}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (kp : KernelPrimFwdContracts world)
    (hp : WorldProvidesFnWellFormed enums world (qualified "obj_to_klimbs")
      [("x", .enum objQName)]
      (qualifyExprF F objToKlimbsFn.body))
    {n : Nat} {w : SourceValue F} {h : Heap F}
    (hwf : Generic.wellFormed enums w = true)
    (hbvr : BVR P objQName bytesQName h (.lit (.nat n)) w) :
    ∃ d p h', Heap.Extends h h' ∧
      EvalFnN world d (qualified "obj_to_klimbs") [w] h p h' ∧
      RepLimbs h' n p := by
  have hprep := hp [w] (by simp [hbvr.type_eq]) (by simp [hwf])
  simp only [List.map, List.zip, List.zipWith] at hprep
  have hBody : qualifyExprF F objToKlimbsFn.body =
      .matchValue (.var "x")
        [(.construct (.named objQName []) "BN" [.bind "v"], .var "v"),
         (.construct (.named objQName []) "N" [.bind "v"], .call "KernelPrim::klimbs_of_field" (some []) [.var "v"])] := by
    simp [objToKlimbsFn, matchE, pC, pN, callE, vE, objTy, qualifyExprF, qualifyExpr,
      qualifyPat, qualifyTy, qualifyName, Lower.hasDoubleColon, objName, objQName, qualified, moduleName,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
  generalize hv : Fir.Val.lit (.nat n) = v at hbvr
  cases hbvr with
  | nat hsmall =>
    cases hv
    obtain ⟨dK, pK, h', ext', hfnK, hrepK⟩ := kp.klimbs_of_field_mk n h hsmall
    refine ⟨dK + 1, pK, h', ext', .intro hprep ?_, hrepK.toRepLimbs⟩
    rw [hBody]
    have hsel : SourceSemantics.selectArm world [] h (.construct objQName "N" [.field (n : F)])
        [(.construct (.named objQName []) "BN" [.bind "v"], .var "v"),
         (.construct (.named objQName []) "N" [.bind "v"], .call "KernelPrim::klimbs_of_field" (some []) [.var "v"])] =
        .ok (some ([("v", .field (n : F))], .call "KernelPrim::klimbs_of_field" (some []) [.var "v"])) := by
      simp only [SourceSemantics.selectArm, bind, Except.bind]
      rw [matchPat_construct_ne (by decide : ("BN" : String) ≠ "N")]
      have hhit := matchPat_construct_binds (world := world) (h := h)
        (enumNm := objQName) (ctorNm := "N") (vars := ["v"]) (ws := [.field (n : F)]) rfl
      rw [show List.map Generic.Pattern.bind ["v"] = [.bind "v"] from rfl] at hhit
      rw [hhit]; rfl
    exact .matchValue (.var (by simp)) hsel (mkF_call hfnK (.cons (.var (by simp)) .nil) (by omega))
  | natBig hlim =>
    cases hv
    rename_i p
    refine ⟨0, p, h, Heap.Extends.refl h, .intro hprep ?_, hlim⟩
    rw [hBody]
    have hsel : SourceSemantics.selectArm world [] h (.construct objQName "BN" [p])
        [(.construct (.named objQName []) "BN" [.bind "v"], .var "v"),
         (.construct (.named objQName []) "N" [.bind "v"], .call "KernelPrim::klimbs_of_field" (some []) [.var "v"])] =
        .ok (some ([("v", p)], .var "v")) := by
      simp only [SourceSemantics.selectArm, bind, Except.bind]
      have hhit := matchPat_construct_binds (world := world) (h := h)
        (enumNm := objQName) (ctorNm := "BN") (vars := ["v"]) (ws := [p]) rfl
      rw [show List.map Generic.Pattern.bind ["v"] = [.bind "v"] from rfl] at hhit
      rw [hhit]; rfl
    exact .matchValue (.var (by simp)) hsel (.var (by simp))
  | erased | str _ | ctor _ _ _ _ => cases hv

/-- Constructive forward simulation of `Prog::obj_to_field(x)` on any `BVR` `Nat` with `n < natLimit`. -/
theorem evalFnN_objToField_fwd {P : Program}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (kp : KernelPrimFwdContracts world)
    (hp : WorldProvidesFnWellFormed enums world (qualified "obj_to_field")
      [("x", .enum objQName)]
      (qualifyExprF F objToFieldFn.body))
    {n : Nat} {w : SourceValue F} {h : Heap F}
    (hwf : Generic.wellFormed enums w = true) (hsmall : n < natLimit)
    (hbvr : BVR P objQName bytesQName h (.lit (.nat n)) w) :
    ∃ d h', Heap.Extends h h' ∧
      EvalFnN world d (qualified "obj_to_field") [w] h (.field (n : F)) h' := by
  have hprep := hp [w] (by simp [hbvr.type_eq]) (by simp [hwf])
  simp only [List.map, List.zip, List.zipWith] at hprep
  have hBody : qualifyExprF F objToFieldFn.body =
      .matchValue (.var "x")
        [(.construct (.named objQName []) "N" [.bind "v"], .var "v"),
         (.construct (.named objQName []) "BN" [.bind "v"], .call "KernelPrim::klimbs_to_field" (some []) [.var "v"])] := by
    simp [objToFieldFn, matchE, pC, pN, callE, vE, objTy, qualifyExprF, qualifyExpr,
      qualifyPat, qualifyTy, qualifyName, Lower.hasDoubleColon, objName, objQName, qualified, moduleName,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
  generalize hv : Fir.Val.lit (.nat n) = v at hbvr
  cases hbvr with
  | nat _ =>
    cases hv
    refine ⟨0, h, Heap.Extends.refl h, .intro hprep ?_⟩
    rw [hBody]
    have hsel : SourceSemantics.selectArm world [] h (.construct objQName "N" [.field (n : F)])
        [(.construct (.named objQName []) "N" [.bind "v"], .var "v"),
         (.construct (.named objQName []) "BN" [.bind "v"], .call "KernelPrim::klimbs_to_field" (some []) [.var "v"])] =
        .ok (some ([("v", .field (n : F))], .var "v")) := by
      simp only [SourceSemantics.selectArm, bind, Except.bind]
      have hhit := matchPat_construct_binds (world := world) (h := h)
        (enumNm := objQName) (ctorNm := "N") (vars := ["v"]) (ws := [.field (n : F)]) rfl
      rw [show List.map Generic.Pattern.bind ["v"] = [.bind "v"] from rfl] at hhit
      rw [hhit]; rfl
    exact .matchValue (.var (by simp)) hsel (.var (by simp))
  | natBig hlim =>
    cases hv
    rename_i p
    obtain ⟨dK, h', ext', hfnK⟩ := kp.klimbs_to_field_mk n p h hlim hsmall
    refine ⟨dK + 1, h', ext', .intro hprep ?_⟩
    rw [hBody]
    have hsel : SourceSemantics.selectArm world [] h (.construct objQName "BN" [p])
        [(.construct (.named objQName []) "N" [.bind "v"], .var "v"),
         (.construct (.named objQName []) "BN" [.bind "v"], .call "KernelPrim::klimbs_to_field" (some []) [.var "v"])] =
        .ok (some ([("v", p)], .call "KernelPrim::klimbs_to_field" (some []) [.var "v"])) := by
      simp only [SourceSemantics.selectArm, bind, Except.bind]
      rw [matchPat_construct_ne (by decide : ("N" : String) ≠ "BN")]
      have hhit := matchPat_construct_binds (world := world) (h := h)
        (enumNm := objQName) (ctorNm := "BN") (vars := ["v"]) (ws := [p]) rfl
      rw [show List.map Generic.Pattern.bind ["v"] = [.bind "v"] from rfl] at hhit
      rw [hhit]; rfl
    exact .matchValue (.var (by simp)) hsel (mkF_call hfnK (.cons (.var (by simp)) .nil) (by omega))
  | erased | str _ | ctor _ _ _ _ => cases hv

/-- Constructive forward simulation of `Prog::obj_to_u32(x)` on any `BVR` `Nat` with `n < 2^32`. -/
theorem evalFnN_objToU32_fwd {P : Program}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (hh : HintTypesOk world) (hu32 : U32CoreFwdContracts world) (kp : KernelPrimFwdContracts world)
    (hpU32 : WorldProvidesFnTyped world (qualified "u32_of_field") [("x", .field)]
      (qualifyExprF F u32OfFieldFn.body))
    (hp : WorldProvidesFnWellFormed enums world (qualified "obj_to_u32")
      [("x", .enum objQName)]
      (qualifyExprF F objToU32Fn.body))
    {n : Nat} {w : SourceValue F} {h : Heap F}
    (hwf : Generic.wellFormed enums w = true) (h32 : n < U32.base)
    (hbvr : BVR P objQName bytesQName h (.lit (.nat n)) w) :
    ∃ d r h', Heap.Extends h h' ∧
      EvalFnN world d (qualified "obj_to_u32") [w] h r h' ∧ isU32Val n r := by
  have hprep := hp [w] (by simp [hbvr.type_eq]) (by simp [hwf])
  simp only [List.map, List.zip, List.zipWith] at hprep
  have hBody : qualifyExprF F objToU32Fn.body =
      .matchValue (.var "x")
        [(.construct (.named objQName []) "N" [.bind "v"], .call (qualified "u32_of_field") (some []) [.var "v"]),
         (.construct (.named objQName []) "BN" [.bind "v"], .call "KernelPrim::klimbs_to_u32" (some []) [.var "v"])] := by
    simp [objToU32Fn, matchE, pC, pN, callE, vE, objTy, qualifyExprF, qualifyExpr,
      qualifyPat, qualifyTy, qualifyName, Lower.hasDoubleColon, objName, objQName, qualified, moduleName,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
  generalize hv : Fir.Val.lit (.nat n) = v at hbvr
  cases hbvr with
  | nat _ =>
    cases hv
    obtain ⟨dU, rU, hrU, hfnU⟩ := evalFnN_u32OfField_fwd hh hu32 hpU32 h32 h
    refine ⟨dU + 1, rU, h, Heap.Extends.refl h, .intro hprep ?_, hrU⟩
    rw [hBody]
    have hsel : SourceSemantics.selectArm world [] h (.construct objQName "N" [.field (n : F)])
        [(.construct (.named objQName []) "N" [.bind "v"], .call (qualified "u32_of_field") (some []) [.var "v"]),
         (.construct (.named objQName []) "BN" [.bind "v"], .call "KernelPrim::klimbs_to_u32" (some []) [.var "v"])] =
        .ok (some ([("v", .field (n : F))], .call (qualified "u32_of_field") (some []) [.var "v"])) := by
      simp only [SourceSemantics.selectArm, bind, Except.bind]
      have hhit := matchPat_construct_binds (world := world) (h := h)
        (enumNm := objQName) (ctorNm := "N") (vars := ["v"]) (ws := [.field (n : F)]) rfl
      rw [show List.map Generic.Pattern.bind ["v"] = [.bind "v"] from rfl] at hhit
      rw [hhit]; rfl
    exact .matchValue (.var (by simp)) hsel (mkF_call hfnU (.cons (.var (by simp)) .nil) (by omega))
  | natBig hlim =>
    cases hv
    rename_i p
    obtain ⟨dK, rK, h', ext', hfnK, hrK⟩ := kp.klimbs_to_u32_mk n p h hlim h32
    refine ⟨dK + 1, rK, h', ext', .intro hprep ?_, hrK⟩
    rw [hBody]
    have hsel : SourceSemantics.selectArm world [] h (.construct objQName "BN" [p])
        [(.construct (.named objQName []) "N" [.bind "v"], .call (qualified "u32_of_field") (some []) [.var "v"]),
         (.construct (.named objQName []) "BN" [.bind "v"], .call "KernelPrim::klimbs_to_u32" (some []) [.var "v"])] =
        .ok (some ([("v", p)], .call "KernelPrim::klimbs_to_u32" (some []) [.var "v"])) := by
      simp only [SourceSemantics.selectArm, bind, Except.bind]
      rw [matchPat_construct_ne (by decide : ("N" : String) ≠ "BN")]
      have hhit := matchPat_construct_binds (world := world) (h := h)
        (enumNm := objQName) (ctorNm := "BN") (vars := ["v"]) (ws := [p]) rfl
      rw [show List.map Generic.Pattern.bind ["v"] = [.bind "v"] from rfl] at hhit
      rw [hhit]; rfl
    exact .matchValue (.var (by simp)) hsel (mkF_call hfnK (.cons (.var (by simp)) .nil) (by omega))
  | erased | str _ | ctor _ _ _ _ => cases hv

/-- Constructive forward simulation of `Prog::obj_to_u64(x)` on any `BVR` `Nat` with `n < 2^64`. -/
theorem evalFnN_objToU64_fwd {P : Program}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (hu64 : U8U64FwdContracts world) (kp : KernelPrimFwdContracts world)
    (hp : WorldProvidesFnWellFormed enums world (qualified "obj_to_u64")
      [("x", .enum objQName)]
      (qualifyExprF F objToU64Fn.body))
    {n : Nat} {w : SourceValue F} {h : Heap F}
    (hwf : Generic.wellFormed enums w = true) (h64 : n < U64.base)
    (hbvr : BVR P objQName bytesQName h (.lit (.nat n)) w) :
    ∃ d r h', Heap.Extends h h' ∧
      EvalFnN world d (qualified "obj_to_u64") [w] h r h' ∧ isU64Val n r := by
  have hprep := hp [w] (by simp [hbvr.type_eq]) (by simp [hwf])
  simp only [List.map, List.zip, List.zipWith] at hprep
  have hBody : qualifyExprF F objToU64Fn.body =
      .matchValue (.var "x")
        [(.construct (.named objQName []) "N" [.bind "v"], .call "UInt64::from_field" (some []) [.var "v"]),
         (.construct (.named objQName []) "BN" [.bind "v"], .call "KernelPrim::klimbs_to_u64" (some []) [.var "v"])] := by
    simp [objToU64Fn, matchE, pC, pN, callE, vE, objTy, qualifyExprF, qualifyExpr,
      qualifyPat, qualifyTy, qualifyName, Lower.hasDoubleColon, objName, objQName, qualified, moduleName,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
  generalize hv : Fir.Val.lit (.nat n) = v at hbvr
  cases hbvr with
  | nat hsmall =>
    cases hv
    refine ⟨3, u64WordOfNat F n, h, Heap.Extends.refl h, .intro hprep ?_, isU64Val_u64WordOfNat h64⟩
    rw [hBody]
    have hsel : SourceSemantics.selectArm world [] h (.construct objQName "N" [.field (n : F)])
        [(.construct (.named objQName []) "N" [.bind "v"], .call "UInt64::from_field" (some []) [.var "v"]),
         (.construct (.named objQName []) "BN" [.bind "v"], .call "KernelPrim::klimbs_to_u64" (some []) [.var "v"])] =
        .ok (some ([("v", .field (n : F))], .call "UInt64::from_field" (some []) [.var "v"])) := by
      simp only [SourceSemantics.selectArm, bind, Except.bind]
      have hhit := matchPat_construct_binds (world := world) (h := h)
        (enumNm := objQName) (ctorNm := "N") (vars := ["v"]) (ws := [.field (n : F)]) rfl
      rw [show List.map Generic.Pattern.bind ["v"] = [.bind "v"] from rfl] at hhit
      rw [hhit]; rfl
    exact .matchValue (.var (by simp)) hsel
      (mkF_call (hu64.u64_from_field_mk n h hsmall) (.cons (.var (by simp)) .nil) (by omega))
  | natBig hlim =>
    cases hv
    rename_i p
    obtain ⟨dK, rK, h', ext', hfnK, hrK⟩ := kp.klimbs_to_u64_mk n p h hlim h64
    refine ⟨dK + 1, rK, h', ext', .intro hprep ?_, hrK⟩
    rw [hBody]
    have hsel : SourceSemantics.selectArm world [] h (.construct objQName "BN" [p])
        [(.construct (.named objQName []) "N" [.bind "v"], .call "UInt64::from_field" (some []) [.var "v"]),
         (.construct (.named objQName []) "BN" [.bind "v"], .call "KernelPrim::klimbs_to_u64" (some []) [.var "v"])] =
        .ok (some ([("v", p)], .call "KernelPrim::klimbs_to_u64" (some []) [.var "v"])) := by
      simp only [SourceSemantics.selectArm, bind, Except.bind]
      rw [matchPat_construct_ne (by decide : ("N" : String) ≠ "BN")]
      have hhit := matchPat_construct_binds (world := world) (h := h)
        (enumNm := objQName) (ctorNm := "BN") (vars := ["v"]) (ws := [p]) rfl
      rw [show List.map Generic.Pattern.bind ["v"] = [.bind "v"] from rfl] at hhit
      rw [hhit]; rfl
    exact .matchValue (.var (by simp)) hsel (mkF_call hfnK (.cons (.var (by simp)) .nil) (by omega))
  | erased | str _ | ctor _ _ _ _ => cases hv

/-! ### Recursive `bigDataToObjFn` & `bigObjToDataFn` Constructive Forward Simulation -/

/-- Value-level bound predicate for unboxing a `Fir.Val` into a `BigRep` slot:
`.bigNat` imposes ZERO bound (arbitrary-precision `Nat`), `.base .w64` (with `hasBN = true`)
allows full 64-bit values `< 2^64`, and bounded `.base (.nat b)` requires `< min b natLimit`. -/
def BigValFitsRep (hasBN : Bool) : BigRep → Fir.Val → Prop
  | .bigNat, .lit (.nat _) => True
  | .base (.nat b), .lit (.nat n) => n < min b natLimit
  | .base .w8, .lit (.nat n) => n < 256
  | .base .w16, .lit (.nat n) => n < 65536
  | .base .w32, .lit (.nat n) => n < U32.base
  | .base .w64, .lit (.nat n) => if hasBN then n < U64.base else n < natLimit
  | .base .irr, .erased => True
  | .base (.enum _), .ctor _ [] => True
  | .base (.data _), .ctor _ _ => True
  | .base .obj, _ => True
  | _, _ => False

/-- Recursive value-level bound predicate for unboxing `Obj` into `D<d>` via `bigObjToDataFn`. -/
inductive BigValFitsData (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (fast : FastRepEnv) (hasBN : Bool) : Nat → Fir.Val → Prop where
  | ctor {d ci : Nat} {D : DataDecl CtorKey} {c : CtorInfo} {fl : List Shape} {fs : List Fir.Val}
      (hD : cert.data? d = some D) (hci : D.ctors[ci]? = some (c.key, fl))
      (hlen : fs.length = fl.length)
      (hfits : ∀ i (hi : i < fl.length),
        BigValFitsRep hasBN (bigDataFieldRep plan fast d ci i fl[i]) (fs[i]'(hlen ▸ hi)))
      (henums : ∀ i (hi : i < fl.length) ind,
        bigDataFieldRep plan fast d ci i fl[i] = .base (.enum ind) →
        ∃ (ks : List CtorKey) (c' : CtorInfo) (idx : Nat) (entry : Lam.CtorInfo),
          cert.enum? ind = some ks ∧ fs[i]'(hlen ▸ hi) = .ctor c' [] ∧ c'.key ∈ ks ∧
          P.ctors[idx]? = some entry ∧ entry.key = c'.key ∧ entry.arity = 0)
      (hdatas : ∀ i (hi : i < fl.length) d',
        bigDataFieldRep plan fast d ci i fl[i] = .base (.data d') →
        BigValFitsData P cert plan fast hasBN d' (fs[i]'(hlen ▸ hi))) :
      BigValFitsData P cert plan fast hasBN d (.ctor c fs)

theorem bigRepDemandOk_of_needObj {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {d : Demand} (hobj : d.needObj = true) (r : BigRep) :
    BigRepDemandOk P cert plan fast d r := by
  cases r with
  | bigNat => trivial
  | base r =>
    cases r with
    | obj => exact hobj
    | data _ => intro _ _ _ _ _ _ _ _ _ _ _; exact hobj
    | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ => trivial

private theorem eval_enumToObj_arms_fwd {P : Program} {cert : ShapeCert} {feat : Features}
    {sched : CircuitSchedule} {world : World F} {d : Nat} {loc : Environment F Nat}
    {h : Heap F} {ind : Src.CId} {ks : List CtorKey} {c : CtorInfo} {idx : Nat}
    {entry : Lam.CtorInfo} {raw : Lower.Expr}
    (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (henum : cert.enum? ind = some ks) (hmem : c.key ∈ ks)
    (atIdx : P.ctors[idx]? = some entry) (keyEq : entry.key = c.key) (harity : entry.arity = 0)
    (evRaw : EvalExprN world d [] loc (qualifyExprF F raw) h
      (.construct (enumQName ind) (ctorNameOf idx c.key) []) h) :
    let cx : TCx := { P, cert, feat, sched }
    EvalExprN world d [] loc
      (qualifyExprF F (TypedLower.dataToObjFieldExpr cx (.enum ind) raw))
      h (.construct objQName (ctorNameOf idx c.key) []) h := by
  let cx : TCx := { P, cert, feat, sched }
  have hce : cx.ctorEntry? c.key = some (idx, entry) := by
    change Lower.ctorEntry? P c.key = some (idx, entry)
    rw [← keyEq]; exact ctorEntry?_complete hkeys atIdx
  let nm := ctorNameOf idx c.key
  have hnmEq : ctorNameOf idx entry.key = nm := by rw [keyEq]
  let armsRaw : List (Lower.Pat × Lower.Expr) :=
    ks.filterMap fun k0 =>
      (cx.ctorEntry? k0).map fun (idx0, entry0) =>
        let nm0 := ctorNameOf idx0 entry0.key
        (.construct (.named (enumName ind) []) nm0 [], mk nm0 [])
  have hmemArm : (.construct (.named (enumQName ind) []) nm ([] : List (Aiur.Generic.Pattern F)),
      qualifyExprF F (mk nm [])) ∈
      armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
    rw [List.mem_map]
    refine ⟨(.construct (.named (enumName ind) []) nm [], mk nm []), ?_, ?_⟩
    · rw [List.mem_filterMap]; refine ⟨c.key, hmem, ?_⟩; simp [hce, hnmEq]
    · simp [qualifyPatF, qualifyPat, qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map]
  have hbefore : ∀ p b,
      (p, b) ∈ armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) →
      ∃ (c0 : String) (vs0 : List String), p = .construct (.named (enumQName ind) []) c0 (vs0.map .bind) ∧
        (c0 = nm → vs0 = [] ∧ b = qualifyExprF F (mk nm [])) := by
    intro p b hm'
    obtain ⟨arm, harm, heqArm⟩ := List.mem_map.mp hm'
    obtain ⟨k0, _, hfm⟩ := List.mem_filterMap.mp harm
    cases hce0 : cx.ctorEntry? k0 with
    | none => simp [hce0] at hfm
    | some pr0 =>
      rcases pr0 with ⟨idx0, entry0⟩
      simp only [hce0, Option.map_some, Option.some.injEq] at hfm
      subst hfm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqArm
      refine ⟨ctorNameOf idx0 entry0.key, [], ?_, ?_⟩
      · simp [qualifyPatF, qualifyPat, qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map]
      · intro hceq
        have ⟨atIdx0, _⟩ := ctorEntry?_sound hce0
        have ⟨hidxEq, hentEq⟩ := ctorNameOf_inj_of_keys hnd atIdx0 atIdx (hceq.trans hnmEq.symm)
        subst hidxEq; subst hentEq
        exact ⟨rfl, by simp [hnmEq]⟩
  have hsel := selectArm_ctor_nodup (world := world) (h := h) (vars := []) (ws := []) rfl hmemArm hbefore
  have evBody : EvalExprN world d [] loc (qualifyExprF F (mk nm [])) h
      (.construct objQName nm []) h := by
    simp only [mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj, List.map]
    simpa [instanceName, Instance.symbol] using
      (EvalExprN.construct (world := world) (d := d) (types := []) (locals := loc)
        (name := objQName) (typeArgs := some []) (ctor := nm) (before := h) .nil)
  have _ := harity
  simp only [TypedLower.dataToObjFieldExpr, henum, Option.getD_some, matchE,
    qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
  rw [TypedForward.map_qualifyArmsF_fwd]
  exact .matchValue evRaw hsel evBody

private theorem eval_objToEnum_arms_fwd {P : Program} {cert : ShapeCert} {feat : Features}
    {sched : CircuitSchedule} {world : World F} {d : Nat} {loc : Environment F Nat}
    {h : Heap F} {ind : Src.CId} {ks : List CtorKey} {c : CtorInfo} {idx : Nat}
    {entry : Lam.CtorInfo} {raw : Lower.Expr}
    (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (henum : cert.enum? ind = some ks) (hmem : c.key ∈ ks)
    (atIdx : P.ctors[idx]? = some entry) (keyEq : entry.key = c.key) (harity : entry.arity = 0)
    (evRaw : EvalExprN world d [] loc (qualifyExprF F raw) h
      (.construct objQName (ctorNameOf idx c.key) []) h) :
    let cx : TCx := { P, cert, feat, sched }
    EvalExprN world d [] loc
      (qualifyExprF F (TypedLower.objToDataFieldExpr cx (.enum ind) raw))
      h (.construct (enumQName ind) (ctorNameOf idx c.key) []) h := by
  let cx : TCx := { P, cert, feat, sched }
  have hce : cx.ctorEntry? c.key = some (idx, entry) := by
    change Lower.ctorEntry? P c.key = some (idx, entry)
    rw [← keyEq]; exact ctorEntry?_complete hkeys atIdx
  let nm := ctorNameOf idx c.key
  have hnmEq : ctorNameOf idx entry.key = nm := by rw [keyEq]
  let armsRaw : List (Lower.Pat × Lower.Expr) :=
    ks.filterMap fun k0 =>
      (cx.ctorEntry? k0).map fun (idx0, entry0) =>
        let nm0 := ctorNameOf idx0 entry0.key
        (pC nm0 [], .construct (enumName ind) (some []) nm0 [])
  have hmemArm : (.construct (.named objQName []) nm ([] : List (Aiur.Generic.Pattern F)),
      qualifyExprF F (.construct (enumName ind) (some []) nm [])) ∈
      armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
    rw [List.mem_map]
    refine ⟨(pC nm [], .construct (enumName ind) (some []) nm []), ?_, ?_⟩
    · rw [List.mem_filterMap]; refine ⟨c.key, hmem, ?_⟩; simp [hce, hnmEq]
    · simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map]
  have hbefore : ∀ p b,
      (p, b) ∈ armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) →
      ∃ (c0 : String) (vs0 : List String), p = .construct (.named objQName []) c0 (vs0.map .bind) ∧
        (c0 = nm → vs0 = [] ∧ b = qualifyExprF F (.construct (enumName ind) (some []) nm [])) := by
    intro p b hm'
    obtain ⟨arm, harm, heqArm⟩ := List.mem_map.mp hm'
    obtain ⟨k0, _, hfm⟩ := List.mem_filterMap.mp harm
    cases hce0 : cx.ctorEntry? k0 with
    | none => simp [hce0] at hfm
    | some pr0 =>
      rcases pr0 with ⟨idx0, entry0⟩
      simp only [hce0, Option.map_some, Option.some.injEq] at hfm
      subst hfm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqArm
      refine ⟨ctorNameOf idx0 entry0.key, [], ?_, ?_⟩
      · simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map]
      · intro hceq
        have ⟨atIdx0, _⟩ := ctorEntry?_sound hce0
        have ⟨hidxEq, hentEq⟩ := ctorNameOf_inj_of_keys hnd atIdx0 atIdx (hceq.trans hnmEq.symm)
        subst hidxEq; subst hentEq
        exact ⟨rfl, by simp [hnmEq]⟩
  have hsel := selectArm_ctor_nodup (world := world) (h := h) (vars := []) (ws := []) rfl hmemArm hbefore
  have evBody : EvalExprN world d [] loc (qualifyExprF F (.construct (enumName ind) (some []) nm [])) h
      (.construct (enumQName ind) nm []) h := by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_enumName, List.map]
    simpa [instanceName, Instance.symbol] using
      (EvalExprN.construct (world := world) (d := d) (types := []) (locals := loc)
        (name := enumQName ind) (typeArgs := some []) (ctor := nm) (before := h) .nil)
  have _ := harity
  simp only [TypedLower.objToDataFieldExpr, henum, Option.getD_some, matchE,
    qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
  rw [TypedForward.map_qualifyArmsF_fwd]
  exact .matchValue evRaw hsel evBody

/-- Constructive forward simulation for `BigNatLower.bigDataToObjFn` (`Prog::coerce_d<d>_to_obj`)
on arbitrary recursive and mutually recursive `DataDecl`s (including `.bigNat`, `.w64`, `.w32`,
and pointer-boxed fields!). -/
theorem evalFnN_bigDataToObj_fwd (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hobj : lp.demand.needObj = true)
    (hdc : lp.demand.needDataCoerce = true)
    (hbnOk : lpHasObjBN lp = true ∨ ∀ {v : Fir.Val} {w : SourceValue F} {h : Heap F},
      BVR P objQName bytesQName h v w → noObjBNVal w = true) :
    ∀ (m : Nat) (d : Nat) (v : Fir.Val) (w : SourceValue F) (h : Heap F),
      valDepth v ≤ m →
      (bigFast P cert).validDataArr.getD d false = true →
      (bps.stFinal.needBigNat = false → ValWithinLimit v) →
      BTVR P cert plan (bigFast P cert) h (.base (.data d)) v w →
      ∃ depth w' h', Heap.Extends h h' ∧
        EvalFnN world depth (qualified (dataToObjFnName d)) [w] h w' h' ∧
        BVR P objQName bytesQName h' v w' := by
  intro m
  induction m with
  | zero =>
    intro d v _ _ hm
    cases v <;> simp [valDepth] at hm
  | succ m ih =>
    intro d v w h hm hval hlimNoBN hbtvr
    let feat := scanFeatures P
    let fast := bigFast P cert
    let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    have hdcF : bps.stFinal.base.demand.needDataCoerce = true := bps.hDemand ▸ hdc
    have hNode :
        ∃ D ci c fl idx entry fs ws wnode,
          cert.data? d = some D ∧
          D.ctors[ci]? = some (c.key, fl) ∧
          P.ctors[idx]? = some entry ∧
          entry.key = c.key ∧
          fs.length = entry.arity ∧
          fl.length = entry.arity ∧
          v = .ctor c fs ∧
          wnode = .construct (dataQName d) (ctorNameOf idx c.key) ws ∧
          BTVRDataFields P cert plan fast h d ci 0 fl fs ws ∧
          ∀ depth, EvalExprN world depth [] [("x", w)]
            (qualifyExprF F (if cx.isPtrData d then .load (vE "x") else vE "x"))
            h wnode h := by
      cases hbtvr with
      | dataVal hnp hD hct atIdx keyEq arEq flLen flds =>
        refine ⟨_, _, _, _, _, _, _, _, _, hD, hct, atIdx, keyEq, arEq, flLen, rfl, rfl, flds, fun depth => ?_⟩
        change EvalExprN world depth [] [("x", _)]
          (qualifyExprF F (if fast.isPtrData d then .load (vE "x") else vE "x")) h _ h
        rw [hnp]; simp only [Bool.false_eq_true, ↓reduceIte, qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
        exact .var (by simp)
      | dataPtrVal hp hat hD hct atIdx keyEq arEq flLen flds =>
        rename_i addr
        refine ⟨_, _, _, _, _, _, _, _, _, hD, hct, atIdx, keyEq, arEq, flLen, rfl, rfl, flds, fun depth => ?_⟩
        change EvalExprN world depth [] [("x", _)]
          (qualifyExprF F (if fast.isPtrData d then .load (vE "x") else vE "x")) h _ h
        rw [hp]; simp only [↓reduceIte, qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
        exact .load (value := .ptr (.enum (dataQName d)) addr) (.var (by simp)) (by simp [loadValue, hat])
    obtain ⟨D, ci, c, fl, idx, entry, fs, ws, wnode, hD, hci, atIdx, keyEq, arEq, flLen,
      rfl, rfl, flds, evScrut⟩ := hNode
    have hct : (c.key, fl) ∈ D.ctors := List.mem_of_getElem? hci
    have hwfW : Generic.wellFormed enums w = true :=
      BTVR.wellFormed fw.enumsOk hbnOk (bigRepDemandOk_of_needObj hobj (.base (.data d))) hbtvr
    have hprep := bps.providesBigDataToObj fw hdcF hD hval [w]
      (by simp [BTVR.type_eq hbtvr]) (by simp [hwfW])
    simp only [List.map, List.zip, List.zipWith] at hprep
    have hce : cx.fast.ctorEntry? P c.key = some (idx, entry) := by
      have hctFast := (fastRepEnvOk_dataField hfok hD hct).1
      rw [hctFast]; rw [← keyEq]; exact ctorEntry?_complete bps.keysNd atIdx
    let nm := ctorNameOf idx c.key
    have hnmEq : ctorNameOf idx entry.key = nm := by rw [keyEq]
    have hwsLen : ws.length = fl.length := by
      have hl := congrArg List.length (BTVRDataFields.types_eq flds)
      simpa using hl
    let fvars := (List.range fl.length).map localName
    let bodyLoc : Environment F Nat := fvars.zip ws ++ [("x", w)]
    have hdepFs : ∀ u ∈ fs, valDepth u ≤ m := fun u hu => by
      have hlt := valDepth_lt_ctor (c := c) hu; omega
    have hlimFs : bps.stFinal.needBigNat = false → ∀ u ∈ fs, ValWithinLimit u := fun hnb u hu => by
      cases hlimNoBN hnb with | ctor _ hf => exact hf u hu
    have hEvalFields :
        ∀ (k : Nat) (fl' : List Shape) (fs' : List Fir.Val) (ws' : List (SourceValue F)) (h0 : Heap F),
          fl.drop k = fl' →
          k + fl'.length = fl.length →
          (∀ j < fl'.length, ws[k + j]? = ws'[j]?) →
          (∀ u ∈ fs', valDepth u ≤ m) →
          (bps.stFinal.needBigNat = false → ∀ u ∈ fs', ValWithinLimit u) →
          BTVRDataFields P cert plan fast h0 d ci k fl' fs' ws' →
          ∃ depth ps h', Heap.Extends h0 h' ∧
            EvalArgsN world depth [] bodyLoc
              ((((fl'.zip ((List.range fl'.length).map fun j => localName (k + j))).zipIdx k).map
                fun ((sh, fv), fi) =>
                  let fr := cx.dataFieldRep d ci fi sh
                  let raw := if cx.dataFieldNeedsPtr d fr then .load (vE fv) else vE fv
                  Aiur.Generic.Expr.store (bigDataToObjFieldExpr cx bps.stFinal.needBigNat fr raw)).map
                (qualifyExprF F))
              h0 ps h' ∧
            BVRs P objQName bytesQName h' fs' ps := by
      intro k fl'
      induction fl' generalizing k with
      | nil =>
        intro fs' ws' h0 _ _ _ _ _ hf0
        cases hf0
        exact ⟨0, [], h0, Heap.Extends.refl h0, .nil, .nil⟩
      | cons sh fltl ihFl =>
        intro fs' ws' h0 hdrop hkl hwsMatch hdep' hlim' hf0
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
          simpa [bodyLoc, hfv] using find?_zip_localName_range (rest := [("x", w)]) hg
        cases fs' with
        | nil => cases hf0
        | cons u fstl =>
          cases ws' with
          | nil => cases hf0
          | cons w0 wstl =>
            have hwk : ws[k]? = some w0 := by simpa using hwsMatch 0 (by simp)
            have hHeadRaw :
                ∃ wraw, BTVR P cert plan fast h0 (bigDataFieldRep plan fast d ci k sh) u wraw ∧
                  (∀ depth, EvalExprN world depth [] bodyLoc
                    (qualifyExprF F (if cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci k sh)
                      then .load (vE (localName k)) else vE (localName k)))
                    h0 wraw h0) ∧
                  BTVRDataFields P cert plan fast h0 d ci (k + 1) fltl fstl wstl := by
              cases hf0 with
              | consInline hnp hd tl =>
                refine ⟨w0, hd, fun depth => ?_, tl⟩
                change EvalExprN world depth [] bodyLoc
                  (qualifyExprF F (if bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci k sh)
                    then .load (vE (localName k)) else vE (localName k))) h0 w0 h0
                rw [hnp]; simp only [Bool.false_eq_true, ↓reduceIte, qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
                exact .var (hfindK w0 hwk)
              | consPtr hp hat hd tl =>
                rename_i addr' wraw'
                refine ⟨wraw', hd, fun depth => ?_, tl⟩
                change EvalExprN world depth [] bodyLoc
                  (qualifyExprF F (if bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci k sh)
                    then .load (vE (localName k)) else vE (localName k))) h0 wraw' h0
                rw [hp]; simp only [↓reduceIte, qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
                exact .load (value := .ptr wraw'.type addr') (.var (hfindK _ hwk)) (by simp [loadValue, hat])
            obtain ⟨wraw, hbtvrU, evRaw, htl0⟩ := hHeadRaw
            let fr := bigDataFieldRep plan fast d ci k sh
            let rawE : Lower.Expr :=
              if cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci k sh)
              then .load (vE (localName k)) else vE (localName k)
            have hbtvrU' : BTVR P cert plan fast h0 fr u wraw := hbtvrU
            have hHeadObj :
                ∃ dH wobj h1, Heap.Extends h0 h1 ∧
                  EvalExprN world dH [] bodyLoc
                    (qualifyExprF F (bigDataToObjFieldExpr cx bps.stFinal.needBigNat fr rawE))
                    h0 wobj h1 ∧
                  BVR P objQName bytesQName h1 u wobj := by
              cases hfr : fr with
              | bigNat =>
                have hbigFinal : bps.stFinal.needBigNat = true :=
                  bps.hDatasMarkFinal d D ci c.key fl k sh hD hval hci hkFl hfr
                have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbigFinal
                have hu64 := fw.u8u64 ht64
                have hkp := fw.kprim (Or.inr (Or.inr ht64))
                have hpSing := bps.providesKlimbsSingleToObj fw (Or.inr ⟨hdcF, hbigFinal⟩)
                have hpK2O := bps.providesKlimbsToObj fw (Or.inr ⟨hdcF, hbigFinal⟩)
                rw [hfr] at hbtvrU'
                cases hbtvrU' with
                | bigNat hlim =>
                  obtain ⟨dK, wobj, h1, ext1, hfnK, hbvrK⟩ :=
                    evalFnN_klimbsToObj_fwd fc hu64 hkp hpSing hpK2O hlim
                  refine ⟨dK + 1, wobj, h1, ext1, ?_, hbvrK⟩
                  simp only [bigDataToObjFieldExpr, callE, qualifyExprF, qualifyExpr,
                    Aiur.Generic.Expr.map, List.map]
                  have hq : qualifyName "klimbs_to_obj" = qualified "klimbs_to_obj" := rfl
                  rw [hq]
                  exact mkF_call hfnK (.cons (evRaw (dK + 1)) .nil) (by omega)
              | base r =>
                rw [hfr] at hbtvrU'
                cases r with
                | irr =>
                  cases hbtvrU'
                  refine ⟨0, .construct objQName "E" [], h0, Heap.Extends.refl h0, ?_, .erased⟩
                  simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, seqE, erasedE, mk,
                    qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
                    qualifyName_obj, Option.map_some, List.map]
                  exact mkF_let_wild (evRaw 0) (by
                    simpa [instanceName, Instance.symbol] using
                      (EvalExprN.construct (world := world) (d := 0) (types := []) (locals := bodyLoc)
                        (name := objQName) (typeArgs := some []) (ctor := "E") (before := h0) .nil))
                | nat b =>
                  cases hbtvrU' with
                  | nat hsm =>
                    rename_i nU
                    refine ⟨0, .construct objQName "N" [.field (nU : F)], h0, Heap.Extends.refl h0,
                      ?_, .nat (lt_of_lt_of_le hsm (Nat.min_le_right _ _))⟩
                    simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, natE, mk,
                      qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj, List.map]
                    simpa [qualifyExprF, instanceName, Instance.symbol] using
                      (EvalExprN.construct (world := world) (d := 0) (types := []) (locals := bodyLoc)
                        (name := objQName) (typeArgs := some []) (ctor := "N") (before := h0)
                        (.cons (evRaw 0) .nil))
                | w8 =>
                  cases hbtvrU' with
                  | w8 hsm =>
                    rename_i nU
                    refine ⟨0, .construct objQName "N" [.field (nU : F)], h0, Heap.Extends.refl h0,
                      ?_, .nat (lt_trans hsm (by unfold natLimit; omega))⟩
                    simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, natE, mk,
                      qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj, List.map]
                    simpa [qualifyExprF, instanceName, Instance.symbol] using
                      (EvalExprN.construct (world := world) (d := 0) (types := []) (locals := bodyLoc)
                        (name := objQName) (typeArgs := some []) (ctor := "N") (before := h0)
                        (.cons (evRaw 0) .nil))
                | w16 =>
                  cases hbtvrU' with
                  | w16 hsm =>
                    rename_i nU
                    refine ⟨0, .construct objQName "N" [.field (nU : F)], h0, Heap.Extends.refl h0,
                      ?_, .nat (lt_trans hsm (by unfold natLimit; omega))⟩
                    simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, natE, mk,
                      qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj, List.map]
                    simpa [qualifyExprF, instanceName, Instance.symbol] using
                      (EvalExprN.construct (world := world) (d := 0) (types := []) (locals := bodyLoc)
                        (name := objQName) (typeArgs := some []) (ctor := "N") (before := h0)
                        (.cons (evRaw 0) .nil))
                | w32 =>
                  cases hbtvrU' with
                  | w32 hw32 =>
                    rename_i nU
                    have hw32D : fast.datasHasW32 = true :=
                      bps.hDatasMarkW32 d D ci c.key fl k sh hD hval hci hkFl hfr
                    have hu32 := fw.u32Core (Or.inr (Or.inl hw32D))
                    obtain ⟨dC, hC⟩ := hu32.compact_mk nU wraw h0 hw32
                    obtain ⟨dCF, hCF⟩ := hu32.compact_field_mk (nU : F) h0
                    have hnLt : nU < natLimit := by
                      obtain ⟨b0, b1, b2, b3, h0', h1', h2', h3', rfl, _⟩ := hw32
                      unfold U32.pack natLimit; omega
                    let dU := max dC dCF + 1
                    refine ⟨dU, .construct objQName "N" [.field (nU : F)], h0, Heap.Extends.refl h0,
                      ?_, .nat hnLt⟩
                    simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, natE, mk, callE,
                      qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj, List.map]
                    have hqC : qualifyName "UInt32::compact" = "UInt32::compact" := rfl
                    have hqCF : qualifyName "UInt32::compact_field" = "UInt32::compact_field" := rfl
                    rw [hqC, hqCF]
                    simpa [qualifyExprF, instanceName, Instance.symbol] using
                      (EvalExprN.construct (world := world) (d := dU) (types := []) (locals := bodyLoc)
                        (name := objQName) (typeArgs := some []) (ctor := "N") (before := h0)
                        (.cons (mkF_call hCF (.cons (mkF_call hC (.cons (evRaw dU) .nil) (by omega)) .nil) (by omega)) .nil))
                | w64 =>
                  cases hbtvrU' with
                  | w64 hw64 =>
                    rename_i nU
                    have hu64D : bps.stFinal.base.demand.needU64Bitwise = true :=
                      bps.hDatasMarkW64 d D ci c.key fl k sh hD hval hci hkFl hfr
                    have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needU64 hu64D
                    have hu64 := fw.u8u64 ht64
                    have hkp := fw.kprim (Or.inr (Or.inr ht64))
                    cases hbn : bps.stFinal.needBigNat with
                    | true =>
                      have hpU64 := bps.providesU64ToObj fw (Or.inr ⟨hdcF, hbn⟩)
                      obtain ⟨dU, wobj, h1, ext1, hfnU, hbvrU⟩ :=
                        evalFnN_u64ToObj_fwd fc hu64 hkp hpU64 hw64
                      refine ⟨dU + 1, wobj, h1, ext1, ?_, hbvrU⟩
                      simp only [bigDataToObjFieldExpr, ↓reduceIte, callE, qualifyExprF,
                        qualifyExpr, Aiur.Generic.Expr.map, List.map]
                      have hq : qualifyName "u64_to_obj" = qualified "u64_to_obj" := rfl
                      rw [hq]
                      exact mkF_call hfnU (.cons (evRaw (dU + 1)) .nil) (by omega)
                    | false =>
                      have hlimU := hlim' hbn (.lit (.nat nU)) List.mem_cons_self
                      cases hlimU with
                      | nat hnSmall =>
                        refine ⟨2, .construct objQName "N" [.field (nU : F)], h0, Heap.Extends.refl h0,
                          ?_, .nat hnSmall⟩
                        simp only [bigDataToObjFieldExpr, Bool.false_eq_true, ↓reduceIte,
                          TypedLower.dataToObjFieldExpr, natE, mk, callE, qualifyExprF, qualifyExpr,
                          Aiur.Generic.Expr.map, qualifyName_obj, List.map]
                        have hq : qualifyName "UInt64::to_field" = "UInt64::to_field" := rfl
                        rw [hq]
                        simpa [qualifyExprF, instanceName, Instance.symbol] using
                          (EvalExprN.construct (world := world) (d := 2) (types := []) (locals := bodyLoc)
                            (name := objQName) (typeArgs := some []) (ctor := "N") (before := h0)
                            (.cons (mkF_call (hu64.u64_to_field_mk nU wraw h0 hw64 hnSmall)
                              (.cons (evRaw 2) .nil) (by omega)) .nil))
                | «enum» ind =>
                  cases hbtvrU' with
                  | enumVal henum hmemE atIdxE keyEqE harE =>
                    rename_i ksE cE idxE entryE
                    refine ⟨0, .construct objQName (ctorNameOf idxE cE.key) [], h0, Heap.Extends.refl h0,
                      ?_, .ctor atIdxE keyEqE (by simp [harE]) .nil⟩
                    simpa [bigDataToObjFieldExpr, cx] using
                      eval_enumToObj_arms_fwd (feat := feat) (sched := sched) bps.keysNd bps.namesNd
                        henum hmemE atIdxE keyEqE harE (evRaw 0)
                | data d' =>
                  have hshMem : sh ∈ fl := List.mem_of_getElem? hkFl
                  have hrepEq := ((fastRepEnvOk_dataField hfok hD hct).2 sh hshMem).1
                  have hrepD' : repOf P cert feat sh = .data d' := by
                    unfold fr bigDataFieldRep at hfr
                    rw [hrepEq] at hfr
                    cases hr : repOf P cert feat sh with
                    | nat _ => rw [hr] at hfr; split at hfr <;> cases hfr
                    | data d'' => rw [hr] at hfr; cases hfr; rfl
                    | irr | w8 | w16 | w32 | w64 | «enum» _ | obj => rw [hr] at hfr; cases hfr
                  have hvalD' : fast.validDataArr.getD d' false = true := by
                    change (bigFast P cert).validDataArr.getD d' false = true
                    rw [fastRepEnvOk_validData hfok d']
                    exact TypedForward.repOf_eq_data_valid_fwd hrepD'
                  obtain ⟨dRec, wobj, h1, ext1, hfnRec, hbvrRec⟩ :=
                    ih d' u wraw h0 (hdep' u List.mem_cons_self) hvalD'
                      (fun hnb => hlim' hnb u List.mem_cons_self) hbtvrU'
                  refine ⟨dRec + 1, wobj, h1, ext1, ?_, hbvrRec⟩
                  simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, callE,
                    qualifyExprF, qualifyExpr, TypedGadgets.qualifyName_dataToObjFnName,
                    Aiur.Generic.Expr.map, List.map]
                  exact mkF_call hfnRec (.cons (evRaw (dRec + 1)) .nil) (by omega)
                | obj =>
                  cases hbtvrU' with
                  | obj hbvrU =>
                    refine ⟨0, wraw, h0, Heap.Extends.refl h0, ?_, hbvrU⟩
                    simpa [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr] using evRaw 0
            obtain ⟨dH, wobj, h1, ext1, evObj, hbvrObj⟩ := hHeadObj
            let addr := h1.length
            let h2 := h1 ++ [wobj]
            have ext12 : Heap.Extends h1 h2 := ⟨[wobj], rfl⟩
            have hat : h2[addr]? = some wobj := by simp [h2, addr]
            have hStore : EvalExprN world dH [] bodyLoc
                (qualifyExprF F (.store (bigDataToObjFieldExpr cx bps.stFinal.needBigNat fr rawE)))
                h0 (.ptr (.enum objQName) addr) h2 := by
              have htyObj : wobj.type = .enum objQName := hbvrObj.type_eq
              have hst : EvalExprN world dH [] bodyLoc
                  (.store (qualifyExprF F (bigDataToObjFieldExpr cx bps.stFinal.needBigNat fr rawE)))
                  h0 (.ptr wobj.type addr) (h1 ++ [wobj]) := .store evObj
              rw [htyObj] at hst
              simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using hst
            have htl2 : BTVRDataFields P cert plan fast h2 d ci (k + 1) fltl fstl wstl :=
              BTVRDataFields.extend (ext1.trans ext12) htl0
            obtain ⟨dT, psT, h3, ext23, evTl, hbvrsT⟩ :=
              ihFl (k + 1) fstl wstl h2 hdrop' (by simp only [List.length_cons] at hkl; omega)
                (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hwsMatch (j + 1) (by simp; omega))
                (fun u' hu' => hdep' u' (List.mem_cons_of_mem _ hu'))
                (fun hnb u' hu' => hlim' hnb u' (List.mem_cons_of_mem _ hu')) htl2
            refine ⟨max dH dT, .ptr (.enum objQName) addr :: psT, h3,
              (ext1.trans ext12).trans ext23, ?_,
              .cons (ext23.getElem?_eq hat) (hbvrObj.extend (ext12.trans ext23)) hbvrsT⟩
            simp only [List.length_cons, hRangeEq, List.zip_cons_cons, List.zipIdx_cons, List.map_cons]
            exact .cons (hStore.mono (Nat.le_max_left _ _)) (evTl.mono (Nat.le_max_right _ _))
    obtain ⟨dF, ps, h', ext', evArgs, hbvrs⟩ :=
      hEvalFields 0 fl fs ws h (by simp) (by simp) (fun j _ => by simp) hdepFs hlimFs flds
    have hRange0 : ((List.range fl.length).map fun j => localName (0 + j)) = fvars := by
      simp [fvars]
    rw [hRange0] at evArgs
    let fieldExprs : List Lower.Expr :=
      ((fl.zip fvars).zipIdx).map fun ((sh, fv), fi) =>
        let fr := cx.dataFieldRep d ci fi sh
        let raw := if cx.dataFieldNeedsPtr d fr then .load (vE fv) else vE fv
        Aiur.Generic.Expr.store (bigDataToObjFieldExpr cx bps.stFinal.needBigNat fr raw)
    let armsRaw : List (Lower.Pat × Lower.Expr) :=
      D.ctors.zipIdx.filterMap fun ((k0, fl0), ci0) =>
        (cx.fast.ctorEntry? P k0).map fun (idx0, entry0) =>
          let nm0 := ctorNameOf idx0 entry0.key
          let fvars0 := (List.range fl0.length).map localName
          let fEs0 := ((fl0.zip fvars0).zipIdx).map fun ((sh, fv), fi) =>
            let fr := cx.dataFieldRep d ci0 fi sh
            let raw := if cx.dataFieldNeedsPtr d fr then .load (vE fv) else vE fv
            Aiur.Generic.Expr.store (bigDataToObjFieldExpr cx bps.stFinal.needBigNat fr raw)
          (Aiur.Generic.Pattern.construct (.named (dataName d) []) nm0 (fvars0.map .bind), mk nm0 fEs0)
    have hmemArm : (.construct (.named (dataQName d) []) nm (fvars.map .bind),
        qualifyExprF F (mk nm fieldExprs)) ∈
        armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
      rw [List.mem_map]
      refine ⟨(.construct (.named (dataName d) []) nm (fvars.map .bind), mk nm fieldExprs), ?_, ?_⟩
      · rw [List.mem_filterMap]
        refine ⟨((c.key, fl), ci), ?_, ?_⟩
        · have hget : D.ctors.zipIdx[ci]? = some ((c.key, fl), ci) := by
            rw [List.getElem?_zipIdx]; simp [hci]
          exact List.mem_of_getElem? hget
        · simp [hce, hnmEq, fvars, fieldExprs]
      · simp [qualifyPatF, qualifyPat, qualifyTy, qualifyName_dataName,
          Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]
    have hbefore : ∀ p b,
        (p, b) ∈ armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) →
        ∃ c0 vs0, p = .construct (.named (dataQName d) []) c0 (vs0.map .bind) ∧
          (c0 = nm → vs0 = fvars ∧ b = qualifyExprF F (mk nm fieldExprs)) := by
      intro p b hm'
      obtain ⟨arm, harm, heqArm⟩ := List.mem_map.mp hm'
      obtain ⟨⟨⟨k0, fl0⟩, ci0⟩, hct0z, hfm⟩ := List.mem_filterMap.mp harm
      have hci0 : D.ctors[ci0]? = some (k0, fl0) := by
        obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.mp hct0z
        rw [List.getElem?_zipIdx] at hi0
        cases hg : D.ctors[i0]? with
        | none => simp [hg] at hi0
        | some pr =>
          simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi0
          obtain ⟨hpr, hciEq⟩ := hi0; subst hciEq; simpa [hpr] using hg
      have hct0 : (k0, fl0) ∈ D.ctors := List.mem_of_getElem? hci0
      have hce0Eq := (fastRepEnvOk_dataField hfok hD hct0).1
      cases hce0 : cx.fast.ctorEntry? P k0 with
      | none => simp [hce0] at hfm
      | some pr0 =>
        rcases pr0 with ⟨idx0, entry0⟩
        simp only [hce0, Option.map_some, Option.some.injEq] at hfm
        subst hfm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqArm
        refine ⟨ctorNameOf idx0 entry0.key, (List.range fl0.length).map localName, ?_, ?_⟩
        · simp [qualifyPatF, qualifyPat, qualifyTy, qualifyName_dataName,
            Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]
        · intro hceq
          have hce0' : Lower.ctorEntry? P k0 = some (idx0, entry0) := hce0Eq ▸ hce0
          have ⟨atIdx0, keyEq0⟩ := ctorEntry?_sound hce0'
          have ⟨hidxEq, hentEq⟩ := ctorNameOf_inj_of_keys bps.namesNd atIdx0 atIdx (hceq.trans hnmEq.symm)
          subst hidxEq; subst hentEq
          have hk0Eq : k0 = c.key := keyEq0.symm.trans keyEq
          subst hk0Eq
          have hdn := fastRepEnvOk_dataCtorsNodup hfok
          obtain ⟨rfl, rfl⟩ := BigNatWholeProof.dataCtorsNodup_idx_eq hdn hD hci0 hci
          exact ⟨rfl, by simp [hnmEq, fvars, fieldExprs]⟩
    have hsel := selectArm_ctor_nodup (world := world) (h := h) (ws := ws)
      (by simp [fvars, hwsLen]) hmemArm hbefore
    have evBody : EvalExprN world dF [] bodyLoc (qualifyExprF F (mk nm fieldExprs)) h
        (.construct objQName nm ps) h' := by
      simp only [mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj]
      rw [TypedForward.map_qualifyExprF_fwd]
      simpa [instanceName, Instance.symbol, fieldExprs, fvars] using
        (EvalExprN.construct (world := world) (d := dF) (types := []) (locals := bodyLoc)
          (name := objQName) (typeArgs := some []) (ctor := nm) (before := h) evArgs)
    refine ⟨dF, .construct objQName nm ps, h', ext', .intro hprep ?_, .ctor atIdx keyEq arEq hbvrs⟩
    simp only [bigDataToObjFn, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    rw [TypedForward.map_qualifyArmsF_fwd]
    exact .matchValue (evScrut dF) hsel evBody

private theorem eval_matchObjN_fwd {world : World F} {d : Nat} {loc : Environment F Nat}
    {h0 h1 : Heap F} {n : Nat} {loadE body : Lower.Expr} {wout : SourceValue F}
    (evScrut : EvalExprN world d [] loc (qualifyExprF F loadE) h0
      (.construct objQName "N" [.field (n : F)]) h0)
    (evBody : EvalExprN world d [] (("v", .field (n : F)) :: loc) (qualifyExprF F body) h0 wout h1) :
    EvalExprN world d [] loc
      (qualifyExprF F (matchE loadE [(pN (.bind "v"), body)])) h0 wout h1 := by
  simp only [matchE, pN, objTy, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
    qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
  have hsel : SourceSemantics.selectArm world [] h0 (.construct objQName "N" [.field (n : F)])
      [(.construct (.named objQName []) "N" [.bind "v"], qualifyExprF F body)] =
      .ok (some ([("v", .field (n : F))], qualifyExprF F body)) := by
    simp only [SourceSemantics.selectArm, bind, Except.bind]
    have hhit := matchPat_construct_binds (world := world) (h := h0)
      (enumNm := objQName) (ctorNm := "N") (vars := ["v"]) (ws := [.field (n : F)]) rfl
    rw [show List.map Generic.Pattern.bind ["v"] = [.bind "v"] from rfl] at hhit
    rw [hhit]; rfl
  exact .matchValue evScrut hsel (by simpa using evBody)

/-- Constructive forward simulation for `BigNatLower.bigObjToDataFn` (`Prog::coerce_obj_to_d<d>`)
on arbitrary recursive and mutually recursive `DataDecl`s (including `.bigNat`, `.w64`, `.w32`,
and pointer-boxed fields!). -/
theorem evalFnN_bigObjToData_fwd
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hobj : lp.demand.needObj = true)
    (hdc : lp.demand.needDataCoerce = true)
    (hu32dem : (bigFast P cert).datasHasW32 = true → bps.stFinal.base.demand.needU32OfField = true)
    (hbnOk : lpHasObjBN lp = true ∨ ∀ {v : Fir.Val} {w : SourceValue F} {h : Heap F},
      BVR P objQName bytesQName h v w → noObjBNVal w = true)
    (hnoBNFalse : bps.stFinal.needBigNat = false → ∀ {v : Fir.Val} {w : SourceValue F} {h : Heap F},
      BVR P objQName bytesQName h v w → noObjBNVal w = true) :
    ∀ (m : Nat) (d : Nat) (v : Fir.Val) (w : SourceValue F) (h : Heap F),
      valDepth v ≤ m →
      (bigFast P cert).validDataArr.getD d false = true →
      BigValFitsData P cert plan (bigFast P cert) bps.stFinal.needBigNat d v →
      BVR P objQName bytesQName h v w →
      ∃ depth w' h', Heap.Extends h h' ∧
        EvalFnN world depth (qualified (objToDataFnName d)) [w] h w' h' ∧
        BTVR P cert plan (bigFast P cert) h' (.base (.data d)) v w' := by
  intro m
  induction m with
  | zero =>
    intro d v _ _ hm
    cases v <;> simp [valDepth] at hm
  | succ m ih =>
    intro d v w h hm hval hfits hbvr
    let feat := scanFeatures P
    let fast := bigFast P cert
    let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    have hdcF : bps.stFinal.base.demand.needDataCoerce = true := bps.hDemand ▸ hdc
    cases hfits with
    | ctor hD hci hlenFs hfitsF henumsF hdatasF =>
      rename_i ci D c fl fs
      have hct : (c.key, fl) ∈ D.ctors := List.mem_of_getElem? hci
      have hwfW : Generic.wellFormed enums w = true :=
        BVR.wellFormed fw.enumsOk hobj (hbnOk.elim Or.inl (fun h0 => Or.inr (h0 hbvr))) hbvr
      have hprep := bps.providesBigObjToData fw hdcF hD hval [w]
        (by simp [hbvr.type_eq]) (by simp [hwfW])
      simp only [List.map, List.zip, List.zipWith] at hprep
      generalize hvEq : Fir.Val.ctor c fs = v0 at hbvr
      cases hbvr with
      | erased | nat _ | natBig _ | str _ => cases hvEq
      | ctor atIdx keyEq arEq hbvrs =>
        cases hvEq
        rename_i idx entry ps
        have hflLen : fl.length = entry.arity := hlenFs.symm.trans arEq
        have hce : cx.fast.ctorEntry? P c.key = some (idx, entry) := by
          have hctFast := (fastRepEnvOk_dataField hfok hD hct).1
          rw [hctFast]; rw [← keyEq]; exact ctorEntry?_complete bps.keysNd atIdx
        let nm := ctorNameOf idx c.key
        have hnmEq : ctorNameOf idx entry.key = nm := by rw [keyEq]
        have hpsLen : ps.length = fl.length := (BigNatWholeProof.BVRs.length_eq hbvrs).symm.trans hlenFs
        let fvars := (List.range fl.length).map localName
        let bodyLoc : Environment F Nat := fvars.zip ps ++ [("x", .construct objQName nm ps)]
        have hdepFs : ∀ u ∈ fs, valDepth u ≤ m := fun u hu => by
          have hlt := valDepth_lt_ctor (c := c) hu; omega
        have hEvalFields :
            ∀ (k : Nat) (fl' : List Shape) (fs' : List Fir.Val) (ps' : List (SourceValue F)) (h0 : Heap F),
              fl.drop k = fl' →
              k + fl'.length = fl.length →
              fs'.length = fl'.length →
              (∀ j < fl'.length, ps[k + j]? = ps'[j]?) →
              (∀ j (hj : j < fl'.length),
                let fr := bigDataFieldRep plan fast d ci (k + j) fl'[j]
                ∃ (hjFs : j < fs'.length),
                  BigValFitsRep bps.stFinal.needBigNat fr (fs'[j]'hjFs) ∧
                  (∀ ind, fr = .base (.enum ind) →
                    ∃ (ks : List CtorKey) (c' : CtorInfo) (idx' : Nat) (entry' : Lam.CtorInfo),
                      cert.enum? ind = some ks ∧
                      fs'[j]'hjFs = .ctor c' [] ∧ c'.key ∈ ks ∧
                      P.ctors[idx']? = some entry' ∧ entry'.key = c'.key ∧ entry'.arity = 0) ∧
                  (∀ d', fr = .base (.data d') →
                    BigValFitsData P cert plan fast bps.stFinal.needBigNat d' (fs'[j]'hjFs))) →
              (∀ u ∈ fs', valDepth u ≤ m) →
              BVRs P objQName bytesQName h0 fs' ps' →
              ∃ depth ws' h', Heap.Extends h0 h' ∧
                EvalArgsN world depth [] bodyLoc
                  ((((fl'.zip ((List.range fl'.length).map fun j => localName (k + j))).zipIdx k).map
                    fun ((sh, fv), fi) =>
                      let fr := cx.dataFieldRep d ci fi sh
                      let typed := bigObjToDataFieldExpr cx bps.stFinal.needBigNat fr (.load (vE fv))
                      if cx.dataFieldNeedsPtr d fr then .store typed else typed).map
                    (qualifyExprF F))
                  h0 ws' h' ∧
                BTVRDataFields P cert plan fast h' d ci k fl' fs' ws' := by
          intro k fl'
          induction fl' generalizing k with
          | nil =>
            intro fs' ps' h0 _ _ hflFs _ _ _ hbv0
            cases hbv0 with
            | nil => exact ⟨0, [], h0, Heap.Extends.refl h0, .nil, .nil⟩
            | cons _ _ _ => simp at hflFs
          | cons sh fltl ihFl =>
            intro fs' ps' h0 hdrop hkl hflFs hpsMatch hfits' hdep' hbv0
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
              simpa [bodyLoc, hfv] using find?_zip_localName_range (rest := [("x", .construct objQName nm ps)]) hg
            cases hbv0 with
            | nil => simp at hflFs
            | cons hat0 hbvr0 hbvTl =>
              rename_i u fstl addr0 wobj0 pstl
              have hpk : ps[k]? = some (.ptr (.enum objQName) addr0) := by
                simpa using hpsMatch 0 (by simp)
              have evLoad : ∀ depth, EvalExprN world depth [] bodyLoc
                  (qualifyExprF F (.load (vE (localName k)))) h0 wobj0 h0 := fun depth => by
                simp only [qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
                exact .load (value := .ptr (.enum objQName) addr0) (.var (hfindK _ hpk))
                  (by simp [loadValue, hat0, hbvr0.type_eq])
              have hwfObj0 : Generic.wellFormed enums wobj0 = true :=
                BVR.wellFormed fw.enumsOk hobj (hbnOk.elim Or.inl (fun h0' => Or.inr (h0' hbvr0))) hbvr0
              obtain ⟨_, hfit0, henum0, hdata0⟩ := hfits' 0 (by simp)
              simp only [Nat.add_zero, List.getElem_cons_zero] at hfit0 henum0 hdata0
              let fr := bigDataFieldRep plan fast d ci k sh
              let loadE : Lower.Expr := .load (vE (localName k))
              have hfit0' : BigValFitsRep bps.stFinal.needBigNat fr u := hfit0
              have henum0' : ∀ ind, fr = .base (.enum ind) →
                  ∃ (ks : List CtorKey) (c' : CtorInfo) (idx' : Nat) (entry' : Lam.CtorInfo),
                    cert.enum? ind = some ks ∧ u = .ctor c' [] ∧ c'.key ∈ ks ∧
                    P.ctors[idx']? = some entry' ∧ entry'.key = c'.key ∧ entry'.arity = 0 := henum0
              have hdata0' : ∀ d', fr = .base (.data d') →
                  BigValFitsData P cert plan fast bps.stFinal.needBigNat d' u := hdata0
              have hHeadTyped :
                  ∃ dH wtyped h1, Heap.Extends h0 h1 ∧
                    EvalExprN world dH [] bodyLoc
                      (qualifyExprF F (bigObjToDataFieldExpr cx bps.stFinal.needBigNat fr loadE))
                      h0 wtyped h1 ∧
                    BTVR P cert plan fast h1 fr u wtyped := by
                cases hfr : fr with
                | bigNat =>
                  rw [hfr] at hfit0'
                  cases u with
                  | lit l =>
                    cases l with
                    | nat nU =>
                      have hbigFinal : bps.stFinal.needBigNat = true :=
                        bps.hDatasMarkFinal d D ci c.key fl k sh hD hval hci hkFl hfr
                      have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbigFinal
                      have hkp := fw.kprim (Or.inr (Or.inr ht64))
                      have hpO2K := bps.providesObjToKlimbs fw (Or.inr ⟨hdcF, hbigFinal⟩)
                      obtain ⟨dK, pK, h1, ext1, hfnK, hlimK⟩ :=
                        evalFnN_objToKlimbs_fwd hkp hpO2K hwfObj0 hbvr0
                      refine ⟨dK + 1, pK, h1, ext1, ?_, .bigNat hlimK⟩
                      simp only [bigObjToDataFieldExpr, callE, qualifyExprF, qualifyExpr,
                        Aiur.Generic.Expr.map, List.map]
                      have hq : qualifyName "obj_to_klimbs" = qualified "obj_to_klimbs" := rfl
                      rw [hq]
                      exact mkF_call hfnK (.cons (evLoad (dK + 1)) .nil) (by omega)
                    | str _ => cases hfit0'
                  | erased | ctor _ _ => cases hfit0'
                | base r =>
                  rw [hfr] at hfit0' henum0' hdata0'
                  cases r with
                  | irr =>
                    cases u with
                    | erased =>
                      generalize hv0 : Fir.Val.erased = v' at hbvr0
                      cases hbvr0 with
                      | erased =>
                        refine ⟨0, .tuple [], h0, Heap.Extends.refl h0, ?_, .irr⟩
                        simp only [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr, matchE, pC,
                          objTy, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, qualifyName_obj,
                          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
                        have hsel : SourceSemantics.selectArm world [] h0 (.construct objQName "E" [])
                            [(.construct (.named objQName []) "E" [], .tuple [])] =
                            .ok (some ([], .tuple [])) := by
                          simp only [SourceSemantics.selectArm, bind, Except.bind]
                          have hhit := matchPat_construct_binds (world := world) (h := h0)
                            (enumNm := objQName) (ctorNm := "E") (vars := []) (ws := []) rfl
                          rw [show List.map Generic.Pattern.bind ([] : List String) = [] from rfl] at hhit
                          rw [hhit]; rfl
                        exact .matchValue (evLoad 0) hsel (.tuple .nil)
                      | nat _ | natBig _ | str _ | ctor _ _ _ _ => cases hv0
                    | lit _ | ctor _ _ => cases hfit0'
                  | nat b =>
                    cases u with
                    | lit l =>
                      cases l with
                      | nat nU =>
                        have hnLt : nU < min b natLimit := hfit0'
                        have hnLim : nU < natLimit := lt_of_lt_of_le hnLt (Nat.min_le_right _ _)
                        cases hbn : bps.stFinal.needBigNat with
                        | true =>
                          have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbn
                          have hkp := fw.kprim (Or.inr (Or.inr ht64))
                          have hpO2F := bps.providesObjToField fw (Or.inr ⟨hdcF, hbn⟩)
                          obtain ⟨dK, h1, ext1, hfnK⟩ :=
                            evalFnN_objToField_fwd hkp hpO2F hwfObj0 hnLim hbvr0
                          refine ⟨dK + 1, .field (nU : F), h1, ext1, ?_, .nat hnLt⟩
                          simp only [bigObjToDataFieldExpr, ↓reduceIte, callE, qualifyExprF,
                            qualifyExpr, Aiur.Generic.Expr.map, List.map]
                          have hq : qualifyName "obj_to_field" = qualified "obj_to_field" := rfl
                          rw [hq]
                          exact mkF_call hfnK (.cons (evLoad (dK + 1)) .nil) (by omega)
                        | false =>
                          have hnoBN0 : noObjBNVal wobj0 = true := hnoBNFalse hbn hbvr0
                          generalize hv0 : Fir.Val.lit (.nat nU) = v' at hbvr0
                          cases hbvr0 with
                          | nat _ =>
                            cases hv0
                            refine ⟨0, .field (nU : F), h0, Heap.Extends.refl h0, ?_, .nat hnLt⟩
                            simpa [bigObjToDataFieldExpr, hbn, BigRep.toBaseRep, TypedLower.objToDataFieldExpr] using
                              eval_matchObjN_fwd (evLoad 0)
                                (by simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp))
                          | natBig _ => cases hv0; simp [noObjBNVal] at hnoBN0
                          | erased | str _ | ctor _ _ _ _ => cases hv0
                      | str _ => cases hfit0'
                    | erased | ctor _ _ => cases hfit0'
                  | w8 =>
                    cases u with
                    | lit l =>
                      cases l with
                      | nat nU =>
                        have hn8 : nU < 256 := hfit0'
                        have hnLim : nU < natLimit := lt_trans hn8 (by unfold natLimit; omega)
                        cases hbn : bps.stFinal.needBigNat with
                        | true =>
                          have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbn
                          have hkp := fw.kprim (Or.inr (Or.inr ht64))
                          have hpO2F := bps.providesObjToField fw (Or.inr ⟨hdcF, hbn⟩)
                          obtain ⟨dK, h1, ext1, hfnK⟩ :=
                            evalFnN_objToField_fwd hkp hpO2F hwfObj0 hnLim hbvr0
                          refine ⟨dK + 1, .field (nU : F), h1, ext1, ?_, .w8 hn8⟩
                          simp only [bigObjToDataFieldExpr, ↓reduceIte, callE, qualifyExprF,
                            qualifyExpr, Aiur.Generic.Expr.map, List.map]
                          have hq : qualifyName "obj_to_field" = qualified "obj_to_field" := rfl
                          rw [hq]
                          exact mkF_call hfnK (.cons (evLoad (dK + 1)) .nil) (by omega)
                        | false =>
                          have hnoBN0 : noObjBNVal wobj0 = true := hnoBNFalse hbn hbvr0
                          generalize hv0 : Fir.Val.lit (.nat nU) = v' at hbvr0
                          cases hbvr0 with
                          | nat _ =>
                            cases hv0
                            refine ⟨0, .field (nU : F), h0, Heap.Extends.refl h0, ?_, .w8 hn8⟩
                            simpa [bigObjToDataFieldExpr, hbn, BigRep.toBaseRep, TypedLower.objToDataFieldExpr] using
                              eval_matchObjN_fwd (evLoad 0)
                                (by simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp))
                          | natBig _ => cases hv0; simp [noObjBNVal] at hnoBN0
                          | erased | str _ | ctor _ _ _ _ => cases hv0
                      | str _ => cases hfit0'
                    | erased | ctor _ _ => cases hfit0'
                  | w16 =>
                    cases u with
                    | lit l =>
                      cases l with
                      | nat nU =>
                        have hn16 : nU < 65536 := hfit0'
                        have hnLim : nU < natLimit := lt_trans hn16 (by unfold natLimit; omega)
                        cases hbn : bps.stFinal.needBigNat with
                        | true =>
                          have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbn
                          have hkp := fw.kprim (Or.inr (Or.inr ht64))
                          have hpO2F := bps.providesObjToField fw (Or.inr ⟨hdcF, hbn⟩)
                          obtain ⟨dK, h1, ext1, hfnK⟩ :=
                            evalFnN_objToField_fwd hkp hpO2F hwfObj0 hnLim hbvr0
                          refine ⟨dK + 1, .field (nU : F), h1, ext1, ?_, .w16 hn16⟩
                          simp only [bigObjToDataFieldExpr, ↓reduceIte, callE, qualifyExprF,
                            qualifyExpr, Aiur.Generic.Expr.map, List.map]
                          have hq : qualifyName "obj_to_field" = qualified "obj_to_field" := rfl
                          rw [hq]
                          exact mkF_call hfnK (.cons (evLoad (dK + 1)) .nil) (by omega)
                        | false =>
                          have hnoBN0 : noObjBNVal wobj0 = true := hnoBNFalse hbn hbvr0
                          generalize hv0 : Fir.Val.lit (.nat nU) = v' at hbvr0
                          cases hbvr0 with
                          | nat _ =>
                            cases hv0
                            refine ⟨0, .field (nU : F), h0, Heap.Extends.refl h0, ?_, .w16 hn16⟩
                            simpa [bigObjToDataFieldExpr, hbn, BigRep.toBaseRep, TypedLower.objToDataFieldExpr] using
                              eval_matchObjN_fwd (evLoad 0)
                                (by simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp))
                          | natBig _ => cases hv0; simp [noObjBNVal] at hnoBN0
                          | erased | str _ | ctor _ _ _ _ => cases hv0
                      | str _ => cases hfit0'
                    | erased | ctor _ _ => cases hfit0'
                  | w32 =>
                    cases u with
                    | lit l =>
                      cases l with
                      | nat nU =>
                        have hn32 : nU < U32.base := hfit0'
                        have hw32D : fast.datasHasW32 = true :=
                          bps.hDatasMarkW32 d D ci c.key fl k sh hD hval hci hkFl hfr
                        have hu32F : bps.stFinal.base.demand.needU32OfField = true := hu32dem hw32D
                        have hu32 := fw.u32Core (Or.inr (Or.inl hw32D))
                        have hpU32 := bps.providesU32OfField fw hu32F
                        cases hbn : bps.stFinal.needBigNat with
                        | true =>
                          have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbn
                          have hkp := fw.kprim (Or.inr (Or.inr ht64))
                          have hpO2U32 := bps.providesObjToU32 fw (Or.inr ⟨hdcF, hbn, hu32F⟩)
                          obtain ⟨dK, rK, h1, ext1, hfnK, hrK⟩ :=
                            evalFnN_objToU32_fwd fw.hints hu32 hkp hpU32 hpO2U32 hwfObj0 hn32 hbvr0
                          refine ⟨dK + 1, rK, h1, ext1, ?_, .w32 hrK⟩
                          simp only [bigObjToDataFieldExpr, ↓reduceIte, callE, qualifyExprF,
                            qualifyExpr, Aiur.Generic.Expr.map, List.map]
                          have hq : qualifyName "obj_to_u32" = qualified "obj_to_u32" := rfl
                          rw [hq]
                          exact mkF_call hfnK (.cons (evLoad (dK + 1)) .nil) (by omega)
                        | false =>
                          have hnoBN0 : noObjBNVal wobj0 = true := hnoBNFalse hbn hbvr0
                          generalize hv0 : Fir.Val.lit (.nat nU) = v' at hbvr0
                          cases hbvr0 with
                          | nat _ =>
                            cases hv0
                            obtain ⟨dU, rU, hrU, hfnU⟩ := evalFnN_u32OfField_fwd fw.hints hu32 hpU32 hn32 h0
                            refine ⟨dU + 1, rU, h0, Heap.Extends.refl h0, ?_, .w32 hrU⟩
                            simpa [bigObjToDataFieldExpr, hbn, TypedLower.objToDataFieldExpr] using
                              eval_matchObjN_fwd (evLoad (dU + 1)) (by
                                simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                                have hq : qualifyName "u32_of_field" = qualified "u32_of_field" := rfl
                                rw [hq]
                                exact mkF_call hfnU (.cons (.var (by simp)) .nil) (by omega))
                          | natBig _ => cases hv0; simp [noObjBNVal] at hnoBN0
                          | erased | str _ | ctor _ _ _ _ => cases hv0
                      | str _ => cases hfit0'
                    | erased | ctor _ _ => cases hfit0'
                  | w64 =>
                    cases u with
                    | lit l =>
                      cases l with
                      | nat nU =>
                        have hu64D : bps.stFinal.base.demand.needU64Bitwise = true :=
                          bps.hDatasMarkW64 d D ci c.key fl k sh hD hval hci hkFl hfr
                        have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needU64 hu64D
                        have hu64 := fw.u8u64 ht64
                        have hkp := fw.kprim (Or.inr (Or.inr ht64))
                        cases hbn : bps.stFinal.needBigNat with
                        | true =>
                          have hn64 : nU < U64.base := by simpa [BigValFitsRep, hbn] using hfit0'
                          have hpO2U64 := bps.providesObjToU64 fw (Or.inr ⟨hdcF, hbn⟩)
                          obtain ⟨dK, rK, h1, ext1, hfnK, hrK⟩ :=
                            evalFnN_objToU64_fwd hu64 hkp hpO2U64 hwfObj0 hn64 hbvr0
                          refine ⟨dK + 1, rK, h1, ext1, ?_, .w64 hrK⟩
                          simp only [bigObjToDataFieldExpr, ↓reduceIte, callE, qualifyExprF,
                            qualifyExpr, Aiur.Generic.Expr.map, List.map]
                          have hq : qualifyName "obj_to_u64" = qualified "obj_to_u64" := rfl
                          rw [hq]
                          exact mkF_call hfnK (.cons (evLoad (dK + 1)) .nil) (by omega)
                        | false =>
                          have hnLim : nU < natLimit := by simpa [BigValFitsRep, hbn] using hfit0'
                          have hnoBN0 : noObjBNVal wobj0 = true := hnoBNFalse hbn hbvr0
                          generalize hv0 : Fir.Val.lit (.nat nU) = v' at hbvr0
                          cases hbvr0 with
                          | nat _ =>
                            cases hv0
                            refine ⟨3, u64WordOfNat F nU, h0, Heap.Extends.refl h0, ?_,
                              .w64 (isU64Val_u64WordOfNat (lt_trans hnLim (by unfold natLimit U64.base; omega)))⟩
                            simpa [bigObjToDataFieldExpr, hbn, TypedLower.objToDataFieldExpr] using
                              eval_matchObjN_fwd (evLoad 3) (by
                                simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                                have hq : qualifyName "UInt64::from_field" = "UInt64::from_field" := rfl
                                rw [hq]
                                exact mkF_call (hu64.u64_from_field_mk nU h0 hnLim)
                                  (.cons (.var (by simp)) .nil) (by omega))
                          | natBig _ => cases hv0; simp [noObjBNVal] at hnoBN0
                          | erased | str _ | ctor _ _ _ _ => cases hv0
                      | str _ => cases hfit0'
                    | erased | ctor _ _ => cases hfit0'
                  | «enum» ind =>
                    obtain ⟨ksE, cE, idxE, entryE, henumE, huEq, hmemE, atIdxE, keyEqE, harE⟩ := henum0' ind rfl
                    subst huEq
                    generalize hv0 : Fir.Val.ctor cE [] = v' at hbvr0
                    cases hbvr0 with
                    | ctor atIdx0 keyEq0 arEq0 hbvrs0 =>
                      cases hv0
                      cases hbvrs0
                      have hce1 := ctorEntry?_complete bps.keysNd atIdx0
                      have hce2 := ctorEntry?_complete bps.keysNd atIdxE
                      rw [keyEq0, ← keyEqE] at hce1
                      rw [hce1, Option.some.injEq, Prod.mk.injEq] at hce2
                      have evLoadE : EvalExprN world 0 [] bodyLoc
                          (qualifyExprF F (.load (vE (localName k)))) h0
                          (.construct objQName (ctorNameOf idxE cE.key) []) h0 := by
                        simpa [hce2.1] using evLoad 0
                      refine ⟨0, .construct (enumQName ind) (ctorNameOf idxE cE.key) [], h0, Heap.Extends.refl h0,
                        ?_, .enumVal henumE hmemE atIdxE keyEqE harE⟩
                      simpa [bigObjToDataFieldExpr, cx] using
                        eval_objToEnum_arms_fwd (feat := feat) (sched := sched) bps.keysNd bps.namesNd
                          henumE hmemE atIdxE keyEqE harE evLoadE
                    | erased | nat _ | natBig _ | str _ => cases hv0
                  | data d' =>
                    have hshMem : sh ∈ fl := List.mem_of_getElem? hkFl
                    have hrepEq := ((fastRepEnvOk_dataField hfok hD hct).2 sh hshMem).1
                    have hrepD' : repOf P cert feat sh = .data d' := by
                      unfold fr bigDataFieldRep at hfr
                      rw [hrepEq] at hfr
                      cases hr : repOf P cert feat sh with
                      | nat _ => rw [hr] at hfr; split at hfr <;> cases hfr
                      | data d'' => rw [hr] at hfr; cases hfr; rfl
                      | irr | w8 | w16 | w32 | w64 | «enum» _ | obj => rw [hr] at hfr; cases hfr
                    have hvalD' : fast.validDataArr.getD d' false = true := by
                      change (bigFast P cert).validDataArr.getD d' false = true
                      rw [fastRepEnvOk_validData hfok d']
                      exact TypedForward.repOf_eq_data_valid_fwd hrepD'
                    obtain ⟨dRec, wtyped, h1, ext1, hfnRec, hbtvrRec⟩ :=
                      ih d' u wobj0 h0 (hdep' u List.mem_cons_self) hvalD' (hdata0' d' rfl) hbvr0
                    refine ⟨dRec + 1, wtyped, h1, ext1, ?_, hbtvrRec⟩
                    simp only [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr, callE,
                      qualifyExprF, qualifyExpr, TypedGadgets.qualifyName_objToDataFnName,
                      Aiur.Generic.Expr.map, List.map]
                    exact mkF_call hfnRec (.cons (evLoad (dRec + 1)) .nil) (by omega)
                  | obj =>
                    refine ⟨0, wobj0, h0, Heap.Extends.refl h0, ?_, .obj hbvr0⟩
                    simpa [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr] using evLoad 0
              obtain ⟨dH, wtyped, h1, ext1, evTyped, hbtvrTyped⟩ := hHeadTyped
              by_cases hptrF : bigDataFieldNeedsPtr fast d fr = true
              · let addrF := h1.length
                let h2 := h1 ++ [wtyped]
                have ext12 : Heap.Extends h1 h2 := ⟨[wtyped], rfl⟩
                have hatF : h2[addrF]? = some wtyped := by simp [h2, addrF]
                have evField : EvalExprN world dH [] bodyLoc
                    (qualifyExprF F (if cx.dataFieldNeedsPtr d fr then
                      .store (bigObjToDataFieldExpr cx bps.stFinal.needBigNat fr loadE)
                      else bigObjToDataFieldExpr cx bps.stFinal.needBigNat fr loadE))
                    h0 (.ptr wtyped.type addrF) h2 := by
                  change EvalExprN world dH [] bodyLoc
                    (qualifyExprF F (if bigDataFieldNeedsPtr fast d fr then
                      .store (bigObjToDataFieldExpr cx bps.stFinal.needBigNat fr loadE)
                      else bigObjToDataFieldExpr cx bps.stFinal.needBigNat fr loadE))
                    h0 (.ptr wtyped.type addrF) h2
                  rw [hptrF]; simp only [↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                  exact .store evTyped
                obtain ⟨dT, wsT, h3, ext23, evTl, hbtvrTl⟩ :=
                  ihFl (k + 1) fstl pstl h2 hdrop' (by simp only [List.length_cons] at hkl; omega)
                    (by simp only [List.length_cons] at hflFs; omega)
                    (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hpsMatch (j + 1) (by simp; omega))
                    (fun j hj => by
                      have h1' := hfits' (j + 1) (by simp; omega)
                      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1')
                    (fun u' hu' => hdep' u' (List.mem_cons_of_mem _ hu'))
                    (BigNatWholeProof.BVRs.extend (ext1.trans ext12) hbvTl)
                refine ⟨max dH dT, .ptr wtyped.type addrF :: wsT, h3,
                  (ext1.trans ext12).trans ext23, ?_,
                  .consPtr hptrF (ext23.getElem?_eq hatF) (hbtvrTyped.extend (ext12.trans ext23)) hbtvrTl⟩
                simp only [List.length_cons, hRangeEq, List.zip_cons_cons, List.zipIdx_cons, List.map_cons]
                exact .cons (evField.mono (Nat.le_max_left _ _)) (evTl.mono (Nat.le_max_right _ _))
              · have hptrFF : bigDataFieldNeedsPtr fast d fr = false := Bool.eq_false_iff.mpr hptrF
                have evField : EvalExprN world dH [] bodyLoc
                    (qualifyExprF F (if cx.dataFieldNeedsPtr d fr then
                      .store (bigObjToDataFieldExpr cx bps.stFinal.needBigNat fr loadE)
                      else bigObjToDataFieldExpr cx bps.stFinal.needBigNat fr loadE))
                    h0 wtyped h1 := by
                  change EvalExprN world dH [] bodyLoc
                    (qualifyExprF F (if bigDataFieldNeedsPtr fast d fr then
                      .store (bigObjToDataFieldExpr cx bps.stFinal.needBigNat fr loadE)
                      else bigObjToDataFieldExpr cx bps.stFinal.needBigNat fr loadE))
                    h0 wtyped h1
                  rw [hptrFF]; simp only [Bool.false_eq_true, ↓reduceIte]; exact evTyped
                obtain ⟨dT, wsT, h2, ext12, evTl, hbtvrTl⟩ :=
                  ihFl (k + 1) fstl pstl h1 hdrop' (by simp only [List.length_cons] at hkl; omega)
                    (by simp only [List.length_cons] at hflFs; omega)
                    (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hpsMatch (j + 1) (by simp; omega))
                    (fun j hj => by
                      have h1' := hfits' (j + 1) (by simp; omega)
                      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1')
                    (fun u' hu' => hdep' u' (List.mem_cons_of_mem _ hu'))
                    (BigNatWholeProof.BVRs.extend ext1 hbvTl)
                refine ⟨max dH dT, wtyped :: wsT, h2, ext1.trans ext12, ?_,
                  .consInline hptrFF (hbtvrTyped.extend ext12) hbtvrTl⟩
                simp only [List.length_cons, hRangeEq, List.zip_cons_cons, List.zipIdx_cons, List.map_cons]
                exact .cons (evField.mono (Nat.le_max_left _ _)) (evTl.mono (Nat.le_max_right _ _))
        obtain ⟨dF, ws, h', ext', evArgs, hbtvrFields⟩ :=
          hEvalFields 0 fl fs ps h (by simp) (by simp) hlenFs (fun j _ => by simp)
            (fun j hj => ⟨hlenFs ▸ hj, by simpa using hfitsF j hj,
              by simpa using henumsF j hj, by simpa using hdatasF j hj⟩) hdepFs hbvrs
        have hRange0 : ((List.range fl.length).map fun j => localName (0 + j)) = fvars := by
          simp [fvars]
        rw [hRange0] at evArgs
        let fieldExprs : List Lower.Expr :=
          ((fl.zip fvars).zipIdx).map fun ((sh, fv), fi) =>
            let fr := cx.dataFieldRep d ci fi sh
            let typed := bigObjToDataFieldExpr cx bps.stFinal.needBigNat fr (.load (vE fv))
            if cx.dataFieldNeedsPtr d fr then .store typed else typed
        let nodeExpr : Lower.Expr := .construct (dataName d) (some []) nm fieldExprs
        let armBody : Lower.Expr := if cx.isPtrData d then .store nodeExpr else nodeExpr
        let armsRaw : List (Lower.Pat × Lower.Expr) :=
          D.ctors.zipIdx.filterMap fun ((k0, fl0), ci0) =>
            (cx.fast.ctorEntry? P k0).map fun (idx0, entry0) =>
              let nm0 := ctorNameOf idx0 entry0.key
              let fvars0 := (List.range fl0.length).map localName
              let fEs0 := ((fl0.zip fvars0).zipIdx).map fun ((sh, fv), fi) =>
                let fr := cx.dataFieldRep d ci0 fi sh
                let typed := bigObjToDataFieldExpr cx bps.stFinal.needBigNat fr (.load (vE fv))
                if cx.dataFieldNeedsPtr d fr then .store typed else typed
              let nd0 : Lower.Expr := .construct (dataName d) (some []) nm0 fEs0
              (pC nm0 (fvars0.map .bind), if cx.isPtrData d then .store nd0 else nd0)
        have hmemArm : (.construct (.named objQName []) nm (fvars.map .bind),
            qualifyExprF F armBody) ∈
            armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
          rw [List.mem_map]
          refine ⟨(pC nm (fvars.map .bind), armBody), ?_, ?_⟩
          · rw [List.mem_filterMap]
            refine ⟨((c.key, fl), ci), ?_, ?_⟩
            · have hget : D.ctors.zipIdx[ci]? = some ((c.key, fl), ci) := by
                rw [List.getElem?_zipIdx]; simp [hci]
              exact List.mem_of_getElem? hget
            · simp [hce, hnmEq, fvars, armBody, nodeExpr, fieldExprs]
          · simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj,
              Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]
        have hbefore : ∀ p b,
            (p, b) ∈ armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) →
            ∃ c0 vs0, p = .construct (.named objQName []) c0 (vs0.map .bind) ∧
              (c0 = nm → vs0 = fvars ∧ b = qualifyExprF F armBody) := by
          intro p b hm'
          obtain ⟨arm, harm, heqArm⟩ := List.mem_map.mp hm'
          obtain ⟨⟨⟨k0, fl0⟩, ci0⟩, hct0z, hfm⟩ := List.mem_filterMap.mp harm
          have hci0 : D.ctors[ci0]? = some (k0, fl0) := by
            obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.mp hct0z
            rw [List.getElem?_zipIdx] at hi0
            cases hg : D.ctors[i0]? with
            | none => simp [hg] at hi0
            | some pr =>
              simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi0
              obtain ⟨hpr, hciEq⟩ := hi0; subst hciEq; simpa [hpr] using hg
          have hct0 : (k0, fl0) ∈ D.ctors := List.mem_of_getElem? hci0
          have hce0Eq := (fastRepEnvOk_dataField hfok hD hct0).1
          cases hce0 : cx.fast.ctorEntry? P k0 with
          | none => simp [hce0] at hfm
          | some pr0 =>
            rcases pr0 with ⟨idx0, entry0⟩
            simp only [hce0, Option.map_some, Option.some.injEq] at hfm
            subst hfm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqArm
            refine ⟨ctorNameOf idx0 entry0.key, (List.range fl0.length).map localName, ?_, ?_⟩
            · simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj,
                Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]
            · intro hceq
              have hce0' : Lower.ctorEntry? P k0 = some (idx0, entry0) := hce0Eq ▸ hce0
              have ⟨atIdx0, keyEq0⟩ := ctorEntry?_sound hce0'
              have ⟨hidxEq, hentEq⟩ := ctorNameOf_inj_of_keys bps.namesNd atIdx0 atIdx (hceq.trans hnmEq.symm)
              subst hidxEq; subst hentEq
              have hk0Eq : k0 = c.key := keyEq0.symm.trans keyEq
              subst hk0Eq
              have hdn := fastRepEnvOk_dataCtorsNodup hfok
              obtain ⟨rfl, rfl⟩ := BigNatWholeProof.dataCtorsNodup_idx_eq hdn hD hci0 hci
              exact ⟨rfl, by simp [hnmEq, fvars, armBody, nodeExpr, fieldExprs]⟩
        have hsel := selectArm_ctor_nodup (world := world) (h := h) (ws := ps)
          (by simp [fvars, hpsLen]) hmemArm hbefore
        have evNode : EvalExprN world dF [] bodyLoc (qualifyExprF F nodeExpr) h
            (.construct (dataQName d) nm ws) h' := by
          simp only [nodeExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_dataName]
          rw [TypedForward.map_qualifyExprF_fwd]
          simpa [instanceName, Instance.symbol, fieldExprs, fvars] using
            (EvalExprN.construct (world := world) (d := dF) (types := []) (locals := bodyLoc)
              (name := dataQName d) (typeArgs := some []) (ctor := nm) (before := h) evArgs)
        by_cases hptrD : fast.isPtrData d = true
        · let addrD := h'.length
          let h'' := h' ++ [.construct (dataQName d) nm ws]
          have ext'' : Heap.Extends h' h'' := ⟨[.construct (dataQName d) nm ws], rfl⟩
          have hatD : h''[addrD]? = some (.construct (dataQName d) nm ws) := by simp [h'', addrD]
          refine ⟨dF, .ptr (.enum (dataQName d)) addrD, h'', ext'.trans ext'', .intro hprep ?_,
            .dataPtrVal hptrD hatD hD hci atIdx keyEq arEq hflLen (BTVRDataFields.extend ext'' hbtvrFields)⟩
          simp only [bigObjToDataFn, matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          rw [TypedForward.map_qualifyArmsF_fwd]
          refine .matchValue (.var (by simp [nm])) hsel ?_
          change EvalExprN world dF [] bodyLoc
            (qualifyExprF F (if fast.isPtrData d then .store nodeExpr else nodeExpr))
            h (.ptr (.enum (dataQName d)) addrD) h''
          rw [hptrD]; simp only [↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          simpa [qualifyExprF, Value.type] using EvalExprN.store evNode
        · have hptrDF : fast.isPtrData d = false := Bool.eq_false_iff.mpr hptrD
          refine ⟨dF, .construct (dataQName d) nm ws, h', ext', .intro hprep ?_,
            .dataVal hptrDF hD hci atIdx keyEq arEq hflLen hbtvrFields⟩
          simp only [bigObjToDataFn, matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          rw [TypedForward.map_qualifyArmsF_fwd]
          refine .matchValue (.var (by simp [nm])) hsel ?_
          change EvalExprN world dF [] bodyLoc
            (qualifyExprF F (if fast.isPtrData d then .store nodeExpr else nodeExpr))
            h (.construct (dataQName d) nm ws) h'
          rw [hptrDF]; simp only [Bool.false_eq_true, ↓reduceIte]; exact evNode

end BigHelpersFwd

/-! ## Section 4: Constructive Forward Coercions (`coerceBigE`) & Operand Lowering (`tArgBigE`) -/

section BigCoerceAndArgsFwd

variable {F : Type} [Field F] [DecidableEq F]

/-- Target value-shape precondition for constructive `BigNatLower.coerceBigE` forward simulation.
For non-`.obj` sources, `BigNatLower.isSafeCoerceBig` already guarantees every widening coercion is
total; this predicate supplies the target-shape witness needed when unboxing `.base .obj` into a
specific target representation (`.bigNat`, `.base .irr`, `.base (.enum ind)`, `.base (.data d)`). -/
def BFwdTargetOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (fast : FastRepEnv) (hasBN : Bool) : BigRep → Fir.Val → Prop
  | .bigNat, .lit (.nat _) => True
  | .bigNat, _ => False
  | .base .irr, .erased => True
  | .base .irr, _ => False
  | .base (.enum ind), .ctor c [] =>
      ∃ (ks : List CtorKey) (idx : Nat) (entry : Lam.CtorInfo),
        cert.enum? ind = some ks ∧ c.key ∈ ks ∧
        P.ctors[idx]? = some entry ∧ entry.key = c.key ∧ entry.arity = 0
  | .base (.enum _), _ => False
  | .base (.data d), v => BigValFitsData P cert plan fast hasBN d v
  | .base (.nat _), _ | .base .w8, _ | .base .w16, _ | .base .w32, _
  | .base .w64, _ | .base .obj, _ => True

theorem BFwdTargetOk.obj {P cert plan fast hasBN v} :
    BFwdTargetOk P cert plan fast hasBN (.base .obj) v := trivial

theorem BFwdTargetOk.bigNat {P cert plan fast hasBN n} :
    BFwdTargetOk P cert plan fast hasBN .bigNat (.lit (.nat n)) := trivial

theorem BFwdTargetOk.irr {P cert plan fast hasBN} :
    BFwdTargetOk P cert plan fast hasBN (.base .irr) .erased := trivial

theorem BFwdTargetOk.nat {P cert plan fast hasBN b v} :
    BFwdTargetOk P cert plan fast hasBN (.base (.nat b)) v := trivial

theorem BFwdTargetOk.w8 {P cert plan fast hasBN v} :
    BFwdTargetOk P cert plan fast hasBN (.base .w8) v := trivial

theorem BFwdTargetOk.w16 {P cert plan fast hasBN v} :
    BFwdTargetOk P cert plan fast hasBN (.base .w16) v := trivial

theorem BFwdTargetOk.w32 {P cert plan fast hasBN v} :
    BFwdTargetOk P cert plan fast hasBN (.base .w32) v := trivial

theorem BFwdTargetOk.w64 {P cert plan fast hasBN v} :
    BFwdTargetOk P cert plan fast hasBN (.base .w64) v := trivial

private theorem bBind_fwd_inv {α β : Type} {m : BLowerM α} {f : α → BLowerM β}
    {st st' : BState} {b : β} (h : (m >>= f) st = .ok (b, st')) :
    ∃ a st1, m st = .ok (a, st1) ∧ f a st1 = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases h1 : m st with
  | error _ => simp [h1] at h
  | ok r1 => rcases r1 with ⟨a, st1⟩; simp only [h1] at h; exact ⟨a, st1, rfl, h⟩

private theorem bLift_err_elim {α : Type} {fL : {β : Type} → Except String β → BLowerM β}
    {msg : String} {st st' : BState} {r : α}
    (h : fL (throw msg) st = .ok (r, st'))
    (hdef : ∀ {β : Type} (e : Except String β) s, fL e s =
      match e with | .ok a => .ok (a, s) | .error err => .error err) : False := by
  rw [hdef] at h; simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem bLiftBase_fwd_inv {α : Type} {fB : TLowerM α → BLowerM α}
    {m : TLowerM α} {st st' : BState} {a : α}
    (h : fB m st = .ok (a, st'))
    (hdef : ∀ (k : TLowerM α) (s : BState), fB k s =
      match k s.base with | .ok (x, b') => .ok (x, { s with base := b' }) | .error e => .error e) :
    ∃ b', m st.base = .ok (a, b') ∧ st' = { st with base := b' } := by
  rw [hdef] at h
  cases hm : m st.base with
  | error _ => simp [hm] at h
  | ok res =>
    rcases res with ⟨a', b'⟩
    simp only [hm, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨b', rfl, rfl⟩

private theorem tBind_fwd_inv {α β : Type} {m : TLowerM α} {f : α → TLowerM β}
    {st st' : TState} {b : β} (h : (m >>= f) st = .ok (b, st')) :
    ∃ a st1, m st = .ok (a, st1) ∧ f a st1 = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases h1 : m st with
  | error _ => simp [h1] at h
  | ok r1 => rcases r1 with ⟨a, st1⟩; simp only [h1] at h; exact ⟨a, st1, rfl, h⟩

private abbrev u32ToFieldExpr (e : Lower.Expr) : Lower.Expr :=
  callE "UInt32::compact_field" [callE "UInt32::compact" [e]]

private theorem eval_u32ToFieldE_fwd {world : World F} {d0 n : Nat}
    {locals : Environment F Nat} {h h1 : Heap F} {e : Lower.Expr} {w : SourceValue F}
    (hu32 : U32CoreFwdContracts world)
    (evE : EvalExprN world d0 [] locals (qualifyExprF F e) h w h1)
    (hw32 : isU32Val n w) :
    ∃ d1, d0 ≤ d1 ∧
      EvalExprN world d1 [] locals (qualifyExprF F (u32ToFieldExpr e)) h (.field (n : F)) h1 := by
  obtain ⟨dC, hC⟩ := hu32.compact_mk n w h1 hw32
  obtain ⟨dCF, hCF⟩ := hu32.compact_field_mk (n : F) h1
  let d1 := max d0 (max dC dCF + 1)
  refine ⟨d1, Nat.le_max_left _ _, ?_⟩
  simp only [u32ToFieldExpr, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
  have hqC : qualifyName "UInt32::compact" = "UInt32::compact" := rfl
  have hqCF : qualifyName "UInt32::compact_field" = "UInt32::compact_field" := rfl
  rw [hqC, hqCF]
  exact mkF_call hCF (.cons (mkF_call hC (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)) .nil) (by omega)

private theorem tMapM_enumArms_inv {α : Type} {f : CtorKey → TLowerM α}
    (hf : ∀ k s0 a s1, f k s0 = .ok (a, s1) → s1 = s0) :
    ∀ (ks : List CtorKey) (s0 s1 : TState) (as : List α),
      ks.mapM f s0 = .ok (as, s1) →
      s1 = s0 ∧
      (∀ k ∈ ks, ∃ a ∈ as, f k s0 = .ok (a, s0)) ∧
      (∀ a ∈ as, ∃ k ∈ ks, f k s0 = .ok (a, s0))
  | [], s0, s1, as, hm => by
    simp only [List.mapM, List.mapM.loop, List.reverse_nil, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | k :: kt, s0, s1, as, hm => by
    rw [List.mapM_cons] at hm
    obtain ⟨a0, sa, h0, hm⟩ := tBind_fwd_inv hm
    obtain ⟨atl, sb, htl, hm⟩ := tBind_fwd_inv hm
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    have hsa : sa = s0 := hf k s0 a0 sa h0
    rw [hsa] at h0 htl
    obtain ⟨hsb, hIn, hAll⟩ := tMapM_enumArms_inv hf kt s0 sb atl htl
    refine ⟨hsb, ?_, ?_⟩
    · intro k' hk'
      rcases List.mem_cons.mp hk' with rfl | hrest
      · exact ⟨a0, List.mem_cons_self, h0⟩
      · obtain ⟨a', ha', hfa'⟩ := hIn k' hrest
        exact ⟨a', List.mem_cons_of_mem _ ha', hfa'⟩
    · intro a' ha'
      rcases List.mem_cons.mp ha' with rfl | hrest
      · exact ⟨k, List.mem_cons_self, h0⟩
      · obtain ⟨k', hk', hfk'⟩ := hAll a' hrest
        exact ⟨k', List.mem_cons_of_mem _ hk', hfk'⟩

/-- Constructive forward simulation for the `liftBase (TypedLower.coerceE ...)` branch of
`BigNatLower.coerceBigE` on all remaining safe `(r1, r2)` base-representation pairs. -/
private theorem eval_baseCoerceE_safe_fwd
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    {r1 r2 : Rep} {e e' : Lower.Expr} {sb sb' : TState}
    (hne : r1 ≠ r2)
    (hnotW64Obj : ¬ (r1 = .w64 ∧ r2 = .obj))
    (hnotDataObj : ∀ d, ¬ (r1 = .data d ∧ r2 = .obj))
    (hnotObjData : ∀ d, ¬ (r1 = .obj ∧ r2 = .data d))
    (hco : TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } r1 r2 e sb = .ok (e', sb'))
    (hsafe : isSafeCoerceBig (.base r1) (.base r2) = true)
    (hdem : DemandLe sb'.demand bps.stFinal.base.demand)
    (hu32From : r1 = .w32 → lp.demand.needU32OfField = true ∨ (bigFast P cert).datasHasW32 = true ∨
      lp.tier = .u32 ∨ lp.tier = .u64)
    {d0 : Nat} {locals : Environment F Nat} {h h1 : Heap F} {v : Fir.Val} {w : SourceValue F}
    (htok : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat (.base r2) v)
    (evE : EvalExprN world d0 [] locals (qualifyExprF F e) h w h1)
    (hbtvr : BTVR P cert plan (bigFast P cert) h1 (.base r1) v w) :
    ∃ d1 w' h', d0 ≤ d1 ∧ Heap.Extends h1 h' ∧
      EvalExprN world d1 [] locals (qualifyExprF F e') h w' h' ∧
      BTVR P cert plan (bigFast P cert) h' (.base r2) v w' := by
  let feat := scanFeatures P
  let cx : TCx := { P, cert, feat, sched }
  have hneB : (r1 == r2) = false := beq_false_of_ne hne
  have hneBig : (BigRep.base r1 == BigRep.base r2) = false :=
    beq_false_of_ne (fun h => hne (by injection h))
  simp only [isSafeCoerceBig, hneBig, Bool.false_eq_true, ↓reduceIte] at hsafe
  unfold TypedLower.coerceE at hco
  simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hco
  have go :
      ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α)
        (fF : TLowerM String) (fM : (Demand → Demand) → TLowerM Unit)
        (fU32F : Lower.Expr → Lower.Expr),
        (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error err => .error err) →
        (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (∀ x, fU32F x = u32ToFieldExpr x) →
        (match r1, r2 with
        | .nat a, .nat b => (if a ≤ b then pure e else pure e : TLowerM Lower.Expr)
        | .w8, .nat _ | .w8, .w16 => pure e
        | .w16, .nat _ => pure e
        | .nat a, .w8 =>
          if a ≤ 256 then pure e
          else do fM fun d => { d with needCheckU56 := true }
                  let tmp ← fF
                  return letE tmp e (seqE (callE "check_u8" [vE tmp]) (vE tmp))
        | .nat a, .w16 =>
          if a ≤ 65536 then pure e
          else do fM fun d => { d with needCheckU16 := true }
                  let tmp ← fF
                  return letE tmp e (seqE (callE "check_u16" [vE tmp]) (vE tmp))
        | .nat _, .w32 | .w8, .w32 | .w16, .w32 => do
          fM fun d => { d with needU32OfField := true }
          return callE "u32_of_field" [e]
        | .w32, .nat _ | .w32, .w8 | .w32, .w16 => pure (fU32F e)
        | .nat _, .w64 | .w8, .w64 | .w16, .w64 => do
          fM fun d => { d with needU64Bitwise := true }
          return callE "UInt64::from_field" [e]
        | .w64, .nat _ | .w64, .w8 | .w64, .w16 => do
          fM fun d => { d with needU64Bitwise := true }
          return callE "UInt64::to_field" [e]
        | .w32, .w64 => do
          fM fun d => { d with needU64Bitwise := true }
          return callE "UInt64::from_field" [fU32F e]
        | .w64, .w32 => do
          fM fun d => { d with needU64Bitwise := true }
          let tmp ← fF
          return letE tmp e <| callE "UInt32::from_bytes"
            [.array [.index (vE tmp) 0, .index (vE tmp) 1, .index (vE tmp) 2, .index (vE tmp) 3]]
        | .irr, .obj => do fM fun d => { d with needObj := true }; return seqE e erasedE
        | .nat _, .obj | .w8, .obj | .w16, .obj => do
          fM fun d => { d with needObj := true }; return natE e
        | .w32, .obj => do
          fM fun d => { d with needObj := true }; return natE (fU32F e)
        | .w64, .obj => do
          fM fun d => { d with needObj := true, needU64Bitwise := true }
          return natE (callE "UInt64::to_field" [e])
        | .enum ind, .obj => do
          fM fun d => { d with needObj := true }
          let some ks := cx.cert.enum? ind | fL (throw s!"coerce: unknown enum {ind}")
          let arms ← ks.mapM fun k => do
            let some (idx, entry) := cx.ctorEntry? k | fL (throw "coerce enum: missing ctor")
            let nm := ctorNameOf idx entry.key
            return ((Aiur.Generic.Pattern.construct (.named (enumName ind) []) nm [] : Lower.Pat), mk nm [])
          return matchE e arms
        | .data d, .obj =>
          if validData cx.P cx.cert d then do
            fM fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || TypedLower.datasHasW32 cx }
            return callE (dataToObjFnName d) [e]
          else fL (throw s!"coerce: invalid data {d}")
        | .obj, .irr => do
          fM fun d => { d with needObj := true }
          return matchE e [(pC "E" [], .tuple [])]
        | .obj, .nat _ | .obj, .w8 | .obj, .w16 => do
          fM fun d => { d with needObj := true }
          let tmp ← fF
          return matchE e [(pN (.bind tmp), vE tmp)]
        | .obj, .w32 => do
          fM fun d => { d with needObj := true, needU32OfField := true }
          let tmp ← fF
          return matchE e [(pN (.bind tmp), callE "u32_of_field" [vE tmp])]
        | .obj, .w64 => do
          fM fun d => { d with needObj := true, needU64Bitwise := true }
          let tmp ← fF
          return matchE e [(pN (.bind tmp), callE "UInt64::from_field" [vE tmp])]
        | .obj, .enum ind => do
          fM fun d => { d with needObj := true }
          let some ks := cx.cert.enum? ind | fL (throw s!"coerce: unknown enum {ind}")
          let arms ← ks.mapM fun k => do
            let some (idx, entry) := cx.ctorEntry? k | fL (throw "coerce obj→enum: missing ctor")
            let nm := ctorNameOf idx entry.key
            return (pC nm [], (Aiur.Generic.Expr.construct (enumName ind) (some []) nm [] : Lower.Expr))
          return matchE e arms
        | .obj, .data d =>
          if validData cx.P cx.cert d then do
            fM fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || TypedLower.datasHasW32 cx }
            return callE (objToDataFnName d) [e]
          else fL (throw s!"coerce: invalid data {d}")
        | _, _ => fL (throw s!"unsupported coercion from {reprStr r1} to {reprStr r2}")) sb = .ok (e', sb') →
        ∃ d1 w' h', d0 ≤ d1 ∧ Heap.Extends h1 h' ∧
          EvalExprN world d1 [] locals (qualifyExprF F e') h w' h' ∧
          BTVR P cert plan (bigFast P cert) h' (.base r2) v w' := by
    intro fL fF fM fU32F hfL hfF hfM hfU32F h0
    have mkU32OfField : ∀ {n : Nat},
        n < U32.base →
        (do fM fun d => { d with needU32OfField := true }; pure (callE "u32_of_field" [e])) sb = .ok (e', sb') →
        v = .lit (.nat n) → w = .field (n : F) →
        ∃ d1 w' h', d0 ≤ d1 ∧ Heap.Extends h1 h' ∧
          EvalExprN world d1 [] locals (qualifyExprF F e') h w' h' ∧
          BTVR P cert plan (bigFast P cert) h' (.base .w32) v w' := by
      intro n hn32 hm hvEq hwEq
      subst hvEq; subst hwEq
      simp only [bind, StateT.bind, Except.bind, hfM, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hu32F : bps.stFinal.base.demand.needU32OfField = true := hdem.needU32OfField rfl
      have hu32LP : lp.demand.needU32OfField = true := bps.hDemand.symm ▸ hu32F
      obtain ⟨dU, rU, hrU, hfnU⟩ := evalFnN_u32OfField_fwd fw.hints (fw.u32Core (Or.inl hu32LP))
        (bps.providesU32OfField fw hu32F) hn32 h1
      let d1 := max d0 (dU + 1)
      refine ⟨d1, rU, h1, Nat.le_max_left _ _, Heap.Extends.refl _, ?_, .w32 hrU⟩
      simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
      have hq : qualifyName "u32_of_field" = qualified "u32_of_field" := rfl
      rw [hq]
      exact mkF_call hfnU (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
    have mkU64OfField : ∀ {n : Nat},
        n < natLimit →
        (do fM fun d => { d with needU64Bitwise := true }; pure (callE "UInt64::from_field" [e])) sb = .ok (e', sb') →
        v = .lit (.nat n) → w = .field (n : F) →
        ∃ d1 w' h', d0 ≤ d1 ∧ Heap.Extends h1 h' ∧
          EvalExprN world d1 [] locals (qualifyExprF F e') h w' h' ∧
          BTVR P cert plan (bigFast P cert) h' (.base .w64) v w' := by
      intro n hnLim hm hvEq hwEq
      subst hvEq; subst hwEq
      simp only [bind, StateT.bind, Except.bind, hfM, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hu64F : bps.stFinal.base.demand.needU64Bitwise = true := hdem.needU64Bitwise rfl
      have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needU64 hu64F
      let d1 := max d0 3
      refine ⟨d1, u64WordOfNat F n, h1, Nat.le_max_left _ _, Heap.Extends.refl _, ?_,
        .w64 (isU64Val_u64WordOfNat (lt_trans hnLim (by unfold natLimit U64.base; omega)))⟩
      simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
      have hq : qualifyName "UInt64::from_field" = "UInt64::from_field" := rfl
      rw [hq]
      exact mkF_call ((fw.u8u64 ht64).u64_from_field_mk n h1 hnLim)
        (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
    have mkFieldToObj : ∀ {n : Nat},
        n < natLimit →
        (do fM fun d => { d with needObj := true }; pure (natE e)) sb = .ok (e', sb') →
        v = .lit (.nat n) → w = .field (n : F) →
        ∃ d1 w' h', d0 ≤ d1 ∧ Heap.Extends h1 h' ∧
          EvalExprN world d1 [] locals (qualifyExprF F e') h w' h' ∧
          BTVR P cert plan (bigFast P cert) h' (.base .obj) v w' := by
      intro n hnLim hm hvEq hwEq
      subst hvEq; subst hwEq
      simp only [bind, StateT.bind, Except.bind, hfM, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨d0, .construct objQName "N" [.field (n : F)], h1, Nat.le_refl _, Heap.Extends.refl _,
        ?_, .obj (.nat hnLim)⟩
      simpa [natE, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj,
        instanceName, Instance.symbol] using
        (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
          (name := objQName) (typeArgs := some []) (ctor := "N") (before := h) (.cons evE .nil))
    cases r1 with
    | irr =>
      cases hbtvr
      cases r2 with
      | obj =>
        simp only [bind, StateT.bind, Except.bind, hfM, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        refine ⟨d0, .construct objQName "E" [], h1, Nat.le_refl _, Heap.Extends.refl _, ?_, .obj .erased⟩
        simp only [seqE, erasedE, mk, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map, qualifyName_obj, Option.map_some, List.map]
        exact mkF_let_wild evE (by
          simpa [instanceName, Instance.symbol] using
            (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
              (name := objQName) (typeArgs := some []) (ctor := "E") (before := h1) .nil))
      | _ => simp at hsafe
    | nat a =>
      cases hbtvr with
      | nat hnA =>
        rename_i n
        have hnLim : n < natLimit := lt_of_lt_of_le hnA (Nat.min_le_right _ _)
        cases r2 with
        | nat b =>
          have hab : min a natLimit ≤ min b natLimit := of_decide_eq_true hsafe
          have heEq : e' = e := by
            by_cases hle : a ≤ b <;>
              (simp only [hle, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq] at h0; exact h0.1.symm)
          subst heEq
          exact ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, evE,
            .nat (lt_of_lt_of_le hnA hab)⟩
        | w8 =>
          have ha256 : min a natLimit ≤ 256 := of_decide_eq_true hsafe
          have haLe : a ≤ 256 := by unfold natLimit at ha256; omega
          simp only [haLe, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h0
          obtain ⟨rfl, _⟩ := h0
          exact ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, evE,
            .w8 (lt_of_lt_of_le hnA ha256)⟩
        | w16 =>
          have ha65 : min a natLimit ≤ 65536 := of_decide_eq_true hsafe
          have haLe : a ≤ 65536 := by unfold natLimit at ha65; omega
          simp only [haLe, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h0
          obtain ⟨rfl, _⟩ := h0
          exact ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, evE,
            .w16 (lt_of_lt_of_le hnA ha65)⟩
        | w32 =>
          have ha32 : min a natLimit ≤ 2 ^ 32 := of_decide_eq_true hsafe
          exact mkU32OfField (lt_of_lt_of_le hnA (by unfold U32.base; omega)) h0 rfl rfl
        | w64 => exact mkU64OfField hnLim h0 rfl rfl
        | obj => exact mkFieldToObj hnLim h0 rfl rfl
        | irr | «enum» _ | data _ => simp at hsafe
    | w8 =>
      cases hbtvr with
      | w8 hn8 =>
        rename_i n
        have hnLim : n < natLimit := lt_trans hn8 (by unfold natLimit; omega)
        cases r2 with
        | nat b =>
          have hb : 256 ≤ min b natLimit := of_decide_eq_true hsafe
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, _⟩ := h0
          exact ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, evE,
            .nat (lt_of_lt_of_le hn8 hb)⟩
        | w16 =>
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, _⟩ := h0
          exact ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, evE, .w16 (by omega)⟩
        | w32 => exact mkU32OfField (by unfold U32.base; omega) h0 rfl rfl
        | w64 => exact mkU64OfField hnLim h0 rfl rfl
        | obj => exact mkFieldToObj hnLim h0 rfl rfl
        | irr | w8 | «enum» _ | data _ => simp at hsafe
    | w16 =>
      cases hbtvr with
      | w16 hn16 =>
        rename_i n
        have hnLim : n < natLimit := lt_trans hn16 (by unfold natLimit; omega)
        cases r2 with
        | nat b =>
          have hb : 65536 ≤ min b natLimit := of_decide_eq_true hsafe
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, _⟩ := h0
          exact ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, evE,
            .nat (lt_of_lt_of_le hn16 hb)⟩
        | w32 => exact mkU32OfField (by unfold U32.base; omega) h0 rfl rfl
        | w64 => exact mkU64OfField hnLim h0 rfl rfl
        | obj => exact mkFieldToObj hnLim h0 rfl rfl
        | irr | w8 | w16 | «enum» _ | data _ => simp at hsafe
    | w32 =>
      cases hbtvr with
      | w32 hw32 =>
        rename_i n
        have hn32 : n < U32.base := by
          obtain ⟨b0, b1, b2, b3, h0', h1', h2', h3', rfl, _⟩ := hw32
          unfold U32.pack U32.base; omega
        have hnLim : n < natLimit := lt_trans hn32 (by unfold U32.base natLimit; omega)
        cases r2 with
        | nat b =>
          have hb : 2 ^ 32 ≤ min b natLimit := of_decide_eq_true hsafe
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, _⟩ := h0
          rw [hfU32F]
          obtain ⟨d1, hd1, evF⟩ := eval_u32ToFieldE_fwd (fw.u32Core (hu32From rfl)) evE hw32
          exact ⟨d1, .field (n : F), h1, hd1, Heap.Extends.refl _, evF,
            .nat (lt_of_lt_of_le hn32 (by unfold U32.base; exact hb))⟩
        | w64 =>
          simp only [bind, StateT.bind, Except.bind, hfM, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          rw [hfU32F]
          have hu64F : bps.stFinal.base.demand.needU64Bitwise = true := hdem.needU64Bitwise rfl
          have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needU64 hu64F
          obtain ⟨dF, hdF, evF⟩ :=
            eval_u32ToFieldE_fwd (fw.u32Core (Or.inr (Or.inr (Or.inr ht64)))) evE hw32
          let d1 := max dF 3
          refine ⟨d1, u64WordOfNat F n, h1, le_trans hdF (Nat.le_max_left _ _),
            Heap.Extends.refl _, ?_, .w64 (isU64Val_u64WordOfNat (by unfold U32.base U64.base at *; omega))⟩
          have hq : qualifyName "UInt64::from_field" = "UInt64::from_field" := rfl
          simpa [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hq] using
            mkF_call ((fw.u8u64 ht64).u64_from_field_mk n h1 hnLim)
              (.cons (evF.mono (Nat.le_max_left _ _)) .nil) (by omega)
        | obj =>
          simp only [bind, StateT.bind, Except.bind, hfM, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          rw [hfU32F]
          obtain ⟨d1, hd1, evF⟩ := eval_u32ToFieldE_fwd (fw.u32Core (hu32From rfl)) evE hw32
          refine ⟨d1, .construct objQName "N" [.field (n : F)], h1, hd1, Heap.Extends.refl _,
            ?_, .obj (.nat hnLim)⟩
          simpa [natE, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj,
            instanceName, Instance.symbol] using
            (EvalExprN.construct (world := world) (d := d1) (types := []) (locals := locals)
              (name := objQName) (typeArgs := some []) (ctor := "N") (before := h) (.cons evF .nil))
        | irr | w8 | w16 | w32 | «enum» _ | data _ => simp at hsafe
    | «enum» ind =>
      cases hbtvr with
      | enumVal henum hmem atIdx keyEq har =>
        rename_i ks c idx entry
        cases r2 with
        | obj =>
          obtain ⟨_, s1, h1m, h0⟩ := tBind_fwd_inv h0
          simp only [hfM, Except.ok.injEq, Prod.mk.injEq] at h1m
          obtain ⟨_, rfl⟩ := h1m
          simp only [cx, henum] at h0
          obtain ⟨arms, s2, hmap, h0⟩ := tBind_fwd_inv h0
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          have hStepEq : ∀ k s0 a s',
              (match cx.ctorEntry? k with
               | some (idx0, entry0) =>
                 pure ((Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx0 entry0.key) [] : Lower.Pat),
                   mk (ctorNameOf idx0 entry0.key) [])
               | _ => fL (throw "coerce enum: missing ctor")) s0 = .ok (a, s') → s' = s0 := by
            intro k s0 a s' hs
            cases hce0 : cx.ctorEntry? k with
            | none => simp only [hce0, hfL, throw, throwThe, MonadExceptOf.throw] at hs; cases hs
            | some pr0 =>
              rw [hce0] at hs
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
              exact hs.2.symm
          obtain ⟨_, hIn, hAll⟩ := tMapM_enumArms_inv hStepEq ks _ s2 arms hmap
          obtain ⟨armC, hmemRaw, harmEq⟩ := hIn c.key hmem
          have hceC : cx.ctorEntry? c.key = some (idx, entry) := by
            change Lower.ctorEntry? P c.key = some (idx, entry)
            rw [← keyEq]; exact ctorEntry?_complete bps.keysNd atIdx
          rw [hceC] at harmEq
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harmEq
          obtain ⟨harmEq, _⟩ := harmEq
          let nm := ctorNameOf idx c.key
          have hnmEq : ctorNameOf idx entry.key = nm := by rw [keyEq]
          have hmemArm : (.construct (.named (enumQName ind) []) nm ([] : List (Aiur.Generic.Pattern F)),
              qualifyExprF F (mk nm [])) ∈
              arms.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
            rw [List.mem_map]; refine ⟨armC, hmemRaw, ?_⟩
            rw [← harmEq, hnmEq]
            simp [qualifyPatF, qualifyPat, qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map]
          have hbefore : ∀ p b,
              (p, b) ∈ arms.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) →
              ∃ (c0 : String) (vs0 : List String),
                p = .construct (.named (enumQName ind) []) c0 (vs0.map .bind) ∧
                (c0 = nm → vs0 = [] ∧ b = qualifyExprF F (mk nm [])) := by
            intro p b hm'
            obtain ⟨arm0, harm0, heq0⟩ := List.mem_map.mp hm'
            obtain ⟨k0, _, hfk0⟩ := hAll arm0 harm0
            cases hce0 : cx.ctorEntry? k0 with
            | none => simp only [hce0, hfL, throw, throwThe, MonadExceptOf.throw] at hfk0; cases hfk0
            | some pr0 =>
              rcases pr0 with ⟨idx0, entry0⟩
              rw [hce0] at hfk0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfk0
              rw [← hfk0.1] at heq0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq0
              refine ⟨ctorNameOf idx0 entry0.key, [], ?_, ?_⟩
              · simp [qualifyPatF, qualifyPat, qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map]
              · intro hceq; exact ⟨rfl, by rw [hceq]⟩
          have hsel := selectArm_ctor_nodup (world := world) (h := h1) (vars := []) (ws := []) rfl hmemArm hbefore
          refine ⟨d0, .construct objQName nm [], h1, Nat.le_refl _, Heap.Extends.refl _, ?_,
            .obj (.ctor atIdx keyEq (by simp [har]) .nil)⟩
          simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          rw [TypedForward.map_qualifyArmsF_fwd]
          refine .matchValue evE hsel ?_
          simp only [mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj, List.map]
          simpa [instanceName, Instance.symbol] using
            (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
              (name := objQName) (typeArgs := some []) (ctor := nm) (before := h1) .nil)
        | _ => simp at hsafe
    | obj =>
      cases hbtvr with
      | obj hbvr =>
        cases r2 with
        | irr =>
          cases v with
          | erased =>
            cases hbvr
            simp only [bind, StateT.bind, Except.bind, hfM, pure, StateT.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            refine ⟨d0, .tuple [], h1, Nat.le_refl _, Heap.Extends.refl _, ?_, .irr⟩
            simp only [matchE, pC, objTy, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
              qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
            have hsel : SourceSemantics.selectArm world [] h1 (.construct objQName "E" [])
                [(.construct (.named objQName []) "E" [], .tuple [])] =
                .ok (some ([], .tuple [])) := by
              simp only [SourceSemantics.selectArm, bind, Except.bind]
              have hhit := matchPat_construct_binds (world := world) (h := h1)
                (enumNm := objQName) (ctorNm := "E") (vars := []) (ws := []) rfl
              rw [show List.map Generic.Pattern.bind ([] : List String) = [] from rfl] at hhit
              rw [hhit]; rfl
            exact .matchValue evE hsel (.tuple .nil)
          | lit _ | ctor _ _ => cases htok
        | «enum» ind =>
          cases v with
          | ctor c fs =>
            cases fs with
            | cons _ _ => cases htok
            | nil =>
              obtain ⟨ks, idx, entry, henum, hmem, atIdx, keyEq, har⟩ := htok
              generalize hv0 : Fir.Val.ctor c [] = v' at hbvr
              cases hbvr with
              | erased | nat _ | natBig _ | str _ => cases hv0
              | ctor atIdx0 keyEq0 arEq0 hbvrs0 =>
                cases hv0; cases hbvrs0
                have hce1 := ctorEntry?_complete bps.keysNd atIdx0
                have hce2 := ctorEntry?_complete bps.keysNd atIdx
                rw [keyEq0, ← keyEq] at hce1
                rw [hce1, Option.some.injEq, Prod.mk.injEq] at hce2
                have evE' : EvalExprN world d0 [] locals (qualifyExprF F e) h
                    (.construct objQName (ctorNameOf idx c.key) []) h1 := by
                  simpa [hce2.1] using evE
                obtain ⟨_, s1, h1m, h0⟩ := tBind_fwd_inv h0
                simp only [hfM, Except.ok.injEq, Prod.mk.injEq] at h1m
                obtain ⟨_, rfl⟩ := h1m
                simp only [cx, henum] at h0
                obtain ⟨arms, s2, hmap, h0⟩ := tBind_fwd_inv h0
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
                obtain ⟨rfl, rfl⟩ := h0
                have hStepEq : ∀ k s0 a s',
                    (match cx.ctorEntry? k with
                     | some (idx', entry') =>
                       pure (pC (ctorNameOf idx' entry'.key) [],
                         (Aiur.Generic.Expr.construct (enumName ind) (some []) (ctorNameOf idx' entry'.key) [] : Lower.Expr))
                     | _ => fL (throw "coerce obj→enum: missing ctor")) s0 = .ok (a, s') →
                    s' = s0 := by
                  intro k s0 a s' hs
                  cases hce0 : cx.ctorEntry? k with
                  | none => simp only [hce0, hfL, throw, throwThe, MonadExceptOf.throw] at hs; cases hs
                  | some pr0 =>
                    rw [hce0] at hs
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
                    exact hs.2.symm
                obtain ⟨_, hIn, hAll⟩ := tMapM_enumArms_inv hStepEq ks _ s2 arms hmap
                obtain ⟨armC, hmemRaw, harmEq⟩ := hIn c.key hmem
                have hceC : cx.ctorEntry? c.key = some (idx, entry) := by
                  change Lower.ctorEntry? P c.key = some (idx, entry)
                  rw [← keyEq]; exact ctorEntry?_complete bps.keysNd atIdx
                rw [hceC] at harmEq
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harmEq
                obtain ⟨harmEq, _⟩ := harmEq
                let nm := ctorNameOf idx c.key
                have hnmEq : ctorNameOf idx entry.key = nm := by rw [keyEq]
                have hmemArm : (.construct (.named objQName []) nm ([] : List (Aiur.Generic.Pattern F)),
                    qualifyExprF F (.construct (enumName ind) (some []) nm [])) ∈
                    arms.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
                  rw [List.mem_map]; refine ⟨armC, hmemRaw, ?_⟩
                  rw [← harmEq, hnmEq]
                  simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map]
                have hbefore : ∀ p b,
                    (p, b) ∈ arms.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) →
                    ∃ (c0 : String) (vs0 : List String),
                      p = .construct (.named objQName []) c0 (vs0.map .bind) ∧
                      (c0 = nm → vs0 = [] ∧ b = qualifyExprF F (.construct (enumName ind) (some []) nm [])) := by
                  intro p b hm'
                  obtain ⟨arm0, harm0, heq0⟩ := List.mem_map.mp hm'
                  obtain ⟨k0, _, hfk0⟩ := hAll arm0 harm0
                  cases hce0 : cx.ctorEntry? k0 with
                  | none => simp only [hce0, hfL, throw, throwThe, MonadExceptOf.throw] at hfk0; cases hfk0
                  | some pr0 =>
                    rcases pr0 with ⟨idx', entry'⟩
                    rw [hce0] at hfk0
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfk0
                    rw [← hfk0.1] at heq0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq0
                    refine ⟨ctorNameOf idx' entry'.key, [], ?_, ?_⟩
                    · simp [pC, objTy, qualifyPatF, qualifyPat, qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map]
                    · intro hceq; exact ⟨rfl, by rw [hceq]⟩
                have hsel := selectArm_ctor_nodup (world := world) (h := h1) (vars := []) (ws := []) rfl hmemArm hbefore
                refine ⟨d0, .construct (enumQName ind) nm [], h1, Nat.le_refl _, Heap.Extends.refl _, ?_,
                  .enumVal henum hmem atIdx keyEq har⟩
                simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                rw [TypedForward.map_qualifyArmsF_fwd]
                refine .matchValue evE' hsel ?_
                simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_enumName, List.map]
                simpa [instanceName, Instance.symbol] using
                  (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
                    (name := enumQName ind) (typeArgs := some []) (ctor := nm) (before := h1) .nil)
          | erased | lit _ => cases htok
        | data d => exact False.elim (hnotObjData d ⟨rfl, rfl⟩)
        | _ => simp at hsafe
    | w64 =>
      cases r2 with
      | obj => exact False.elim (hnotW64Obj ⟨rfl, rfl⟩)
      | _ => simp at hsafe
    | data d =>
      cases r2 with
      | obj => exact False.elim (hnotDataObj d ⟨rfl, rfl⟩)
      | _ => simp at hsafe
  refine go _ _ _ _ ?_ ?_ ?_ ?_ hco
  · intro α r s; cases r <;> rfl
  · intro _; rfl
  · intro _ _; rfl
  · intro _; rfl

omit [DecidableEq F] in
private theorem repLimbsC_toRepLimbs {h : Heap F} {n : Nat} {p : SourceValue F}
    (hc : RepLimbsC h n p) : RepLimbs h n p :=
  let ⟨ls, hr, hv, _⟩ := hc; ⟨ls, hr, hv⟩

/-- **Constructive Forward Simulation of `BigNatLower.coerceBigE`**:
under `BigNatLower.isSafeCoerceBig fromR toR = true` (the per-coercion condition checked by
`BigNatLower.noNarrowingCoerceBig`), every lowered coercion simulates forward from `BTVR ... fromR`
to `BTVR ... toR` with heap monotonicity and explicit depth bound. -/
theorem eval_coerceBigE_complete (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hbnOk : lpHasObjBN lp = true ∨ ∀ {v : Fir.Val} {w : SourceValue F} {h : Heap F},
      BVR P objQName bytesQName h v w → noObjBNVal w = true)
    (hnoBNFalse : bps.stFinal.needBigNat = false → ∀ {v : Fir.Val} {w : SourceValue F} {h : Heap F},
      BVR P objQName bytesQName h v w → noObjBNVal w = true)
    {fromR toR : BigRep} {e e' : Lower.Expr} {st st' : BState}
    (hco : coerceBigE (BigCx.mk { P := P, cert := cert, feat := scanFeatures P, sched := sched }
      plan (bigFast P cert)) fromR toR e st = .ok (e', st'))
    (hsafe : isSafeCoerceBig fromR toR = true)
    (hBLe : BStateLe st' bps.stFinal)
    (hu32From : fromR = .base .w32 → lp.demand.needU32OfField = true ∨
      (bigFast P cert).datasHasW32 = true ∨ lp.tier = .u32 ∨ lp.tier = .u64)
    {d0 : Nat} {locals : Environment F Nat} {h h1 : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hlimNoBN : bps.stFinal.needBigNat = false → ValWithinLimit v)
    (htok : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat toR v)
    (evE : EvalExprN world d0 [] locals (qualifyExprF F e) h w h1)
    (hbtvr : BTVR P cert plan (bigFast P cert) h1 fromR v w) :
    ∃ d1 w' h', d0 ≤ d1 ∧ Heap.Extends h1 h' ∧
      EvalExprN world d1 [] locals (qualifyExprF F e') h w' h' ∧
      BTVR P cert plan (bigFast P cert) h' toR v w' := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  unfold coerceBigE at hco
  by_cases hsame : (fromR == toR) = true
  · have heq : fromR = toR := beq_iff_eq.mp hsame
    subst heq
    simp only [hsame, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hco
    obtain ⟨rfl, _⟩ := hco
    exact ⟨d0, w, h1, Nat.le_refl _, Heap.Extends.refl _, evE, hbtvr⟩
  · have hsameF : (fromR == toR) = false := Bool.eq_false_iff.mpr hsame
    have hsafeOrig : isSafeCoerceBig fromR toR = true := hsafe
    simp only [hsameF, Bool.false_eq_true, ↓reduceIte] at hco
    simp only [isSafeCoerceBig, hsameF, Bool.false_eq_true, ↓reduceIte] at hsafe
    have mkMarkBig : ∀ {fM : BLowerM Unit} {s1 : BState},
        fM st = .ok ((), s1) →
        (∀ (s : BState), fM s = .ok ((), { s with
          needBigNat := true
          base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
        s1.needBigNat = true := fun hm hd => by
      rw [hd] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); rfl
    cases fromR with
    | bigNat =>
      cases hbtvr with
      | bigNat hlim =>
        rename_i n
        cases toR with
        | bigNat => exact absurd (beq_self_eq_true _) hsame
        | base r2 =>
          cases r2 with
          | obj =>
            obtain ⟨_, s1, h1m, hco⟩ := bBind_fwd_inv hco
            have hflags : s1.needBigNat = true ∧ s1.needKlimbsToObj = true := by
              have hdef : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ (s : BState), fM s = .ok ((), { s with
                    needBigNat := true
                    needKlimbsToObj := true
                    base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  s1.needBigNat = true ∧ s1.needKlimbsToObj = true := fun _ hm hd => by
                rw [hd] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact ⟨rfl, rfl⟩
              exact hdef _ h1m (fun _ => rfl)
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            have hbn : bps.stFinal.needBigNat = true := hBLe.flags.needBigNat hflags.1
            have hk2o : bps.stFinal.needKlimbsToObj = true := hBLe.flags.needKlimbsToObj hflags.2
            have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbn
            obtain ⟨dK, wobj, h', ext', hfnK, hbvrK⟩ :=
              evalFnN_klimbsToObj_fwd fc (fw.u8u64 ht64) (fw.kprim (Or.inr (Or.inr ht64)))
                (bps.providesKlimbsSingleToObj fw (Or.inl hk2o))
                (bps.providesKlimbsToObj fw (Or.inl hk2o)) hlim
            let d1 := max d0 (dK + 1)
            refine ⟨d1, wobj, h', Nat.le_max_left _ _, ext', ?_, .obj hbvrK⟩
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
            have hq : qualifyName "klimbs_to_obj" = qualified "klimbs_to_obj" := rfl
            rw [hq]
            exact mkF_call hfnK (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
          | _ => simp at hsafe
    | base r1 =>
      cases toR with
      | bigNat =>
        cases r1 with
        | nat a =>
          cases hbtvr with
          | nat hnA =>
            rename_i n
            have hnLim : n < natLimit := lt_of_lt_of_le hnA (Nat.min_le_right _ _)
            obtain ⟨_, s1, h1m, hco⟩ := bBind_fwd_inv hco
            have hbn1 : s1.needBigNat = true := mkMarkBig h1m (fun _ => rfl)
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat (hBLe.flags.needBigNat hbn1)
            obtain ⟨dK, pK, h', ext', hfnK, hlimK⟩ :=
              (fw.kprim (Or.inr (Or.inr ht64))).klimbs_of_field_mk n h1 hnLim
            let d1 := max d0 (dK + 1)
            refine ⟨d1, pK, h', Nat.le_max_left _ _, ext', ?_, .bigNat (repLimbsC_toRepLimbs hlimK)⟩
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
            have hq : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
            rw [hq]
            exact mkF_call hfnK (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
        | w8 =>
          cases hbtvr with
          | w8 hn8 =>
            rename_i n
            have hnLim : n < natLimit := lt_trans hn8 (by unfold natLimit; omega)
            obtain ⟨_, s1, h1m, hco⟩ := bBind_fwd_inv hco
            have hbn1 : s1.needBigNat = true := mkMarkBig h1m (fun _ => rfl)
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat (hBLe.flags.needBigNat hbn1)
            obtain ⟨dK, pK, h', ext', hfnK, hlimK⟩ :=
              (fw.kprim (Or.inr (Or.inr ht64))).klimbs_of_field_mk n h1 hnLim
            let d1 := max d0 (dK + 1)
            refine ⟨d1, pK, h', Nat.le_max_left _ _, ext', ?_, .bigNat (repLimbsC_toRepLimbs hlimK)⟩
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
            have hq : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
            rw [hq]
            exact mkF_call hfnK (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
        | w16 =>
          cases hbtvr with
          | w16 hn16 =>
            rename_i n
            have hnLim : n < natLimit := lt_trans hn16 (by unfold natLimit; omega)
            obtain ⟨_, s1, h1m, hco⟩ := bBind_fwd_inv hco
            have hbn1 : s1.needBigNat = true := mkMarkBig h1m (fun _ => rfl)
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat (hBLe.flags.needBigNat hbn1)
            obtain ⟨dK, pK, h', ext', hfnK, hlimK⟩ :=
              (fw.kprim (Or.inr (Or.inr ht64))).klimbs_of_field_mk n h1 hnLim
            let d1 := max d0 (dK + 1)
            refine ⟨d1, pK, h', Nat.le_max_left _ _, ext', ?_, .bigNat (repLimbsC_toRepLimbs hlimK)⟩
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
            have hq : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
            rw [hq]
            exact mkF_call hfnK (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
        | w32 =>
          cases hbtvr with
          | w32 hw32 =>
            rename_i n
            obtain ⟨_, s1, h1m, hco⟩ := bBind_fwd_inv hco
            have hbn1 : s1.needBigNat = true := mkMarkBig h1m (fun _ => rfl)
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat (hBLe.flags.needBigNat hbn1)
            obtain ⟨dK, pK, h', ext', hfnK, hlimK⟩ :=
              (fw.kprim (Or.inr (Or.inr ht64))).klimbs_of_u32_mk n w h1 hw32
            let d1 := max d0 (dK + 1)
            refine ⟨d1, pK, h', Nat.le_max_left _ _, ext', ?_, .bigNat (repLimbsC_toRepLimbs hlimK)⟩
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
            have hq : qualifyName "KernelPrim::klimbs_of_u32" = "KernelPrim::klimbs_of_u32" := rfl
            rw [hq]
            exact mkF_call hfnK (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
        | w64 =>
          cases hbtvr with
          | w64 hw64 =>
            rename_i n
            obtain ⟨_, s1, h1m, hco⟩ := bBind_fwd_inv hco
            have hbn1 : s1.needBigNat = true := mkMarkBig h1m (fun _ => rfl)
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat (hBLe.flags.needBigNat hbn1)
            obtain ⟨dK, pK, h', ext', hfnK, hlimK⟩ :=
              (fw.kprim (Or.inr (Or.inr ht64))).klimbs_of_u64_mk n w h1 hw64
            let d1 := max d0 (dK + 1)
            refine ⟨d1, pK, h', Nat.le_max_left _ _, ext', ?_, .bigNat (repLimbsC_toRepLimbs hlimK)⟩
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
            have hq : qualifyName "KernelPrim::klimbs_of_u64" = "KernelPrim::klimbs_of_u64" := rfl
            rw [hq]
            exact mkF_call hfnK (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
        | obj =>
          cases hbtvr with
          | obj hbvr =>
            cases v with
            | lit l =>
              cases l with
              | nat n =>
                obtain ⟨_, s1, h1m, hco⟩ := bBind_fwd_inv hco
                have hflags : s1.needBigNat = true ∧ s1.needObjToKlimbs = true ∧ s1.base.demand.needObj = true := by
                  have hdef : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                      (∀ (s : BState), fM s = .ok ((), { s with
                        needBigNat := true
                        needObjToKlimbs := true
                        base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                      s1.needBigNat = true ∧ s1.needObjToKlimbs = true ∧ s1.base.demand.needObj = true := fun _ hm hd => by
                    rw [hd] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact ⟨rfl, rfl, rfl⟩
                  exact hdef _ h1m (fun _ => rfl)
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
                obtain ⟨rfl, rfl⟩ := hco
                have hbn : bps.stFinal.needBigNat = true := hBLe.flags.needBigNat hflags.1
                have ho2k : bps.stFinal.needObjToKlimbs = true := hBLe.flags.needObjToKlimbs hflags.2.1
                have hobj : lp.demand.needObj = true :=
                  bps.hDemand.symm ▸ hBLe.base.demand.needObj hflags.2.2
                have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbn
                have hwfObj : Generic.wellFormed enums w = true :=
                  BVR.wellFormed fw.enumsOk hobj (hbnOk.elim Or.inl (fun h0' => Or.inr (h0' hbvr))) hbvr
                obtain ⟨dK, pK, h', ext', hfnK, hlimK⟩ :=
                  evalFnN_objToKlimbs_fwd (fw.kprim (Or.inr (Or.inr ht64)))
                    (bps.providesObjToKlimbs fw (Or.inl ho2k)) hwfObj hbvr
                let d1 := max d0 (dK + 1)
                refine ⟨d1, pK, h', Nat.le_max_left _ _, ext', ?_, .bigNat hlimK⟩
                simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
                have hq : qualifyName "obj_to_klimbs" = qualified "obj_to_klimbs" := rfl
                rw [hq]
                exact mkF_call hfnK (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
              | str _ => cases htok
            | erased | ctor _ _ => cases htok
        | irr | «enum» _ | data _ => simp at hsafe
      | base r2 =>
        have hneR : r1 ≠ r2 := fun hEq => hsame (by subst hEq; simp)
        -- Intercept the three BigNat-specific base coercions (`w64 → obj`, `data → obj`, `obj → data`),
        -- and delegate all remaining safe `(r1, r2)` pairs to `eval_baseCoerceE_safe_fwd`.
        match r1, r2 with
        | .w64, .obj =>
          cases hbtvr with
          | w64 hw64 =>
            rename_i n
            obtain ⟨_, s1, h1m, hco⟩ := bBind_fwd_inv hco
            have hflags : s1.needBigNat = true ∧ s1.needU64ToObj = true := by
              have hdef : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ (s : BState), fM s = .ok ((), { s with
                    needBigNat := true
                    needU64ToObj := true
                    base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  s1.needBigNat = true ∧ s1.needU64ToObj = true := fun _ hm hd => by
                rw [hd] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact ⟨rfl, rfl⟩
              exact hdef _ h1m (fun _ => rfl)
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            have hbn : bps.stFinal.needBigNat = true := hBLe.flags.needBigNat hflags.1
            have hu2o : bps.stFinal.needU64ToObj = true := hBLe.flags.needU64ToObj hflags.2
            have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat hbn
            obtain ⟨dK, wobj, h', ext', hfnK, hbvrK⟩ :=
              evalFnN_u64ToObj_fwd fc (fw.u8u64 ht64) (fw.kprim (Or.inr (Or.inr ht64)))
                (bps.providesU64ToObj fw (Or.inl hu2o)) hw64
            let d1 := max d0 (dK + 1)
            refine ⟨d1, wobj, h', Nat.le_max_left _ _, ext', ?_, .obj hbvrK⟩
            simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
            have hq : qualifyName "u64_to_obj" = qualified "u64_to_obj" := rfl
            rw [hq]
            exact mkF_call hfnK (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
        | .data d, .obj =>
          by_cases hval : (bigFast P cert).validDataArr.getD d false = true
          · simp only [hval, ↓reduceIte] at hco
            obtain ⟨_, s1, h1m, hco⟩ := bBind_fwd_inv hco
            have hflags : s1.base.demand.needObj = true ∧ s1.base.demand.needDataCoerce = true := by
              have hdef : ∀ (fM : (Demand → Demand) → BLowerM Unit) (u : Demand → Demand),
                  fM u st = .ok ((), s1) →
                  (∀ u' (s : BState), fM u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
                  (u st.base.demand).needObj = true ∧ (u st.base.demand).needDataCoerce = true →
                  s1.base.demand.needObj = true ∧ s1.base.demand.needDataCoerce = true :=
                fun _ _ hm hd hres => by rw [hd] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact hres
              exact hdef _ _ h1m (fun _ _ => rfl) ⟨rfl, rfl⟩
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            have hobj : lp.demand.needObj = true := bps.hDemand.symm ▸ hBLe.base.demand.needObj hflags.1
            have hdc : lp.demand.needDataCoerce = true := bps.hDemand.symm ▸ hBLe.base.demand.needDataCoerce hflags.2
            obtain ⟨dF, wobj, h', ext', hfnF, hbvrF⟩ :=
              evalFnN_bigDataToObj_fwd fc fw bps hfok hobj hdc hbnOk (valDepth v) d v w h1
                (Nat.le_refl _) hval hlimNoBN hbtvr
            let d1 := max d0 (dF + 1)
            refine ⟨d1, wobj, h', Nat.le_max_left _ _, ext', ?_, .obj hbvrF⟩
            simp only [callE, qualifyExprF, qualifyExpr, TypedGadgets.qualifyName_dataToObjFnName,
              Aiur.Generic.Expr.map, List.map]
            exact mkF_call hfnF (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
          · have hvalF : (bigFast P cert).validDataArr.getD d false = false := Bool.eq_false_iff.mpr hval
            simp only [hvalF, Bool.false_eq_true, ↓reduceIte] at hco
            exact False.elim (bLift_err_elim hco (fun _ _ => rfl))
        | .obj, .data d =>
          cases hbtvr with
          | obj hbvr =>
            by_cases hval : (bigFast P cert).validDataArr.getD d false = true
            · simp only [hval, ↓reduceIte] at hco
              obtain ⟨_, s1, h1m, hco⟩ := bBind_fwd_inv hco
              have hflags : s1.base.demand.needObj = true ∧ s1.base.demand.needDataCoerce = true ∧
                  (fast.datasHasW32 = true → s1.base.demand.needU32OfField = true) := by
                have hdef : ∀ (fM : (Demand → Demand) → BLowerM Unit) (u : Demand → Demand),
                    fM u st = .ok ((), s1) →
                    (∀ u' (s : BState), fM u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
                    (u st.base.demand).needObj = true ∧ (u st.base.demand).needDataCoerce = true ∧
                      (fast.datasHasW32 = true → (u st.base.demand).needU32OfField = true) →
                    s1.base.demand.needObj = true ∧ s1.base.demand.needDataCoerce = true ∧
                      (fast.datasHasW32 = true → s1.base.demand.needU32OfField = true) :=
                  fun _ _ hm hd hres => by rw [hd] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact hres
                exact hdef _ _ h1m (fun _ _ => rfl) ⟨rfl, rfl, fun hw => by
                  change (st.base.demand.needU32OfField || fast.datasHasW32) = true
                  simp [hw]⟩
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
              obtain ⟨rfl, rfl⟩ := hco
              have hobj : lp.demand.needObj = true := bps.hDemand.symm ▸ hBLe.base.demand.needObj hflags.1
              have hdc : lp.demand.needDataCoerce = true := bps.hDemand.symm ▸ hBLe.base.demand.needDataCoerce hflags.2.1
              have hu32dem : fast.datasHasW32 = true → bps.stFinal.base.demand.needU32OfField = true :=
                fun hw => hBLe.base.demand.needU32OfField (hflags.2.2 hw)
              obtain ⟨dF, wtyped, h', ext', hfnF, hbtvrF⟩ :=
                evalFnN_bigObjToData_fwd fw bps hfok hobj hdc hu32dem hbnOk hnoBNFalse
                  (valDepth v) d v w h1 (Nat.le_refl _) hval htok hbvr
              let d1 := max d0 (dF + 1)
              refine ⟨d1, wtyped, h', Nat.le_max_left _ _, ext', ?_, hbtvrF⟩
              simp only [callE, qualifyExprF, qualifyExpr, TypedGadgets.qualifyName_objToDataFnName,
                Aiur.Generic.Expr.map, List.map]
              exact mkF_call hfnF (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
            · have hvalF : (bigFast P cert).validDataArr.getD d false = false := Bool.eq_false_iff.mpr hval
              simp only [hvalF, Bool.false_eq_true, ↓reduceIte] at hco
              exact False.elim (bLift_err_elim hco (fun _ _ => rfl))
        | .obj, .nat _ | .obj, .w8 | .obj, .w16 | .obj, .w32 | .obj, .w64 =>
          simp at hsafe
        | .irr, _ | .nat _, _ | .w8, _ | .w16, _ | .w32, _ | .enum _, _
        | .w64, .irr | .w64, .nat _ | .w64, .w8 | .w64, .w16 | .w64, .w32 | .w64, .w64 | .w64, .enum _ | .w64, .data _
        | .data _, .irr | .data _, .nat _ | .data _, .w8 | .data _, .w16 | .data _, .w32 | .data _, .w64 | .data _, .enum _ | .data _, .data _
        | .obj, .irr | .obj, .enum _ | .obj, .obj =>
          dsimp only at hco
          obtain ⟨sb', hcoBase, hstEq⟩ := bLiftBase_fwd_inv hco (fun _ _ => rfl)
          have hdem : DemandLe sb'.demand bps.stFinal.base.demand := by
            have hle := hBLe.base.demand; rw [hstEq] at hle; exact hle
          exact eval_baseCoerceE_safe_fwd fw bps hneR
            (by intro ⟨h1, h2⟩; cases h1 <;> cases h2) (by intro d ⟨h1, h2⟩; cases h1 <;> cases h2)
            (by intro d ⟨h1, h2⟩; cases h1 <;> cases h2)
            hcoBase hsafeOrig
            hdem (fun h => hu32From (by rw [h])) htok evE hbtvr

/-! ### Forward Operand Lowering (`tArgBigRaw`, `tArgBigE`, `tArgBigEs`) -/

/-- Forward coverage predicate matching `BigNatWholeProof.BEnvRel`: every variable bound in `vm`
is present in the Aiur lexical environment `locals`. -/
def BArgCovered (vm : BVarMap) (locals : Environment F Nat) : Arg → Prop
  | .var x => ∀ nx r, vm.lookup x = some (nx, r) → ∃ w, locals.find? (·.1 == nx) = some (nx, w)
  | _ => True

/-- List-level forward coverage predicate for `tArgBigEs`. -/
def BArgsCovered (vm : BVarMap) (locals : Environment F Nat) (as : List Arg) : Prop :=
  ∀ a ∈ as, BArgCovered vm locals a

/-- Safe operand-coercion predicate matching `BigNatLower.isSafeArgCoerceBig`:
literals lowered directly to `.bigNat` or `.base .w64` bypass `coerceBigE`; all other operands
require `BigNatLower.isSafeCoerceBig r target = true` on their raw `tArgBigRaw` representation `r`. -/
def BigArgSafe (vm : BVarMap) (a : Arg) (target : BigRep) : Prop :=
  match a, target with
  | .lit (.nat _), .bigNat => True
  | .lit (.nat _), .base .w64 => True
  | .var x, _ => ∀ nx r, vm.lookup x = some (nx, r) → isSafeCoerceBig r target = true
  | .lit (.nat n), _ =>
      isSafeCoerceBig (if n < natLimit then .base (.nat (n + 1)) else .bigNat) target = true
  | .lit (.str _), _ => isSafeCoerceBig (.base .obj) target = true
  | .erased, _ => isSafeCoerceBig (.base .irr) target = true

/-- **Constructive Forward Simulation of `BigNatLower.tArgBigRaw`**:
every raw operand lowering (variable lookup, small or arbitrary-precision `Nat` literal,
string literal, or erased value) simulates `Fir.Arg.eval` forward into `EvalExprN` + `BTVR`. -/
theorem eval_tArgBigRaw_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {a : Arg} {v : Fir.Val} {e : Lower.Expr} {r : BigRep} {st st' : BState}
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgCovered vm locals a)
    (harg : tArgBigRaw vm a st = .ok ((e, r), st'))
    (hBLe : BStateLe st' bps.stFinal)
    (heval : a.eval ρ = some v) :
    BStateLe st st' ∧
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' r v w := by
  have hle : BStateLe st st' := (BigNatWholeProof.tArgBigRaw_spec harg).1
  refine ⟨hle, ?_⟩
  cases a with
  | var x =>
    unfold tArgBigRaw at harg
    cases hl : vm.lookup x with
    | none =>
      simp only [hl] at harg
      exact False.elim (bLift_err_elim harg (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := harg
      obtain ⟨w, hloc⟩ := hcov nx rx hl
      obtain ⟨v', hρ', hbtvr⟩ := henv.rel x nx rx w hl hloc
      simp only [Fir.Arg.eval] at heval
      rw [heval, Option.some.injEq] at hρ'
      subst hρ'
      exact ⟨0, w, h, Heap.Extends.refl h,
        by simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using
          EvalExprN.var (world := world) (d := 0) (types := []) hloc, hbtvr⟩
  | lit l =>
    cases l with
    | nat n =>
      unfold tArgBigRaw at harg
      by_cases hn : n < natLimit
      · simp only [hn, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at harg
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := harg
        simp only [Fir.Arg.eval, Option.some.injEq] at heval; subst heval
        refine ⟨0, .field (n : F), h, Heap.Extends.refl h, ?_,
          .nat (Nat.lt_min.mpr ⟨by omega, hn⟩)⟩
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .literal
      · simp only [hn, ↓reduceIte] at harg
        obtain ⟨_, s1, h1m, harg⟩ := bBind_fwd_inv harg
        have hbn1 : s1.needBigNat = true := by
          have hdef : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
              (∀ (s : BState), fM s = .ok ((), { s with
                needBigNat := true
                base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
              s1.needBigNat = true := fun _ hm hd => by
            rw [hd] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); rfl
          exact hdef _ h1m (fun _ => rfl)
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := harg
        simp only [Fir.Arg.eval, Option.some.injEq] at heval; subst heval
        have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat (hBLe.flags.needBigNat hbn1)
        obtain ⟨dK, pK, h', ext', evK, hlimK⟩ :=
          evalExprN_natToKlimbsExpr_fwd (fw.kprim (Or.inr (Or.inr ht64))) (locals := locals) n h
        exact ⟨dK, pK, h', ext', evK, .bigNat (repLimbsC_toRepLimbs hlimK)⟩
    | str s =>
      unfold tArgBigRaw at harg
      obtain ⟨_, s1, _, harg⟩ := bBind_fwd_inv harg
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := harg
      simp only [Fir.Arg.eval, Option.some.injEq] at heval; subst heval
      obtain ⟨wb, h', ext', evB, hrepB⟩ :=
        TypedForward.evalExprN_bytesE_fwd (world := world) (d := 0) (locals := locals) s.toUTF8.toList h
      refine ⟨0, .construct objQName "S" [wb], h', ext', ?_, .obj (.str hrepB)⟩
      simpa [strE, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj,
        instanceName, Instance.symbol] using
        (EvalExprN.construct (world := world) (d := 0) (types := []) (locals := locals)
          (name := objQName) (typeArgs := some []) (ctor := "S") (before := h) (.cons evB .nil))
  | erased =>
    unfold tArgBigRaw at harg
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := harg
    simp only [Fir.Arg.eval, Option.some.injEq] at heval; subst heval
    refine ⟨0, .tuple [], h, Heap.Extends.refl h, ?_, .irr⟩
    simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using
      (EvalExprN.tuple (world := world) (d := 0) (types := []) (locals := locals) (before := h) .nil)

/-- **Constructive Forward Simulation of `BigNatLower.tArgBigE`**:
handles direct arbitrary-precision `Nat → .bigNat` and 64-bit `Nat → .base .w64` literal lowerings,
and composes `eval_tArgBigRaw_complete` + `eval_coerceBigE_complete` on all remaining operands
under `BigArgSafe vm a target`. -/
theorem eval_tArgBigE_complete (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hbnOk : lpHasObjBN lp = true ∨ ∀ {v : Fir.Val} {w : SourceValue F} {h : Heap F},
      BVR P objQName bytesQName h v w → noObjBNVal w = true)
    (hnoBNFalse : bps.stFinal.needBigNat = false → ∀ {v : Fir.Val} {w : SourceValue F} {h : Heap F},
      BVR P objQName bytesQName h v w → noObjBNVal w = true)
    {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h : Heap F} {a : Arg} {target : BigRep} {v : Fir.Val} {e : Lower.Expr} {st st' : BState}
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hcov : BArgCovered vm locals a)
    (hsafe : BigArgSafe vm a target)
    (hu32Vm : (∃ x nx, vm.lookup x = some (nx, .base .w32)) →
      lp.demand.needU32OfField = true ∨ (bigFast P cert).datasHasW32 = true ∨
      lp.tier = .u32 ∨ lp.tier = .u64)
    (harg : tArgBigE (BigCx.mk { P := P, cert := cert, feat := scanFeatures P, sched := sched }
      plan (bigFast P cert)) vm a target st = .ok (e, st'))
    (hBLe : BStateLe st' bps.stFinal)
    (heval : a.eval ρ = some v)
    (hlimNoBN : bps.stFinal.needBigNat = false → ValWithinLimit v)
    (htok : BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat target v) :
    BStateLe st st' ∧
    ∃ d w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
      BTVR P cert plan (bigFast P cert) h' target v w := by
  let cx : BigCx := BigCx.mk { P := P, cert := cert, feat := scanFeatures P, sched := sched }
    plan (bigFast P cert)
  have hle : BStateLe st st' := (BigNatWholeProof.tArgBigE_spec harg).1
  refine ⟨hle, ?_⟩
  have hFallback :
      (do let (e0, r0) ← tArgBigRaw vm a; coerceBigE cx r0 target e0) st = .ok (e, st') →
      (∀ r0 e0 s1, tArgBigRaw vm a st = .ok ((e0, r0), s1) → isSafeCoerceBig r0 target = true) →
      ∃ d w h', Heap.Extends h h' ∧
        EvalExprN world d [] locals (qualifyExprF F e) h w h' ∧
        BTVR P cert plan (bigFast P cert) h' target v w := by
    intro hbind hsafeRaw
    obtain ⟨⟨e0, r0⟩, st1, hraw, hco⟩ := bBind_fwd_inv hbind
    have hle12 : BStateLe st1 st' := (BigNatWholeProof.coerceBigE_spec hco).1
    obtain ⟨_, d0, w0, h1, ext01, ev0, hbtvr0⟩ :=
      eval_tArgBigRaw_complete fw bps henv hcov hraw (hle12.trans hBLe) heval
    have hu32From : r0 = .base .w32 → lp.demand.needU32OfField = true ∨
        (bigFast P cert).datasHasW32 = true ∨ lp.tier = .u32 ∨ lp.tier = .u64 := by
      intro hr0
      cases a with
      | var x =>
        unfold tArgBigRaw at hraw
        cases hl : vm.lookup x with
        | none => simp only [hl] at hraw; exact False.elim (bLift_err_elim hraw (fun _ _ => rfl))
        | some nr =>
          rcases nr with ⟨nx, rx⟩
          simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
          obtain ⟨⟨_, rfl⟩, _⟩ := hraw
          exact hu32Vm ⟨x, nx, hr0 ▸ hl⟩
      | lit l =>
        cases l with
        | nat n =>
          unfold tArgBigRaw at hraw
          by_cases hn : n < natLimit
          · simp only [hn, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
            obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hr0
          · simp only [hn, ↓reduceIte] at hraw
            obtain ⟨_, _, _, hraw⟩ := bBind_fwd_inv hraw
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
            obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hr0
        | str s =>
          unfold tArgBigRaw at hraw
          obtain ⟨_, _, _, hraw⟩ := bBind_fwd_inv hraw
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
          obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hr0
      | erased =>
        unfold tArgBigRaw at hraw
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
        obtain ⟨⟨_, rfl⟩, _⟩ := hraw; cases hr0
    obtain ⟨d1, w', h', _, ext12, ev', hbtvr'⟩ :=
      eval_coerceBigE_complete fc fw bps hfok hbnOk hnoBNFalse hco (hsafeRaw r0 e0 st1 hraw)
        hBLe hu32From hlimNoBN htok ev0 hbtvr0
    exact ⟨d1, w', h', ext01.trans ext12, ev', hbtvr'⟩
  have hsafeOfRaw : ∀ (hnotLitBig : ¬ (∃ n, a = .lit (.nat n) ∧ (target = .bigNat ∨ target = .base .w64))),
      ∀ r0 e0 s1, tArgBigRaw vm a st = .ok ((e0, r0), s1) → isSafeCoerceBig r0 target = true := by
    intro hnot r0 e0 s1 hraw
    cases a with
    | var x =>
      unfold tArgBigRaw at hraw
      cases hl : vm.lookup x with
      | none => simp only [hl] at hraw; exact False.elim (bLift_err_elim hraw (fun _ _ => rfl))
      | some nr =>
        rcases nr with ⟨nx, rx⟩
        simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
        obtain ⟨⟨_, rfl⟩, _⟩ := hraw
        exact hsafe nx rx hl
    | lit l =>
      cases l with
      | nat n =>
        have hs' : isSafeCoerceBig (if n < natLimit then .base (.nat (n + 1)) else .bigNat) target = true := by
          cases target with
          | bigNat => exact False.elim (hnot ⟨n, rfl, Or.inl rfl⟩)
          | base r2 =>
            cases r2 with
            | w64 => exact False.elim (hnot ⟨n, rfl, Or.inr rfl⟩)
            | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj => exact hsafe
        unfold tArgBigRaw at hraw
        by_cases hn : n < natLimit
        · simp only [hn, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
          obtain ⟨⟨_, rfl⟩, _⟩ := hraw; simpa [hn] using hs'
        · simp only [hn, ↓reduceIte] at hraw
          obtain ⟨_, _, _, hraw⟩ := bBind_fwd_inv hraw
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
          obtain ⟨⟨_, rfl⟩, _⟩ := hraw; simpa [hn] using hs'
      | str s =>
        unfold tArgBigRaw at hraw
        obtain ⟨_, _, _, hraw⟩ := bBind_fwd_inv hraw
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
        obtain ⟨⟨_, rfl⟩, _⟩ := hraw; exact hsafe
    | erased =>
      unfold tArgBigRaw at hraw
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨_, rfl⟩, _⟩ := hraw; exact hsafe
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      cases target with
      | bigNat =>
        unfold tArgBigE at harg
        obtain ⟨_, s1, h1m, harg⟩ := bBind_fwd_inv harg
        have hbn1 : s1.needBigNat = true := by
          have hdef : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
              (∀ (s : BState), fM s = .ok ((), { s with
                needBigNat := true
                base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
              s1.needBigNat = true := fun _ hm hd => by
            rw [hd] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); rfl
          exact hdef _ h1m (fun _ => rfl)
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
        obtain ⟨rfl, rfl⟩ := harg
        simp only [Fir.Arg.eval, Option.some.injEq] at heval; subst heval
        have ht64 : lp.tier = .u64 := bps.tier_eq_u64_of_needBigNat (hBLe.flags.needBigNat hbn1)
        obtain ⟨dK, pK, h', ext', evK, hlimK⟩ :=
          evalExprN_natToKlimbsExpr_fwd (fw.kprim (Or.inr (Or.inr ht64))) (locals := locals) n h
        exact ⟨dK, pK, h', ext', evK, .bigNat (repLimbsC_toRepLimbs hlimK)⟩
      | base r2 =>
        cases r2 with
        | w64 =>
          unfold tArgBigE at harg
          by_cases hn64 : n < 2 ^ 64
          · simp only [hn64, ↓reduceIte] at harg
            obtain ⟨_, s1, h1m, harg⟩ := bBind_fwd_inv harg
            have hu64_1 : s1.base.demand.needU64Bitwise = true := by
              have hdef : ∀ (fM : (Demand → Demand) → BLowerM Unit) (u : Demand → Demand),
                  fM u st = .ok ((), s1) →
                  (∀ u' (s : BState), fM u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
                  (u st.base.demand).needU64Bitwise = true → s1.base.demand.needU64Bitwise = true :=
                fun _ _ hm hd hres => by rw [hd] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact hres
              exact hdef _ _ h1m (fun _ _ => rfl) rfl
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
            obtain ⟨rfl, rfl⟩ := harg
            simp only [Fir.Arg.eval, Option.some.injEq] at heval; subst heval
            have ht64 : lp.tier = .u64 :=
              bps.tier_eq_u64_of_needU64 (hBLe.base.demand.needU64Bitwise hu64_1)
            obtain ⟨dU, evU⟩ :=
              evalExprN_u64LitExpr_fwd (fw.kprim (Or.inr (Or.inr ht64))) (locals := locals) (h := h)
                (by unfold U64.base; exact hn64)
            exact ⟨dU, u64WordOfNat F n, h, Heap.Extends.refl h, evU,
              .w64 (isU64Val_u64WordOfNat (by unfold U64.base; exact hn64))⟩
          · simp only [hn64, ↓reduceIte] at harg
            exact False.elim (bLift_err_elim harg (fun _ _ => rfl))
        | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
          exact hFallback harg (hsafeOfRaw (by intro ⟨_, _, h2⟩; rcases h2 with h2 | h2 <;> cases h2))
    | str _ =>
      exact hFallback harg (hsafeOfRaw (by intro ⟨_, h1, _⟩; cases h1))
  | var _ =>
    exact hFallback harg (hsafeOfRaw (by intro ⟨_, h1, _⟩; cases h1))
  | erased =>
    exact hFallback harg (hsafeOfRaw (by intro ⟨_, h1, _⟩; cases h1))

private theorem tArgBigEs_bStateLe {cx : BigCx} {vm : BVarMap} :
    ∀ (xs : List (Arg × BigRep)) (s0 s1 : BState) (es : List Lower.Expr),
      xs.mapM (m := BLowerM) (fun p => tArgBigE cx vm p.1 p.2) s0 = .ok (es, s1) →
      BStateLe s0 s1
  | [], s0, s1, _, hm => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨_, rfl⟩ := hm; exact BStateLe.refl _
  | hd :: tl, s0, s1, _, hm => by
    rw [List.mapM_cons] at hm
    obtain ⟨_, sa, h1, hm⟩ := bBind_fwd_inv hm
    obtain ⟨_, sb, h2, hm⟩ := bBind_fwd_inv hm
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨_, rfl⟩ := hm
    exact (BigNatWholeProof.tArgBigE_spec h1).1.trans (tArgBigEs_bStateLe tl sa sb _ h2)

/-- **Constructive Forward Simulation of `tArgBigEs`** (`(as.zip targets).mapM (tArgBigE cx vm)`):
evaluates a list of BigNat-typed arguments forward into `EvalArgsN` + `BTVRs` with heap
monotonicity and `BStateLe`. -/
theorem eval_tArgBigEs_complete (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : BigNatForwardWorld P cert sched lp plan enums world)
    (bps : BigFwdProgramState P cert sched lp plan)
    (hfok : fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true)
    (hbnOk : lpHasObjBN lp = true ∨ ∀ {v : Fir.Val} {w : SourceValue F} {h : Heap F},
      BVR P objQName bytesQName h v w → noObjBNVal w = true)
    (hnoBNFalse : bps.stFinal.needBigNat = false → ∀ {v : Fir.Val} {w : SourceValue F} {h : Heap F},
      BVR P objQName bytesQName h v w → noObjBNVal w = true)
    {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    (hu32Vm : (∃ x nx, vm.lookup x = some (nx, .base .w32)) →
      lp.demand.needU32OfField = true ∨ (bigFast P cert).datasHasW32 = true ∨
      lp.tier = .u32 ∨ lp.tier = .u64) :
    ∀ {as : List Arg} {targets : List BigRep} {vs : List Fir.Val} {es : List Lower.Expr}
      {st st' : BState} {h : Heap F},
      as.length = targets.length →
      BEnvRel P cert plan (bigFast P cert) h vm ρ locals →
      BArgsCovered vm locals as →
      (∀ i (ha : i < as.length) (ht : i < targets.length), BigArgSafe vm as[i] targets[i]) →
      (as.zip targets).mapM (m := BLowerM)
        (fun p => tArgBigE (BigCx.mk { P := P, cert := cert, feat := scanFeatures P, sched := sched }
          plan (bigFast P cert)) vm p.1 p.2) st = .ok (es, st') →
      BStateLe st' bps.stFinal →
      Fir.evalArgs ρ as = some vs →
      (bps.stFinal.needBigNat = false → ∀ v ∈ vs, ValWithinLimit v) →
      (∀ i (hi : i < targets.length) (hvi : i < vs.length),
        BFwdTargetOk P cert plan (bigFast P cert) bps.stFinal.needBigNat targets[i] vs[i]) →
      BStateLe st st' ∧
      ∃ d ws h', Heap.Extends h h' ∧
        EvalArgsN world d [] locals (es.map (qualifyExprF F)) h ws h' ∧
        BTVRs P cert plan (bigFast P cert) h' targets vs ws
  | [], [], vs, es, st, st', h, _, _, _, _, hmap, _, heval, _, _ => by
    simp only [List.zip_nil_left, List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    simp only [Fir.evalArgs, Option.some.injEq] at heval; subst heval
    exact ⟨BStateLe.refl _, 0, [], h, Heap.Extends.refl h, .nil, .nil⟩
  | [], _ :: _, _, _, _, _, _, hlen, _, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen, _, _, _, _, _, _, _, _ => by simp at hlen
  | a :: atl, r :: rtl, vs, es, st, st', h, hlen, henv, hcov, hsafes, hmap, hBLe, heval, hlims, htoks => by
    simp only [List.zip_cons_cons, List.mapM_cons] at hmap
    obtain ⟨e0, st1, ha0, hmap⟩ := bBind_fwd_inv hmap
    obtain ⟨etl, st2, htl, hmap⟩ := bBind_fwd_inv hmap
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
        have hle12 : BStateLe st1 st2 := tArgBigEs_bStateLe (atl.zip rtl) st1 st2 etl htl
        obtain ⟨hle01, d0, w0, h1, ext01, ev0, hbtvr0⟩ :=
          eval_tArgBigE_complete fc fw bps hfok hbnOk hnoBNFalse henv
            (hcov a List.mem_cons_self) (hsafes 0 (by simp) (by simp)) hu32Vm
            ha0 (hle12.trans hBLe) hv0
            (fun hnb => hlims hnb v0 List.mem_cons_self)
            (htoks 0 (by simp) (by simp))
        obtain ⟨_, d1, wtl, h2, ext12, evTl, hbtvrsTl⟩ :=
          eval_tArgBigEs_complete fc fw bps hfok hbnOk hnoBNFalse hu32Vm (by simpa using hlen)
            (henv.extend ext01) (fun a' ha' => hcov a' (List.mem_cons_of_mem _ ha'))
            (fun i ha ht => hsafes (i + 1) (by simp; omega) (by simp; omega))
            htl hBLe hvtl
            (fun hnb u hu => hlims hnb u (List.mem_cons_of_mem _ hu))
            (fun i hi hvi => htoks (i + 1) (by simp; omega) (by simp; omega))
        refine ⟨hle01.trans hle12, max d0 d1, w0 :: wtl, h2, ext01.trans ext12, ?_,
          .cons (hbtvr0.extend ext12) hbtvrsTl⟩
        simp only [List.map_cons]
        exact .cons (ev0.mono (Nat.le_max_left _ _)) (evTl.mono (Nat.le_max_right _ _))

end BigCoerceAndArgsFwd

/-! ## Section 5: Axiom Footprint Guards (`[propext, Classical.choice, Quot.sound]` only) -/

/-- info: 'IxCC.AiurBackend.BigNatForward.bigNatForwardWorld_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bigNatForwardWorld_of_check

/-- info: 'IxCC.AiurBackend.BigNatForward.BTVR.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTVR.wellFormed

/-- info: 'IxCC.AiurBackend.BigNatForward.BTVR.type_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BTVR.type_eq

/-- info: 'IxCC.AiurBackend.BigNatForward.btvr_of_tvr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms btvr_of_tvr

/-- info: 'IxCC.AiurBackend.BigNatForward.evalFnN_bigDataToObj_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evalFnN_bigDataToObj_fwd

/-- info: 'IxCC.AiurBackend.BigNatForward.evalFnN_bigObjToData_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evalFnN_bigObjToData_fwd

/-- info: 'IxCC.AiurBackend.BigNatForward.eval_coerceBigE_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_coerceBigE_complete

/-- info: 'IxCC.AiurBackend.BigNatForward.eval_tArgBigRaw_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_tArgBigRaw_complete

/-- info: 'IxCC.AiurBackend.BigNatForward.eval_tArgBigE_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_tArgBigE_complete

/-- info: 'IxCC.AiurBackend.BigNatForward.eval_tArgBigEs_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_tArgBigEs_complete

end IxCC.AiurBackend.BigNatForward
