import IxCCAiur.BigNatWholeProof
import IxCCAiur.TypedBackward.WordSim
import IxCCAiur.TypedWordBackward

set_option linter.unusedTactic false

/-! # BigNat Word-Capable & Active-Peephole Backward Simulation (`IxCCAiur.BigNatWordBackward`)

Thin satellite module extending `BigNatWholeProof` without bloating it:
1. **`BigWordWorld`** extending `BigLoweredWorld` with `.u32`/`.u64` `U32LibraryContracts` and
   `U64ExtraContracts` (discharged directly from `checkTypedWorld` + `checkKernelPrimWorld`).
2. **Helper backward soundness lemmas over `BTVR`** for `u64ToObjFn`, `objToU32Fn`, `objToU64Fn`,
   `objLowU32Fn`, and `objLowU64Fn` (reusing `TypedWordBackward`'s Wave-1 proofs).
3. **`bigCoreProgramRelaxed`** + **`typed_backward_sound_big_relaxed`** (dropping `noWordPrims` on
   empty plans by delegating directly to `TypedBackward.typed_backward_sound_bigCompat_N`).
4. **`bigWordCoreProgram`** extending `bigCoreProgram` to ALL 62 fixed-width word ops across
   `.w8`/`.w16`/`.w32`/`.w64`, `.w32`/`.w64` `case` lowering, and active `Peephole.rewriteExpr`
   via `EvalExprSplit` (ZERO `isCleanNoU32` restriction!).
5. **Master theorems** `eval_tCodeBigE_sound_word_N`, `typed_backward_sound_big_word_N`, and
   `typed_backward_sound_big_word`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatWordBackward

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
   allDistinct allDistinct_iff_nodup objCtorNames mk natE erasedE bytesE strE pN pC callE vE litE letE seqE
   matchE addE subE assertion trapE wordE qualifyName qualifyTy qualifyExpr qualifyPat
   qualifyExprF qualifyPatF isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   AllLocalLt qualifyName_obj ctorEntry? ctorEntry?_sound ctorEntry?_complete ctorNameOf_inj_of_nodup
   localName_inj entryParamName_inj qualifyName_funName qualifyName_jpFunName qualifyName_entryName
   qualifyName_u64_from_field qualifyName_u64_to_field qualifyName_u64_and qualifyName_u64_or
   qualifyName_u64_xor)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.World
open IxCC.AiurBackend.Backward
  (BytesRep VR VRs VR_N_inv VR_E_inv VR_S_inv VR_ctor_inv
   EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN
   evalFnN_plain_inv evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_construct_inv
   evalExprN_store_inv evalExprN_load_inv evalExprN_ptrEq_inv evalExprN_binary_inv evalArgsN_append_inv
   eval_bytesE eval_projE EvalCapArgs find?_eq_of_evalCapArgs eval_capNames
   firstPerKey_nil_find?)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedBackward
  (dummyEnc TVR TVRDataFields TVRs TVR_irr_inv TVR_nat_inv TVR_w8_inv TVR_w16_inv TVR_w32_inv
   TVR_w64_inv TVR_enum_inv TVR_obj_inv TVRDataNode TVRScrut
   CoerceTargetOk NzRel OffsRel DemandLe TStateLe TCodeStateLe
   TypedLoweredWorld TypedWordWorld WordArgsOk
   paramsNodup natPinsDistinct codeParamsNodup exportParamsOk noWordPrims isNatCoreRep
   wordAllowedOp wordAllowedPrim wordArgBoundOk wordArgsOk_of_wordArgBoundOk wordRhsOk
   codeWordOk altsWordOk optWordOk codeUsesW32 altsUsesW32 optUsesW32 programUsesW32Any
   w32TierOk wordCoreProgram programUsesW32Any_of_validData_field programUsesW32Any_of_fun
   bigCompatCoreProgram bigCompatAllowedPrim bigCompatW8ArgOk bigCompatRhsOk codeBigCompatOk
   isCleanNoU32 isCleanNoU32List isCleanNoU32Arms isPeepholeU32Name isSimplePat isSimplePatList
   isCleanNoU32List_iff isCleanNoU32Arms_iff isCleanNoU32_ptrEqWrapperBody
   isUserOrJpName isUserOrJpName_funName isUserOrJpName_slowFunName isUserOrJpName_jpFunName
   isUserOrJpName_dataToObjFnName isUserOrJpName_objToDataFnName
   noUserCalls noUserCallsList noUserCallsArms noUserCallsList_iff noUserCallsArms_iff
   noTakesU32Args noTakesU32ArgsList noTakesU32ArgsArms noTakesU32ArgsList_iff noTakesU32ArgsArms_iff
   noPolyCalls noPolyCallsList noPolyCallsArms noPolyCallsList_iff noPolyCallsArms_iff
   peepholeArgsClean peepholeArgsCleanList peepholeArgsCleanArms
   peepholeArgsCleanList_iff peepholeArgsCleanArms_iff peepholeArgsClean_of_noTakesU32Args
   EvalExprSplit EvalArgsSplit evalExprSplit_literal_inv evalExprSplit_var_inv
   evalExprSplit_let_bind_inv evalExprSplit_let_wildcard_inv evalExprSplit_callUser_inv
   evalExprSplit_callOther_inv evalExprSplit_callOther1_inv evalExprSplit_match_inv
   evalExprSplit_construct_inv evalExprSplit_of_isTrapExpr evalArgsSplit_append_inv
   eval_capNames_split evalExprSplit_localsAgree
   U32ArgsAllWordsSplit U32ExprSafeSplit U32ArgsSafeSplit U32ArmsSafeSplit
   u32ExprSafeSplit_of_noTakesU32Args u32ExprSafeSplit_localsAgree
   evalFnN_rewritten_split_inv evalFnN_rewritten_clean_inv
   PeepInv PeepLeaf FnPeepInv coerceE_split_extract
   typed_backward_sound_word_N typed_backward_sound_word
   typed_backward_sound_bigCompat_N typed_backward_sound_bigCompat
   PtrEqClockBudget ClockBound funList_mem_of_fun?
   evalExprN_project_inv evalExprN_call2_inv
   qualifyName_enumName qualifyName_dataName valOk_nat_bound valOk_w8_bound valOk_w16_bound
   evalExprN_assert01_elim evalExprN_match_lit_wild_inv lookupLoaded_eq_some evalExprN_of_isTrapExpr
   noNatBoundNarrowing codeNarrowFree altsNarrowFree optNarrowFree codeOk_bind_inv_of_narrowFree
   codeNarrowFree_bind codeNarrowFree_jp codeNarrowFree_case)
open IxCC.AiurBackend.KernelPrimSpec
open IxCC.AiurBackend.KernelPrimLink
open IxCC.AiurBackend.BigNatLower
open IxCC.AiurBackend.BigNatWholeProof

/-! ## Section 1: `BigWordWorld`, Helper Accessors & Tier Lemmas -/

section BigWordWorldSection

variable {F : Type} [Field F] [DecidableEq F]

/-- Tier-aware word world bundle extending `BigLoweredWorld` with `U32LibraryContracts`
across both `.u32` and `.u64` tiers plus `Gadgets.U64ExtraContracts` on `.u64`.
Discharged directly from `TypedWorld.checkTypedWorld` + `checkKernelPrimWorld` with ZERO
extra world checks! -/
structure BigWordWorld (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan) (world : World F)
    (boundFids : List FunId := []) : Prop where
  lw : BigLoweredWorld P cert sched lp plan world boundFids
  u32Lib : (lp.tier = .u32 ∨ lp.tier = .u64) → U32LibraryContracts world
  u64Extra : lp.tier = .u64 → Gadgets.U64ExtraContracts world

/-- Discharge `BigWordWorld` directly from `checkTypedWorld` and `checkKernelPrimWorld`. -/
theorem bigWordWorld_of_check (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {profileRows : Std.HashMap String Nat}
    (hlow : lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan))
    (s : Generic.Source F)
    (hTyped : checkTypedWorld s lp = true)
    (hKp : plan.isEmpty = false → checkKernelPrimWorld s = true) :
    BigWordWorld P cert sched lp plan s.world := by
  have hlw := bigLoweredWorld_of_check fc hlow s hTyped hKp
  refine ⟨hlw, ?_, fun h64 => TypedWorld.typedWorld_u64ExtraContracts_of_check fc.toFieldCompatible h64 hTyped⟩
  intro ht
  rcases ht with h32 | h64
  · unfold checkTypedWorld at hTyped
    simp only [h32, Bool.and_eq_true] at hTyped
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible hTyped.1.1 hTyped.1.2
  · exact hlw.u32Lib h64

/-- Discharge `BigWordWorld` from `checkTypedWorld` and `checkKernelPrimLinkedWorld`. -/
theorem bigWordWorld_of_linkedCheck (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec}
    {profileRows : Std.HashMap String Nat}
    (hlow : lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan))
    (s : Generic.Source F)
    (hTyped : checkTypedWorld s lp = true)
    (hLink : checkKernelPrimLinkedWorld s lp aliasSpec? = true)
    (hUses : plan.isEmpty = false → usesKernelPrimLibrary lp.program.functions = true) :
    BigWordWorld P cert sched lp plan s.world :=
  bigWordWorld_of_check fc hlow s hTyped fun hne =>
    (checkKernelPrimLinkedWorld_sound hLink).2 (hUses hne)

/-- On the empty-plan fast path (`plan.isEmpty = true`), `BigWordWorld` lowers directly to
`TypedBackward.TypedWordWorld`. -/
theorem BigWordWorld.toTypedWordWorld {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan} {world : World F}
    (ww : BigWordWorld P cert sched lp plan world) (hEmpty : plan.isEmpty = true) :
    TypedWordWorld P cert sched lp world :=
  ⟨ww.lw.toTypedLoweredWorld hEmpty, ww.u32Lib, ww.u64Extra⟩

/-- `w32TierOk` + `programUsesW32Any` guarantees `lp.tier = .u32 ∨ lp.tier = .u64` on a
non-empty BigNat plan. -/
theorem tier_u32_or_u64_of_w32TierOk_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (ps : BigProgramState P cert sched lp plan)
    (hw32 : w32TierOk P cert = true) (huses : programUsesW32Any P cert = true) :
    lp.tier = .u32 ∨ lp.tier = .u64 := by
  have hfeat : (scanFeatures P).usesW32 = true ∨ (scanFeatures P).usesW64 = true ∨
      (scanFeatures P).usesBitwiseNat = true := by
    unfold w32TierOk at hw32
    simp only [huses, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hw32
    rcases hw32 with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have ht := ps.hTier
  dsimp only at ht
  rw [ht]
  by_cases hdl : sched.demandLink = true
  · simp only [hdl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : (ps.stFinal.base.demand.needU64Bitwise || ps.stFinal.needBigNat) = true
    · exact Or.inr (by simp [hu])
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, tableTier]
      rcases hfeat with hw | h64 | hbw
      · by_cases h64b : ((scanFeatures P).usesW64 || (scanFeatures P).usesBitwiseNat) = true
        · exact Or.inr (by simp [h64b])
        · exact Or.inl (by simp [h64b, hw])
      · exact Or.inr (by simp [h64])
      · exact Or.inr (by simp [hbw])
  · exact Or.inr (by simp [hdl])

/-- Helper membership accessors on `BigProgramState` for all word and Obj↔Word helpers. -/
theorem hasU32Mul_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (hd : lp.demand.needU32Mul = true) :
    WorldHasFn world (qualified "u32_mul") ["a", "b"] (qualifyExprF F u32MulFn.body) :=
  ps.hasHelper lw (g := u32MulFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Comp_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (hd : lp.demand.needU32Comp = true) :
    WorldHasFn world (qualified "u32_complement") ["a"] (qualifyExprF F u32ComplementFn.body) :=
  ps.hasHelper lw (g := u32ComplementFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Div_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (hd : lp.demand.needU32Div = true) :
    WorldHasFn world (qualified "u32_div") ["a", "b"] (qualifyExprF F u32DivFn.body) :=
  ps.hasHelper lw (g := u32DivFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Mod_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (hd : lp.demand.needU32Mod = true) :
    WorldHasFn world (qualified "u32_mod") ["a", "b"] (qualifyExprF F u32ModFn.body) :=
  ps.hasHelper lw (g := u32ModFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Shl_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (hd : lp.demand.needU32Shl = true) :
    WorldHasFn world (qualified "u32_shl") ["a", "b"] (qualifyExprF F u32ShlFn.body) :=
  ps.hasHelper lw (g := u32ShlFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32Shr_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (hd : lp.demand.needU32Shr = true) :
    WorldHasFn world (qualified "u32_shr") ["a", "b"] (qualifyExprF F u32ShrFn.body) :=
  ps.hasHelper lw (g := u32ShrFn) (by unfold demandedHelpers; simp [hd])

theorem hasU32OfField_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (hd : lp.demand.needU32OfField = true) :
    WorldHasFn world (qualified "u32_of_field") ["x"] (qualifyExprF F u32OfFieldFn.body) :=
  ps.hasHelper lw (g := u32OfFieldFn) (by unfold demandedHelpers; simp [hd])

theorem hasU64Shl_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (hd : lp.demand.needU64Shl = true) :
    WorldHasFn world (qualified "u64_shl") ["a", "b"] (qualifyExprF F u64ShlFn.body) :=
  ps.hasHelper lw (g := u64ShlFn) (by unfold demandedHelpers; simp [hd])

theorem hasU64Shr_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (hd : lp.demand.needU64Shr = true) :
    WorldHasFn world (qualified "u64_shr") ["a", "b"] (qualifyExprF F u64ShrFn.body) :=
  ps.hasHelper lw (g := u64ShrFn) (by unfold demandedHelpers; simp [hd])

theorem hasWAdd_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (hd : lp.demand.needU64DivMod = true) :
    WorldHasFn world (qualified "w_add") ["x", "y"] (qualifyExprF F Lower.wAdd.body) := by
  simpa [Lower.wAdd, Lower.helper] using
    ps.hasHelper lw (g := Lower.wAdd) (by unfold demandedHelpers; simp [hd])

theorem hasWDivmod_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (hd : lp.demand.needU64DivMod = true) :
    WorldHasFn world (qualified "w_divmod") ["x", "y"] (qualifyExprF F Lower.wDivmod.body) := by
  simpa [Lower.wDivmod, Lower.helper] using
    ps.hasHelper lw (g := Lower.wDivmod) (by unfold demandedHelpers; simp [hd])

theorem hasU64ToObj_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (h : ps.stFinal.needU64ToObj = true ∨ (lp.demand.needDataCoerce = true ∧ ps.stFinal.needBigNat = true)) :
    WorldHasFn world (qualified "u64_to_obj") ["u"] (qualifyExprF F u64ToObjFn.body) :=
  ps.hasObjHelper lw (g := u64ToObjFn) (by
    unfold objUnboxHelpersOf; rw [← ps.hDemand]
    rcases h with h1 | ⟨h2, h3⟩
    · simp [h1]
    · simp [h2, h3])

theorem hasObjToU32_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (h : ps.stFinal.needObjToU32 = true ∨
      (lp.demand.needDataCoerce = true ∧ ps.stFinal.needBigNat = true ∧ lp.demand.needU32OfField = true)) :
    WorldHasFn world (qualified "obj_to_u32") ["x"] (qualifyExprF F objToU32Fn.body) :=
  ps.hasObjHelper lw (g := objToU32Fn) (by
    unfold objUnboxHelpersOf; rw [← ps.hDemand]
    rcases h with h1 | ⟨h2, h3, h4⟩
    · simp [h1]
    · simp [h2, h3, h4])

theorem hasObjToU64_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (h : ps.stFinal.needObjToU64 = true ∨ (lp.demand.needDataCoerce = true ∧ ps.stFinal.needBigNat = true)) :
    WorldHasFn world (qualified "obj_to_u64") ["x"] (qualifyExprF F objToU64Fn.body) :=
  ps.hasObjHelper lw (g := objToU64Fn) (by
    unfold objUnboxHelpersOf; rw [← ps.hDemand]
    rcases h with h1 | ⟨h2, h3⟩
    · simp [h1]
    · simp [h2, h3])

theorem hasObjLowU32_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjLowU32 = true) :
    WorldHasFn world (qualified "obj_low_u32") ["a"] (qualifyExprF F objLowU32Fn.body) :=
  ps.hasObjHelper lw (g := objLowU32Fn) (by unfold objUnboxHelpersOf; simp [h])

theorem hasObjLowU64_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjLowU64 = true) :
    WorldHasFn world (qualified "obj_low_u64") ["a"] (qualifyExprF F objLowU64Fn.body) :=
  ps.hasObjHelper lw (g := objLowU64Fn) (by unfold objUnboxHelpersOf; simp [h])

/-! ### Unconditional `BStateLe` / `BCodeStateLe` Lemmas for `BigNatLower` (All Word Ops & Reps) -/

private def wordRepPub : IxCC.Src.Width → Rep
  | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64

private def wordOutRepPub (w : IxCC.Src.Width) : IxCC.Src.WordOp → Option Rep
  | .decEq | .decLt | .decLe | .toNat => none
  | .convert w' => some (wordRepPub w')
  | _ => some (wordRepPub w)

private def bLiftPub {α : Type} (x : Except String α) : BLowerM α :=
  fun s => match x with | .ok a => .ok (a, s) | .error e => .error e

private def liftBasePub {α : Type} (m : TLowerM α) : BLowerM α :=
  fun s => match m s.base with
    | .ok (a, b') => .ok (a, { s with base := b' })
    | .error e => .error e

private def bFreshLocalPub : BLowerM String :=
  fun s => .ok (localName s.base.nextLocal,
    { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })

private def bMarkPub (f : Demand → Demand) : BLowerM Unit :=
  fun s => .ok ((), { s with base := { s.base with demand := f s.base.demand } })

private def bMarkBigNatPub : BLowerM Unit :=
  fun s => .ok ((), { s with
    needBigNat := true
    base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })

private def bMarkStatePub (f : BState → BState) : BLowerM Unit :=
  fun s => .ok ((), f s)

private theorem bBind_inv {α β : Type} {m : BLowerM α} {f : α → BLowerM β}
    {st st' : BState} {b : β} (h : (m >>= f) st = .ok (b, st')) :
    ∃ a sm, m st = .ok (a, sm) ∧ f a sm = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases hm : m st with
  | error _ => simp [hm] at h
  | ok r => rcases r with ⟨a, sm⟩; simp only [hm] at h; exact ⟨a, sm, rfl, h⟩

private theorem liftBase_stateLe {α : Type} {fL : TLowerM α → BLowerM α}
    {m : TLowerM α} {st st' : BState} {a : α}
    (h : fL m st = .ok (a, st'))
    (hfL : ∀ m s, fL m s = liftBasePub m s)
    (hle : ∀ b', m st.base = .ok (a, b') → TStateLe st.base b') :
    BStateLe st st' := by
  rw [hfL] at h; unfold liftBasePub at h
  cases hm : m st.base with
  | error _ => simp [hm] at h
  | ok r =>
    rcases r with ⟨a0, b'⟩
    simp only [hm, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hle b' hm, BFlagsLe.withBase st b'⟩

private theorem bFreshLocal_stateLe {fF : BLowerM String}
    {st st' : BState} {nm : String} (h : fF st = .ok (nm, st'))
    (hfF : ∀ s, fF s = bFreshLocalPub s) :
    nm = localName st.base.nextLocal ∧
    st' = { st with base := { st.base with nextLocal := st.base.nextLocal + 1 } } ∧
    BStateLe st st' := by
  rw [hfF] at h; unfold bFreshLocalPub at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨rfl, rfl, ⟨⟨Nat.le_succ _, le_refl _, rfl, TypedBackward.DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩⟩

private theorem bMark_stateLe {fM : (Demand → Demand) → BLowerM Unit}
    {u : Demand → Demand} {st st' : BState} {x : Unit}
    (h : fM u st = .ok (x, st'))
    (hfM : ∀ u s, fM u s = bMarkPub u s)
    (hu : ∀ d, DemandLe d (u d)) :
    st' = { st with base := { st.base with demand := u st.base.demand } } ∧
    BStateLe st st' := by
  rw [hfM] at h; unfold bMarkPub at h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨rfl, ⟨⟨le_refl _, le_refl _, rfl, hu _⟩, BFlagsLe.withBase _ _⟩⟩

private theorem bMarkState_stateLe {fS : (BState → BState) → BLowerM Unit}
    {u : BState → BState} {st st' : BState} {x : Unit}
    (h : fS u st = .ok (x, st'))
    (hfS : ∀ u s, fS u s = bMarkStatePub u s)
    (hu : ∀ s, BStateLe s (u s)) :
    st' = u st ∧ BStateLe st st' := by
  rw [hfS] at h; unfold bMarkStatePub at h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨rfl, hu st⟩

private theorem bLift_throw_false {α : Type} {fL : Except String α → BLowerM α}
    {msg : String} {st st' : BState} {a : α}
    (h : fL (throw msg) st = .ok (a, st'))
    (hfL : ∀ x s, fL x s = bLiftPub x s) : False := by
  rw [hfL] at h; unfold bLiftPub at h; cases h

private theorem markBigRep_stateLe {fM : BigRep → BLowerM Unit}
    {r : BigRep} {st st' : BState} {x : Unit} (h : fM r st = .ok (x, st'))
    (hBig : ∀ s, fM .bigNat s = .ok ((), { s with
        needBigNat := true,
        base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hObj : ∀ s, fM (.base .obj) s = .ok ((), { s with
        base := { s.base with demand := { s.base.demand with needObj := true } } }))
    (hW64 : ∀ s, fM (.base .w64) s = .ok ((), { s with
        base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hOther : ∀ (r' : BigRep) (s : BState), r' ≠ .bigNat → r' ≠ .base .obj → r' ≠ .base .w64 → fM r' s = .ok ((), s)) :
    st'.base.nextLocal = st.base.nextLocal ∧
    st'.base.lifted = st.base.lifted ∧
    BStateLe st st' := by
  have hd : ∀ (s : BState), DemandLe s.base.demand { s.base.demand with needU64Bitwise := true } :=
    fun _ => by constructor <;> first | exact id | (intro _; rfl)
  have hdO : ∀ (s : BState), DemandLe s.base.demand { s.base.demand with needObj := true } :=
    fun _ => by constructor <;> first | exact id | (intro _; rfl)
  have hf : ∀ (s : BState) (b : TState), BFlagsLe s { s with needBigNat := true, base := b } :=
    fun _ _ => by constructor <;> first | exact id | (intro _; rfl)
  cases r with
  | bigNat =>
    rw [hBig] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, rfl, ⟨⟨le_refl _, le_refl _, rfl, hd st⟩, hf st _⟩⟩
  | base rb =>
    cases rb with
    | obj =>
      rw [hObj] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨rfl, rfl, ⟨⟨le_refl _, le_refl _, rfl, hdO st⟩, BFlagsLe.withBase _ _⟩⟩
    | w64 =>
      rw [hW64] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨rfl, rfl, ⟨⟨le_refl _, le_refl _, rfl, hd st⟩, BFlagsLe.withBase _ _⟩⟩
    | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ =>
      rw [hOther _ st (by intro h0; cases h0) (by intro h0; cases h0) (by intro h0; cases h0)] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨rfl, rfl, BStateLe.refl _⟩

private theorem forIn_markBigRep_stateLe {α : Type} (g : α → BigRep) {fM : BigRep → BLowerM Unit}
    (xs : List α) {st st' : BState} {x : PUnit}
    (hm : (forIn (m := BLowerM) xs PUnit.unit fun a _ => do
        fM (g a); pure (ForInStep.yield PUnit.unit)) st = .ok (x, st'))
    (hBig : ∀ s, fM .bigNat s = .ok ((), { s with
        needBigNat := true,
        base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hObj : ∀ s, fM (.base .obj) s = .ok ((), { s with
        base := { s.base with demand := { s.base.demand with needObj := true } } }))
    (hW64 : ∀ s, fM (.base .w64) s = .ok ((), { s with
        base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hOther : ∀ (r' : BigRep) (s : BState), r' ≠ .bigNat → r' ≠ .base .obj → r' ≠ .base .w64 → fM r' s = .ok ((), s)) :
    st'.base.nextLocal = st.base.nextLocal ∧
    st'.base.lifted = st.base.lifted ∧
    BStateLe st st' := by
  induction xs generalizing st with
  | nil =>
    simp only [forIn, List.forIn'_nil, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨_, rfl⟩ := hm; exact ⟨rfl, rfl, BStateLe.refl _⟩
  | cons hd tl ih =>
    simp only [forIn, List.forIn'_cons] at hm
    obtain ⟨st0, sm, h0, hm⟩ := bBind_inv hm
    obtain ⟨_, sA, hA, h0⟩ := bBind_inv h0
    obtain ⟨hnl1, hlf1, hle1⟩ := markBigRep_stateLe hA hBig hObj hW64 hOther
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    obtain ⟨hnl2, hlf2, hle2⟩ := ih hm
    exact ⟨hnl2.trans hnl1, hlf2.trans hlf1, hle1.trans hle2⟩

/-- Public mirror of `BigNatLower.withUnboxedWordArgs`. -/
def withUnboxedWordArgsPub (cx : BigCx) (vm : BVarMap) (w : IxCC.Src.Width)
    (as : List Arg) (k : BVarMap → List Arg → BLowerM Lower.Expr) : BLowerM Lower.Expr :=
  let rec go (vm' : BVarMap) (revAs : List Arg) : List Arg → BLowerM Lower.Expr
    | [] => k vm' revAs.reverse
    | a :: rest =>
      match a with
      | .var x =>
        match vm'.lookup x with
        | some (nx, .base .obj) => do
          let ux ← bFreshLocalPub
          let unboxed ← coerceBigE cx (.base .obj) (.base (wordRepPub w)) (vE nx)
          let body ← go ((x, ux, .base (wordRepPub w)) :: vm') (.var x :: revAs) rest
          return letE ux unboxed body
        | some (nx, .bigNat) => do
          let ux ← bFreshLocalPub
          let unboxed ← coerceBigE cx .bigNat (.base (wordRepPub w)) (vE nx)
          let body ← go ((x, ux, .base (wordRepPub w)) :: vm') (.var x :: revAs) rest
          return letE ux unboxed body
        | _ => go vm' (a :: revAs) rest
      | _ => go vm' (a :: revAs) rest
  go vm [] as

private theorem withUnboxedWordArgs_go_poly (cx : BigCx) (w : IxCC.Src.Width)
    (k : BVarMap → List Arg → BLowerM Lower.Expr)
    (fGo : BVarMap → List Arg → List Arg → BLowerM Lower.Expr)
    (hNil : ∀ vm' rev, fGo vm' rev [] = k vm' rev.reverse)
    (hCons : ∀ vm' rev a rest, fGo vm' rev (a :: rest) =
      match a with
      | .var x =>
        match vm'.lookup x with
        | some (nx, .base .obj) => do
          let ux ← bFreshLocalPub
          let unboxed ← coerceBigE cx (.base .obj) (.base (wordRepPub w)) (vE nx)
          let body ← fGo ((x, ux, .base (wordRepPub w)) :: vm') (.var x :: rev) rest
          return letE ux unboxed body
        | some (nx, .bigNat) => do
          let ux ← bFreshLocalPub
          let unboxed ← coerceBigE cx .bigNat (.base (wordRepPub w)) (vE nx)
          let body ← fGo ((x, ux, .base (wordRepPub w)) :: vm') (.var x :: rev) rest
          return letE ux unboxed body
        | _ => fGo vm' (a :: rev) rest
      | _ => fGo vm' (a :: rev) rest) :
    ∀ as vm' rev, fGo vm' rev as = withUnboxedWordArgsPub.go cx w k vm' rev as
  | [], vm', rev => by rw [hNil]; rfl
  | a :: rest, vm', rev => by
    rw [hCons]; unfold withUnboxedWordArgsPub.go
    cases a with
    | lit _ | erased => exact withUnboxedWordArgs_go_poly cx w k fGo hNil hCons rest vm' _
    | var x =>
      cases hl : vm'.lookup x with
      | none => simp only [hl]; exact withUnboxedWordArgs_go_poly cx w k fGo hNil hCons rest vm' _
      | some nr =>
        rcases nr with ⟨nx, rx⟩
        cases rx with
        | bigNat =>
          simp only [hl]
          have ih := withUnboxedWordArgs_go_poly cx w k fGo hNil hCons rest
          funext s; simp only [bind, ih]
        | base rb =>
          cases rb with
          | obj =>
            simp only [hl]
            have ih := withUnboxedWordArgs_go_poly cx w k fGo hNil hCons rest
            funext s; simp only [bind, ih]
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
            simp only [hl]; exact withUnboxedWordArgs_go_poly cx w k fGo hNil hCons rest vm' _

private theorem withUnboxedWordArgs_poly
    (fUnbox : BigCx → BVarMap → IxCC.Src.Width → List Arg →
      (BVarMap → List Arg → BLowerM Lower.Expr) → BLowerM Lower.Expr)
    (hDef : ∀ cx vm w as k, ∃ fGo : BVarMap → List Arg → List Arg → BLowerM Lower.Expr,
      fUnbox cx vm w as k = fGo vm [] as ∧
      (∀ vm' rev, fGo vm' rev [] = k vm' rev.reverse) ∧
      (∀ vm' rev a rest, fGo vm' rev (a :: rest) =
        match a with
        | .var x =>
          match vm'.lookup x with
          | some (nx, .base .obj) => do
            let ux ← bFreshLocalPub
            let unboxed ← coerceBigE cx (.base .obj) (.base (wordRepPub w)) (vE nx)
            let body ← fGo ((x, ux, .base (wordRepPub w)) :: vm') (.var x :: rev) rest
            return letE ux unboxed body
          | some (nx, .bigNat) => do
            let ux ← bFreshLocalPub
            let unboxed ← coerceBigE cx .bigNat (.base (wordRepPub w)) (vE nx)
            let body ← fGo ((x, ux, .base (wordRepPub w)) :: vm') (.var x :: rev) rest
            return letE ux unboxed body
          | _ => fGo vm' (a :: rev) rest
        | _ => fGo vm' (a :: rev) rest)) :
    ∀ cx vm w as k, fUnbox cx vm w as k = withUnboxedWordArgsPub cx vm w as k := by
  intro cx vm w as k
  obtain ⟨fGo, hEq, hN, hC⟩ := hDef cx vm w as k
  rw [hEq]; exact withUnboxedWordArgs_go_poly cx w k fGo hN hC as vm []

private theorem withUnboxedWordArgsPub_stateLe {cx : BigCx} {vm : BVarMap} {w : IxCC.Src.Width}
    {as : List Arg} {k : BVarMap → List Arg → BLowerM Lower.Expr}
    {s0 s1 : BState} {e : Lower.Expr}
    (h : withUnboxedWordArgsPub cx vm w as k s0 = .ok (e, s1))
    (hk : ∀ vm' as' sa sb ea, k vm' as' sa = .ok (ea, sb) → BStateLe sa sb) :
    BStateLe s0 s1 := by
  have aux : ∀ as0 vm0 rev0 sa sb ea,
      withUnboxedWordArgsPub.go cx w k vm0 rev0 as0 sa = .ok (ea, sb) → BStateLe sa sb := by
    intro as0; induction as0 with
    | nil => intro vm0 rev0 sa sb ea h0; exact hk _ _ _ _ _ h0
    | cons a rest ih =>
      intro vm0 rev0 sa sb ea h0; unfold withUnboxedWordArgsPub.go at h0
      cases a with
      | lit _ | erased => exact ih _ _ _ _ _ h0
      | var x =>
        cases hl : vm0.lookup x with
        | none => simp only [hl] at h0; exact ih _ _ _ _ _ h0
        | some nr =>
          rcases nr with ⟨nx, rx⟩
          cases rx with
          | bigNat =>
            simp only [hl] at h0
            obtain ⟨ux, s2, hf2, h0⟩ := bBind_inv h0
            obtain ⟨_, _, hle2⟩ := bFreshLocal_stateLe hf2 (fun _ => rfl)
            obtain ⟨unb, s3, hco3, h0⟩ := bBind_inv h0
            obtain ⟨bd, s4, hgo4, h0⟩ := bBind_inv h0
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
            exact (hle2.trans (coerceBigE_spec hco3).1).trans (ih _ _ _ _ _ hgo4)
          | base rb =>
            cases rb with
            | obj =>
              simp only [hl] at h0
              obtain ⟨ux, s2, hf2, h0⟩ := bBind_inv h0
              obtain ⟨_, _, hle2⟩ := bFreshLocal_stateLe hf2 (fun _ => rfl)
              obtain ⟨unb, s3, hco3, h0⟩ := bBind_inv h0
              obtain ⟨bd, s4, hgo4, h0⟩ := bBind_inv h0
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
              exact (hle2.trans (coerceBigE_spec hco3).1).trans (ih _ _ _ _ _ hgo4)
            | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
              simp only [hl] at h0; exact ih _ _ _ _ _ h0
  exact aux as vm [] s0 s1 e h

private theorem dataCtorIdx_go_poly (k : CtorKey)
    (fGo : Nat → List (CtorKey × List Shape) → Option (Nat × List Shape))
    (hNil : ∀ i, fGo i [] = none)
    (hCons : ∀ i k' fl rest, fGo i ((k', fl) :: rest) =
      if k' == k then some (i, fl) else fGo (i + 1) rest) :
    ∀ cs i, fGo i cs = dataCtorIdxPub.go k i cs
  | [], i => hNil i
  | (k', fl) :: rest, i => by
    rw [hCons]; unfold dataCtorIdxPub.go; split
    · rfl
    · exact dataCtorIdx_go_poly k fGo hNil hCons rest (i + 1)

private theorem dataCtorIdx_poly
    (fDCI : DataDecl CtorKey → CtorKey → Option (Nat × List Shape))
    (hDef : ∀ D k, ∃ fGo : Nat → List (CtorKey × List Shape) → Option (Nat × List Shape),
      fDCI D k = fGo 0 D.ctors ∧
      (∀ i, fGo i [] = none) ∧
      (∀ i k' fl rest, fGo i ((k', fl) :: rest) =
        if k' == k then some (i, fl) else fGo (i + 1) rest)) :
    ∀ D k, fDCI D k = dataCtorIdxPub D k := by
  intro D k
  obtain ⟨fGo, hEq, hN, hC⟩ := hDef D k
  rw [hEq]; exact dataCtorIdx_go_poly k fGo hN hC D.ctors 0

private theorem tPrimBigE_stateLe {cx : BigCx} {vm : BVarMap} {op : Prim} {as : List Arg}
    {target : BigRep} {st st' : BState} {res : Lower.Expr}
    (hprim : tPrimBigE cx vm op as target st = .ok (res, st')) :
    BStateLe st st' := by
  have hdBig : ∀ (s : BState), DemandLe s.base.demand { s.base.demand with needU64Bitwise := true } :=
    fun _ => by constructor <;> first | exact id | (intro _; rfl)
  have hfBig : ∀ (s : BState) (b : TState), BFlagsLe s { s with needBigNat := true, base := b } :=
    fun _ _ => by constructor <;> first | exact id | (intro _; rfl)
  have hMarkBig : ∀ {fM : BLowerM Unit} {s0 s1 : BState} {x : Unit},
      fM s0 = .ok (x, s1) → (∀ s, fM s = bMarkBigNatPub s) → BStateLe s0 s1 := fun h0 hf => by
    rw [hf] at h0; unfold bMarkBigNatPub at h0
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
    exact ⟨⟨le_refl _, le_refl _, rfl, hdBig _⟩, hfBig _ _⟩
  cases op with
  | natPred | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd
  | natLand | natLor | natXor | natShl | natShr | natBeq | natBle | natBlt =>
    exact (tPrimBigE_spec (by rfl) hprim).1
  | arr aop =>
    dsimp only [tPrimBigE] at hprim
    exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
  | word w wop =>
    dsimp only [tPrimBigE] at hprim
    have hUnbox : ∀ {fUnbox : BigCx → BVarMap → IxCC.Src.Width → List Arg →
            (BVarMap → List Arg → BLowerM Lower.Expr) → BLowerM Lower.Expr}
        {k : BVarMap → List Arg → BLowerM Lower.Expr} {as0 : List Arg} {s0 s1 : BState} {e0 : Lower.Expr},
        fUnbox cx vm w as0 k s0 = .ok (e0, s1) →
        (∀ vm' as' sa sb ea, k vm' as' sa = .ok (ea, sb) → BStateLe sa sb) →
        (∀ cx' vm' w' as' k', fUnbox cx' vm' w' as' k' = withUnboxedWordArgsPub cx' vm' w' as' k') →
        BStateLe s0 s1 := by
      intro fUnbox k as0 s0 s1 e0 h hk hfU
      rw [hfU] at h; exact withUnboxedWordArgsPub_stateLe h hk
    have hOfNatArg : ∀ {fBig fW64 fObj : BVarMap → Arg → Bool}
        {fMB : BLowerM Unit} {fM : (Demand → Demand) → BLowerM Unit}
        {fMS : (BState → BState) → BLowerM Unit} {fF : BLowerM String}
        {fL : TLowerM Lower.Expr → BLowerM Lower.Expr} {fBV : BVarMap → TVarMap}
        {fWR : IxCC.Src.Width → Rep} (a : Arg),
        (if fBig vm a then do
           fMB
           let xa ← tArgBigE cx vm a .bigNat
           let (fnName, outR) := match w with
             | .w8 => ("KernelPrim::klimbs_low_u8", Rep.w8)
             | .w16 => ("KernelPrim::klimbs_low_u16", Rep.w16)
             | .w32 => ("KernelPrim::klimbs_low_u32", Rep.w32)
             | .w64 => ("KernelPrim::klimbs_low_u64", Rep.w64)
           coerceBigE cx (.base outR) target (callE fnName [xa])
         else if fW64 vm a then do
           fM fun d => { d with needU64Bitwise := true }
           let xa ← tArgBigE cx vm a (.base .w64)
           let (raw, outR) ← match w with
             | .w8 => pure (callE "UInt8::to_field" [.index xa 0], Rep.w8)
             | .w16 =>
               let tmp ← fF
               pure (letE tmp xa <| addE (callE "UInt8::to_field" [.index (vE tmp) 0])
                 (.binary .mul (litE 256) (callE "UInt8::to_field" [.index (vE tmp) 1])), Rep.w16)
             | .w32 =>
               let tmp ← fF
               pure (letE tmp xa <| callE "UInt32::from_bytes"
                 [.array [.index (vE tmp) 0, .index (vE tmp) 1, .index (vE tmp) 2, .index (vE tmp) 3]], Rep.w32)
             | .w64 => pure (xa, Rep.w64)
           coerceBigE cx (.base outR) target raw
         else if fObj vm a then do
           fMB
           fM fun d => { d with needObj := true }
           let xa ← tArgBigE cx vm a (.base .obj)
           let (fnName, outR) ← match w with
             | .w8 => fMS fun s => { s with needObjLowU8 := true }; pure ("obj_low_u8", Rep.w8)
             | .w16 => fMS fun s => { s with needObjLowU16 := true }; pure ("obj_low_u16", Rep.w16)
             | .w32 => fM fun d => { d with needU32OfField := true }; fMS fun s => { s with needObjLowU32 := true }; pure ("obj_low_u32", Rep.w32)
             | .w64 => fMS fun s => { s with needObjLowU64 := true }; pure ("obj_low_u64", Rep.w64)
           coerceBigE cx (.base outR) target (callE fnName [xa])
         else do
           let outR := fWR w
           let e ← fL (TypedLower.tPrimE cx.base (fBV vm) (.word w .ofNat) [a] outR)
           coerceBigE cx (.base outR) target e) st = .ok (res, st') →
        (∀ s, fMB s = bMarkBigNatPub s) →
        (∀ u s, fM u s = bMarkPub u s) →
        (∀ u s, fMS u s = bMarkStatePub u s) →
        (∀ s, fF s = bFreshLocalPub s) →
        (∀ m s, fL m s = liftBasePub m s) →
        BStateLe st st' := by
      intro fBig fW64 fObj fMB fM fMS fF fL fBV fWR a h0 hfMB hfM hfMS hfF hfL
      split at h0
      · obtain ⟨_, s1, h1, h0⟩ := bBind_inv h0
        obtain ⟨xa, s2, h2, h3⟩ := bBind_inv h0
        exact ((hMarkBig h1 hfMB).trans (tArgBigE_spec h2).1).trans (coerceBigE_spec h3).1
      · split at h0
        · obtain ⟨_, s1, h1, h0⟩ := bBind_inv h0
          obtain ⟨_, hle1⟩ := bMark_stateLe h1 hfM
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          obtain ⟨xa, s2, h2, h0⟩ := bBind_inv h0
          cases w with
          | w8 | w64 =>
            obtain ⟨⟨raw, outR⟩, s3, h3, h4⟩ := bBind_inv h0
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
            obtain ⟨_, rfl⟩ := h3
            exact (hle1.trans (tArgBigE_spec h2).1).trans (coerceBigE_spec h4).1
          | w16 | w32 =>
            dsimp only at h0
            obtain ⟨tmp, sF, hF, h0⟩ := bBind_inv h0
            obtain ⟨_, _, hleF⟩ := bFreshLocal_stateLe hF hfF
            obtain ⟨⟨raw, outR⟩, s3, h3, h4⟩ := bBind_inv h0
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
            obtain ⟨_, rfl⟩ := h3
            exact ((hle1.trans (tArgBigE_spec h2).1).trans hleF).trans (coerceBigE_spec h4).1
        · split at h0
          · obtain ⟨_, s1, h1, h0⟩ := bBind_inv h0
            obtain ⟨_, s2, h2, h0⟩ := bBind_inv h0
            obtain ⟨_, hle2⟩ := bMark_stateLe h2 hfM
              (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨xa, s3, h3, h0⟩ := bBind_inv h0
            cases w with
            | w8 | w16 | w64 =>
              dsimp only at h0
              obtain ⟨_, sS, hS, h0⟩ := bBind_inv h0
              obtain ⟨_, hleS⟩ := bMarkState_stateLe hS hfMS
                (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
              obtain ⟨⟨fnName, outR⟩, s4, h4, h5⟩ := bBind_inv h0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
              obtain ⟨_, rfl⟩ := h4
              exact ((((hMarkBig h1 hfMB).trans hle2).trans (tArgBigE_spec h3).1).trans hleS).trans (coerceBigE_spec h5).1
            | w32 =>
              dsimp only at h0
              obtain ⟨_, sM, hM, h0⟩ := bBind_inv h0
              obtain ⟨_, hleM⟩ := bMark_stateLe hM hfM
                (fun _ => by constructor <;> first | exact id | (intro _; rfl))
              obtain ⟨_, sS, hS, h0⟩ := bBind_inv h0
              obtain ⟨_, hleS⟩ := bMarkState_stateLe hS hfMS
                (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
              obtain ⟨⟨fnName, outR⟩, s4, h4, h5⟩ := bBind_inv h0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
              obtain ⟨_, rfl⟩ := h4
              exact (((((hMarkBig h1 hfMB).trans hle2).trans (tArgBigE_spec h3).1).trans hleM).trans hleS).trans
                (coerceBigE_spec h5).1
          · obtain ⟨e1, s1, h1, h2⟩ := bBind_inv h0
            exact (liftBase_stateLe h1 hfL
              (fun _ hb => (TypedBackward.tPrimE_spec hb).1)).trans (coerceBigE_spec h2).1
    have hIf : ∀ {c : Bool} {m1 m2 : BLowerM Lower.Expr} {s0 s1 : BState} {e0 : Lower.Expr},
        (if c = true then m1 else m2) s0 = .ok (e0, s1) →
        (m1 s0 = .ok (e0, s1) → BStateLe s0 s1) →
        (m2 s0 = .ok (e0, s1) → BStateLe s0 s1) → BStateLe s0 s1 := by
      intro c m1 m2 s0 s1 e0 h h1 h2
      cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at h
      · exact h2 h
      · exact h1 h
    have hSomeWord : ∀ {wop' : IxCC.Src.WordOp} {outR : Rep} {as' : List Arg} {tvm : TVarMap}
        {fL : TLowerM Lower.Expr → BLowerM Lower.Expr}
        {s0 s1 : BState} {e0 : Lower.Expr},
        (do let e ← fL (TypedLower.tPrimE cx.base tvm (.word w wop') as' outR)
            coerceBigE cx (.base outR) target e : BLowerM Lower.Expr) s0 = .ok (e0, s1) →
        (∀ m s, fL m s = liftBasePub m s) →
        BStateLe s0 s1 := by
      intro wop' outR as' tvm fL s0 s1 e0 h hfL
      obtain ⟨e1, sm, ha, hb⟩ := bBind_inv h
      exact (liftBase_stateLe ha hfL (fun _ hb0 => (TypedBackward.tPrimE_spec hb0).1)).trans
        (coerceBigE_spec hb).1
    have hNoneWord : ∀ {wop' : IxCC.Src.WordOp} {as' : List Arg} {tvm : TVarMap}
        {fL : TLowerM Lower.Expr → BLowerM Lower.Expr}
        {fBL : Except String Lower.Expr → BLowerM Lower.Expr}
        {s0 s1 : BState} {e0 : Lower.Expr},
        (match target with
         | .base tr => fL (TypedLower.tPrimE cx.base tvm (.word w wop') as' tr)
         | .bigNat => fBL (throw "bool word prim targeting bigNat") : BLowerM Lower.Expr) s0 = .ok (e0, s1) →
        (∀ m s, fL m s = liftBasePub m s) →
        (∀ x s, fBL x s = bLiftPub x s) →
        BStateLe s0 s1 := by
      intro wop' as' tvm fL fBL s0 s1 e0 h hfL hfBL
      cases target with
      | bigNat => exact False.elim (bLift_throw_false h hfBL)
      | base tr =>
        exact liftBase_stateLe h hfL (fun _ hb0 => (TypedBackward.tPrimE_spec hb0).1)
    have hDefaultNone : ∀ {as0 : List Arg} {c : Bool}
        {fUnbox : BigCx → BVarMap → IxCC.Src.Width → List Arg →
          (BVarMap → List Arg → BLowerM Lower.Expr) → BLowerM Lower.Expr}
        {k : BVarMap → List Arg → BLowerM Lower.Expr},
        (if c = true then fUnbox cx vm w as0 k else k vm as0) st = .ok (res, st') →
        (∀ vm' as' s0 s1 e0, k vm' as' s0 = .ok (e0, s1) → BStateLe s0 s1) →
        (∀ cx' vm' w' as' k', fUnbox cx' vm' w' as' k' = withUnboxedWordArgsPub cx' vm' w' as' k') →
        BStateLe st st' := fun h hk hfU =>
      hIf h (fun h1 => hUnbox h1 hk hfU) (fun h2 => hk _ _ _ _ _ h2)
    have hUnboxEq : ∀ (fUnbox : BigCx → BVarMap → IxCC.Src.Width → List Arg →
          (BVarMap → List Arg → BLowerM Lower.Expr) → BLowerM Lower.Expr),
        (∀ cx' vm' w' as' k', ∃ fGo : BVarMap → List Arg → List Arg → BLowerM Lower.Expr,
          fUnbox cx' vm' w' as' k' = fGo vm' [] as' ∧
          (∀ vm'' rev, fGo vm'' rev [] = k' vm'' rev.reverse) ∧
          (∀ vm'' rev a rest, fGo vm'' rev (a :: rest) =
            match a with
            | .var x =>
              match vm''.lookup x with
              | some (nx, .base .obj) => do
                let ux ← bFreshLocalPub
                let unboxed ← coerceBigE cx' (.base .obj) (.base (wordRepPub w')) (vE nx)
                let body ← fGo ((x, ux, .base (wordRepPub w')) :: vm'') (.var x :: rev) rest
                return letE ux unboxed body
              | some (nx, .bigNat) => do
                let ux ← bFreshLocalPub
                let unboxed ← coerceBigE cx' .bigNat (.base (wordRepPub w')) (vE nx)
                let body ← fGo ((x, ux, .base (wordRepPub w')) :: vm'') (.var x :: rev) rest
                return letE ux unboxed body
              | _ => fGo vm'' (a :: rev) rest
            | _ => fGo vm'' (a :: rev) rest)) →
        ∀ cx' vm' w' as' k', fUnbox cx' vm' w' as' k' = withUnboxedWordArgsPub cx' vm' w' as' k' :=
      fun fU hD => withUnboxedWordArgs_poly fU hD
    cases wop with
    | ofNat =>
      cases as with
      | nil => exact hSomeWord (outR := _) hprim (fun _ _ => rfl)
      | cons a rest =>
        cases rest with
        | cons b tl =>
          cases a with
          | lit l =>
            cases l with
            | nat _ | str _ =>
              exact hDefaultNone hprim
                (fun _ _ _ _ _ h2 => hSomeWord (outR := _) h2 (fun _ _ => rfl))
                (hUnboxEq _ fun _ _ w' _ _ => by cases w' <;> exact ⟨_, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
          | var _ | erased =>
            exact hDefaultNone hprim
              (fun _ _ _ _ _ h2 => hSomeWord (outR := _) h2 (fun _ _ => rfl))
              (hUnboxEq _ fun _ _ w' _ _ => by cases w' <;> exact ⟨_, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
        | nil =>
          cases a with
          | lit l =>
            cases l with
            | nat n =>
              cases w with
              | w8 | w16 | w32 =>
                dsimp only at hprim
                obtain ⟨⟨raw, outR⟩, s1, h1, h2⟩ := bBind_inv hprim
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1); exact (coerceBigE_spec h2).1
              | w64 =>
                dsimp only at hprim
                obtain ⟨_, sM, hM, hprim⟩ := bBind_inv hprim
                obtain ⟨_, hleM⟩ := bMark_stateLe hM (fun _ _ => rfl)
                  (fun _ => by constructor <;> first | exact id | (intro _; rfl))
                obtain ⟨⟨raw, outR⟩, s1, h1, h2⟩ := bBind_inv hprim
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1); exact hleM.trans (coerceBigE_spec h2).1
            | str s => exact hOfNatArg (.lit (.str s)) hprim (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
          | var x => exact hOfNatArg (.var x) hprim (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
          | erased => exact hOfNatArg .erased hprim (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    | toNat =>
      cases as with
      | nil => exact hNoneWord hprim (fun _ _ => rfl) (fun _ _ => rfl)
      | cons a rest =>
        cases rest with
        | nil =>
          obtain ⟨xa, s1, h1, h2⟩ := bBind_inv hprim
          exact (tArgBigE_spec h1).1.trans (coerceBigE_spec h2).1
        | cons b tl =>
          exact hDefaultNone hprim
            (fun _ _ _ _ _ h2 => hNoneWord h2 (fun _ _ => rfl) (fun _ _ => rfl))
            (hUnboxEq _ fun _ _ w' _ _ => by cases w' <;> exact ⟨_, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
    | decEq | decLt | decLe =>
      dsimp only at hprim
      exact hDefaultNone hprim
        (fun _ _ _ _ _ h2 => hNoneWord h2 (fun _ _ => rfl) (fun _ _ => rfl))
        (hUnboxEq _ fun _ _ w' _ _ => by cases w' <;> exact ⟨_, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
    | _ =>
      dsimp only at hprim
      exact hDefaultNone hprim
        (fun _ _ _ _ _ h2 => hSomeWord (outR := _) h2 (fun _ _ => rfl))
        (hUnboxEq _ fun _ _ w' _ _ => by cases w' <;> exact ⟨_, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

private theorem tRhsBigE_stateLe {cx : BigCx} {vm : BVarMap} {nz : List Var}
    {offs : OffMap} {loaded : LoadedMap} {r : Rhs} {target : BigRep}
    {st st' : BState} {res : Lower.Expr} {xOff? : Option (String × Nat)}
    (hrhs : tRhsBigE cx vm nz offs loaded r target st = .ok ((res, xOff?), st')) :
    BStateLe st st' := by
  have hbTrap : ∀ {fT : BigCx → BigRep → String → BLowerM Lower.Expr}
      {r0 : BigRep} {msg : String} {s0 s1 : BState} {e0 : Lower.Expr},
      fT cx r0 msg s0 = .ok (e0, s1) →
      (∀ r' msg' s', (fT cx r' msg' s').map Prod.snd =
        (BigNatLower.tCaseBigE cx "__t" (.base .irr) r' [] (some (litE 0)) s').map Prod.snd) →
      BStateLe s0 s1 := by
    intro fT r0 msg s0 s1 e0 ht heq
    have h0 := heq r0 msg s0
    rw [ht] at h0
    cases hc : tCaseBigE cx "__t" (.base .irr) r0 [] (some (litE 0)) s0 with
    | error _ => rw [hc] at h0; cases h0
    | ok p =>
      rcases p with ⟨e', s'⟩
      rw [hc] at h0
      simp only [Except.map, Except.ok.injEq] at h0
      subst h0
      exact (tCaseBigE_spec hc).1
  have hTrapEqPf : ∀ {fT : BigCx → BigRep → String → BLowerM Lower.Expr}
      {r0 : BigRep} {msg : String} {s0 s1 : BState} {e0 : Lower.Expr},
      fT cx r0 msg s0 = .ok (e0, s1) →
      (∀ r' msg' s', ∃ fD : BigRep → BLowerM Lower.Expr,
        fT cx r' msg' s' = (do let dv ← fD r'; return seqE (.builtin (.assertEq (assertion msg')) [litE 0, litE 1]) dv) s' ∧
        tCaseBigE cx "__t" (.base .irr) r' [] (some (litE 0)) s' =
          (do let dv ← fD r'; return seqE (.builtin (.assertEq (assertion "case on erased value")) [litE 0, litE 1]) dv) s') →
      BStateLe s0 s1 := by
    intro fT r0 msg s0 s1 e0 ht hD
    apply hbTrap ht
    intro r' msg' s'
    obtain ⟨fD, h1, h2⟩ := hD r' msg' s'
    rw [h1, h2]
    simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
    cases fD r' s' <;> rfl
  have hStepDown : ∀ {fSD : BigCx → OffMap → Var → String → BigRep → BigRep → BLowerM (Lower.Expr × Option (String × Nat))}
      {x : Var} {nx : String} {rx : BigRep} {s0 s1 : BState} {e0 : Lower.Expr} {o0 : Option (String × Nat)},
      fSD cx offs x nx rx target s0 = .ok ((e0, o0), s1) →
      (∀ o x' nx' rx' t', fSD cx o x' nx' rx' t' =
        match o.lookup x' with
        | some (baseNm, d) =>
          if d < 256 then do
            let e ← coerceBigE cx (.base (.nat rx'.fieldBound)) t' (subE (vE baseNm) (litE (d + 1)))
            return (e, match t' with | .base (.nat _) => some (baseNm, d + 1) | _ => none)
          else do
            let e ← coerceBigE cx (.base (.nat rx'.fieldBound)) t' (subE (vE nx') (litE 1))
            return (e, match t' with | .base (.nat _) => some (nx', 1) | _ => none)
        | none => do
          let e ← coerceBigE cx (.base (.nat rx'.fieldBound)) t' (subE (vE nx') (litE 1))
          return (e, match t' with | .base (.nat _) => some (nx', 1) | _ => none)) →
      BStateLe s0 s1 := by
    intro fSD x nx rx s0 s1 e0 o0 hs hdef
    rw [hdef] at hs
    cases hlu : offs.lookup x with
    | none =>
      simp only [hlu] at hs
      obtain ⟨e1, s2, hco, hs⟩ := bBind_inv hs
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
      obtain ⟨_, rfl⟩ := hs; exact (coerceBigE_spec hco).1
    | some bd =>
      rcases bd with ⟨baseNm, d⟩
      simp only [hlu] at hs
      by_cases hd : d < 256
      · simp only [hd, ↓reduceIte] at hs
        obtain ⟨e1, s2, hco, hs⟩ := bBind_inv hs
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
        obtain ⟨_, rfl⟩ := hs; exact (coerceBigE_spec hco).1
      · simp only [hd, ↓reduceIte] at hs
        obtain ⟨e1, s2, hco, hs⟩ := bBind_inv hs
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
        obtain ⟨_, rfl⟩ := hs; exact (coerceBigE_spec hco).1
  cases r with
  | arg _ | call _ _ => exact (tRhsBigE_spec (by rfl) hrhs).1
  | ctor c as =>
    dsimp only [tRhsBigE] at hrhs
    cases hc : cx.fast.ctorEntry? cx.base.P c.key with
    | none => simp only [hc] at hrhs; exact False.elim (bLift_throw_false hrhs (fun _ _ => rfl))
    | some ie =>
      rcases ie with ⟨idx, entry⟩
      simp only [hc] at hrhs
      by_cases har : (as.length == entry.arity && c.arity == entry.arity) = true
      · simp only [har, ↓reduceIte] at hrhs
        have hObjBranch : ∀ {fM : (Demand → Demand) → BLowerM Unit} (tgt : BigRep),
            (do fM fun d => { d with needObj := true }
                let argEs ← as.mapM fun a => do pure (.store (← tArgBigE cx vm a (.base .obj)))
                let e ← coerceBigE cx (.base .obj) tgt (mk (ctorNameOf idx entry.key) argEs)
                pure (e, none) : BLowerM _) st = .ok ((res, xOff?), st') →
            (∀ u s, fM u s = bMarkPub u s) →
            BStateLe st st' := by
          intro fM tgt hrun hfM
          obtain ⟨_, sM, hM, hrun⟩ := bBind_inv hrun
          obtain ⟨_, hleM⟩ := bMark_stateLe hM hfM
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          obtain ⟨es, s2, hes, hrun⟩ := bBind_inv hrun
          obtain ⟨e1, s3, hco, hpair⟩ := bBind_inv hrun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hpair)
          have hmap : ∀ (xs : List Arg) (sa sb : BState) (es0 : List Lower.Expr),
              xs.mapM (m := BLowerM) (fun a => do pure (.store (← tArgBigE cx vm a (.base .obj)))) sa =
                .ok (es0, sb) → BStateLe sa sb := by
            intro xs; induction xs with
            | nil =>
              intro sa sb es0 hm0
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at hm0
              obtain ⟨_, rfl⟩ := hm0; exact BStateLe.refl _
            | cons hd tl ih =>
              intro sa sb es0 hm0; rw [List.mapM_cons] at hm0
              obtain ⟨e0, sm, h0, hm0⟩ := bBind_inv hm0
              obtain ⟨et, s3, ht, hm0⟩ := bBind_inv hm0
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm0)
              obtain ⟨ae, sA, hA, h0⟩ := bBind_inv h0
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
              exact (tArgBigE_spec hA).1.trans (ih _ _ _ ht)
          exact (hleM.trans (hmap _ _ _ _ hes)).trans (coerceBigE_spec hco).1
        cases target with
        | bigNat => dsimp only at hrhs; exact hObjBranch .bigNat hrhs (fun _ _ => rfl)
        | base tr =>
          cases tr with
          | «enum» _ =>
            dsimp only at hrhs
            obtain ⟨_, sm, h1, h2⟩ := bBind_inv hrhs
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h2)
            exact BStateLe.refl _
          | data d =>
            dsimp only at hrhs
            cases hD : cx.fast.datasArr[d]? with
            | none =>
              simp only [hD] at hrhs
              obtain ⟨_, _, h1, _⟩ := bBind_inv hrhs
              exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
            | some D =>
              simp only [hD] at hrhs
              have hStepData : ∀ {fD : DataDecl CtorKey → CtorKey → Option (Nat × List Shape)}
                  {errM : BLowerM (Lower.Expr × Option (String × Nat))}
                  {mkRes : List Lower.Expr → BLowerM (Lower.Expr × Option (String × Nat))},
                  ((do
                    let some (ci, fl) := fD D c.key | errM
                    let fes ← (as.zip fl).zipIdx.mapM fun ((a, sh), fi) => do
                      let fr := cx.dataFieldRep d ci fi sh
                      let ae ← tArgBigE cx vm a fr
                      pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae else ae)
                    mkRes fes) : BLowerM (Lower.Expr × Option (String × Nat))) st = .ok ((res, xOff?), st') →
                  (∀ D0 k0, fD D0 k0 = dataCtorIdxPub D0 k0) →
                  (∃ msg, errM st = .error msg) →
                  (∀ fes s, mkRes fes s = .ok ((
                    (if cx.isPtrData d then Aiur.Generic.Expr.store (.construct (dataName d) (some []) (ctorNameOf idx entry.key) fes)
                     else .construct (dataName d) (some []) (ctorNameOf idx entry.key) fes), none), s)) →
                  ∃ ci fl fes,
                    ((as.zip fl).zipIdx.mapM (m := BLowerM) fun ((a, sh), fi) => do
                      let fr := cx.dataFieldRep d ci fi sh
                      let ae ← tArgBigE cx vm a fr
                      pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae else ae)) st = .ok (fes, st') := by
                intro fD errM mkRes h0 hfD ⟨msg, herr⟩ hmk
                rw [hfD] at h0
                cases hci : dataCtorIdxPub D c.key with
                | none => simp only [hci] at h0; rw [herr] at h0; cases h0
                | some cf =>
                  rcases cf with ⟨ci, fl⟩
                  simp only [hci] at h0
                  obtain ⟨fes, s2, hmap, h0⟩ := bBind_inv h0
                  rw [hmk] at h0
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
                  exact ⟨ci, fl, fes, hmap⟩
              obtain ⟨ci, fl, fes, hfs⟩ := hStepData hrhs
                (dataCtorIdx_poly _ fun _ _ => ⟨_, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩)
                ⟨_, rfl⟩ (fun _ _ => rfl)
              have hmap : ∀ (xs : List ((Arg × Shape) × Nat)) (sa sb : BState) (es : List Lower.Expr),
                  xs.mapM (m := BLowerM) (fun ((a, sh), fi) => do
                    let fr := cx.dataFieldRep d ci fi sh
                    let ae ← tArgBigE cx vm a fr
                    pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae else ae)) sa =
                    .ok (es, sb) → BStateLe sa sb := by
                intro xs; induction xs with
                | nil =>
                  intro sa sb es hm0
                  simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                    Except.ok.injEq, Prod.mk.injEq] at hm0
                  obtain ⟨_, rfl⟩ := hm0; exact BStateLe.refl _
                | cons hd tl ih =>
                  intro sa sb es hm0; rw [List.mapM_cons] at hm0
                  obtain ⟨e0, sm, h0, hm0⟩ := bBind_inv hm0
                  obtain ⟨et, s3, ht, hm0⟩ := bBind_inv hm0
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm0)
                  obtain ⟨ae, sA, hA, h0⟩ := bBind_inv h0
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
                  exact (tArgBigE_spec hA).1.trans (ih _ _ _ ht)
              exact hmap _ _ _ _ hfs
          | irr | nat _ | w8 | w16 | w32 | w64 | obj => dsimp only at hrhs; exact hObjBranch (.base _) hrhs (fun _ _ => rfl)
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at hrhs
        obtain ⟨_, _, h1, _⟩ := bBind_inv hrhs
        exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
  | proj x c i =>
    dsimp only [tRhsBigE] at hrhs
    have hdBig : ∀ (s : BState), DemandLe s.base.demand { s.base.demand with needU64Bitwise := true } :=
      fun _ => by constructor <;> first | exact id | (intro _; rfl)
    have hfBig : ∀ (s : BState) (b : TState), BFlagsLe s { s with needBigNat := true, base := b } :=
      fun _ _ => by constructor <;> first | exact id | (intro _; rfl)
    cases hl : vm.lookup x with
    | none => simp only [hl] at hrhs; exact False.elim (bLift_throw_false hrhs (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl] at hrhs
      cases rx with
      | bigNat =>
        by_cases hns : (cx.base.P.known.natSucc == some c && i == 0) = true
        · simp only [hns, ↓reduceIte] at hrhs
          obtain ⟨_, s1, h1, hrhs⟩ := bBind_inv hrhs
          have hle1 : BStateLe st s1 := by
            have hMk : ∀ {fM : BLowerM Unit} {sa sb : BState} {u : Unit},
                fM sa = .ok (u, sb) → (∀ s, fM s = bMarkBigNatPub s) → BStateLe sa sb := fun hm hd => by
              rw [hd] at hm; unfold bMarkBigNatPub at hm
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
              exact ⟨⟨le_refl _, le_refl _, rfl, hdBig _⟩, hfBig _ _⟩
            exact hMk h1 (fun _ => rfl)
          by_cases hnzx : nz.contains x = true
          · simp only [hnzx, ↓reduceIte] at hrhs
            obtain ⟨e2, s2, h2, hrhs⟩ := bBind_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨_, rfl⟩ := hrhs; exact hle1.trans (coerceBigE_spec h2).1
          · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs
            obtain ⟨tr, s2, h2, hrhs⟩ := bBind_inv hrhs
            obtain ⟨e3, s3, h3, hrhs⟩ := bBind_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨_, rfl⟩ := hrhs
            exact (hle1.trans (hTrapEqPf h2 (fun _ _ _ => ⟨_, rfl, rfl⟩))).trans (coerceBigE_spec h3).1
        · simp only [hns, Bool.false_eq_true, ↓reduceIte] at hrhs
          obtain ⟨tr, s1, h1, hrhs⟩ := bBind_inv hrhs
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
          obtain ⟨_, rfl⟩ := hrhs; exact hTrapEqPf h1 (fun _ _ _ => ⟨_, rfl, rfl⟩)
      | base rb =>
        cases rb with
        | nat _ | w8 | w16 =>
          by_cases hns : (cx.base.P.known.natSucc == some c && i == 0) = true
          · simp only [hns, ↓reduceIte] at hrhs
            by_cases hnzx : nz.contains x = true
            · simp only [hnzx, ↓reduceIte] at hrhs; exact hStepDown hrhs (fun _ _ _ _ _ => rfl)
            · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs
              obtain ⟨tr, s1, h1, hrhs⟩ := bBind_inv hrhs
              obtain ⟨e2, s2, h2, hrhs⟩ := bBind_inv hrhs
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
              obtain ⟨_, rfl⟩ := hrhs
              exact (hTrapEqPf h1 (fun _ _ _ => ⟨_, rfl, rfl⟩)).trans (coerceBigE_spec h2).1
          · simp only [hns, Bool.false_eq_true, ↓reduceIte] at hrhs
            obtain ⟨tr, s1, h1, hrhs⟩ := bBind_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨_, rfl⟩ := hrhs; exact hTrapEqPf h1 (fun _ _ _ => ⟨_, rfl, rfl⟩)
        | data d =>
          cases hD : cx.fast.datasArr[d]? with
          | none => simp only [hD] at hrhs; exact False.elim (bLift_throw_false hrhs (fun _ _ => rfl))
          | some D =>
            simp only [hD] at hrhs
            have hProjD : ∀ {fDC : DataDecl CtorKey → CtorKey → Option (Nat × List Shape)}
                {fF : BLowerM String} {fT : BigCx → BigRep → String → BLowerM Lower.Expr},
                (match fDC D c with
                 | some (ci, fl) =>
                   match cx.fast.ctorEntry? cx.base.P c, fl[i]? with
                   | some (idx, entry), some sh => do
                     let q ← fF
                     let body ← coerceBigE cx (cx.dataFieldRep d ci i sh) target
                       (if cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci i sh) then .load (vE q) else vE q)
                     pure (matchE
                       (if cx.isPtrData d then
                          match lookupLoaded loaded x d with | some vx => vE vx | none => .load (vE nx)
                        else vE nx)
                       [(Generic.Pattern.construct (Ty.named (dataName d) []) (ctorNameOf idx entry.key)
                          (List.map (fun j => if j = i then Generic.Pattern.bind q else Generic.Pattern.wildcard)
                            (List.range entry.arity)), body)], none)
                   | _, _ => do pure (← fT cx target "projection of missing data field", none)
                 | none => do pure (← fT cx target "projection of missing data ctor", none) : BLowerM _) st =
                  .ok ((res, xOff?), st') →
                (∀ s, fF s = bFreshLocalPub s) →
                (∀ r' msg' s', ∃ fD : BigRep → BLowerM Lower.Expr,
                  fT cx r' msg' s' = (do let dv ← fD r'; return seqE (.builtin (.assertEq (assertion msg')) [litE 0, litE 1]) dv) s' ∧
                  tCaseBigE cx "__t" (.base .irr) r' [] (some (litE 0)) s' =
                    (do let dv ← fD r'; return seqE (.builtin (.assertEq (assertion "case on erased value")) [litE 0, litE 1]) dv) s') →
                BStateLe st st' := by
              intro fDC fF fT h0 hfF hTD
              cases hci : fDC D c with
              | none =>
                simp only [hci] at h0
                obtain ⟨tr, s1, h1, h0⟩ := bBind_inv h0
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
                exact hTrapEqPf h1 hTD
              | some cf =>
                rcases cf with ⟨ci, fl⟩
                simp only [hci] at h0
                cases hce : cx.fast.ctorEntry? cx.base.P c with
                | none =>
                  simp only [hce] at h0
                  obtain ⟨tr, s1, h1, h0⟩ := bBind_inv h0
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
                  exact hTrapEqPf h1 hTD
                | some ie =>
                  cases hsh : fl[i]? with
                  | none =>
                    simp only [hce, hsh] at h0
                    obtain ⟨tr, s1, h1, h0⟩ := bBind_inv h0
                    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
                    exact hTrapEqPf h1 hTD
                  | some sh =>
                    simp only [hce, hsh] at h0
                    obtain ⟨q, s1, h1, h0⟩ := bBind_inv h0
                    obtain ⟨_, _, hle1⟩ := bFreshLocal_stateLe h1 hfF
                    obtain ⟨bd, s2, h2, h0⟩ := bBind_inv h0
                    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
                    exact hle1.trans (coerceBigE_spec h2).1
            exact hProjD hrhs (fun _ => rfl) (fun _ _ _ => ⟨_, rfl, rfl⟩)
        | obj =>
          obtain ⟨_, s1, h1, hrhs⟩ := bBind_inv hrhs
          obtain ⟨_, hle1⟩ := bMark_stateLe h1 (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          by_cases hns : (cx.base.P.known.natSucc == some c && i == 0) = true
          · simp only [hns, ↓reduceIte] at hrhs
            obtain ⟨_, s2, h2, hrhs⟩ := bBind_inv hrhs
            have hle2 : BStateLe s1 s2 := by
              have hMk : ∀ {fM : BLowerM Unit} {sa sb : BState} {u : Unit},
                  fM sa = .ok (u, sb) →
                  (∀ s, fM s = .ok ((), { s with
                    needBigNat := true, needKlimbsToObj := true,
                    base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  BStateLe sa sb := fun hm hd => by
                rw [hd] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
                exact ⟨⟨le_refl _, le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                  by constructor <;> first | exact id | (intro _; rfl)⟩
              exact hMk h2 (fun _ => rfl)
            obtain ⟨qn, s3, h3, hrhs⟩ := bBind_inv hrhs
            obtain ⟨_, _, hle3⟩ := bFreshLocal_stateLe h3 (fun _ => rfl)
            obtain ⟨qbn, s4, h4, hrhs⟩ := bBind_inv hrhs
            obtain ⟨_, _, hle4⟩ := bFreshLocal_stateLe h4 (fun _ => rfl)
            obtain ⟨tr, s5, h5, hrhs⟩ := bBind_inv hrhs
            obtain ⟨e6, s6, h6, hrhs⟩ := bBind_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨_, rfl⟩ := hrhs
            exact ((((hle1.trans hle2).trans hle3).trans hle4).trans
              (hTrapEqPf h5 (fun _ _ _ => ⟨_, rfl, rfl⟩))).trans (coerceBigE_spec h6).1
          · simp only [hns, Bool.false_eq_true, ↓reduceIte] at hrhs
            obtain ⟨e2, s2, h2, hrhs⟩ := bBind_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨_, rfl⟩ := hrhs; exact hle1.trans (coerceBigE_spec h2).1
        | irr | w32 | w64 | «enum» _ =>
          obtain ⟨tr, s1, h1, hrhs⟩ := bBind_inv hrhs
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
          obtain ⟨_, rfl⟩ := hrhs; exact hTrapEqPf h1 (fun _ _ _ => ⟨_, rfl, rfl⟩)
  | prim op as =>
    dsimp only [tRhsBigE] at hrhs
    have hPrimRet : ∀ {op' : Prim} {as' : List Arg} {tgt' : BigRep}
        {s0 s1 : BState} {e0 : Lower.Expr} {o0 : Option (String × Nat)},
        (do return (← tPrimBigE cx vm op' as' tgt', none) : BLowerM _) s0 = .ok ((e0, o0), s1) →
        BStateLe s0 s1 := by
      intro op' as' tgt' s0 s1 e0 o0 hp
      obtain ⟨e1, s2, h1, hp⟩ := bBind_inv hp
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
      exact tPrimBigE_stateLe h1
    have hOffArm : ∀ {as' : List Arg} {b' : Nat} (x : Var) (k : Nat),
        (match offs.lookup x with
         | some (baseNm, d) =>
           if k ≤ d then
             if k == d then pure (vE baseNm, some (baseNm, 0))
             else pure (subE (vE baseNm) (litE (d - k)), some (baseNm, d - k))
           else do return (← tPrimBigE cx vm .natAdd as' (.base (.nat b')), none)
         | none => do return (← tPrimBigE cx vm .natAdd as' (.base (.nat b')), none) : BLowerM _) st =
          .ok ((res, xOff?), st') → BStateLe st st' := by
      intro as' b' x k ho
      cases hl : offs.lookup x with
      | none => simp only [hl] at ho; exact hPrimRet ho
      | some bd =>
        rcases bd with ⟨baseNm, d⟩
        simp only [hl] at ho
        by_cases hle : k ≤ d
        · simp only [hle, ↓reduceIte] at ho
          by_cases heq : (k == d) = true
          · simp only [heq, ↓reduceIte] at ho
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj ho); exact BStateLe.refl _
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at ho
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj ho); exact BStateLe.refl _
        · simp only [hle, ↓reduceIte] at ho; exact hPrimRet ho
    split at hrhs
    · rename_i x b
      by_cases hnzx : nz.contains x = true
      · simp only [hnzx, ↓reduceIte] at hrhs
        cases hl : vm.lookup x with
        | none => simp only [hl] at hrhs; exact hPrimRet hrhs
        | some nr =>
          rcases nr with ⟨nx, rx⟩
          simp only [hl] at hrhs
          by_cases hfn : rx.isFieldNat = true
          · simp only [hfn, ↓reduceIte] at hrhs; exact hStepDown hrhs (fun _ _ _ _ _ => rfl)
          · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hrhs; exact hPrimRet hrhs
      · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs; exact hPrimRet hrhs
    · rename_i x b
      by_cases hnzx : nz.contains x = true
      · simp only [hnzx, ↓reduceIte] at hrhs
        cases hl : vm.lookup x with
        | none => simp only [hl] at hrhs; exact hPrimRet hrhs
        | some nr =>
          rcases nr with ⟨nx, rx⟩
          simp only [hl] at hrhs
          by_cases hfn : rx.isFieldNat = true
          · simp only [hfn, ↓reduceIte] at hrhs; exact hStepDown hrhs (fun _ _ _ _ _ => rfl)
          · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hrhs; exact hPrimRet hrhs
      · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs; exact hPrimRet hrhs
    · exact hOffArm _ _ hrhs
    · exact hOffArm _ _ hrhs
    · exact hPrimRet hrhs

mutual

private theorem tCodeBigE_stateLe {cx : BigCx} {fid : FunId} {retR : BigRep} :
    ∀ {vm : BVarMap} {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
      {c : Code} {st st' : BState} {res : Lower.Expr},
      tCodeBigE cx fid retR vm jenv nz offs loaded c st = .ok (res, st') →
      BCodeStateLe st st'
  | vm, jenv, nz, offs, loaded, .bind x r k, st, st', res, hcode => by
    dsimp only [tCodeBigE] at hcode
    obtain ⟨_, s1, h1, hcode⟩ := bBind_inv hcode
    obtain ⟨_, _, hle1⟩ := markBigRep_stateLe h1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun (r' : BigRep) (s' : BState) h1 h2 h3 => by cases r' with
        | bigNat => exact False.elim (h1 rfl)
        | base rb => cases rb with
          | obj => exact False.elim (h2 rfl)
          | w64 => exact False.elim (h3 rfl)
          | _ => rfl)
    cases hpre : preloadBigProj? cx vm loaded x r k with
    | some znd =>
      rcases znd with ⟨z, nzNm, d⟩
      simp only [hpre] at hcode
      obtain ⟨vx, s2, h2, hcode⟩ := bBind_inv hcode
      obtain ⟨_, _, hle2⟩ := bFreshLocal_stateLe h2 (fun _ => rfl)
      obtain ⟨⟨re, xo⟩, s3, h3, hcode⟩ := bBind_inv hcode
      obtain ⟨nx, s4, h4, hcode⟩ := bBind_inv hcode
      obtain ⟨_, _, hle4⟩ := bFreshLocal_stateLe h4 (fun _ => rfl)
      obtain ⟨ke, s5, h5, hcode⟩ := bBind_inv hcode
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
      obtain ⟨_, rfl⟩ := hcode
      exact (((hle1.trans hle2).trans (tRhsBigE_stateLe h3)).trans hle4).toCodeLe.trans
        (tCodeBigE_stateLe h5)
    | none =>
      simp only [hpre] at hcode
      obtain ⟨⟨re, xo⟩, s2, h2, hcode⟩ := bBind_inv hcode
      obtain ⟨nx, s3, h3, hcode⟩ := bBind_inv hcode
      obtain ⟨_, _, hle3⟩ := bFreshLocal_stateLe h3 (fun _ => rfl)
      obtain ⟨ke, s4, h4, hcode⟩ := bBind_inv hcode
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
      obtain ⟨_, rfl⟩ := hcode
      exact ((hle1.trans (tRhsBigE_stateLe h2)).trans hle3).toCodeLe.trans
        (tCodeBigE_stateLe h4)
  | vm, jenv, nz, offs, loaded, .jp j ps isRec body k, st, st', res, hcode => by
    dsimp only [tCodeBigE] at hcode
    obtain ⟨uid, s1, h1, hcode⟩ := bBind_inv hcode
    have hle1 : BStateLe st s1 := by
      have hf : ∀ {fJ : BLowerM Nat} {s0 s1 : BState} {u : Nat},
          fJ s0 = .ok (u, s1) →
          (∀ s, fJ s = .ok (s.base.nextJp, { s with base := { s.base with nextJp := s.base.nextJp + 1 } })) →
          BStateLe s0 s1 := fun h0 hdef => by
        rw [hdef] at h0; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
        exact ⟨⟨le_refl _, Nat.le_succ _, rfl, TypedBackward.DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
      exact hf h1 (fun _ => rfl)
    obtain ⟨_, s2, h2, hcode⟩ := bBind_inv hcode
    obtain ⟨_, s3, h3, hcode⟩ := bBind_inv hcode
    obtain ⟨_, s4, h4, hcode⟩ := bBind_inv hcode
    obtain ⟨_, _, hle4⟩ := markBigRep_stateLe h4 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun (r' : BigRep) (s : BState) h1 h2 h3 => by cases r' with
        | bigNat => exact False.elim (h1 rfl)
        | base rb => cases rb with
          | obj => exact False.elim (h2 rfl)
          | w64 => exact False.elim (h3 rfl)
          | _ => rfl)
    obtain ⟨pns, s5, h5, hcode⟩ := bBind_inv hcode
    have hle5 : BStateLe s4 s5 := by
      have hf : ∀ {fFL : Nat → BLowerM (List String)} {n : Nat} {s0 s1 : BState} {ls : List String},
          fFL n s0 = .ok (ls, s1) →
          (∀ s, fFL 0 s = .ok ([], s)) →
          (∀ k s, fFL (k + 1) s =
            (fFL k { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } }).bind
              fun (t, s') => .ok (localName s.base.nextLocal :: t, s')) →
          BStateLe s0 s1 := fun {fFL n s0 s1 ls} hm h0 hS => by
        induction n generalizing s0 ls with
        | zero => rw [h0] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact BStateLe.refl _
        | succ k ih =>
          rw [hS] at hm
          cases hr : fFL k { s0 with base := { s0.base with nextLocal := s0.base.nextLocal + 1 } } with
          | error _ => rw [hr] at hm; cases hm
          | ok p =>
            rcases p with ⟨t, s'⟩
            rw [hr] at hm; simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq] at hm
            obtain ⟨_, rfl⟩ := hm
            have hstep : BStateLe s0 { s0 with base := { s0.base with nextLocal := s0.base.nextLocal + 1 } } :=
              ⟨⟨Nat.le_succ _, le_refl _, rfl, TypedBackward.DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
            exact hstep.trans (ih hr)
      exact hf h5 (fun _ => rfl) (fun _ _ => rfl)
    obtain ⟨be, s6, h6, hcode⟩ := bBind_inv hcode
    obtain ⟨_, s7, h7, hcode⟩ := bBind_inv hcode
    have hle7 : BCodeStateLe s6 s7 := by
      have hf : ∀ {fE : Lower.Fn → BLowerM Unit} {g : Lower.Fn} {s0 s1 : BState} {u : Unit},
          fE g s0 = .ok (u, s1) →
          (∀ g0 s, fE g0 s = .ok ((), { s with base := { s.base with lifted := s.base.lifted ++ [g0] } })) →
          BCodeStateLe s0 s1 := fun h0 hdef => by
        rw [hdef] at h0; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
        exact ⟨⟨le_refl _, le_refl _, fun _ hg => List.mem_append_left _ hg, TypedBackward.DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
      exact hf h7 (fun _ _ => rfl)
    have hle2 : BStateLe s1 s2 :=
      (forIn_markBigRep_stateLe (α := String × BigRep) Prod.snd _ h2
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun (r' : BigRep) (s : BState) h1 h2 h3 => by cases r' with
          | bigNat => exact False.elim (h1 rfl)
          | base rb => cases rb with
            | obj => exact False.elim (h2 rfl)
            | w64 => exact False.elim (h3 rfl)
            | _ => rfl)).2.2
    have hle3 : BStateLe s2 s3 :=
      (forIn_markBigRep_stateLe (α := BigRep) id _ h3
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun (r' : BigRep) (s : BState) h1 h2 h3 => by cases r' with
          | bigNat => exact False.elim (h1 rfl)
          | base rb => cases rb with
            | obj => exact False.elim (h2 rfl)
            | w64 => exact False.elim (h3 rfl)
            | _ => rfl)).2.2
    exact (((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).toCodeLe.trans
      (tCodeBigE_stateLe h6)).trans (hle7.trans (tCodeBigE_stateLe hcode))
  | vm, jenv, nz, offs, loaded, .jmp j as, st, st', res, hcode => by
    dsimp only [tCodeBigE] at hcode
    cases hji : jenv.find? (·.id == j) with
    | none => simp only [hji] at hcode; exact False.elim (bLift_throw_false hcode (fun _ _ => rfl))
    | some ji =>
      simp only [hji] at hcode
      by_cases har : (as.length == ji.paramReps.length) = true
      · simp only [har, ↓reduceIte] at hcode
        obtain ⟨aes, s1, h1, hcode⟩ := bBind_inv hcode
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
        obtain ⟨_, rfl⟩ := hcode
        have hmap : ∀ (xs : List (Arg × BigRep)) (sa sb : BState) (es : List Lower.Expr),
            xs.mapM (m := BLowerM) (fun p => tArgBigE cx vm p.1 p.2) sa = .ok (es, sb) → BStateLe sa sb := by
          intro xs; induction xs with
          | nil =>
            intro sa sb es hm
            simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at hm
            obtain ⟨_, rfl⟩ := hm; exact BStateLe.refl _
          | cons hd tl ih =>
            intro sa sb es hm; rw [List.mapM_cons] at hm
            obtain ⟨e0, sm, h0, hm⟩ := bBind_inv hm
            obtain ⟨et, s2, ht, hm⟩ := bBind_inv hm
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
            obtain ⟨_, rfl⟩ := hm
            exact (tArgBigE_spec h0).1.trans (ih _ _ _ ht)
        exact (hmap _ _ _ _ h1).toCodeLe
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at hcode
        obtain ⟨_, _, h1, _⟩ := bBind_inv hcode
        exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
  | vm, jenv, nz, offs, loaded, .case x alts d, st, st', res, hcode => by
    dsimp only [tCodeBigE] at hcode
    cases hl : vm.lookup x with
    | none => simp only [hl] at hcode; exact False.elim (bLift_throw_false hcode (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl] at hcode
      have hRest : ∀ (nx0 : String) (ld0 : LoadedMap) (s0 s1 : BState) (e0 : Lower.Expr),
          (do let altExprs ← tAltsBigE cx fid retR vm jenv nz offs ld0 x rx alts
              let dExpr ← tOptBigE cx fid retR vm jenv nz offs ld0 d
              tCaseBigE cx nx0 rx retR altExprs dExpr) s0 = .ok (e0, s1) →
          BCodeStateLe s0 s1 := by
        intro nx0 ld0 s0 s1 e0 hr
        obtain ⟨ae, s2, h2, hr⟩ := bBind_inv hr
        obtain ⟨de, s3, h3, h4⟩ := bBind_inv hr
        exact ((tAltsBigE_stateLe h2).trans (tOptBigE_stateLe h3)).trans
          (tCaseBigE_spec h4).1.toCodeLe
      cases rx with
      | base rb =>
        cases rb with
        | data did =>
          by_cases hptr : cx.isPtrData did = true
          · simp only [hptr, ↓reduceIte] at hcode
            cases hld : lookupLoaded loaded x did with
            | some vx => simp only [hld] at hcode; exact hRest _ _ _ _ _ hcode
            | none =>
              simp only [hld] at hcode
              obtain ⟨vx, s1, h1, hcode⟩ := bBind_inv hcode
              obtain ⟨_, _, hle1⟩ := bFreshLocal_stateLe h1 (fun _ => rfl)
              obtain ⟨ae, s2, h2, hcode⟩ := bBind_inv hcode
              obtain ⟨de, s3, h3, hcode⟩ := bBind_inv hcode
              obtain ⟨ce, s4, h4, hcode⟩ := bBind_inv hcode
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
              obtain ⟨_, rfl⟩ := hcode
              exact ((hle1.toCodeLe.trans (tAltsBigE_stateLe h2)).trans
                (tOptBigE_stateLe h3)).trans (tCaseBigE_spec h4).1.toCodeLe
          · simp only [hptr, Bool.false_eq_true, ↓reduceIte] at hcode; exact hRest _ _ _ _ _ hcode
        | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
          exact hRest _ _ _ _ _ hcode
      | bigNat => exact hRest _ _ _ _ _ hcode
  | vm, jenv, nz, offs, loaded, .ret a, st, st', res, hcode =>
    (tArgBigE_spec hcode).1.toCodeLe
  | vm, jenv, nz, offs, loaded, .tcall f as, st, st', res, hcode => by
    dsimp only [tCodeBigE] at hcode
    cases hfun : cx.base.P.fun? f with
    | none => simp only [hfun] at hcode; exact False.elim (bLift_throw_false hcode (fun _ _ => rfl))
    | some fd =>
      simp only [hfun] at hcode
      by_cases hsz : f < cx.base.P.size
      · simp only [hsz, ↓reduceIte] at hcode
        by_cases har : (as.length == fd.params.length) = true
        · simp only [har, ↓reduceIte] at hcode
          obtain ⟨aes, s1, h1, h2⟩ := bBind_inv hcode
          have hmap : ∀ (xs : List (Arg × BigRep)) (sa sb : BState) (es : List Lower.Expr),
              xs.mapM (m := BLowerM) (fun p => tArgBigE cx vm p.1 p.2) sa = .ok (es, sb) → BStateLe sa sb := by
            intro xs; induction xs with
            | nil =>
              intro sa sb es hm
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at hm
              obtain ⟨_, rfl⟩ := hm; exact BStateLe.refl _
            | cons hd tl ih =>
              intro sa sb es hm; rw [List.mapM_cons] at hm
              obtain ⟨e0, sm, h0, hm⟩ := bBind_inv hm
              obtain ⟨et, s2, ht, hm⟩ := bBind_inv hm
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
              obtain ⟨_, rfl⟩ := hm
              exact (tArgBigE_spec h0).1.trans (ih _ _ _ ht)
          exact ((hmap _ _ _ _ h1).trans (coerceBigE_spec h2).1).toCodeLe
        · simp only [har, Bool.false_eq_true, ↓reduceIte] at hcode
          obtain ⟨_, _, h1, _⟩ := bBind_inv hcode
          exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
      · simp only [hsz, ↓reduceIte] at hcode
        obtain ⟨_, _, h1, _⟩ := bBind_inv hcode
        exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
  | vm, jenv, nz, offs, loaded, .trap, st, st', res, hcode =>
    (tCodeBigE_spec (by rfl : codeBigOk cx.base.P cx.base.cert cx.base.feat cx.fast
      (cx.base.funShapes fid) .trap = true) hcode).1

private theorem tAltsBigE_stateLe {cx : BigCx} {fid : FunId} {retR : BigRep} :
    ∀ {vm : BVarMap} {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
      {scrut : Var} {scrutR : BigRep} {alts : List Alt} {st st' : BState}
      {res : List (CtorKey × Lower.Expr)},
      tAltsBigE cx fid retR vm jenv nz offs loaded scrut scrutR alts st = .ok (res, st') →
      BCodeStateLe st st'
  | _, _, _, _, _, _, _, [], _, _, _, h => by
    unfold tAltsBigE at h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact BCodeStateLe.refl _
  | _, _, _, _, _, _, _, .mk k b :: rest, _, _, _, h => by
    unfold tAltsBigE at h
    obtain ⟨be, sm, h1, h⟩ := bBind_inv h
    obtain ⟨re, s2, h2, h⟩ := bBind_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact (tCodeBigE_stateLe h1).trans (tAltsBigE_stateLe h2)

private theorem tOptBigE_stateLe {cx : BigCx} {fid : FunId} {retR : BigRep} :
    ∀ {vm : BVarMap} {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
      {d : Option Code} {st st' : BState} {res : Option Lower.Expr},
      tOptBigE cx fid retR vm jenv nz offs loaded d st = .ok (res, st') →
      BCodeStateLe st st'
  | _, _, _, _, _, none, _, _, _, h => by
    unfold tOptBigE at h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact BCodeStateLe.refl _
  | _, _, _, _, _, some c, _, _, _, h => by
    unfold tOptBigE at h
    obtain ⟨ce, sm, h1, h⟩ := bBind_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact tCodeBigE_stateLe h1

end

private theorem tFunBigE_stateLe {cx : BigCx} {fid : FunId} {fd : Fun}
    {ptrEqWrap? : Option PtrEqWrapSpec} {st st' : BState} {fns : List Lower.Fn}
    (hfun : tFunBigE cx fid fd ptrEqWrap? st = .ok (fns, st')) :
    BStateLe st st' := by
  unfold tFunBigE at hfun
  obtain ⟨_, s1, h1, hfun⟩ := bBind_inv hfun
  obtain ⟨_, s2, h2, hfun⟩ := bBind_inv hfun
  have hle1 : BStateLe st s1 :=
    (forIn_markBigRep_stateLe (α := BigRep) id _ h1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun (r' : BigRep) (s : BState) h1 h2 h3 => by cases r' with
        | bigNat => exact False.elim (h1 rfl)
        | base rb => cases rb with
          | obj => exact False.elim (h2 rfl)
          | w64 => exact False.elim (h3 rfl)
          | _ => rfl)).2.2
  obtain ⟨_, _, hle2⟩ := markBigRep_stateLe h2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun (r' : BigRep) (s : BState) h1 h2 h3 => by cases r' with
      | bigNat => exact False.elim (h1 rfl)
      | base rb => cases rb with
        | obj => exact False.elim (h2 rfl)
        | w64 => exact False.elim (h3 rfl)
        | _ => rfl)
  obtain ⟨pns, s3, h3, hfun⟩ := bBind_inv hfun
  have hle3 : BStateLe s2 s3 := by
    have hf : ∀ {fFL : Nat → BLowerM (List String)} {n : Nat} {s0 s1 : BState} {ls : List String},
        fFL n s0 = .ok (ls, s1) →
        (∀ s, fFL 0 s = .ok ([], s)) →
        (∀ k s, fFL (k + 1) s =
          (fFL k { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } }).bind
            fun (t, s') => .ok (localName s.base.nextLocal :: t, s')) →
        BStateLe s0 s1 := fun {fFL n s0 s1 ls} hm h0 hS => by
      induction n generalizing s0 ls with
      | zero => rw [h0] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact BStateLe.refl _
      | succ k ih =>
        rw [hS] at hm
        cases hr : fFL k { s0 with base := { s0.base with nextLocal := s0.base.nextLocal + 1 } } with
        | error _ => rw [hr] at hm; cases hm
        | ok p =>
          rcases p with ⟨t, s'⟩
          rw [hr] at hm; simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq] at hm
          obtain ⟨_, rfl⟩ := hm
          have hstep : BStateLe s0 { s0 with base := { s0.base with nextLocal := s0.base.nextLocal + 1 } } :=
            ⟨⟨Nat.le_succ _, le_refl _, rfl, TypedBackward.DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
          exact hstep.trans (ih hr)
    exact hf h3 (fun _ => rfl) (fun _ _ => rfl)
  obtain ⟨prevL, s4, h4, hfun⟩ := bBind_inv hfun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h4)
  obtain ⟨_, s5, h5, hfun⟩ := bBind_inv hfun
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h5)
  obtain ⟨bd, s6, h6, hfun⟩ := bBind_inv hfun
  have hle6 := tCodeBigE_stateLe h6
  obtain ⟨liftedH, s7, h7, hfun⟩ := bBind_inv hfun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h7)
  obtain ⟨_, s8, h8, hfun⟩ := bBind_inv hfun
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h8)
  have hstEq : st' = { s6 with base := { s6.base with lifted := s3.base.lifted } } := by
    cases ptrEqWrap? with
    | none =>
      exact (Prod.mk.inj (Except.ok.inj hfun)).2.symm
    | some w =>
      dsimp only at hfun
      by_cases hlen : (pns.length == w.prefixLen + 2) = true
      · simp only [hlen, ↓reduceIte] at hfun
        cases hdrop : pns.drop w.prefixLen with
        | nil => simp only [hdrop] at hfun; exact (Prod.mk.inj (Except.ok.inj hfun)).2.symm
        | cons p0 rest =>
          cases rest with
          | nil => simp only [hdrop] at hfun; exact (Prod.mk.inj (Except.ok.inj hfun)).2.symm
          | cons p1 rest2 =>
            cases rest2 with
            | nil => simp only [hdrop] at hfun; exact (Prod.mk.inj (Except.ok.inj hfun)).2.symm
            | cons _ _ => simp only [hdrop] at hfun; exact (Prod.mk.inj (Except.ok.inj hfun)).2.symm
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hfun
        exact (Prod.mk.inj (Except.ok.inj hfun)).2.symm
  rw [hstEq]
  have hle123 := (hle1.trans hle2).trans hle3
  refine ⟨⟨Nat.le_trans hle123.base.nextLocal hle6.base.nextLocal,
    Nat.le_trans hle123.base.nextJp hle6.base.nextJp,
    hle123.base.lifted,
    hle123.base.demand.trans hle6.base.demand⟩,
    hle123.flags.trans ((BFlagsLe.withBase s3 _).trans (hle6.flags.trans (BFlagsLe.withBase s6 _)))⟩

/-- If ANY valid data field has BigRep `.base .w64`, the initial `markBigRep` sweep in
`lowerProgramWithBigNat` marks `lp.demand.needU64Bitwise = true` (hence `lp.tier = .u64`). -/
theorem needU64Bitwise_of_bigValidData_w64 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (hlow : ∃ profileRows : Std.HashMap String Nat,
      lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan))
    (hne : plan.isEmpty = false)
    {d ci fi : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape}
    (hD : cert.data? d = some D)
    (hv : (bigFast P cert).validDataArr.getD d false = true)
    (hc : D.ctors[ci]? = some (k, fl)) (hsh : fl[fi]? = some sh)
    (hw64 : bigDataFieldRep plan (bigFast P cert) d ci fi sh = .base .w64) :
    lp.demand.needU64Bitwise = true := by
  obtain ⟨profileRows, hlow⟩ := hlow
  have hStep :
      ∀ (fMark : BigRep → BLowerM Unit),
        (∀ r s, ∃ s', fMark r s = .ok ((), s') ∧
          (s.base.demand.needU64Bitwise = true → s'.base.demand.needU64Bitwise = true) ∧
          (r = .base .w64 → s'.base.demand.needU64Bitwise = true)) →
        (do
          let feat := scanFeatures P
          let fast := buildFastRepEnv P cert feat
          let bigPlan := inferBigNatPlanFast P cert sched fast
          if bigPlan.isEmpty then
            return (← TypedLower.lowerProgram P cert sched profileRows, .empty)
          unless allDistinct (P.ctors.map (·.key)) do
            throw "duplicate constructor key in constructor table"
          unless allDistinct (objCtorNames P) do
            throw "duplicate constructor name in constructor table"
          let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan, fast }
          let ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
          let repDataId (s : Shape) : Option Nat :=
            match fast.repOf s with | .data d => some d | _ => none
          let repEnumId (s : Shape) : Option IxCC.Src.CId :=
            match fast.repOf s with | .enum ind => some ind | _ => none
          let ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands profileRows
          let ((fns, entriesWithReps), st) ← (do
            for entry in cx.base.cert.datas.zipIdx do
              let D0 : IxCC.Shape.DataDecl CtorKey := entry.1
              let d0 : Nat := entry.2
              if cx.fast.validDataArr.getD d0 false then
                for ((_, fl0), ci0) in D0.ctors.zipIdx do
                  for (sh0, fi0) in fl0.zipIdx do
                    fMark (cx.dataFieldRep d0 ci0 fi0 sh0)
            let fnGroups ← P.funList.mapM fun (f, fd) =>
              tFunBigE cx f fd (ptrEqWraps.find? (·.fid == f))
            let entries ← ((List.range P.exports.length).zip P.exports).mapM fun (i, f) => tEntryBigE cx i f
            pure (fnGroups.flatten, entries) : BLowerM _).run {}
          let dm := st.base.demand
          let needBigNat := st.needBigNat
          let usesRangeCheck :=
            dm.needCheckU56 || dm.needCheckU16 || dm.needCheckU24 || dm.needSubBorrow56 ||
            dm.needMul56 || dm.needDivMod56
          let tier :=
            if !sched.demandLink then .u64
            else if dm.needU64Bitwise || needBigNat then .u64
            else tableTier feat sched usesRangeCheck
          let usePair := tier == .u32 || tier == .u64
          let objUnboxHelpers : List Lower.Fn :=
            (if st.needKlimbsToObj || (dm.needDataCoerce && needBigNat) then [klimbsSingleToObjFn, klimbsToObjFn] else []) ++
            (if st.needU64ToObj || (dm.needDataCoerce && needBigNat) then [u64ToObjFn] else []) ++
            (if st.needObjToKlimbs || (dm.needDataCoerce && needBigNat) then [objToKlimbsFn] else []) ++
            (if st.needObjToField || (dm.needDataCoerce && needBigNat) then [objToFieldFn] else []) ++
            (if st.needObjToU32 || (dm.needDataCoerce && needBigNat && dm.needU32OfField) then [objToU32Fn] else []) ++
            (if st.needObjToU64 || (dm.needDataCoerce && needBigNat) then [objToU64Fn] else []) ++
            (if st.needObjNatBeq then [objNatBeqFn] else []) ++
            (if st.needObjNatBle then [objNatBleFn] else []) ++
            (if st.needObjNatBlt then [objNatBltFn] else []) ++
            (if st.needObjNatPred then [objNatPredFn] else []) ++
            (if st.needObjNatAdd then [objAddNNFn, objNatAddFn] else []) ++
            (if st.needObjNatSub then [objNatSubFn] else []) ++
            (if st.needObjNatMul then [objMulU32Fn, objMulNNFn, objNatMulFn] else []) ++
            (if st.needObjNatDiv then [objDivNNFn, objNatDivFn] else []) ++
            (if st.needObjNatMod then [objModNNFn, objNatModFn] else []) ++
            (if st.needObjNatGcd then [objNatGcdFn] else []) ++
            (if st.needObjNatLand then [objNatBitFn "obj_nat_land" "UInt64::and" "KernelPrim::klimbs_land"] else []) ++
            (if st.needObjNatLor then [objNatBitFn "obj_nat_lor" "UInt64::or" "KernelPrim::klimbs_lor"] else []) ++
            (if st.needObjNatXor then [objNatBitFn "obj_nat_xor" "UInt64::xor" "KernelPrim::klimbs_xor"] else []) ++
            (if st.needObjNatShr then [objNatShrFn] else []) ++
            (if st.needObjLowU8 then [objLowU8Fn] else []) ++
            (if st.needObjLowU16 then [objLowU16Fn] else []) ++
            (if st.needObjLowU32 then [objLowU32Fn] else []) ++
            (if st.needObjLowU64 then [objLowU64Fn] else [])
          let helpers := demandedHelpers dm usePair ++ objUnboxHelpers ++ bigDemandedDataCoerceFns cx needBigNat dm
          let enums :=
            TypedLower.enumDecls cx.base ++
            bigDataDecls cx ++
            (if dm.needBytes || dm.needObj then [Lower.bytesEnumDecl] else []) ++
            (if dm.needObj then
              [if needBigNat then objEnumDeclWithBigNat P else Lower.objEnumDecl P]
             else [])
          let fns := fns.map IxCC.AiurBackend.Peephole.rewriteFn
          return ({
            program := { functions := entriesWithReps.map Prod.fst ++ fns ++ helpers, enums }
            tier
            exportReps := entriesWithReps.map Prod.snd
            demand := dm
            cert
            exportIsBigNat := P.exports.map fun f => cx.retRep f == .bigNat
          }, bigPlan) : Except String (LoweredProgram × BigNatPlan)) = .ok (lp, plan) →
        lp.demand.needU64Bitwise = true := by
    intro fMark hMark hrun
    dsimp only at hrun
    cases hemp : (inferBigNatPlanFast P cert sched (buildFastRepEnv P cert (scanFeatures P))).isEmpty with
    | true =>
      simp only [hemp, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hrun
      cases htp : TypedLower.lowerProgram P cert sched profileRows with
      | error _ => simp [htp] at hrun
      | ok lp0 =>
        simp only [htp, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨_, rfl⟩ := hrun
        simp [BigNatPlan.isEmpty, BigNatPlan.empty] at hne
    | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hrun
      by_cases hk : allDistinct (P.ctors.map (·.key)) = true
      · by_cases hn : allDistinct (objCtorNames P) = true
        · simp only [hk, hn, ↓reduceIte] at hrun
          have hForS : ∀ {α : Type} (xs : List α) (Hit : α → Prop)
              (step : α → BLowerM (ForInStep PUnit)),
              (∀ a s, ∃ s', step a s = .ok (.yield PUnit.unit, s') ∧
                (s.base.demand.needU64Bitwise = true → s'.base.demand.needU64Bitwise = true) ∧
                (Hit a → s'.base.demand.needU64Bitwise = true)) →
              ∀ s0 : BState, ∃ s1 : BState,
                (forIn (m := BLowerM) xs PUnit.unit fun a _ => step a) s0 = .ok (PUnit.unit, s1) ∧
                (s0.base.demand.needU64Bitwise = true → s1.base.demand.needU64Bitwise = true) ∧
                ((∃ a ∈ xs, Hit a) → s1.base.demand.needU64Bitwise = true) := by
            intro α xs Hit step hst
            induction xs with
            | nil =>
              intro s0
              exact ⟨s0, rfl, id, fun ⟨_, hm, _⟩ => by cases hm⟩
            | cons a tl ih =>
              intro s0
              obtain ⟨s1, hs1, hmo1, hhit1⟩ := hst a s0
              obtain ⟨s2, hs2, hmo2, hhit2⟩ := ih s1
              refine ⟨s2, ?_, fun hb => hmo2 (hmo1 hb), fun ⟨x, hx, hH⟩ => ?_⟩
              · simp only [forIn, List.forIn'_cons, bind, StateT.bind, Except.bind, hs1]
                exact hs2
              · simp only [List.mem_cons] at hx
                rcases hx with rfl | hxt
                · exact hmo2 (hhit1 hH)
                · exact hhit2 ⟨x, hxt, hH⟩
          let feat := scanFeatures P
          let fast := buildFastRepEnv P cert feat
          let bigPlan := inferBigNatPlanFast P cert sched fast
          let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan, fast }
          have hDatas : ∃ stDatas : BState,
              (forIn (m := BLowerM) cx.base.cert.datas.zipIdx PUnit.unit fun entry _ =>
                if cx.fast.validDataArr.getD entry.2 false then
                  StateT.bind
                    (forIn (m := BLowerM) entry.1.ctors.zipIdx PUnit.unit fun c _ =>
                      match c with
                      | ((_, fl0), ci0) =>
                        StateT.bind
                          (forIn (m := BLowerM) fl0.zipIdx PUnit.unit fun sf _ =>
                            match sf with
                            | (sh0, fi0) =>
                              StateT.bind (fMark (cx.dataFieldRep entry.2 ci0 fi0 sh0)) fun _ =>
                                StateT.pure (ForInStep.yield PUnit.unit))
                          fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                    fun _ => StateT.pure (ForInStep.yield PUnit.unit)
                else StateT.pure (ForInStep.yield PUnit.unit)) {} = .ok (PUnit.unit, stDatas) ∧
              (∀ d0 D0 ci0 k0 fl0 fi0 sh0, cert.data? d0 = some D0 →
                fast.validDataArr.getD d0 false = true →
                D0.ctors[ci0]? = some (k0, fl0) → fl0[fi0]? = some sh0 →
                bigDataFieldRep bigPlan fast d0 ci0 fi0 sh0 = .base .w64 →
                stDatas.base.demand.needU64Bitwise = true) := by
            obtain ⟨stDatas, hEq, _, hhit⟩ := hForS cert.datas.zipIdx
              (fun entry => fast.validDataArr.getD entry.2 false = true ∧
                ∃ c ∈ entry.1.ctors.zipIdx, ∃ sf ∈ c.1.2.zipIdx,
                  cx.dataFieldRep entry.2 c.2 sf.2 sf.1 = .base .w64)
              (fun entry =>
                if cx.fast.validDataArr.getD entry.2 false then
                  StateT.bind
                    (forIn (m := BLowerM) entry.1.ctors.zipIdx PUnit.unit fun c _ =>
                      match c with
                      | ((_, fl0), ci0) =>
                        StateT.bind
                          (forIn (m := BLowerM) fl0.zipIdx PUnit.unit fun sf _ =>
                            match sf with
                            | (sh0, fi0) =>
                              StateT.bind (fMark (cx.dataFieldRep entry.2 ci0 fi0 sh0)) fun _ =>
                                StateT.pure (ForInStep.yield PUnit.unit))
                          fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                    fun _ => StateT.pure (ForInStep.yield PUnit.unit)
                else StateT.pure (ForInStep.yield PUnit.unit))
              (fun entry s => by
                by_cases hv0 : fast.validDataArr.getD entry.2 false = true
                · obtain ⟨s2, h2eq, hm2, hh2⟩ := hForS entry.1.ctors.zipIdx
                    (fun c => ∃ sf ∈ c.1.2.zipIdx, cx.dataFieldRep entry.2 c.2 sf.2 sf.1 = .base .w64)
                    (fun c => match c with
                      | ((_, fl0), ci0) =>
                        StateT.bind
                          (forIn (m := BLowerM) fl0.zipIdx PUnit.unit fun sf _ =>
                            match sf with
                            | (sh0, fi0) =>
                              StateT.bind (fMark (cx.dataFieldRep entry.2 ci0 fi0 sh0)) fun _ =>
                                StateT.pure (ForInStep.yield PUnit.unit))
                          fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                    (fun c s0 => by
                      rcases c with ⟨⟨k0, fl0⟩, ci0⟩
                      obtain ⟨s3, h3eq, hm3, hh3⟩ := hForS fl0.zipIdx
                        (fun sf => cx.dataFieldRep entry.2 ci0 sf.2 sf.1 = .base .w64)
                        (fun sf => match sf with
                          | (sh0, fi0) =>
                            StateT.bind (fMark (cx.dataFieldRep entry.2 ci0 fi0 sh0)) fun _ =>
                              StateT.pure (ForInStep.yield PUnit.unit))
                        (fun sf s1 => by
                          rcases sf with ⟨sh0, fi0⟩
                          obtain ⟨s4, hm, hmo4, hw4⟩ := hMark (cx.dataFieldRep entry.2 ci0 fi0 sh0) s1
                          exact ⟨s4, by simp [StateT.bind, StateT.pure, hm], hmo4, hw4⟩) s0
                      exact ⟨s3, by simp [StateT.bind, StateT.pure, h3eq], hm3, hh3⟩) s
                  exact ⟨s2, by simp [cx, hv0, StateT.bind, StateT.pure, h2eq], hm2, fun ⟨_, hex⟩ => hh2 hex⟩
                · refine ⟨s, ?_, id, fun ⟨hv', _⟩ => False.elim (hv0 hv')⟩
                  have hvf : cx.fast.validDataArr.getD entry.2 false = false := Bool.eq_false_iff.mpr hv0
                  simp [hvf, StateT.pure, pure, Except.pure]) {}
            refine ⟨stDatas, hEq, fun d0 D0 ci0 k0 fl0 fi0 sh0 hD0 hv0 hc0 hsh0 hw0 => ?_⟩
            have hmemD : (D0, d0) ∈ cert.datas.zipIdx := by
              have ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hD0
              exact List.mem_of_getElem? (show (cert.datas.zipIdx)[d0]? = some (D0, d0) by simp [hlt, hget])
            have hmemC : ((k0, fl0), ci0) ∈ D0.ctors.zipIdx := by
              have ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hc0
              exact List.mem_of_getElem? (show (D0.ctors.zipIdx)[ci0]? = some ((k0, fl0), ci0) by simp [hlt, hget])
            have hmemF : (sh0, fi0) ∈ fl0.zipIdx := by
              have ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hsh0
              exact List.mem_of_getElem? (show (fl0.zipIdx)[fi0]? = some (sh0, fi0) by simp [hlt, hget])
            exact hhit ⟨(D0, d0), hmemD, hv0, ((k0, fl0), ci0), hmemC, (sh0, fi0), hmemF, hw0⟩
          obtain ⟨stDatas, hDatasEq, hDatasW64⟩ := hDatas
          simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at hrun
          rw [hDatasEq] at hrun
          simp only at hrun
          cases hfg : P.funList.mapM (m := BLowerM)
              (fun x => tFunBigE cx x.1 x.2 (PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData
                (fun s => match fast.repOf s with | .data d => some d | _ => none)
                (fun s => match fast.repOf s with | .enum ind => some ind | _ => none)
                (PtrEqReflect.discoverPtrEqCands P cert) profileRows |>.find? (·.fid == x.1))) stDatas with
          | error _ =>
            simp only [cx, bigPlan, fast, feat] at hfg
            rw [hfg] at hrun; cases hrun
          | ok res1 =>
            rcases res1 with ⟨fnGroups, stFuns⟩
            have hfg' := hfg
            simp only [cx, bigPlan, fast, feat] at hfg'
            rw [hfg'] at hrun
            dsimp only at hrun
            cases hen : ((List.range P.exports.length).zip P.exports).mapM (m := BLowerM)
                (fun x => tEntryBigE cx x.1 x.2) stFuns with
            | error _ =>
              simp only [cx, bigPlan, fast, feat] at hen
              rw [hen] at hrun; cases hrun
            | ok res2 =>
              rcases res2 with ⟨entries, stFinal⟩
              have hen' := hen
              simp only [cx, bigPlan, fast, feat] at hen'
              rw [hen'] at hrun
              simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
              obtain ⟨rfl, rfl⟩ := hrun
              have hMapMLe : ∀ {α β : Type} (xs : List α) (f : α → BLowerM β)
                  (hf : ∀ x ∈ xs, ∀ s0 s1 b, f x s0 = .ok (b, s1) → BStateLe s0 s1)
                  {s0 s1 : BState} {bs : List β},
                  xs.mapM f s0 = .ok (bs, s1) → BStateLe s0 s1 := by
                intro α β xs f hf
                induction xs with
                | nil =>
                  intro s0 s1 bs hm
                  simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                    Except.ok.injEq, Prod.mk.injEq] at hm
                  obtain ⟨_, rfl⟩ := hm; exact BStateLe.refl _
                | cons a tl ih =>
                  intro s0 s1 bs hm
                  rw [List.mapM_cons] at hm
                  simp only [bind, StateT.bind, Except.bind] at hm
                  cases h1 : f a s0 with
                  | error _ => simp [h1] at hm
                  | ok r1 =>
                    rcases r1 with ⟨b1, sm⟩
                    simp only [h1] at hm
                    cases h2 : tl.mapM f sm with
                    | error _ => simp [h2] at hm
                    | ok r2 =>
                      rcases r2 with ⟨bt, s2⟩
                      simp only [h2, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                      obtain ⟨_, rfl⟩ := hm
                      exact (hf a (List.mem_cons_self ..) s0 sm b1 h1).trans
                        (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h2)
              have hle1 : BStateLe stDatas stFuns :=
                hMapMLe P.funList _ (fun _ _ _ _ _ h => tFunBigE_stateLe h) hfg
              have hle2 : BStateLe stFuns stFinal :=
                hMapMLe ((List.range P.exports.length).zip P.exports) _
                  (fun _ _ _ _ _ h => (tEntryBigE_spec h).1) hen
              have hle := hle1.trans hle2
              exact hle.base.demand.needU64Bitwise (hDatasW64 d D ci k fl fi sh hD hv hc hsh hw64)
        · have hnf : allDistinct (objCtorNames P) = false := Bool.eq_false_iff.mpr hn
          simp [hk, hnf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrun
      · have hkf : allDistinct (P.ctors.map (·.key)) = false := Bool.eq_false_iff.mpr hk
        simp [hkf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrun
  exact hStep _ (fun r s => by cases r with
    | bigNat => exact ⟨_, rfl, fun _ => rfl, fun h => by cases h⟩
    | base rb => cases rb with
      | w64 => exact ⟨_, rfl, fun _ => rfl, fun _ => rfl⟩
      | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
        exact ⟨_, rfl, id, fun h => by cases h⟩) hlow

end BigWordWorldSection

/-! ## Section 2: `BTVR` Backward Soundness for the 5 BigNat Word↔Obj Helpers -/

section BigNatWordObjHelpers

variable {F : Type} [Field F] [DecidableEq F]

/-- Backward soundness of `BigNatLower.u64ToObjFn` (`Prog::u64_to_obj`) over `BTVR`:
maps any `BTVR ... (.base .w64) v wu` to `BTVR ... (.base .obj) v r`. -/
theorem eval_u64ToObj_btvr {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    (hfn : WorldHasFn world (qualified "u64_to_obj") ["u"] (qualifyExprF F u64ToObjFn.body))
    {v : Fir.Val} {wu r : SourceValue F} {h h' : Heap F}
    (hbtvr : BTVR P cert plan fast h (.base .w64) v wu)
    (ev : EvalFn world (qualified "u64_to_obj") [wu] h r h') :
    Heap.Extends h h' ∧ BTVR P cert plan fast h' (.base .obj) v r := by
  obtain ⟨n, hwu, rfl⟩ := BTVR_w64_inv hbtvr
  obtain ⟨ext, hrep⟩ := TypedWordBackward.eval_u64ToObj fc kp hfn hwu ev
  cases hrep with
  | small hsmall => exact ⟨ext, .obj (.nat hsmall)⟩
  | big hp => exact ⟨ext, .obj (.natBig hp)⟩

/-- Backward soundness of `BigNatLower.objToU32Fn` (`Prog::obj_to_u32`) over `BVR`/`BTVR`:
extracts `v = .lit (.nat n)` and `isU32Word (n % U32.base) r`. -/
theorem eval_objToU32_bvr {P : Program} {world : World F}
    (fc : FieldCompatible64 F) (u32 : U32Contracts world) (kp : KernelPrimContracts world)
    (hu32Of : WorldHasFn world (qualified "u32_of_field") ["x"] (qualifyExprF F u32OfFieldFn.body))
    (hfn : WorldHasFn world (qualified "obj_to_u32") ["x"] (qualifyExprF F objToU32Fn.body))
    {v : Fir.Val} {wx r : SourceValue F} {h h' : Heap F}
    (hbvr : BVR P objQName bytesQName h v wx)
    (ev : EvalFn world (qualified "obj_to_u32") [wx] h r h') :
    ∃ n : Nat, v = .lit (.nat n) ∧ Heap.Extends h h' ∧ isU32Word (n % U32.base) r := by
  obtain ⟨n, hvn, ext, hres⟩ := TypedWordBackward.eval_objToU32_any fc u32 kp hu32Of hfn
    (P := fun n => v = .lit (.nat n))
    (fun vv hEq => by
      subst hEq
      obtain ⟨n, hn, rfl, hveq⟩ := BVR_nat_inv hbvr
      exact ⟨n, rfl, hn, hveq⟩)
    (fun vp hEq => by
      subst hEq
      obtain ⟨n, rfl, hp⟩ := BVR_natBig_inv hbvr
      exact ⟨n, rfl, hp⟩) ev
  exact ⟨n, hvn, ext, hres⟩

/-- Backward soundness of `BigNatLower.objToU32Fn` (`Prog::obj_to_u32`) directly over `BTVR`
given a `CoerceTargetOk ... .w32 v` bound (`n < U32.base`). -/
theorem eval_objToU32_btvr {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {world : World F}
    (fc : FieldCompatible64 F) (u32 : U32Contracts world) (kp : KernelPrimContracts world)
    (hu32Of : WorldHasFn world (qualified "u32_of_field") ["x"] (qualifyExprF F u32OfFieldFn.body))
    (hfn : WorldHasFn world (qualified "obj_to_u32") ["x"] (qualifyExprF F objToU32Fn.body))
    {v : Fir.Val} {wx r : SourceValue F} {h h' : Heap F}
    (hbtvr : BTVR P cert plan fast h (.base .obj) v wx)
    (hTarget : ∀ n, v = .lit (.nat n) → n < U32.base)
    (ev : EvalFn world (qualified "obj_to_u32") [wx] h r h') :
    Heap.Extends h h' ∧ BTVR P cert plan fast h' (.base .w32) v r := by
  obtain ⟨n, rfl, ext, hres⟩ := eval_objToU32_bvr fc u32 kp hu32Of hfn (BTVR_obj_inv hbtvr) ev
  rw [Nat.mod_eq_of_lt (hTarget n rfl)] at hres
  exact ⟨ext, .w32 hres⟩

/-- Backward soundness of `BigNatLower.objToU64Fn` (`Prog::obj_to_u64`) directly over `BTVR`
(no extra bound needed — `obj_to_u64` dynamically proves `n < 2^64`!). -/
theorem eval_objToU64_btvr {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    (hfn : WorldHasFn world (qualified "obj_to_u64") ["x"] (qualifyExprF F objToU64Fn.body))
    {v : Fir.Val} {wx r : SourceValue F} {h h' : Heap F}
    (hbtvr : BTVR P cert plan fast h (.base .obj) v wx)
    (ev : EvalFn world (qualified "obj_to_u64") [wx] h r h') :
    Heap.Extends h h' ∧ BTVR P cert plan fast h' (.base .w64) v r := by
  have hbvr := BTVR_obj_inv hbtvr
  obtain ⟨n, rfl, ext, _, hres⟩ := TypedWordBackward.eval_objToU64_any fc kp hfn
    (P := fun n => v = .lit (.nat n))
    (fun vv hEq => by
      subst hEq
      obtain ⟨n, hn, rfl, hveq⟩ := BVR_nat_inv hbvr
      exact ⟨n, rfl, hn, hveq⟩)
    (fun vp hEq => by
      subst hEq
      obtain ⟨n, rfl, hp⟩ := BVR_natBig_inv hbvr
      exact ⟨n, rfl, hp⟩) ev
  exact ⟨ext, .w64 hres⟩

/-- Backward soundness of `BigNatLower.objLowU32Fn` (`Prog::obj_low_u32`) over `BVR`/`BTVR`:
extracts `v = .lit (.nat n)`, `h' = h`, and `isU32Word (n % U32.base) r`. -/
theorem eval_objLowU32_btvr {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {world : World F}
    (fc : FieldCompatible64 F) (u32 : U32Contracts world) (kp : KernelPrimContracts world)
    (hu32Of : WorldHasFn world (qualified "u32_of_field") ["x"] (qualifyExprF F u32OfFieldFn.body))
    (hfn : WorldHasFn world (qualified "obj_low_u32") ["a"] (qualifyExprF F objLowU32Fn.body))
    {v : Fir.Val} {wa r : SourceValue F} {h h' : Heap F}
    (hbtvr : BTVR P cert plan fast h (.base .obj) v wa)
    (ev : EvalFn world (qualified "obj_low_u32") [wa] h r h') :
    ∃ n : Nat, v = .lit (.nat n) ∧ h' = h ∧
      BTVR P cert plan fast h' (.base .w32) (.lit (.nat (n % U32.base))) r := by
  have hbvr := BTVR_obj_inv hbtvr
  obtain ⟨n, hvn, rfl, hres⟩ := TypedWordBackward.eval_objLowU32_any fc u32 kp hu32Of hfn
    (P := fun n => v = .lit (.nat n))
    (fun vv hEq => by
      subst hEq
      obtain ⟨n, hn, rfl, hveq⟩ := BVR_nat_inv hbvr
      exact ⟨n, rfl, hn, hveq⟩)
    (fun vp hEq => by
      subst hEq
      obtain ⟨n, rfl, hp⟩ := BVR_natBig_inv hbvr
      exact ⟨n, rfl, hp⟩) ev
  exact ⟨n, hvn, rfl, .w32 hres⟩

/-- Backward soundness of `BigNatLower.objLowU64Fn` (`Prog::obj_low_u64`) over `BVR`/`BTVR`:
extracts `v = .lit (.nat n)`, `h' = h`, and `isU64Val (n % U64.base) r`. -/
theorem eval_objLowU64_btvr {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    (hfn : WorldHasFn world (qualified "obj_low_u64") ["a"] (qualifyExprF F objLowU64Fn.body))
    {v : Fir.Val} {wa r : SourceValue F} {h h' : Heap F}
    (hbtvr : BTVR P cert plan fast h (.base .obj) v wa)
    (ev : EvalFn world (qualified "obj_low_u64") [wa] h r h') :
    ∃ n : Nat, v = .lit (.nat n) ∧ h' = h ∧
      BTVR P cert plan fast h' (.base .w64) (.lit (.nat (n % U64.base))) r := by
  have hbvr := BTVR_obj_inv hbtvr
  obtain ⟨n, hvn, rfl, hres⟩ := TypedWordBackward.eval_objLowU64_any fc kp hfn
    (P := fun n => v = .lit (.nat n))
    (fun vv hEq => by
      subst hEq
      obtain ⟨n, hn, rfl, hveq⟩ := BVR_nat_inv hbvr
      exact ⟨n, rfl, hn, hveq⟩)
    (fun vp hEq => by
      subst hEq
      obtain ⟨n, rfl, hp⟩ := BVR_natBig_inv hbvr
      exact ⟨n, rfl, hp⟩) ev
  exact ⟨n, hvn, rfl, .w64 hres⟩

end BigNatWordObjHelpers

/-! ## Section 3: `bigCoreProgramRelaxed` (Dropping `noWordPrims` on Empty Plans!) -/

section BigCoreRelaxed

variable {F : Type} [Field F] [DecidableEq F]

/-- Relaxed `bigCoreProgram` predicate: identical to `BigNatWholeProof.bigCoreProgram`, EXCEPT
on the `plan.isEmpty = true` branch it drops `noWordPrims P` and uses
`TypedBackward.bigCompatCoreProgram P cert` (allowing `UInt8.{ofNat, toNat, land, lor, xor}`
without needing `exportParamsOk` or `noWordPrims`!). -/
def bigCoreProgramRelaxed (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  let feat := scanFeatures P
  let fast := buildFastRepEnv P cert feat
  (Fir.Shape.check P cert && noNatBoundNarrowing P cert) &&
  paramsNodup P &&
  natPinsDistinct P &&
  !feat.usesW32 &&
  fastRepEnvOk P cert feat fast &&
  (P.funList.all fun (f, fd) =>
    let fsh := cert.fn f
    (fd.params.all fun (p, _) =>
      (fast.repOf (fsh.var p) == repOf P cert feat (fsh.var p)) &&
      isNatCoreRep (repOf P cert feat (fsh.var p))) &&
    (fast.repOf fsh.ret == repOf P cert feat fsh.ret) &&
    isNatCoreRep (repOf P cert feat fsh.ret) &&
    codeBigOk P cert feat fast fsh fd.body) &&
  (!plan.isEmpty || (bigCompatCoreProgram P cert && fastPtrMatch P cert feat plan fast))

theorem bigCoreProgram_of_relaxed_nonempty {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigCoreProgramRelaxed P cert plan = true) (hne : plan.isEmpty = false) :
    bigCoreProgram P cert plan = true := by
  simpa [bigCoreProgram, bigCoreProgramRelaxed, hne] using h

/-- **Clock-Bounded Relaxed BigNat Backward Simulation (Empty + Non-Empty Plans, NO `noWordPrims`,
NO `exportParamsOk`!):**
On `plan.isEmpty = true`, delegates directly to `TypedBackward.typed_backward_sound_bigCompat_N`!
On `plan.isEmpty = false`, delegates directly to `BigNatWholeProof.eval_tCodeBigE_sound_N`! -/
theorem typed_backward_sound_big_relaxed_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world)
    (hbc : bigCoreProgramRelaxed P cert plan = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {d B : Nat}
    (hEmpty : plan.isEmpty = true →
      PtrEqClockBudget P cert sched h' (some B) ∧
      noObjBNHeap h = true ∧ noObjBNVals ws = true)
    (hNonEmpty : plan.isEmpty = false →
      BigPtrEqClockBudgetOn P cert sched plan (some h') (some (0, B)))
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h') :
    ∃ k v, k ≤ d + 1 + B ∧ Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (BigNatWholeProof.retBigRep cert plan (bigFast P cert) f) v r := by
  cases hemp : plan.isEmpty with
  | false =>
    have hbcOrig := bigCoreProgram_of_relaxed_nonempty hbc hemp
    obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hemp
    have hbud := hNonEmpty hemp
    have hBound := bigBoundHook_nil P cert plan world (some (0, B))
    obtain ⟨k, v, hkRel, hcall, hbtvr⟩ :=
      bFunSoundN_of_bCodeSound fc lw ps hbcOrig hbud hBound
        (fun d' _ => eval_tCodeBigE_sound_N fc lw ps hbcOrig hbud hBound d')
        d (Nat.lt_succ_self d) f fd hfun hsz vs ws h r h' hbtvrs hvsOk evN (HeapBelow.refl h')
    simp only [RelClockBound, Nat.zero_add, Nat.one_mul] at hkRel
    exact ⟨k, v, hkRel, by rw [Fir.run_eq]; exact hcall, hbtvr⟩
  | true =>
    obtain ⟨hbud, hnoH, hnoW⟩ := hEmpty hemp
    have hbc' := hbc
    simp only [bigCoreProgramRelaxed, hemp, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hbc'
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hfok⟩, hfuns⟩, ⟨hcompat, hpm⟩⟩ := hbc'
    have hfmem := List.all_eq_true.mp hfuns (f, fd) (funList_mem_of_fun? hfun hsz)
    simp only [Bool.and_eq_true, beq_iff_eq] at hfmem
    obtain ⟨hretNotBig, hparamNotBig⟩ := fastPtrMatch_fun hpm hfun hsz
    have hparamEq : paramBigReps cert plan (bigFast P cert) f fd =
        ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)).map BigRep.base := by
      have h1 : ∀ (ps : List Var),
          (∀ p ∈ ps, (bigFast P cert).repOf ((cert.fn f).var p) = repOf P cert (scanFeatures P) ((cert.fn f).var p)) →
          (∀ p ∈ ps, plan.isBigVar f p = false) →
          ps.map (BigNatWholeProof.varBigRep cert plan (bigFast P cert) f) =
            (ps.map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)).map BigRep.base := by
        intro ps; induction ps with
        | nil => intro _ _; rfl
        | cons p pt ih =>
          intro hr hnb
          simp only [List.map_cons]
          refine congrArg₂ List.cons ?_ (ih (fun q hq => hr q (List.mem_cons_of_mem _ hq))
            (fun q hq => hnb q (List.mem_cons_of_mem _ hq)))
          unfold BigNatWholeProof.varBigRep; rw [hr p List.mem_cons_self]
          cases repOf P cert (scanFeatures P) ((cert.fn f).var p) <;> simp [hnb p List.mem_cons_self]
      apply h1 (fd.params.map Prod.fst) _ hparamNotBig
      intro p hp
      obtain ⟨⟨p', σ⟩, hmem, rfl⟩ := List.mem_map.mp hp
      have hp1 := List.all_eq_true.mp hfmem.1.1.1 (p', σ) hmem
      simp only [Bool.and_eq_true, beq_iff_eq] at hp1
      exact hp1.1
    have hretEq : BigNatWholeProof.retBigRep cert plan (bigFast P cert) f =
        .base (repOf P cert (scanFeatures P) (cert.fn f).ret) := by
      unfold BigNatWholeProof.retBigRep; rw [hfmem.1.1.2]
      cases repOf P cert (scanFeatures P) (cert.fn f).ret <;> simp [hretNotBig]
    have htvrs := BTVRs.toTVRs hfok hpm hnoH hnoW (hparamEq ▸ hbtvrs)
    obtain ⟨k, v, hk, hrun, htvr⟩ :=
      typed_backward_sound_bigCompat_N fc (lw.toTypedLoweredWorld hemp) hcompat
        hfun hsz hbud htvrs hvsOk evN
    exact ⟨k, v, hk, hrun, hretEq ▸ BTVR.ofTVR hfok hpm htvr⟩

/-- **Unconditional Relaxed BigNat Backward Simulation (Empty + Non-Empty Plans, NO `noWordPrims`,
NO `exportParamsOk`!):**
Discharges both `plan.isEmpty = false` (via `BigNatWholeProof.typed_backward_sound_big_nonempty`)
and `plan.isEmpty = true` (via `TypedBackward.typed_backward_sound_bigCompat`). -/
theorem typed_backward_sound_big_relaxed {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world)
    (hbc : bigCoreProgramRelaxed P cert plan = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hEmpty : plan.isEmpty = true → noObjBNHeap h = true ∧ noObjBNVals ws = true)
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (ev : EvalFn world (qualified (funName f)) ws h r h') :
    ∃ k v, Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (BigNatWholeProof.retBigRep cert plan (bigFast P cert) f) v r := by
  cases hemp : plan.isEmpty with
  | false =>
    exact typed_backward_sound_big_nonempty fc lw hemp
      (bigCoreProgram_of_relaxed_nonempty hbc hemp) hfun hsz hbtvrs hvsOk ev
  | true =>
    obtain ⟨hnoH, hnoW⟩ := hEmpty hemp
    have hbc' := hbc
    simp only [bigCoreProgramRelaxed, hemp, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hbc'
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hfok⟩, hfuns⟩, ⟨hcompat, hpm⟩⟩ := hbc'
    have hfmem := List.all_eq_true.mp hfuns (f, fd) (funList_mem_of_fun? hfun hsz)
    simp only [Bool.and_eq_true, beq_iff_eq] at hfmem
    obtain ⟨hretNotBig, hparamNotBig⟩ := fastPtrMatch_fun hpm hfun hsz
    have hparamEq : paramBigReps cert plan (bigFast P cert) f fd =
        ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)).map BigRep.base := by
      have h1 : ∀ (ps : List Var),
          (∀ p ∈ ps, (bigFast P cert).repOf ((cert.fn f).var p) = repOf P cert (scanFeatures P) ((cert.fn f).var p)) →
          (∀ p ∈ ps, plan.isBigVar f p = false) →
          ps.map (BigNatWholeProof.varBigRep cert plan (bigFast P cert) f) =
            (ps.map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)).map BigRep.base := by
        intro ps; induction ps with
        | nil => intro _ _; rfl
        | cons p pt ih =>
          intro hr hnb
          simp only [List.map_cons]
          refine congrArg₂ List.cons ?_ (ih (fun q hq => hr q (List.mem_cons_of_mem _ hq))
            (fun q hq => hnb q (List.mem_cons_of_mem _ hq)))
          unfold BigNatWholeProof.varBigRep; rw [hr p List.mem_cons_self]
          cases repOf P cert (scanFeatures P) ((cert.fn f).var p) <;> simp [hnb p List.mem_cons_self]
      apply h1 (fd.params.map Prod.fst) _ hparamNotBig
      intro p hp
      obtain ⟨⟨p', σ⟩, hmem, rfl⟩ := List.mem_map.mp hp
      have hp1 := List.all_eq_true.mp hfmem.1.1.1 (p', σ) hmem
      simp only [Bool.and_eq_true, beq_iff_eq] at hp1
      exact hp1.1
    have hretEq : BigNatWholeProof.retBigRep cert plan (bigFast P cert) f =
        .base (repOf P cert (scanFeatures P) (cert.fn f).ret) := by
      unfold BigNatWholeProof.retBigRep; rw [hfmem.1.1.2]
      cases repOf P cert (scanFeatures P) (cert.fn f).ret <;> simp [hretNotBig]
    have htvrs := BTVRs.toTVRs hfok hpm hnoH hnoW (hparamEq ▸ hbtvrs)
    obtain ⟨k, v, hrun, htvr⟩ :=
      typed_backward_sound_bigCompat fc (lw.toTypedLoweredWorld hemp) hcompat
        hfun hsz htvrs hvsOk ev
    exact ⟨k, v, hrun, hretEq ▸ BTVR.ofTVR hfok hpm htvr⟩

end BigCoreRelaxed

/-! ## Section 4: `bigWordCoreProgram` Predicate & `FastRepEnv` / `BTVR` Bridges -/

section BigWordPredicates

/-- Word-capable `FastRepEnv` agreement predicate: identical to `BigNatWholeProof.fastRepEnvOk`
EXCEPT it drops `isNatCoreRep` on data fields (allowing `.w32` and `.w64` fields in `cert.datas`)
and verifies `fast.datasHasW32` whenever any valid data field uses `.w32`. -/
def fastRepEnvWordOk (P : Program) (cert : ShapeCert) (feat : Features) (fast : FastRepEnv) : Bool :=
  (fast.datasArr.size == cert.datas.length) &&
  ((List.range cert.datas.length).all fun d =>
    (fast.validDataArr.getD d false == validData P cert d) &&
    match fast.datasArr[d]?, cert.data? d with
    | some D1, some D2 => D1.ctors == D2.ctors
    | none, none => true
    | _, _ => false) &&
  (fast.validDataArr.size == cert.datas.length) &&
  (cert.datas.all fun D =>
    D.ctors.all fun (k, fl) =>
      (fast.ctorEntry? P k == ctorEntry? P k) &&
      fl.all fun sh => fast.repOf sh == repOf P cert feat sh) &&
  (cert.enums.all fun (_, ks) =>
    ks.all fun k => fast.ctorEntry? P k == ctorEntry? P k) &&
  dataCtorsNodup cert &&
  (fast.datasHasW32 || !(cert.datas.zipIdx.any fun (D, d) =>
    validData P cert d && D.ctors.any fun (_, fl) => fl.any fun sh => repOf P cert feat sh == .w32))

/-- Word-capable BigNat RHS check: allows ALL 16 `Nat` prims + ALL 62 fixed-width word prims
(`.w8` 15, `.w16` 15, `.w32` 15, `.w64` 17) with `wordRhsOk` operand bounds, plus `fast.ctorEntry?`
agreement for constructors and projections. -/
def bigWordAllowedRhs (P : Program) (fast : FastRepEnv) (fsh : FunShapes) : Rhs → Bool
  | .prim op as => wordRhsOk fsh (.prim op as)
  | .ctor c _ => fast.ctorEntry? P c.key == ctorEntry? P c.key
  | .proj _ c _ => fast.ctorEntry? P c == ctorEntry? P c
  | .arg _ | .call _ _ => true

mutual

def codeBigWordOk (P : Program) (cert : ShapeCert) (feat : Features) (fast : FastRepEnv)
    (fsh : FunShapes) : Code → Bool
  | .bind x r k =>
    bigWordAllowedRhs P fast fsh r &&
    (fast.repOf (fsh.var x) == repOf P cert feat (fsh.var x)) &&
    codeBigWordOk P cert feat fast fsh k
  | .jp _ ps _ b k =>
    ps.all (fun p => fast.repOf (fsh.var p) == repOf P cert feat (fsh.var p)) &&
    codeBigWordOk P cert feat fast fsh b &&
    codeBigWordOk P cert feat fast fsh k
  | .case _ alts d =>
    altsBigWordOk P cert feat fast fsh alts &&
    optBigWordOk P cert feat fast fsh d
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => true

def altsBigWordOk (P : Program) (cert : ShapeCert) (feat : Features) (fast : FastRepEnv)
    (fsh : FunShapes) : List Alt → Bool
  | [] => true
  | .mk k b :: rest =>
    (fast.ctorEntry? P k == ctorEntry? P k) &&
    codeBigWordOk P cert feat fast fsh b &&
    altsBigWordOk P cert feat fast fsh rest

def optBigWordOk (P : Program) (cert : ShapeCert) (feat : Features) (fast : FastRepEnv)
    (fsh : FunShapes) : Option Code → Bool
  | none => true
  | some c => codeBigWordOk P cert feat fast fsh c

end

/-- **Word-Capable BigNat Core Fragment Predicate (`bigWordCoreProgram`):**
Extends `BigNatWholeProof.bigCoreProgram` to ALL 62 fixed-width word ops across
`.w8`/`.w16`/`.w32`/`.w64`, ALL 10 `BigRep`s (including `.base .w32` and `.base .w64` in
functions, join points, `case`, and `cert.datas`), and active `Peephole.rewriteExpr`! -/
def bigWordCoreProgram (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : Bool :=
  let feat := scanFeatures P
  let fast := buildFastRepEnv P cert feat
  (Fir.Shape.check P cert && noNatBoundNarrowing P cert) &&
  paramsNodup P &&
  natPinsDistinct P &&
  w32TierOk P cert &&
  fastRepEnvWordOk P cert feat fast &&
  (P.funList.all fun (f, fd) =>
    let fsh := cert.fn f
    (fd.params.all fun (p, _) => fast.repOf (fsh.var p) == repOf P cert feat (fsh.var p)) &&
    (fast.repOf fsh.ret == repOf P cert feat fsh.ret) &&
    codeBigWordOk P cert feat fast fsh fd.body) &&
  (!plan.isEmpty || fastPtrMatch P cert feat plan fast)

/-! ### Projections from `bigWordCoreProgram` and `fastRepEnvWordOk` -/

theorem bigWordCoreProgram_checked {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigWordCoreProgram P cert plan = true) : Checked P cert := by
  simp only [bigWordCoreProgram, Bool.and_eq_true] at h
  exact Fir.Proof.Shape.check_checked h.1.1.1.1.1.1.1

theorem bigWordCoreProgram_noNatBoundNarrowing {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigWordCoreProgram P cert plan = true) : noNatBoundNarrowing P cert = true := by
  simp only [bigWordCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.2

theorem bigWordCoreProgram_codeNarrowFree {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigWordCoreProgram P cert plan = true) {f : FunId} {fd : Fun}
    (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    codeNarrowFree P cert (cert.fn f) fd.body = true :=
  List.all_eq_true.mp (bigWordCoreProgram_noNatBoundNarrowing h) (f, fd) (funList_mem_of_fun? hfun hsz)

theorem bigWordCoreProgram_paramsNodup {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigWordCoreProgram P cert plan = true) : paramsNodup P = true := by
  simp only [bigWordCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

theorem bigWordCoreProgram_natPinsDistinct {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigWordCoreProgram P cert plan = true) : natPinsDistinct P = true := by
  simp only [bigWordCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem bigWordCoreProgram_w32TierOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigWordCoreProgram P cert plan = true) : w32TierOk P cert = true := by
  simp only [bigWordCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem bigWordCoreProgram_fastOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigWordCoreProgram P cert plan = true) :
    fastRepEnvWordOk P cert (scanFeatures P) (bigFast P cert) = true := by
  simp only [bigWordCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.2

theorem bigWordCoreProgram_fastPtrMatch_empty {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigWordCoreProgram P cert plan = true) (hEmpty : plan.isEmpty = true) :
    fastPtrMatch P cert (scanFeatures P) plan (bigFast P cert) = true := by
  simp only [bigWordCoreProgram, hEmpty, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.2

theorem bigWordCoreProgram_funInfo {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigWordCoreProgram P cert plan = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    let feat := scanFeatures P
    let fast := bigFast P cert
    (fd.params.map Prod.fst).Nodup ∧
    codeParamsNodup fd.body = true ∧
    (∀ p ∈ fd.params.map Prod.fst,
      fast.repOf ((cert.fn f).var p) = repOf P cert feat ((cert.fn f).var p)) ∧
    fast.repOf (cert.fn f).ret = repOf P cert feat (cert.fn f).ret ∧
    codeBigWordOk P cert feat fast (cert.fn f) fd.body = true := by
  have hmem := funList_mem_of_fun? hfun hsz
  have hpnd := List.all_eq_true.mp (bigWordCoreProgram_paramsNodup h) (f, fd) hmem
  simp only [Bool.and_eq_true] at hpnd
  simp only [bigWordCoreProgram, Bool.and_eq_true] at h
  have hfok := List.all_eq_true.mp h.1.2 (f, fd) hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hfok
  refine ⟨(allDistinct_iff_nodup _).mp hpnd.1, hpnd.2, fun p hp => ?_, hfok.1.2, hfok.2⟩
  obtain ⟨⟨p', σ⟩, hm, hpEq⟩ := List.mem_map.mp hp
  dsimp only at hpEq; subst hpEq
  have h1 := List.all_eq_true.mp hfok.1.1 (p', σ) hm
  simpa [beq_iff_eq] using h1

mutual

theorem codeWordOk_of_codeBigWordOk {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} {fsh : FunShapes} :
    ∀ {c : Code}, codeBigWordOk P cert feat fast fsh c = true → codeWordOk fsh c = true
  | .bind _ r k, h => by
    simp only [codeBigWordOk, codeWordOk, Bool.and_eq_true] at h ⊢
    refine ⟨?_, codeWordOk_of_codeBigWordOk h.2⟩
    cases r with
    | prim op as => exact h.1.1
    | arg _ | ctor _ _ | proj _ _ _ | call _ _ => rfl
  | .jp _ _ _ b k, h => by
    simp only [codeBigWordOk, codeWordOk, Bool.and_eq_true] at h ⊢
    exact ⟨codeWordOk_of_codeBigWordOk h.1.2, codeWordOk_of_codeBigWordOk h.2⟩
  | .case _ alts d, h => by
    simp only [codeBigWordOk, codeWordOk, Bool.and_eq_true] at h ⊢
    exact ⟨altsWordOk_of_altsBigWordOk h.1, optWordOk_of_optBigWordOk h.2⟩
  | .jmp _ _, _ | .ret _, _ | .tcall _ _, _ | .trap, _ => rfl

theorem altsWordOk_of_altsBigWordOk {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} {fsh : FunShapes} :
    ∀ {alts : List Alt}, altsBigWordOk P cert feat fast fsh alts = true → altsWordOk fsh alts = true
  | [], _ => rfl
  | .mk _ b :: rest, h => by
    simp only [altsBigWordOk, altsWordOk, Bool.and_eq_true] at h ⊢
    exact ⟨codeWordOk_of_codeBigWordOk h.1.2, altsWordOk_of_altsBigWordOk h.2⟩

theorem optWordOk_of_optBigWordOk {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} {fsh : FunShapes} :
    ∀ {d : Option Code}, optBigWordOk P cert feat fast fsh d = true → optWordOk fsh d = true
  | none, _ => rfl
  | some _, h => codeWordOk_of_codeBigWordOk h

end

theorem wordCoreProgram_of_bigWordCoreProgram {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigWordCoreProgram P cert plan = true) :
    wordCoreProgram P cert = true := by
  simp only [bigWordCoreProgram, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hchk, hnnb⟩, hpnd⟩, hnpd⟩, hw32⟩, _⟩, hfuns⟩, _⟩ := h
  simp only [wordCoreProgram, TypedBackward.wordCoreRepsOk, Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨hchk, hpnd⟩, hnpd⟩, hw32⟩, List.all_eq_true.mpr fun p hp => ?_⟩, hnnb⟩
  rcases p with ⟨f, fd⟩
  have hf := List.all_eq_true.mp hfuns (f, fd) hp
  simp only [Bool.and_eq_true] at hf
  exact codeWordOk_of_codeBigWordOk hf.2

theorem fastRepEnvWordOk_dataCtorsNodup {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvWordOk P cert feat fast = true) :
    dataCtorsNodup cert = true := by
  simp only [fastRepEnvWordOk, Bool.and_eq_true] at h; exact h.1.2

theorem fastRepEnvWordOk_validData {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvWordOk P cert feat fast = true) (d : Nat) :
    fast.validDataArr.getD d false = validData P cert d := by
  simp only [fastRepEnvWordOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, hRange⟩, hVSize⟩, _⟩, _⟩, _⟩, _⟩ := h
  by_cases hd : d < cert.datas.length
  · have h1 := List.all_eq_true.mp hRange d (List.mem_range.mpr hd)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1
  · have hnone : cert.data? d = none := List.getElem?_eq_none (Nat.le_of_not_lt hd)
    have hvd : validData P cert d = false := by simp [validData, hnone]
    rw [hvd]
    have hge : ¬ d < fast.validDataArr.size := by omega
    simp [Array.getD, hge]

theorem fastRepEnvWordOk_datasArr_ctors {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvWordOk P cert feat fast = true)
    {d : Nat} {D₁ D₂ : DataDecl CtorKey}
    (h1 : fast.datasArr[d]? = some D₁) (h2 : cert.data? d = some D₂) :
    D₁.ctors = D₂.ctors := by
  simp only [fastRepEnvWordOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, hRange⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  have hd : d < cert.datas.length := (List.getElem?_eq_some_iff.mp h2).1
  have h0 := List.all_eq_true.mp hRange d (List.mem_range.mpr hd)
  simp only [Bool.and_eq_true, h1, h2, beq_iff_eq] at h0
  exact h0.2

theorem fastRepEnvWordOk_datasArr_some {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvWordOk P cert feat fast = true)
    {d : Nat} {D₂ : DataDecl CtorKey} (h2 : cert.data? d = some D₂) :
    ∃ D₁, fast.datasArr[d]? = some D₁ ∧ D₁.ctors = D₂.ctors := by
  simp only [fastRepEnvWordOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, hRange⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  have hd : d < cert.datas.length := (List.getElem?_eq_some_iff.mp h2).1
  have h0 := List.all_eq_true.mp hRange d (List.mem_range.mpr hd)
  simp only [Bool.and_eq_true, h2] at h0
  cases h1 : fast.datasArr[d]? with
  | none => simp [h1] at h0
  | some D₁ =>
    simp only [h1, beq_iff_eq] at h0
    exact ⟨D₁, rfl, h0.2⟩

theorem fastRepEnvWordOk_datasArr_some_inv {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvWordOk P cert feat fast = true)
    {d : Nat} {D₁ : DataDecl CtorKey} (h1 : fast.datasArr[d]? = some D₁) :
    ∃ D₂, cert.data? d = some D₂ ∧ D₁.ctors = D₂.ctors := by
  simp only [fastRepEnvWordOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hSize, hRange⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  have hd : d < cert.datas.length := by
    have := (Array.getElem?_eq_some_iff.mp h1).1; omega
  have h0 := List.all_eq_true.mp hRange d (List.mem_range.mpr hd)
  simp only [Bool.and_eq_true, h1] at h0
  cases h2 : cert.data? d with
  | none => simp [h2] at h0
  | some D₂ =>
    simp only [h2, beq_iff_eq] at h0
    exact ⟨D₂, rfl, h0.2⟩

theorem fastRepEnvWordOk_dataField {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvWordOk P cert feat fast = true)
    {d : Nat} {D : DataDecl CtorKey} (hD : cert.data? d = some D)
    {k : CtorKey} {fl : List Shape} (hc : (k, fl) ∈ D.ctors) :
    fast.ctorEntry? P k = ctorEntry? P k ∧
    ∀ sh ∈ fl, fast.repOf sh = repOf P cert feat sh := by
  simp only [fastRepEnvWordOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, hDatas⟩, _⟩, _⟩, _⟩ := h
  have hD' := List.all_eq_true.mp hDatas D (List.mem_of_getElem? hD)
  have hc' := List.all_eq_true.mp hD' (k, fl) hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc'
  exact hc'

theorem fastRepEnvWordOk_enumCtor {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvWordOk P cert feat fast = true)
    {ind : IxCC.Src.CId} {ks : List CtorKey} (henum : cert.enum? ind = some ks)
    {k : CtorKey} (hk : k ∈ ks) :
    fast.ctorEntry? P k = ctorEntry? P k := by
  simp only [fastRepEnvWordOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, hEnums⟩, _⟩, _⟩ := h
  unfold ShapeCert.enum? at henum
  cases hfind : cert.enums.find? (fun q => q.1 == ind) with
  | none => simp [hfind] at henum
  | some q =>
    simp only [hfind, Option.map_some, Option.some.injEq] at henum
    have hmem := List.mem_of_find?_eq_some hfind
    have hbeq := List.find?_some hfind
    have heq : q.1 = ind := beq_iff_eq.mp hbeq
    have hq : q = (ind, ks) := Prod.ext heq henum
    subst hq
    have he' := List.all_eq_true.mp hEnums (ind, ks) hmem
    have hk' := List.all_eq_true.mp he' k hk
    simpa [beq_iff_eq] using hk'

theorem fastRepEnvWordOk_datasHasW32 {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvWordOk P cert feat fast = true)
    {d : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape}
    (hD : cert.data? d = some D) (hv : validData P cert d = true)
    (hc : (k, fl) ∈ D.ctors) (hsh : sh ∈ fl) (hw32 : repOf P cert feat sh = .w32) :
    fast.datasHasW32 = true := by
  simp only [fastRepEnvWordOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h.2 with hyes | hno
  · exact hyes
  · exfalso
    have hmemD : (D, d) ∈ cert.datas.zipIdx := by
      have ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hD
      exact List.mem_of_getElem? (show (cert.datas.zipIdx)[d]? = some (D, d) by simp [hlt, hget])
    have hany : (cert.datas.zipIdx.any fun (D0, d0) =>
        validData P cert d0 && D0.ctors.any fun (_, fl0) => fl0.any fun sh0 => repOf P cert feat sh0 == .w32) = true := by
      rw [List.any_eq_true]
      refine ⟨(D, d), hmemD, ?_⟩
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
      exact ⟨hv, (k, fl), hc, sh, hsh, hw32⟩
    rw [hany] at hno; cases hno

/-! ### `BTVR ↔ TVR` Bridges under `fastRepEnvWordOk` (All 9 Base Reps!) -/

section BTVRWordBridges

variable {F : Type} [Field F]

mutual

/-- Lift `TVR` to `BTVR` on the empty-plan fast path across ALL 9 `Rep`s (including `.w32`/`.w64`). -/
theorem BTVR.ofTVR_word {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hfok : fastRepEnvWordOk P cert feat fast = true)
    (hpm : fastPtrMatch P cert feat plan fast = true) :
    ∀ {r : Rep} {v : Fir.Val} {w : SourceValue F},
      TVR P cert feat h r v w → BTVR P cert plan fast h (.base r) v w
  | _, _, _, .irr => .irr
  | _, _, _, .nat hs => .nat hs
  | _, _, _, .w8 hs => .w8 hs
  | _, _, _, .w16 hs => .w16 hs
  | _, _, _, .w32 hw => .w32 hw
  | _, _, _, .w64 hw => .w64 hw
  | _, _, _, .enumVal henum hmem hi hk ha => .enumVal henum hmem hi hk ha
  | .data d, _, _, .dataVal hnp hD hct hi hk ha hfl hfs => by
    obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
    have hnp' : fast.isPtrData d = false := (fastPtrMatch_isPtrData hpm hD).trans hnp
    exact .dataVal hnp' hD hci hi hk ha hfl
      (BTVRDataFields.ofTVR_word hfok hpm hD hci (fi := 0) (by simp) hfs)
  | .data d, _, _, .dataPtrVal hp hat hD hct hi hk ha hfl hfs => by
    obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
    have hp' : fast.isPtrData d = true := (fastPtrMatch_isPtrData hpm hD).trans hp
    exact .dataPtrVal hp' hat hD hci hi hk ha hfl
      (BTVRDataFields.ofTVR_word hfok hpm hD hci (fi := 0) (by simp) hfs)
  | _, _, _, .obj hvr => .obj (BVR.ofVR hvr)

theorem BTVRDataFields.ofTVR_word {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hfok : fastRepEnvWordOk P cert feat fast = true)
    (hpm : fastPtrMatch P cert feat plan fast = true)
    {d ci : Nat} {D : DataDecl CtorKey} {k : CtorKey} {flAll : List Shape}
    (hD : cert.data? d = some D) (hci : D.ctors[ci]? = some (k, flAll)) :
    ∀ {fl : List Shape} {fi : Nat}, flAll.drop fi = fl →
      {vs : List Fir.Val} → {ws : List (SourceValue F)} →
      TVRDataFields P cert feat h d fl vs ws →
      BTVRDataFields P cert plan fast h d ci fi fl vs ws
  | [], _, _, _, _, .nil => .nil
  | sh :: sht, fi, hdrop, _, _, .consInline hnp hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
    have hct : (k, flAll) ∈ D.ctors := List.mem_of_getElem? hci
    have hrep := (fastRepEnvWordOk_dataField hfok hD hct).2 sh (List.mem_of_getElem? hfi)
    obtain ⟨hnotBig, hneeds⟩ := fastPtrMatch_dataField hpm hD hci hfi
    have hbr : bigDataFieldRep plan fast d ci fi sh = .base (repOf P cert feat sh) := by
      unfold bigDataFieldRep; rw [hrep]
      cases repOf P cert feat sh <;> simp [hnotBig]
    have hnp' : bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci fi sh) = false := by
      rw [hbr]; unfold bigDataFieldNeedsPtr; dsimp only; rw [← hrep, hneeds]; exact hnp
    exact .consInline hnp' (hbr ▸ BTVR.ofTVR_word hfok hpm hd)
      (BTVRDataFields.ofTVR_word hfok hpm hD hci hdrop' tl)
  | sh :: sht, fi, hdrop, _, _, .consPtr hp hat hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
    have hct : (k, flAll) ∈ D.ctors := List.mem_of_getElem? hci
    have hrep := (fastRepEnvWordOk_dataField hfok hD hct).2 sh (List.mem_of_getElem? hfi)
    obtain ⟨hnotBig, hneeds⟩ := fastPtrMatch_dataField hpm hD hci hfi
    have hbr : bigDataFieldRep plan fast d ci fi sh = .base (repOf P cert feat sh) := by
      unfold bigDataFieldRep; rw [hrep]
      cases repOf P cert feat sh <;> simp [hnotBig]
    have hp' : bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci fi sh) = true := by
      rw [hbr]; unfold bigDataFieldNeedsPtr; dsimp only; rw [← hrep, hneeds]; exact hp
    exact .consPtr hp' hat (hbr ▸ BTVR.ofTVR_word hfok hpm hd)
      (BTVRDataFields.ofTVR_word hfok hpm hD hci hdrop' tl)

end

omit [Field F] in
private theorem noObjBNHeap_getElem?_w {h : Heap F} {addr : Nat} {w : SourceValue F}
    (hh : noObjBNHeap h = true) (hat : h[addr]? = some w) : noObjBNVal w = true := by
  unfold noObjBNHeap at hh
  induction h generalizing addr with
  | nil => cases hat
  | cons hd tl ih =>
    simp only [noObjBNVals, Bool.and_eq_true] at hh
    cases addr with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hat; subst hat; exact hh.1
    | succ a' => simp only [List.getElem?_cons_succ] at hat; exact ih hh.2 hat

mutual

/-- Lower `BTVR` to `TVR` on the empty-plan fast path across ALL 9 `Rep`s (including `.w32`/`.w64`). -/
theorem BTVR.toTVR_word {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hfok : fastRepEnvWordOk P cert feat fast = true)
    (hpm : fastPtrMatch P cert feat plan fast = true)
    (hh : noObjBNHeap h = true) :
    ∀ {r : Rep} {v : Fir.Val} {w : SourceValue F},
      noObjBNVal w = true →
      BTVR P cert plan fast h (.base r) v w →
      TVR P cert feat h r v w
  | _, _, _, _, .irr => .irr
  | _, _, _, _, .nat hs => .nat hs
  | _, _, _, _, .w8 hs => .w8 hs
  | _, _, _, _, .w16 hs => .w16 hs
  | _, _, _, _, .w32 hw => .w32 hw
  | _, _, _, _, .w64 hw => .w64 hw
  | _, _, _, _, .enumVal henum hmem hi hk ha => .enumVal henum hmem hi hk ha
  | .data d, _, _, hno, .dataVal hnp hD hci hi hk ha hfl hfs => by
    simp only [noObjBNVal, Bool.and_eq_true] at hno
    have hnp' : dataIsPtr P cert feat d = false := (fastPtrMatch_isPtrData hpm hD).symm.trans hnp
    exact .dataVal hnp' hD (List.mem_of_getElem? hci) hi hk ha hfl
      (BTVRDataFields.toTVR_word hfok hpm hh hD hci (fi := 0) (by simp) hno.2 hfs)
  | .data d, _, _, _, .dataPtrVal hp hat hD hci hi hk ha hfl hfs => by
    have hnoNode := noObjBNHeap_getElem?_w hh hat
    simp only [noObjBNVal, Bool.and_eq_true] at hnoNode
    have hp' : dataIsPtr P cert feat d = true := (fastPtrMatch_isPtrData hpm hD).symm.trans hp
    exact .dataPtrVal hp' hat hD (List.mem_of_getElem? hci) hi hk ha hfl
      (BTVRDataFields.toTVR_word hfok hpm hh hD hci (fi := 0) (by simp) hnoNode.2 hfs)
  | _, _, _, hno, .obj hbvr => .obj (BVR.toVR hh hno hbvr)

theorem BTVRDataFields.toTVR_word {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hfok : fastRepEnvWordOk P cert feat fast = true)
    (hpm : fastPtrMatch P cert feat plan fast = true)
    (hh : noObjBNHeap h = true)
    {d ci : Nat} {D : DataDecl CtorKey} {k : CtorKey} {flAll : List Shape}
    (hD : cert.data? d = some D) (hci : D.ctors[ci]? = some (k, flAll)) :
    ∀ {fl : List Shape} {fi : Nat}, flAll.drop fi = fl →
      {vs : List Fir.Val} → {ws : List (SourceValue F)} →
      noObjBNVals ws = true →
      BTVRDataFields P cert plan fast h d ci fi fl vs ws →
      TVRDataFields P cert feat h d fl vs ws
  | [], _, _, _, _, _, .nil => .nil
  | sh :: sht, fi, hdrop, _, _, hno, .consInline hnp hd tl => by
    simp only [noObjBNVals, Bool.and_eq_true] at hno
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
    have hct : (k, flAll) ∈ D.ctors := List.mem_of_getElem? hci
    have hrep := (fastRepEnvWordOk_dataField hfok hD hct).2 sh (List.mem_of_getElem? hfi)
    obtain ⟨hnotBig, hneeds⟩ := fastPtrMatch_dataField hpm hD hci hfi
    have hbr : bigDataFieldRep plan fast d ci fi sh = .base (repOf P cert feat sh) := by
      unfold bigDataFieldRep; rw [hrep]
      cases repOf P cert feat sh <;> simp [hnotBig]
    have hnp' : dataFieldNeedsPtr P cert feat d (repOf P cert feat sh) = false := by
      rw [← hneeds, hrep]; rw [hbr] at hnp; exact hnp
    exact .consInline hnp' (BTVR.toTVR_word hfok hpm hh hno.1 (hbr ▸ hd))
      (BTVRDataFields.toTVR_word hfok hpm hh hD hci hdrop' hno.2 tl)
  | sh :: sht, fi, hdrop, _, _, hno, .consPtr hp hat hd tl => by
    simp only [noObjBNVals, Bool.and_eq_true] at hno
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
    have hct : (k, flAll) ∈ D.ctors := List.mem_of_getElem? hci
    have hrep := (fastRepEnvWordOk_dataField hfok hD hct).2 sh (List.mem_of_getElem? hfi)
    obtain ⟨hnotBig, hneeds⟩ := fastPtrMatch_dataField hpm hD hci hfi
    have hbr : bigDataFieldRep plan fast d ci fi sh = .base (repOf P cert feat sh) := by
      unfold bigDataFieldRep; rw [hrep]
      cases repOf P cert feat sh <;> simp [hnotBig]
    have hp' : dataFieldNeedsPtr P cert feat d (repOf P cert feat sh) = true := by
      rw [← hneeds, hrep]; rw [hbr] at hp; exact hp
    exact .consPtr hp' hat (BTVR.toTVR_word hfok hpm hh (noObjBNHeap_getElem?_w hh hat) (hbr ▸ hd))
      (BTVRDataFields.toTVR_word hfok hpm hh hD hci hdrop' hno.2 tl)

end

theorem BTVRs.toTVRs_word {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hfok : fastRepEnvWordOk P cert feat fast = true)
    (hpm : fastPtrMatch P cert feat plan fast = true)
    (hh : noObjBNHeap h = true) :
    ∀ {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      noObjBNVals ws = true →
      BTVRs P cert plan fast h (rs.map BigRep.base) vs ws →
      TVRs P cert feat h rs vs ws
  | [], _, _, _, .nil => .nil
  | _ :: _, _, _, hno, .cons hd tl => by
    simp only [noObjBNVals, Bool.and_eq_true] at hno
    exact .cons (BTVR.toTVR_word hfok hpm hh hno.1 hd) (BTVRs.toTVRs_word hfok hpm hh hno.2 tl)

end BTVRWordBridges

end BigWordPredicates

/-! ## Section 5: Word-Capable `bigDataCoerce`, `coerceBigE`, and `tArgBigE` Backward Soundness -/

section BigWordCoerce

variable {F : Type} [Field F] [DecidableEq F]

/-- Word-capable target-validity predicate for `coerceBigE`: preserves `CoerceTargetOk`
for EVERY base rep (including `.w8`, `.w16`, `.w32`, `.w64`) and is `True` for `.bigNat`. -/
def BCoerceTargetOkWord (P : Program) (cert : ShapeCert) (feat : Features) :
    BigRep → Fir.Val → Prop
  | .base r, v => CoerceTargetOk P cert feat r v
  | .bigNat, _ => True

theorem BCoerceTargetOkWord.of_base {P : Program} {cert : ShapeCert} {feat : Features}
    {r : Rep} {v : Fir.Val} (h : CoerceTargetOk P cert feat r v) :
    BCoerceTargetOkWord P cert feat (.base r) v := h

theorem BCoerceTargetOkWord.toBCoerceTargetOk {P : Program} {cert : ShapeCert} {feat : Features}
    {r : BigRep} {v : Fir.Val} (h : BCoerceTargetOkWord P cert feat r v) :
    BCoerceTargetOk P cert feat r v := by
  cases r with
  | bigNat => exact trivial
  | base rb => exact BCoerceTargetOk.of_base h

theorem BCoerceTargetOkWord.of_valOk_var {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {fid : FunId} {x : Var} {v : Fir.Val}
    (hv : Fir.Shape.ValOk cert dummyEnc ((cert.fn fid).var x) v)
    (hrep : fast.repOf ((cert.fn fid).var x) = repOf P cert (scanFeatures P) ((cert.fn fid).var x)) :
    BCoerceTargetOkWord P cert (scanFeatures P) (BigNatWholeProof.varBigRep cert plan fast fid x) v := by
  unfold BigNatWholeProof.varBigRep
  rw [hrep]
  cases hr : repOf P cert (scanFeatures P) ((cert.fn fid).var x) with
  | nat b =>
    by_cases hbig : plan.isBigVar fid x = true
    · simp [hbig, BCoerceTargetOkWord]
    · simp only [hbig, Bool.false_eq_true, ↓reduceIte, BCoerceTargetOkWord]
      rw [← hr]; exact CoerceTargetOk.of_valOk hv
  | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
    simp only [BCoerceTargetOkWord]
    rw [← hr]; exact CoerceTargetOk.of_valOk hv

theorem BCoerceTargetOkWord.of_valOk_ret {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {fid : FunId} {v : Fir.Val}
    (hv : Fir.Shape.ValOk cert dummyEnc (cert.fn fid).ret v)
    (hrep : fast.repOf (cert.fn fid).ret = repOf P cert (scanFeatures P) (cert.fn fid).ret) :
    BCoerceTargetOkWord P cert (scanFeatures P) (BigNatWholeProof.retBigRep cert plan fast fid) v := by
  unfold BigNatWholeProof.retBigRep
  rw [hrep]
  cases hr : repOf P cert (scanFeatures P) (cert.fn fid).ret with
  | nat b =>
    by_cases hbig : plan.isBigRet fid = true
    · simp [hbig, BCoerceTargetOkWord]
    · simp only [hbig, Bool.false_eq_true, ↓reduceIte, BCoerceTargetOkWord]
      rw [← hr]; exact CoerceTargetOk.of_valOk hv
  | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
    simp only [BCoerceTargetOkWord]
    rw [← hr]; exact CoerceTargetOk.of_valOk hv

theorem BCoerceTargetOkWord.of_valOk_field {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {d ci fi : Nat} {sh : Shape} {v : Fir.Val}
    (hv : Fir.Shape.ValOk cert dummyEnc sh v)
    (hrep : fast.repOf sh = repOf P cert (scanFeatures P) sh) :
    BCoerceTargetOkWord P cert (scanFeatures P) (bigDataFieldRep plan fast d ci fi sh) v := by
  unfold bigDataFieldRep
  rw [hrep]
  cases hr : repOf P cert (scanFeatures P) sh with
  | nat b =>
    by_cases hbig : plan.isBigDataField d ci fi = true
    · simp [hbig, BCoerceTargetOkWord]
    · simp only [hbig, Bool.false_eq_true, ↓reduceIte, BCoerceTargetOkWord]
      rw [← hr]; exact CoerceTargetOk.of_valOk hv
  | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
    simp only [BCoerceTargetOkWord]
    rw [← hr]; exact CoerceTargetOk.of_valOk hv

/-! ### Helper Tier & Demand Facts for Word-Capable BigNat Lowering -/

omit [Field F] [DecidableEq F] in
theorem tier_eq_u64_of_needU64Bitwise_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (ps : BigProgramState P cert sched lp plan)
    (h64 : lp.demand.needU64Bitwise = true) :
    lp.tier = .u64 := by
  have ht := ps.hTier
  dsimp only at ht
  rw [ht]
  have hdm : ps.stFinal.base.demand.needU64Bitwise = true := ps.hDemand ▸ h64
  cases sched.demandLink <;> simp [hdm]

omit [Field F] [DecidableEq F] in
private theorem mapM_stateLe_B {α β : Type} {f : α → BLowerM β} :
    ∀ {xs : List α} {s0 s1 : BState} {bs : List β},
      (∀ x ∈ xs, ∀ sa sb b, f x sa = .ok (b, sb) → BStateLe sa sb) →
      xs.mapM f s0 = .ok (bs, s1) →
      BStateLe s0 s1
  | [], _, _, _, _, hm => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨_, rfl⟩ := hm; exact BStateLe.refl _
  | a :: tl, _, _, _, hle, hm => by
    rw [List.mapM_cons] at hm
    obtain ⟨b1, sm, h1, hm⟩ := bBind_inv hm
    obtain ⟨bt, s2, h2, hm⟩ := bBind_inv hm
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
    exact (hle a List.mem_cons_self _ _ _ h1).trans
      (mapM_stateLe_B (fun x hx => hle x (List.mem_cons_of_mem _ hx)) h2)

omit [Field F] [DecidableEq F] in
theorem needBigNat_of_bigDataField_word {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (ps : BigProgramState P cert sched lp plan)
    {d ci fi : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape}
    (hD : cert.data? d = some D) (hv : (bigFast P cert).validDataArr.getD d false = true)
    (hc : D.ctors[ci]? = some (k, fl)) (hsh : fl[fi]? = some sh)
    (hbig : bigDataFieldRep plan (bigFast P cert) d ci fi sh = .bigNat) :
    ps.stFinal.needBigNat = true := by
  have h0 : ps.stDatas.needBigNat = true := ps.hDatasMarkBig d D ci k fl fi sh hD hv hc hsh hbig
  have hleFuns : BStateLe ps.stDatas ps.stFuns :=
    mapM_stateLe_B (fun _ _ _ _ _ hf => tFunBigE_stateLe hf) ps.hFuns
  have hleEnt : BStateLe ps.stFuns ps.stFinal :=
    mapM_stateLe_B (fun _ _ _ _ _ he => (tEntryBigE_spec he).1) ps.hEntries
  exact hleEnt.flags.needBigNat (hleFuns.flags.needBigNat h0)

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_bigDataToObjFieldExpr_w (cx : BigCx) (hasBN : Bool) (fr : BigRep)
    (raw : Lower.Expr) (hraw : Lower.isPlainExpr raw = true) :
    Lower.isPlainExpr (bigDataToObjFieldExpr cx hasBN fr raw) = true := by
  unfold bigDataToObjFieldExpr
  cases fr with
  | bigNat => simp [callE, Lower.isPlainExpr, Lower.isPlainList, hraw]
  | base r =>
    cases r with
    | w64 =>
      cases hasBN
      · exact TypedGadgets.isPlainExpr_dataToObjFieldExpr cx.base .w64 raw hraw
      · simp [callE, Lower.isPlainExpr, Lower.isPlainList, hraw]
    | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
      exact TypedGadgets.isPlainExpr_dataToObjFieldExpr cx.base _ raw hraw

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_bigObjToDataFieldExpr_w (cx : BigCx) (hasBN : Bool) (fr : BigRep)
    (raw : Lower.Expr) (hraw : Lower.isPlainExpr raw = true) :
    Lower.isPlainExpr (bigObjToDataFieldExpr cx hasBN fr raw) = true := by
  unfold bigObjToDataFieldExpr
  cases fr with
  | bigNat => simp [callE, Lower.isPlainExpr, Lower.isPlainList, hraw]
  | base r =>
    cases r with
    | nat _ | w8 | w16 =>
      cases hasBN
      · simp only [Bool.false_eq_true, ↓reduceIte, BigRep.toBaseRep]
        exact TypedGadgets.isPlainExpr_objToDataFieldExpr cx.base _ raw hraw
      · simp [callE, Lower.isPlainExpr, Lower.isPlainList, hraw]
    | w32 | w64 =>
      cases hasBN
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact TypedGadgets.isPlainExpr_objToDataFieldExpr cx.base _ raw hraw
      · simp [callE, Lower.isPlainExpr, Lower.isPlainList, hraw]
    | irr | «enum» _ | data _ | obj =>
      exact TypedGadgets.isPlainExpr_objToDataFieldExpr cx.base _ raw hraw

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_bigDataToObjFn_w (cx : BigCx) (hasBN : Bool) (d : Nat) (D : DataDecl CtorKey) :
    Lower.isPlainExpr (bigDataToObjFn cx hasBN d D).body = true := by
  unfold bigDataToObjFn
  dsimp only [matchE, Lower.isPlainExpr]
  have hscr : Lower.isPlainExpr (if cx.isPtrData d then .load (vE "x") else vE "x") = true := by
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
    simp only [mk, Lower.isPlainExpr, Lower.isPlainList_iff, List.mem_map]
    rintro _ ⟨⟨⟨sh, fv⟩, fi⟩, _, rfl⟩
    apply isPlainExpr_bigDataToObjFieldExpr_w
    split <;> rfl

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_bigObjToDataFn_w (cx : BigCx) (hasBN : Bool) (d : Nat) (D : DataDecl CtorKey) :
    Lower.isPlainExpr (bigObjToDataFn cx hasBN d D).body = true := by
  unfold bigObjToDataFn
  dsimp only [matchE, vE, Lower.isPlainExpr]
  rw [Bool.true_and, Lower.isPlainArms_iff]
  intro arm harm
  obtain ⟨⟨⟨k, fl⟩, ci⟩, _, hmap⟩ := List.mem_filterMap.mp harm
  cases hc : cx.fast.ctorEntry? cx.base.P k with
  | none => simp [hc] at hmap
  | some ie =>
    rcases ie with ⟨idx, entry⟩
    simp only [hc, Option.map_some, Option.some.injEq] at hmap
    subst hmap
    have hfl : Lower.isPlainList (((fl.zip ((List.range fl.length).map localName)).zipIdx).map fun x =>
        if cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci x.2 x.1.1) = true then
          Aiur.Generic.Expr.store
            (bigObjToDataFieldExpr cx hasBN (cx.dataFieldRep d ci x.2 x.1.1) (Aiur.Generic.Expr.var x.1.2).load)
        else
          bigObjToDataFieldExpr cx hasBN (cx.dataFieldRep d ci x.2 x.1.1) (Aiur.Generic.Expr.var x.1.2).load) = true := by
      rw [Lower.isPlainList_iff]
      intro e he
      obtain ⟨⟨⟨sh, fv⟩, fi⟩, _, rfl⟩ := List.mem_map.mp he
      dsimp only
      have ht := isPlainExpr_bigObjToDataFieldExpr_w cx hasBN (cx.dataFieldRep d ci fi sh) (Aiur.Generic.Expr.var fv).load rfl
      by_cases hp : cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci fi sh) = true
      · simp only [hp, ↓reduceIte, Lower.isPlainExpr]; exact ht
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact ht
    dsimp only
    by_cases hp : cx.isPtrData d = true
    · simp only [hp, ↓reduceIte, Lower.isPlainExpr]; exact hfl
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Lower.isPlainExpr]; exact hfl

omit [Field F] [DecidableEq F] in
private theorem constructorName_objQName_w :
    constructorName [] (.named objQName []) = objQName := by
  simp [constructorName, Ty.toCore, Instance.symbol]

omit [Field F] in
private theorem matchPattern_obj_bind1_w {world : World F} {h : Heap F}
    {c1 c2 x : String} {w : SourceValue F} :
    world.matchPattern [] h (.construct (.named objQName []) c1 [.bind x]) (.construct objQName c2 [w]) =
      .ok (if c2 = c1 then some [(x, w)] else none) := by
  have hcn := constructorName_objQName_w
  by_cases heq : c2 = c1
  · subst heq; simp [World.matchPattern, matchPatternWith, matchListWith, hcn]
  · have hne : (c2 != c1) = true := bne_iff_ne.mpr heq
    simp [World.matchPattern, matchPatternWith, hcn, hne, heq]

omit [Field F] in
private theorem matchPattern_obj_nil_w {world : World F} {h : Heap F}
    {c1 c2 : String} :
    world.matchPattern [] h (.construct (.named objQName []) c1 []) (.construct objQName c2 []) =
      .ok (if c2 = c1 then some [] else none) := by
  have hcn := constructorName_objQName_w
  by_cases heq : c2 = c1
  · subst heq; simp [World.matchPattern, matchPatternWith, matchListWith, hcn]
  · have hne : (c2 != c1) = true := bne_iff_ne.mpr heq
    simp [World.matchPattern, matchPatternWith, hcn, hne, heq]

private theorem evalExprN_tuple0_inv_w {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.tuple []) h r h') :
    r = .tuple [] ∧ h' = h := by
  cases ev with
  | tuple hargs => cases hargs; exact ⟨rfl, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem objCtorNames_idx_inj_w_w {P : Program}
    (hnodup : (objCtorNames P).Nodup)
    {idx1 idx2 : Nat} {e1 e2 : Lam.CtorInfo} {k1 k2 : CtorKey}
    (h1 : P.ctors[idx1]? = some e1) (h2 : P.ctors[idx2]? = some e2)
    (hk1 : e1.key = k1) (hk2 : e2.key = k2)
    (hnm : ctorNameOf idx1 k1 = ctorNameOf idx2 k2) :
    idx1 = idx2 ∧ k1 = k2 := by
  have h1lt : idx1 < P.ctors.length := (List.getElem?_eq_some_iff.mp h1).1
  have h2lt : idx2 < P.ctors.length := (List.getElem?_eq_some_iff.mp h2).1
  have hlen : (objCtorNames P).length = P.ctors.length := by simp [objCtorNames]
  have hi1 : (objCtorNames P)[idx1]'(by omega) = ctorNameOf idx1 k1 := by
    simp only [objCtorNames, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, ← hk1]
    have hget : P.ctors[idx1] = e1 := (List.getElem?_eq_some_iff.mp h1).2
    rw [hget]
  have hi2 : (objCtorNames P)[idx2]'(by omega) = ctorNameOf idx2 k2 := by
    simp only [objCtorNames, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, ← hk2]
    have hget : P.ctors[idx2] = e2 := (List.getElem?_eq_some_iff.mp h2).2
    rw [hget]
  have hfin : (⟨idx1, by omega⟩ : Fin (objCtorNames P).length) = ⟨idx2, by omega⟩ :=
    (List.nodup_iff_injective_getElem.mp hnodup) (hi1.trans (hnm.trans hi2.symm))
  have hidx : idx1 = idx2 := congrArg Fin.val hfin
  subst hidx
  have heq : e1 = e2 := Option.some.inj (h1.symm.trans h2)
  exact ⟨rfl, hk1.symm.trans ((congrArg Lam.CtorInfo.key heq).trans hk2)⟩

omit [Field F] in
private theorem selectArm_obj_bind1_ne_w {world : World F} {h : Heap F}
    {cn1 cn2 nm : String} {w1 : SourceValue F}
    {body : Aiur.Generic.Expr F} {rest : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    (hne : cn1 ≠ cn2) :
    SourceSemantics.selectArm world [] h (.construct objQName cn1 [w1])
      ((.construct (.named objQName []) cn2 [.bind nm], body) :: rest) =
    SourceSemantics.selectArm world [] h (.construct objQName cn1 [w1]) rest := by
  have hbne : (cn1 != cn2) = true := bne_iff_ne.mpr hne
  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName,
    Ty.toCore, hbne]

omit [Field F] in
private theorem selectArm_nil_ne_some_w {world : World F} {h : Heap F} {w : SourceValue F}
    {r : Environment F Nat × Aiur.Generic.Expr F} :
    SourceSemantics.selectArm world [] h w [] ≠ .ok (some r) := by
  simp [SourceSemantics.selectArm]

omit [Field F] [DecidableEq F] in
private theorem repOf_eq_data_valid_w {P : Program} {cert : ShapeCert} {feat : Features}
    {sh : Shape} {d : Nat} (h : repOf P cert feat sh = .data d) :
    validData P cert d = true := by
  cases sh with
  | data d' =>
    simp only [repOf] at h
    by_cases hv : validData P cert d' = true
    · simp only [hv, ↓reduceIte, Rep.data.injEq] at h; subst h; exact hv
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | natLt _ =>
    simp only [repOf] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  | word w => cases w <;> (simp only [repOf] at h; cases h)
  | «enum» _ => simp only [repOf] at h; split at h <;> cases h
  | irr | any | nat | «fn» _ _ | inter _ _ | arr _ _ => simp only [repOf] at h; cases h

omit [DecidableEq F] in
/-- Helper: extracting the low 32-bit `UInt32` word from the first 4 bytes of a `UInt64` value. -/
private theorem isU32Word_low4_of_u64 {n : Nat} {w0 : SourceValue F}
    (hw : isU64Val n w0) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : Nat,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧
      n = U64.pack b0 b1 b2 b3 b4 b5 b6 b7 ∧
      w0 = .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
                   .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)] ∧
      isU32Word (n % U32.base) (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hn, hwEq⟩ := hw
  have hlo : U32.pack b0 b1 b2 b3 < U32.base := by unfold U32.pack U32.base; omega
  have hsplit : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 =
      U32.pack b0 b1 b2 b3 + U32.base * U32.pack b4 b5 b6 b7 := by
    unfold U64.pack U32.pack U32.base; omega
  have hmod : n % U32.base = U32.pack b0 b1 b2 b3 := by
    rw [hn, hsplit, Nat.mul_comm U32.base, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
  refine ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hn, hwEq, ?_⟩
  rw [hmod]
  exact ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩

/-- Helper: inverting `EvalExprN` on `u32ToFieldE e = UInt32::compact_field (UInt32::compact e)`. -/
private theorem eval_u32ToFieldE_word {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {world : World F} {dDepth : Nat} {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F} {Q : Fir.Val → Prop} {e : Lower.Expr}
    (lib : U32LibraryContracts world)
    (ev : EvalExprN world dDepth [] locals
      (qualifyExprF F (callE "UInt32::compact_field" [callE "UInt32::compact" [e]])) h r h')
    (he : ∀ w0 hm, Heap.Extends hm h' → EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ BTVR P cert plan fast hm (.base .w32) v w0 ∧ Heap.Extends h hm) :
    ∃ n, Q (.lit (.nat n)) ∧ n < U32.base ∧ r = .field (n : F) ∧ Heap.Extends h h' := by
  simp only [callE, qualifyExprF, qualifyExpr,
    show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
    show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨_, vc, h1, _, evC, calCf⟩ := evalExprN_call1_inv ev
  obtain ⟨_, vw, h0, _, evW, calC⟩ := evalExprN_call1_inv evC
  obtain ⟨v, hvQ, hbtvr, ext⟩ := he vw h0 (calC.toEvalFn.heap_extends.trans calCf.toEvalFn.heap_extends) evW
  obtain ⟨n, hwu, rfl⟩ := BTVR_w32_inv hbtvr
  have hn : n < U32.base := TypedBackward.WordSupport.isU32Word_lt hwu
  obtain ⟨rfl, h1Eq⟩ := lib.compact n vw h0 vc h1 hwu calC.toEvalFn
  subst h1Eq
  obtain ⟨rfl, h'Eq⟩ := lib.compact_field _ h1 r h' calCf.toEvalFn
  subst h'Eq
  exact ⟨n, hvQ, hn, rfl, ext⟩

/-- Word-capable mutually recursive backward simulation of `bigDataToObjFn` (`coerce_d<d>_to_obj`)
and `bigObjToDataFn` (`coerce_obj_to_d<d>`) for ALL 10 `BigRep` data field types (including
`.base .w32` and `.base .w64`, for both `hasBN = true` and `hasBN = false`!). -/
theorem eval_bigDataCoerce_word_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true)
    (hwf : cert.WF)
    (hdemDC : lp.demand.needDataCoerce = true)
    (hdemU32Of : (bigFast P cert).datasHasW32 = true → lp.demand.needU32OfField = true) :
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
  have hfok : fastRepEnvWordOk P cert feat fast = true := bigWordCoreProgram_fastOk hbw
  have hw32Ok : w32TierOk P cert = true := bigWordCoreProgram_w32TierOk hbw
  have hnd := ps.namesNd
  have hdn := fastRepEnvWordOk_dataCtorsNodup hfok
  have kp : KernelPrimContracts world := ww.lw.kprim ps.planNe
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
    have hFieldToObj : ∀ (fr : BigRep) (raw : Lower.Expr) (loc : Environment F Nat)
        (h0 h1 : Heap F) (wObj : SourceValue F) (v : Fir.Val),
        (fr = .bigNat → ps.stFinal.needBigNat = true) →
        (fr = .base .w32 → lp.tier = .u32 ∨ lp.tier = .u64) →
        (fr = .base .w64 → lp.tier = .u64) →
        (∀ d', fr = .base (.data d') → fast.validDataArr.getD d' false = true) →
        EvalExprN world dDepth [] loc (qualifyExprF F (bigDataToObjFieldExpr cx ps.stFinal.needBigNat fr raw)) h0 wObj h1 →
        (∀ w0 hm, EvalExprN world dDepth [] loc (qualifyExprF F raw) h0 w0 hm →
          BTVR P cert plan fast hm fr v w0 ∧ Heap.Extends h0 hm) →
        BTVR P cert plan fast h1 (.base .obj) v wObj ∧ Heap.Extends h0 h1 := by
      intro fr raw loc h0 h1 wObj v hbnOf hw32T hw64T hvData ev hraw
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
          (ps.hasKlimbsSingleToObj ww.lw (Or.inr ⟨hdemDC, hbig⟩))
          (ps.hasKlimbsToObj ww.lw (Or.inr ⟨hdemDC, hbig⟩)) hp cal.toEvalFn
        exact ⟨.obj hbvr, ext1⟩
      | base r =>
        cases r with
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
        | w32 =>
          simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, natE, mk,
            qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
          have hqObj : qualifyName objName = objQName := rfl
          rw [hqObj] at ev
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
          cases hargs with | cons evU32 htl =>
          cases htl
          obtain ⟨n, rfl, hn, rfl, ext1⟩ := eval_u32ToFieldE_word (ww.u32Lib (hw32T rfl)) evU32
            (fun w0 hm _ ev0 => let ⟨hb, ex⟩ := hraw w0 hm ev0; ⟨v, rfl, hb, ex⟩)
          exact ⟨.obj (.nat (Nat.lt_trans hn (by decide))), ext1⟩
        | w64 =>
          cases hbn : ps.stFinal.needBigNat with
          | true =>
            simp only [bigDataToObjFieldExpr, hbn, ↓reduceIte, callE, qualifyExprF, qualifyExpr,
              Aiur.Generic.Expr.map, List.map] at ev
            have hqU64O : qualifyName "u64_to_obj" = qualified "u64_to_obj" := rfl
            rw [hqU64O] at ev
            obtain ⟨_, vw, hm, _, evRaw, cal⟩ := evalExprN_call1_inv ev
            obtain ⟨hb, ext1⟩ := hraw vw hm evRaw
            obtain ⟨ext2, hbObj⟩ := eval_u64ToObj_btvr fc kp
              (hasU64ToObj_big ww.lw ps (Or.inr ⟨hdemDC, hbn⟩)) hb cal.toEvalFn
            exact ⟨hbObj, ext1.trans ext2⟩
          | false =>
            simp only [bigDataToObjFieldExpr, hbn, Bool.false_eq_true, ↓reduceIte,
              TypedLower.dataToObjFieldExpr, natE, mk, callE, qualifyExprF, qualifyExpr,
              show qualifyName "UInt64::to_field" = "UInt64::to_field" from rfl,
              Aiur.Generic.Expr.map, List.map] at ev
            have hqObj : qualifyName objName = objQName := rfl
            rw [hqObj] at ev
            obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
            cases hargs with | cons evTf htl =>
            cases htl
            obtain ⟨_, vw, hm, _, evRaw, cal⟩ := evalExprN_call1_inv evTf
            obtain ⟨hb, ext1⟩ := hraw vw hm evRaw
            obtain ⟨n, hwu, rfl⟩ := BTVR_w64_inv hb
            obtain ⟨hn, rfl, rfl⟩ := (ww.lw.u64 (hw64T rfl)).to_field n vw hm _ h1 hwu cal.toEvalFn
            exact ⟨.obj (.nat hn), ext1⟩
        | «enum» ind =>
          simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr, matchE,
            qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
          obtain ⟨ks, c, idx, entry, hE, _, hget, hkey, har, rfl, rfl⟩ := BTVR_enum_inv hb
          have hselArm : ∀ (l : List CtorKey) (bs0 : Environment F Nat) (b0 : Aiur.Generic.Expr F),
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
            | nil => intro _ _ hs; cases hs
            | cons k kt ihl =>
              intro bs0 b0 hs
              simp only [List.filterMap_cons] at hs
              cases hce : cx.base.ctorEntry? k with
              | none => simp only [hce, Option.map_none] at hs; exact ihl bs0 b0 hs
              | some ie =>
                rcases ie with ⟨idx', entry'⟩
                simp only [hce, Option.map_some, List.map_cons] at hs
                have hqE : qualifyName (enumName ind) = enumQName ind := TypedBackward.qualifyName_enumName ind
                simp only [SourceSemantics.selectArm, qualifyPat, qualifyTy, hqE,
                  Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName,
                  Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte,
                  List.length_nil, bne_self_eq_false, Bool.false_or, Bool.or_false,
                  bind, Except.bind, pure, Except.pure] at hs
                by_cases hcn : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = true
                · simp only [hcn, ↓reduceIte] at hs; exact ihl bs0 b0 hs
                · have hcnf : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = false :=
                    Bool.eq_false_iff.mpr hcn
                  rw [hcnf] at hs
                  simp [matchListWith] at hs
                  obtain ⟨_, rfl⟩ := hs
                  have hnmEq : ctorNameOf idx c.key = ctorNameOf idx' entry'.key := bne_eq_false_iff_eq.mp hcnf
                  obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
                  obtain ⟨_, hkeq⟩ := objCtorNames_idx_inj_w_w hnd hget hget' hkey rfl hnmEq
                  exact ⟨idx', entry', hget', hkeq.symm, hnmEq.symm, rfl⟩
          have hgetD : (cx.base.cert.enum? ind).getD [] = ks := by simp [cx, hE]
          rw [hgetD] at hsel
          obtain ⟨idx', entry', _, _, hnmEq, rfl⟩ := hselArm ks bs body hsel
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
          have hqD : qualifyName (dataToObjFnName d') = qualified (dataToObjFnName d') :=
            TypedGadgets.qualifyName_dataToObjFnName d'
          rw [hqD] at ev
          obtain ⟨dSub, w0, hm, hdSub, evRaw, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
          obtain ⟨hbObj, ext2⟩ := (ih dSub hdSub).1 d' w0 wObj hm h1 v (hvData d' rfl) hb cal
          exact ⟨hbObj, ext1.trans ext2⟩
        | obj =>
          simp only [bigDataToObjFieldExpr, TypedLower.dataToObjFieldExpr] at ev
          exact hraw wObj h1 ev
    have hFieldToData : ∀ (fr : BigRep) (raw : Lower.Expr) (loc : Environment F Nat)
        (h0 h1 : Heap F) (wOut : SourceValue F) (v : Fir.Val),
        (fr = .bigNat → ps.stFinal.needBigNat = true) →
        (fr = .base .w32 → (lp.tier = .u32 ∨ lp.tier = .u64) ∧ lp.demand.needU32OfField = true) →
        (fr = .base .w64 → lp.tier = .u64) →
        (∀ d', fr = .base (.data d') → fast.validDataArr.getD d' false = true) →
        (∀ r, fr = .base r → CoerceTargetOk P cert feat r v) →
        EvalExprN world dDepth [] loc (qualifyExprF F (bigObjToDataFieldExpr cx ps.stFinal.needBigNat fr raw)) h0 wOut h1 →
        (∀ w0 hm, EvalExprN world dDepth [] loc (qualifyExprF F raw) h0 w0 hm →
          BTVR P cert plan fast hm (.base .obj) v w0 ∧ Heap.Extends h0 hm) →
        BTVR P cert plan fast h1 fr v wOut ∧ Heap.Extends h0 h1 := by
      intro fr raw loc h0 h1 wOut v hbnOf hw32T hw64T hvData htok ev hraw
      cases fr with
      | bigNat =>
        simp only [bigObjToDataFieldExpr, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
        have hqO2K : qualifyName "obj_to_klimbs" = qualified "obj_to_klimbs" := rfl
        rw [hqO2K] at ev
        obtain ⟨_, w0, hm, _, evRaw, cal⟩ := evalExprN_call1_inv ev
        obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
        have hbig : ps.stFinal.needBigNat = true := hbnOf rfl
        obtain ⟨n, rfl, ext2, hlimbs⟩ := eval_objToKlimbs fc kp
          (ps.hasObjToKlimbs ww.lw (Or.inr ⟨hdemDC, hbig⟩)) (BTVR_obj_inv hb) cal.toEvalFn
        exact ⟨.bigNat hlimbs, ext1.trans ext2⟩
      | base r =>
        have htokR : CoerceTargetOk P cert feat r v := htok r rfl
        cases r with
        | irr =>
          simp only [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr, matchE, pC,
            qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
            Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
          have hvr := BTVR_obj_inv hb
          have hqObj : qualifyName objName = objQName := rfl
          have hcn := constructorName_objQName_w
          rw [hqObj] at hsel
          cases hvr with
          | erased =>
            simp [SourceSemantics.selectArm, matchPattern_obj_nil_w] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv_w evB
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
              (ps.hasObjToField ww.lw (Or.inr ⟨hdemDC, hbn⟩)) (BTVR_obj_inv hb) cal.toEvalFn
            exact ⟨.nat (htokR.nat_bound hn), ext1.trans ext2⟩
          | false =>
            simp only [bigObjToDataFieldExpr, BigRep.toBaseRep, hbn, Bool.false_eq_true, ↓reduceIte,
              TypedLower.objToDataFieldExpr, matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyTy, objTy, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
            obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
            have hvr := BTVR_obj_inv hb
            have hqObj : qualifyName objName = objQName := rfl
            have hcn := constructorName_objQName_w
            rw [hqObj] at hsel
            cases hvr with
            | @nat n hn =>
              simp [SourceSemantics.selectArm, matchPattern_obj_bind1_w] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
              simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨_, rfl⟩ := hl
              exact ⟨.nat (htokR.nat_bound hn), ext1⟩
            | erased => simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
            | natBig _ | str _ =>
              rw [selectArm_obj_bind1_ne_w (by decide)] at hsel
              exact False.elim (selectArm_nil_ne_some_w hsel)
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
              (ps.hasObjToField ww.lw (Or.inr ⟨hdemDC, hbn⟩)) (BTVR_obj_inv hb) cal.toEvalFn
            exact ⟨.w8 htokR.w8_bound, ext1.trans ext2⟩
          | false =>
            simp only [bigObjToDataFieldExpr, BigRep.toBaseRep, hbn, Bool.false_eq_true, ↓reduceIte,
              TypedLower.objToDataFieldExpr, matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyTy, objTy, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
            obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
            have hvr := BTVR_obj_inv hb
            have hqObj : qualifyName objName = objQName := rfl
            have hcn := constructorName_objQName_w
            rw [hqObj] at hsel
            cases hvr with
            | @nat n _ =>
              simp [SourceSemantics.selectArm, matchPattern_obj_bind1_w] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
              simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨_, rfl⟩ := hl
              exact ⟨.w8 htokR.w8_bound, ext1⟩
            | erased => simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
            | natBig _ | str _ =>
              rw [selectArm_obj_bind1_ne_w (by decide)] at hsel
              exact False.elim (selectArm_nil_ne_some_w hsel)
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
              (ps.hasObjToField ww.lw (Or.inr ⟨hdemDC, hbn⟩)) (BTVR_obj_inv hb) cal.toEvalFn
            exact ⟨.w16 htokR.w16_bound, ext1.trans ext2⟩
          | false =>
            simp only [bigObjToDataFieldExpr, BigRep.toBaseRep, hbn, Bool.false_eq_true, ↓reduceIte,
              TypedLower.objToDataFieldExpr, matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyTy, objTy, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
            obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
            have hvr := BTVR_obj_inv hb
            have hqObj : qualifyName objName = objQName := rfl
            have hcn := constructorName_objQName_w
            rw [hqObj] at hsel
            cases hvr with
            | @nat n _ =>
              simp [SourceSemantics.selectArm, matchPattern_obj_bind1_w] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
              simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨_, rfl⟩ := hl
              exact ⟨.w16 htokR.w16_bound, ext1⟩
            | erased => simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
            | natBig _ | str _ =>
              rw [selectArm_obj_bind1_ne_w (by decide)] at hsel
              exact False.elim (selectArm_nil_ne_some_w hsel)
            | @ctor c idx _ _ _ _ _ _ _ =>
              have hne := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx c.key)
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn, hne] at hsel
        | w32 =>
          obtain ⟨ht32, hdU32⟩ := hw32T rfl
          cases hbn : ps.stFinal.needBigNat with
          | true =>
            simp only [bigObjToDataFieldExpr, hbn, ↓reduceIte, callE, qualifyExprF, qualifyExpr,
              Aiur.Generic.Expr.map, List.map] at ev
            have hqO2U : qualifyName "obj_to_u32" = qualified "obj_to_u32" := rfl
            rw [hqO2U] at ev
            obtain ⟨_, w0, hm, _, evRaw, cal⟩ := evalExprN_call1_inv ev
            obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
            obtain ⟨ext2, hb32⟩ := eval_objToU32_btvr fc
              (TypedBackward.WordSupport.u32Contracts_of_lib (ww.u32Lib ht32)) kp
              (hasU32OfField_big ww.lw ps hdU32)
              (hasObjToU32_big ww.lw ps (Or.inr ⟨hdemDC, hbn, hdU32⟩))
              hb (fun _ hv => by subst hv; exact TypedBackward.WordSupport.coerceTargetOk_toWord htokR) cal.toEvalFn
            exact ⟨hb32, ext1.trans ext2⟩
          | false =>
            simp only [bigObjToDataFieldExpr, hbn, Bool.false_eq_true, ↓reduceIte,
              TypedLower.objToDataFieldExpr, matchE, pN, vE, callE, qualifyExprF, qualifyExpr,
              qualifyPat, qualifyTy, objTy, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
            obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
            have hvr := BTVR_obj_inv hb
            have hqObj : qualifyName objName = objQName := rfl
            have hcn := constructorName_objQName_w
            rw [hqObj] at hsel
            cases hvr with
            | @nat n hn =>
              simp [SourceSemantics.selectArm, matchPattern_obj_bind1_w] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨_, v1, h2, _, evV, calU⟩ := evalExprN_call1_inv evB
              obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
              simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨_, rfl⟩ := hl
              obtain ⟨rfl, hwu⟩ := TypedGadgets.eval_u32_of_field fc
                (TypedBackward.WordSupport.u32Contracts_of_lib (ww.u32Lib ht32))
                (hasU32OfField_big ww.lw ps hdU32) hn calU.toEvalFn
              have hn32 : n < U32.base := TypedBackward.WordSupport.coerceTargetOk_toWord htokR
              rw [Nat.mod_eq_of_lt hn32] at hwu
              exact ⟨.w32 hwu, ext1⟩
            | erased => simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
            | natBig _ | str _ =>
              rw [selectArm_obj_bind1_ne_w (by decide)] at hsel
              exact False.elim (selectArm_nil_ne_some_w hsel)
            | @ctor c idx _ _ _ _ _ _ _ =>
              have hne := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx c.key)
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn, hne] at hsel
        | w64 =>
          cases hbn : ps.stFinal.needBigNat with
          | true =>
            simp only [bigObjToDataFieldExpr, hbn, ↓reduceIte, callE, qualifyExprF, qualifyExpr,
              Aiur.Generic.Expr.map, List.map] at ev
            have hqO2U : qualifyName "obj_to_u64" = qualified "obj_to_u64" := rfl
            rw [hqO2U] at ev
            obtain ⟨_, w0, hm, _, evRaw, cal⟩ := evalExprN_call1_inv ev
            obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
            obtain ⟨ext2, hb64⟩ := eval_objToU64_btvr fc kp
              (hasObjToU64_big ww.lw ps (Or.inr ⟨hdemDC, hbn⟩)) hb cal.toEvalFn
            exact ⟨hb64, ext1.trans ext2⟩
          | false =>
            simp only [bigObjToDataFieldExpr, hbn, Bool.false_eq_true, ↓reduceIte,
              TypedLower.objToDataFieldExpr, matchE, pN, vE, callE, qualifyExprF, qualifyExpr,
              qualifyPat, qualifyTy, objTy, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
            obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
            have hvr := BTVR_obj_inv hb
            have hqObj : qualifyName objName = objQName := rfl
            have hcn := constructorName_objQName_w
            rw [hqObj] at hsel
            cases hvr with
            | @nat n hn =>
              simp [SourceSemantics.selectArm, matchPattern_obj_bind1_w] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨_, v1, h2, _, evV, calU⟩ := evalExprN_call1_inv evB
              obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
              simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨_, rfl⟩ := hl
              obtain ⟨m, hmLim, hfeq, hwu, rfl⟩ := (ww.lw.u64 (hw64T rfl)).from_field _ _ wOut h1 calU.toEvalFn
              have hnm : n = m := fc.toFieldCompatible.natCast_inj56 hn hmLim (Aiur.Value.field.inj hfeq)
              subst hnm
              exact ⟨.w64 hwu, ext1⟩
            | erased => simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
            | natBig _ | str _ =>
              rw [selectArm_obj_bind1_ne_w (by decide)] at hsel
              exact False.elim (selectArm_nil_ne_some_w hsel)
            | @ctor c idx _ _ _ _ _ _ _ =>
              have hne := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx c.key)
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn, hne] at hsel
        | «enum» ind =>
          simp only [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr, matchE,
            qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨w0, hm, bs, body, evRaw, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
          have hvr := BTVR_obj_inv hb
          obtain ⟨ks, c0, hE, _, rfl⟩ := htokR.enum_inv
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
          obtain ⟨c1, fs1, hvEq, hc1Key, hflen1, _⟩ := BVR_ctor_inv hnd hget' hvr
          obtain ⟨rfl, rfl⟩ := Fir.Val.ctor.inj hvEq
          have har0 : entry'.arity = 0 := by simpa using hflen1.symm
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evB
          have hqE : qualifyName (enumName ind) = enumQName ind := TypedBackward.qualifyName_enumName ind
          rw [hqE] at evB
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
          cases hargs
          rw [← hc1Key]
          exact ⟨.enumVal hE (hc1Key.symm ▸ hkey'.symm ▸ hkMem) hget' hc1Key.symm har0, ext1⟩
        | data d' =>
          simp only [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr, callE,
            qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
          have hqD : qualifyName (objToDataFnName d') = qualified (objToDataFnName d') :=
            TypedGadgets.qualifyName_objToDataFnName d'
          rw [hqD] at ev
          obtain ⟨dSub, w0, hm, hdSub, evRaw, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨hb, ext1⟩ := hraw w0 hm evRaw
          obtain ⟨hbData, ext2⟩ := (ih dSub hdSub).2 d' w0 wOut hm h1 v (hvData d' rfl) hb htokR cal
          exact ⟨hbData, ext1.trans ext2⟩
        | obj =>
          simp only [bigObjToDataFieldExpr, TypedLower.objToDataFieldExpr] at ev
          exact hraw wOut h1 ev
    have hFieldProps : ∀ {d ci fi : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape},
        cert.data? d = some D → fast.validDataArr.getD d false = true →
        D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
        (cx.dataFieldRep d ci fi sh = .bigNat → ps.stFinal.needBigNat = true) ∧
        (cx.dataFieldRep d ci fi sh = .base .w32 → (lp.tier = .u32 ∨ lp.tier = .u64) ∧ lp.demand.needU32OfField = true) ∧
        (cx.dataFieldRep d ci fi sh = .base .w64 → lp.tier = .u64) ∧
        (∀ d', cx.dataFieldRep d ci fi sh = .base (.data d') → fast.validDataArr.getD d' false = true) ∧
        (∀ r, cx.dataFieldRep d ci fi sh = .base r → r = repOf P cert feat sh) := by
      intro d ci fi D k fl sh hD hv hc hsh
      have hctMem : (k, fl) ∈ D.ctors := List.mem_of_getElem? hc
      have hshMem : sh ∈ fl := List.mem_of_getElem? hsh
      have hrepEq : fast.repOf sh = repOf P cert feat sh := (fastRepEnvWordOk_dataField hfok hD hctMem).2 sh hshMem
      have hfrBase : ∀ r, cx.dataFieldRep d ci fi sh = .base r → r = repOf P cert feat sh := by
        intro r hr
        unfold BigCx.dataFieldRep at hr; rw [hrepEq] at hr
        cases hrr : repOf P cert feat sh with
        | nat b =>
          rw [hrr] at hr
          by_cases hbf : plan.isBigDataField d ci fi = true <;> simp [cx, hbf] at hr
          exact hr.symm
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
          rw [hrr] at hr; simp only [BigRep.base.injEq] at hr; exact hr.symm
      refine ⟨fun hbig => needBigNat_of_bigDataField_word ps hD hv hc hsh hbig, ?_, ?_, ?_, hfrBase⟩
      · intro hw32
        have hrep32 : repOf P cert feat sh = .w32 := (hfrBase .w32 hw32).symm
        have hvd : validData P cert d = true := by rw [← fastRepEnvWordOk_validData hfok d]; exact hv
        have huses : programUsesW32Any P cert = true :=
          TypedBackward.programUsesW32Any_of_validData_field hD hvd hctMem hshMem hrep32
        have hdh : fast.datasHasW32 = true :=
          fastRepEnvWordOk_datasHasW32 hfok hD hvd hctMem hshMem hrep32
        exact ⟨tier_u32_or_u64_of_w32TierOk_big ps hw32Ok huses, hdemU32Of hdh⟩
      · intro hw64
        exact tier_eq_u64_of_needU64Bitwise_big ps
          (needU64Bitwise_of_bigValidData_w64 ww.lw.lowered ps.planNe hD hv hc hsh hw64)
      · intro d' hd'
        have hrepD := hfrBase (.data d') hd'
        rw [fastRepEnvWordOk_validData hfok d']
        exact repOf_eq_data_valid_w hrepD.symm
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
          ⟨hnp, ci, D, c, fl, idx, entry, fs, ws, hD, hciGet, hget, hkey, hflen, hflLen, hfields, hv', hw⟩ |
          ⟨hp, addr, wNode, hw, hat, ci, D, c, fl, idx, entry, fs, ws, hD, hciGet, hget, hkey, hflen, hflLen, hfields, hv', hwNode⟩
        · exact ⟨D, ci, c, fl, fs, idx, entry, ws, hD, hciGet, hget, hkey, hflen, hflLen, hfields, Or.inl ⟨hnp, hw⟩, hv'⟩
        · exact ⟨D, ci, c, fl, fs, idx, entry, ws, hD, hciGet, hget, hkey, hflen, hflLen, hfields, Or.inr ⟨hp, addr, hw, hwNode ▸ hat⟩, hv'⟩
      obtain ⟨_, evBody⟩ := evalFnN_plain_inv (ps.hasBigDataToObj ww.lw hdemDC hD hv)
        (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_bigDataToObjFn_w cx ps.stFinal.needBigNat d D) evFn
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
            have hqD : qualifyName (dataName d) = dataQName d := TypedBackward.qualifyName_dataName d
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
              rw [TypedBackward.matchListWith_attach_eq_t, TypedBackward.matchListWith_binds fvs ws hlenEq.symm] at hs
              simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              have hci'Get : D.ctors[ci']? = some (k, fl') := hsub ((k, fl'), ci') List.mem_cons_self
              have hceStd : ctorEntry? P k = some (idx', entry') := by
                rw [← (fastRepEnvWordOk_dataField hfok hD (List.mem_of_getElem? hci'Get)).1]; exact hce
              obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hceStd
              obtain ⟨rfl, hcEqKey⟩ := objCtorNames_idx_inj_w_w hnd hget hget' hkey rfl hnmEq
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
          have hdrop' : fl.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
          obtain ⟨hbnSh, hw32Sh, hw64Sh, hvDataSh, _⟩ := hFieldProps hD hv hciGet hfiGet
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
                    hFieldToObj (cx.dataFieldRep d ci fi sh) _ loc' hA hPre wObj v1
                      hbnSh (fun h32 => (hw32Sh h32).1) hw64Sh hvDataSh evObj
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
                    hFieldToObj (cx.dataFieldRep d ci fi sh) _ loc' hA hPre wObj v1
                      hbnSh (fun h32 => (hw32Sh h32).1) hw64Sh hvDataSh evObj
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
      obtain ⟨hvrs, ext2⟩ := hfieldEv fl 0 fvars fs ws _ h h' psOut (by simp) hfields hcapWs hargsEv'
      exact ⟨.obj (.ctor hget hkey hflen hvrs), ext2⟩
    · -- Part 2: `coerce_obj_to_d<d>` (`bigObjToDataFn`)
      intro d w r h h' v hv hbtvr htok evFn
      have hvr := BTVR_obj_inv hbtvr
      obtain ⟨D, c', fl', fs', hD, hmemD', hvalsOk', hvEq⟩ := htok.data_inv
      obtain ⟨_, evBody⟩ := evalFnN_plain_inv (ps.hasBigObjToData ww.lw hdemDC hD hv)
        (by rw [Lower.isPlainExpr_qualifyExprF]; exact isPlainExpr_bigObjToDataFn_w cx ps.stFinal.needBigNat d D) evFn
      simp only [List.zip_cons_cons, List.zip_nil_right] at evBody
      simp only [bigObjToDataFn, matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evBody
      obtain ⟨w0, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv evBody
      obtain ⟨hlx, hhm⟩ := evalExprN_var_inv evX
      subst hm
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
      obtain ⟨_, hw0⟩ := hlx
      subst w0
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
                rw [TypedBackward.matchListWith_attach_eq_t, TypedBackward.matchListWith_binds fvs psIn hlenEq.symm] at hs
                simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                have hci0Get : D.ctors[ci0]? = some (k, fl0) := hsub ((k, fl0), ci0) List.mem_cons_self
                have hceStd : ctorEntry? P k = some (idx', entry') := by
                  rw [← (fastRepEnvWordOk_dataField hfok hD (List.mem_of_getElem? hci0Get)).1]; exact hce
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
      have hqD : qualifyName (dataName d) = dataQName d := TypedBackward.qualifyName_dataName d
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
          have hdrop' : fl.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
          obtain ⟨hbnSh, hw32Sh, hw64Sh, hvDataSh, hfrBase⟩ := hFieldProps hD hv hciGet hfiGet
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
                intro r' hr'; rw [hfrBase r' hr']; exact CoerceTargetOk.of_valOk hv1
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
                    hbnSh hw32Sh hw64Sh hvDataSh htok1 ev1 hloadCb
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
                    hbnSh hw32Sh hw64Sh hvDataSh htok1 evTy hloadCb
                have extSt : Heap.Extends hA (hPre ++ [wTyped]) :=
                  ext1'.trans (Heap.Extends.append_right hPre [wTyped])
                obtain ⟨hdfRest, extRest⟩ :=
                  ihf (fi + 1) fvt vsRest psRest loc' (hPre ++ [wTyped]) hB wsRest
                    hdrop' (hvrsRest.extend extSt) hvRest hcapRest evRest
                have hatAddr : hB[hPre.length]? = some wTyped := extRest.getElem?_eq (by simp)
                exact ⟨.consPtr hp hatAddr
                  (hbtvr1.extend ((Heap.Extends.append_right hPre [wTyped]).trans extRest)) hdfRest,
                  extSt.trans extRest⟩
      obtain ⟨hdf, ext2⟩ := hfieldEv fl 0 fvars fs psIn _ h hPre wsOut (by simp) hvrs hvalsOk' hcapPs hargsEv'
      have hflLen : fl.length = entry.arity := by have := hvrs.length_eq; omega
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

/-! ### Full 9×9 Base `TypedLower.coerceE` over `BTVR` (All Word/Nat/Enum/Irr/Obj Pairs) -/

private theorem tBind_step_inv {α β : Type} {m : TLowerM α} {f : α → TLowerM β}
    {st st' : TState} {b : β} (h : (m >>= f) st = .ok (b, st')) :
    ∃ a sm, m st = .ok (a, sm) ∧ f a sm = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases hm : m st with
  | error _ => simp [hm] at h
  | ok r => rcases r with ⟨a, sm⟩; simp only [hm] at h; exact ⟨a, sm, rfl, h⟩

private theorem tLift_err_false {α : Type} {fL : Except String α → TLowerM α} {msg : String}
    {st st' : TState} {a : α} (h : fL (throw msg) st = .ok (a, st'))
    (hfL : ∀ x s, fL x s = match x with | .ok v => .ok (v, s) | .error e => .error e) : False := by
  rw [hfL] at h; cases h

private theorem tMark_inv {fM : (Demand → Demand) → TLowerM Unit} {u : Demand → Demand}
    {st st' : TState} {x : Unit} (h : fM u st = .ok (x, st'))
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) :
    st' = { st with demand := u st.demand } := by
  rw [hfM] at h; exact (Prod.mk.inj (Except.ok.inj h)).2.symm

private theorem tFreshLocal_inv {fF : TLowerM String} {st st' : TState} {nm : String}
    (h : fF st = .ok (nm, st'))
    (hfF : ∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) :
    st' = { st with nextLocal := st.nextLocal + 1 } := by
  rw [hfF] at h; exact (Prod.mk.inj (Except.ok.inj h)).2.symm

/-- Backward simulation of `TypedLower.coerceE` over `BTVR` for every `(r1, r2)` pair that
`BigNatLower.coerceBigE` delegates to `liftBase (TypedLower.coerceE cx.base r1 r2 e)`
(i.e. all pairs except `.obj → .nat/.w8/.w16/.w32/.w64/.data`, `.w64 → .obj`, `.data → .obj`). -/
theorem eval_coerceE_base_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {fromR toR : Rep} {e : Lower.Expr} {st st' : TState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Fir.Val → Prop}
    (hNotBigSpecial :
      (fromR = .obj → toR = .irr ∨ (∃ ind, toR = .enum ind) ∨ toR = .obj) ∧
      (fromR = .w64 → toR ≠ .obj) ∧
      (∀ d, fromR ≠ .data d ∨ toR ≠ .obj))
    (hu32Tier : (fromR = .w32 ∨ toR = .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (hco : TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } fromR toR e st = .ok (res, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, Heap.Extends hm h' → EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) hm (.base fromR) v w0 ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Q v → CoerceTargetOk P cert (scanFeatures P) toR v) :
    ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) h' (.base toR) v r ∧ Heap.Extends h h' := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : TCx := { P, cert, feat, sched }
  have hnd := ps.namesNd
  unfold TypedLower.coerceE at hco
  by_cases hEq : (fromR == toR) = true
  · simp only [hEq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl⟩ := hco
    have hfrEq : fromR = toR := beq_iff_eq.mp hEq
    subst hfrEq
    exact he r h' (Heap.Extends.refl _) ev
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hco
    have hToU32 : ∀ (b1 : Rep) (hb : b1 = .nat 0 ∨ (∃ b, b1 = .nat b) ∨ b1 = .w8 ∨ b1 = .w16),
        fromR = b1 → toR = .w32 →
        (do let _ ← TypedLower.coerceE cx b1 .w32 e; pure ()) st = .ok ((), st') → True := fun _ _ _ _ _ => trivial
    clear hToU32
    -- Shared helper for `u32_of_field` from field-nat reps (`.nat _`, `.w8`, `.w16`)
    have hFieldToU32 : fromR.isFieldNat = true → toR = .w32 →
        (∃ s1 : TState, st' = { s1 with demand := { st.demand with needU32OfField := true } }) →
        res = callE "u32_of_field" [e] →
        ∃ v, Q v ∧ BTVR P cert plan fast h' (.base .w32) v r ∧ Heap.Extends h h' := by
      intro hfn hto ⟨s1, hst'⟩ hres
      subst hto; subst hres
      have hdu32 : lp.demand.needU32OfField = true := by
        apply hdem.needU32OfField; rw [hst']
      have ht32 := hu32Tier (Or.inr rfl)
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl,
        Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
      obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
      obtain ⟨n, _, hn, rfl, rfl⟩ := hb.fieldNat_inv (by simpa [BigRep.isFieldNat] using hfn)
      obtain ⟨rfl, hwu⟩ := TypedGadgets.eval_u32_of_field fc
        (TypedBackward.WordSupport.u32Contracts_of_lib (ww.u32Lib ht32))
        (hasU32OfField_big ww.lw ps hdu32) hn cal.toEvalFn
      have hn32 : n < U32.base := TypedBackward.WordSupport.coerceTargetOk_toWord (hTarget _ hvQ)
      rw [Nat.mod_eq_of_lt hn32] at hwu
      exact ⟨.lit (.nat n), hvQ, .w32 hwu, ext1⟩
    -- Shared helper for `UInt64::from_field` from field-nat reps (`.nat _`, `.w8`, `.w16`)
    have hFieldToU64 : fromR.isFieldNat = true → toR = .w64 →
        st'.demand.needU64Bitwise = true →
        res = callE "UInt64::from_field" [e] →
        ∃ v, Q v ∧ BTVR P cert plan fast h' (.base .w64) v r ∧ Heap.Extends h h' := by
      intro hfn hto hd64 hres
      subst hto; subst hres
      have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps (hdem.needU64Bitwise hd64)
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
        Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
      obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
      obtain ⟨n, _, hn, rfl, rfl⟩ := hb.fieldNat_inv (by simpa [BigRep.isFieldNat] using hfn)
      obtain ⟨m, hmLim, hfeq, hwu, rfl⟩ := (ww.lw.u64 hu64).from_field _ hm r h' cal.toEvalFn
      have hnm : n = m := fc.toFieldCompatible.natCast_inj56 hn hmLim (Aiur.Value.field.inj hfeq)
      subst hnm
      exact ⟨.lit (.nat n), hvQ, .w64 hwu, ext1⟩
    -- Shared helper for `natE e` from field-nat reps (`.nat _`, `.w8`, `.w16`)
    have hFieldToObj : fromR.isFieldNat = true → toR = .obj → res = natE e →
        ∃ v, Q v ∧ BTVR P cert plan fast h' (.base .obj) v r ∧ Heap.Extends h h' := by
      intro hfn hto hres
      subst hto; subst hres
      simp only [natE, mk, qualifyExprF, qualifyExpr,
        show qualifyName objName = objQName from rfl,
        Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
      cases hargs with | cons evE htl =>
      cases htl
      obtain ⟨v, hvQ, hb, ext1⟩ := he _ _ (Heap.Extends.refl _) evE
      obtain ⟨n, _, hn, rfl, rfl⟩ := hb.fieldNat_inv (by simpa [BigRep.isFieldNat] using hfn)
      exact ⟨.lit (.nat n), hvQ, .obj (.nat hn), ext1⟩
    -- Shared helper for `UInt64::to_field` to field-nat reps (`.nat b`, `.w8`, `.w16`)
    have hU64ToField : fromR = .w64 → toR.isFieldNat = true →
        st'.demand.needU64Bitwise = true →
        res = callE "UInt64::to_field" [e] →
        ∃ v, Q v ∧ BTVR P cert plan fast h' (.base toR) v r ∧ Heap.Extends h h' := by
      intro hfr htfn hd64 hres
      subst hfr; subst hres
      have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps (hdem.needU64Bitwise hd64)
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::to_field" = "UInt64::to_field" from rfl,
        Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
      obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
      obtain ⟨n, hwu, rfl⟩ := BTVR_w64_inv hb
      obtain ⟨hn, rfl, rfl⟩ := (ww.lw.u64 hu64).to_field n vw hm r h' hwu cal.toEvalFn
      cases toR with
      | nat b => exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound hn), ext1⟩
      | w8 => exact ⟨.lit (.nat n), hvQ, .w8 (hTarget _ hvQ).w8_bound, ext1⟩
      | w16 => exact ⟨.lit (.nat n), hvQ, .w16 (hTarget _ hvQ).w16_bound, ext1⟩
      | irr | w32 | w64 | «enum» _ | data _ | obj => simp [Rep.isFieldNat] at htfn
    -- Shared helper for `u32ToFieldE e` to field-nat reps (`.nat b`, `.w8`, `.w16`)
    have hU32ToField : fromR = .w32 → toR.isFieldNat = true →
        res = callE "UInt32::compact_field" [callE "UInt32::compact" [e]] →
        ∃ v, Q v ∧ BTVR P cert plan fast h' (.base toR) v r ∧ Heap.Extends h h' := by
      intro hfr htfn hres
      subst hfr; subst hres
      have ht32 := hu32Tier (Or.inl rfl)
      obtain ⟨n, hvQ, hn32, rfl, ext1⟩ := eval_u32ToFieldE_word (ww.u32Lib ht32) ev he
      have hn : n < natLimit := Nat.lt_trans hn32 (by decide)
      cases toR with
      | nat b => exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound hn), ext1⟩
      | w8 => exact ⟨.lit (.nat n), hvQ, .w8 (hTarget _ hvQ).w8_bound, ext1⟩
      | w16 => exact ⟨.lit (.nat n), hvQ, .w16 (hTarget _ hvQ).w16_bound, ext1⟩
      | irr | w32 | w64 | «enum» _ | data _ | obj => simp [Rep.isFieldNat] at htfn
    cases fromR with
    | irr =>
      cases toR with
      | obj =>
        obtain ⟨_, s1, _, hco⟩ := tBind_step_inv hco
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        simp only [seqE, erasedE, mk, qualifyExprF, qualifyExpr, qualifyPat,
          show qualifyName objName = objQName from rfl,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        obtain ⟨w0, hm, evE, evEr⟩ := evalExprN_let_wildcard_inv ev
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evEr
        cases hargs
        obtain ⟨v, hvQ, hb, ext1⟩ := he w0 h' (Heap.Extends.refl _) evE
        obtain ⟨rfl, _⟩ := BTVR_irr_inv hb
        exact ⟨.erased, hvQ, .obj .erased, ext1⟩
      | irr => simp at hEq
      | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
        exact False.elim (tLift_err_false (st := st) hco (fun _ _ => rfl))
    | nat a =>
      cases toR with
      | nat b =>
        have hres : res = e := by
          by_cases hab : a ≤ b <;> simp only [hab, ↓reduceIte] at hco
          · exact (Prod.mk.inj (Except.ok.inj hco)).1.symm
          · exact (Prod.mk.inj (Except.ok.inj hco)).1.symm
        subst hres
        obtain ⟨v, hvQ, hb, ext1⟩ := he r h' (Heap.Extends.refl _) ev
        obtain ⟨n, _, hn, rfl, rfl⟩ := hb.fieldNat_inv rfl
        exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound hn), ext1⟩
      | w8 =>
        by_cases ha : a ≤ 256
        · simp only [ha, ↓reduceIte] at hco
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          obtain ⟨v, hvQ, hb, ext1⟩ := he r h' (Heap.Extends.refl _) ev
          obtain ⟨n, hnb, _, rfl, rfl⟩ := hb.fieldNat_inv rfl
          exact ⟨.lit (.nat n), hvQ, .w8 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hnb (Nat.min_le_left _ _)) ha), ext1⟩
        · simp only [ha, ↓reduceIte] at hco
          obtain ⟨_, s1, h1, hco⟩ := tBind_step_inv hco
          have hs1 := tMark_inv h1 (fun _ _ => rfl)
          obtain ⟨tmp, s2, h2, hco⟩ := tBind_step_inv hco
          have hs2 := tFreshLocal_inv h2 (fun _ => rfl)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          have hdu56 : lp.demand.needCheckU56 = true := by
            apply hdem.needCheckU56; rw [hs2, hs1]
          simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
            show qualifyName "check_u8" = qualified "check_u8" from rfl,
            Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, evE, evK⟩ := evalExprN_let_bind_inv ev
          obtain ⟨_, h1, evChk, evRet⟩ := evalExprN_let_wildcard_inv evK
          obtain ⟨_, v1, h2, _, evV1, cal⟩ := evalExprN_call1_inv evChk
          obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
          obtain ⟨_, rfl⟩ := hl1
          have hchkFn := ps.hasCheckU8 ww.lw (Or.inl hdu56)
          obtain ⟨rfl, h1Eq, ⟨m, hm256, rfl⟩⟩ := TypedGadgets.eval_check_u8
            (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdu56]))) hchkFn cal.toEvalFn
          subst h1Eq
          obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
          obtain ⟨_, rfl⟩ := hl2
          obtain ⟨v, hvQ, hb, ext1⟩ := he _ _ (Heap.Extends.refl _) evE
          obtain ⟨n, _, hn, rfl, hfeq⟩ := hb.fieldNat_inv rfl
          have hnm : n = m := fc.toFieldCompatible.natCast_inj56 hn (Nat.lt_trans hm256 (by decide)) (Aiur.Value.field.inj hfeq.symm)
          subst hnm
          exact ⟨.lit (.nat n), hvQ, .w8 hm256, ext1⟩
      | w16 =>
        by_cases ha : a ≤ 65536
        · simp only [ha, ↓reduceIte] at hco
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          obtain ⟨v, hvQ, hb, ext1⟩ := he r h' (Heap.Extends.refl _) ev
          obtain ⟨n, hnb, _, rfl, rfl⟩ := hb.fieldNat_inv rfl
          exact ⟨.lit (.nat n), hvQ, .w16 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hnb (Nat.min_le_left _ _)) ha), ext1⟩
        · simp only [ha, ↓reduceIte] at hco
          obtain ⟨_, s1, h1, hco⟩ := tBind_step_inv hco
          have hs1 := tMark_inv h1 (fun _ _ => rfl)
          obtain ⟨tmp, s2, h2, hco⟩ := tBind_step_inv hco
          have hs2 := tFreshLocal_inv h2 (fun _ => rfl)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          have hdu16 : lp.demand.needCheckU16 = true := by
            apply hdem.needCheckU16; rw [hs2, hs1]
          simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
            show qualifyName "check_u16" = qualified "check_u16" from rfl,
            Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, evE, evK⟩ := evalExprN_let_bind_inv ev
          obtain ⟨_, h1, evChk, evRet⟩ := evalExprN_let_wildcard_inv evK
          obtain ⟨_, v1, h2, _, evV1, cal⟩ := evalExprN_call1_inv evChk
          obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
          obtain ⟨_, rfl⟩ := hl1
          have hchkFn := ps.hasCheckU16 ww.lw hdu16
          obtain ⟨rfl, h1Eq, ⟨m, hm65, rfl⟩⟩ := TypedGadgets.eval_check_u16
            (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdu16]))) hchkFn cal.toEvalFn
          subst h1Eq
          obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
          obtain ⟨_, rfl⟩ := hl2
          obtain ⟨v, hvQ, hb, ext1⟩ := he _ _ (Heap.Extends.refl _) evE
          obtain ⟨n, _, hn, rfl, hfeq⟩ := hb.fieldNat_inv rfl
          have hnm : n = m := fc.toFieldCompatible.natCast_inj56 hn (Nat.lt_trans hm65 (by decide)) (Aiur.Value.field.inj hfeq.symm)
          subst hnm
          exact ⟨.lit (.nat n), hvQ, .w16 hm65, ext1⟩
      | w32 =>
        obtain ⟨_, s1, h1, hco⟩ := tBind_step_inv hco
        have hs1 := tMark_inv h1 (fun _ _ => rfl)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        exact hFieldToU32 rfl rfl ⟨st, hs1⟩ rfl
      | w64 =>
        obtain ⟨_, s1, h1, hco⟩ := tBind_step_inv hco
        have hs1 := tMark_inv h1 (fun _ _ => rfl)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        exact hFieldToU64 rfl rfl (by rw [hs1]) rfl
      | obj =>
        obtain ⟨_, s1, _, hco⟩ := tBind_step_inv hco
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        exact hFieldToObj rfl rfl rfl
      | irr | «enum» _ | data _ => exact False.elim (tLift_err_false (st := st) hco (fun _ _ => rfl))
    | w8 =>
      cases toR with
      | nat b =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        obtain ⟨v, hvQ, hb, ext1⟩ := he r h' (Heap.Extends.refl _) ev
        obtain ⟨n, hn256, rfl, rfl⟩ := BTVR_w8_inv hb
        exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound (Nat.lt_trans hn256 (by decide))), ext1⟩
      | w16 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        obtain ⟨v, hvQ, hb, ext1⟩ := he r h' (Heap.Extends.refl _) ev
        obtain ⟨n, hn256, rfl, rfl⟩ := BTVR_w8_inv hb
        exact ⟨.lit (.nat n), hvQ, .w16 (Nat.lt_trans hn256 (by decide)), ext1⟩
      | w32 =>
        obtain ⟨_, s1, h1, hco⟩ := tBind_step_inv hco
        have hs1 := tMark_inv h1 (fun _ _ => rfl)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        exact hFieldToU32 rfl rfl ⟨st, hs1⟩ rfl
      | w64 =>
        obtain ⟨_, s1, h1, hco⟩ := tBind_step_inv hco
        have hs1 := tMark_inv h1 (fun _ _ => rfl)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        exact hFieldToU64 rfl rfl (by rw [hs1]) rfl
      | obj =>
        obtain ⟨_, s1, _, hco⟩ := tBind_step_inv hco
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        exact hFieldToObj rfl rfl rfl
      | w8 => simp at hEq
      | irr | «enum» _ | data _ => exact False.elim (tLift_err_false (st := st) hco (fun _ _ => rfl))
    | w16 =>
      cases toR with
      | nat b =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        obtain ⟨v, hvQ, hb, ext1⟩ := he r h' (Heap.Extends.refl _) ev
        obtain ⟨n, hn65, rfl, rfl⟩ := BTVR_w16_inv hb
        exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound (Nat.lt_trans hn65 (by decide))), ext1⟩
      | w32 =>
        obtain ⟨_, s1, h1, hco⟩ := tBind_step_inv hco
        have hs1 := tMark_inv h1 (fun _ _ => rfl)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        exact hFieldToU32 rfl rfl ⟨st, hs1⟩ rfl
      | w64 =>
        obtain ⟨_, s1, h1, hco⟩ := tBind_step_inv hco
        have hs1 := tMark_inv h1 (fun _ _ => rfl)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        exact hFieldToU64 rfl rfl (by rw [hs1]) rfl
      | obj =>
        obtain ⟨_, s1, _, hco⟩ := tBind_step_inv hco
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        exact hFieldToObj rfl rfl rfl
      | w16 => simp at hEq
      | irr | w8 | «enum» _ | data _ => exact False.elim (tLift_err_false (st := st) hco (fun _ _ => rfl))
    | w32 =>
      cases toR with
      | nat b | w8 | w16 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        exact hU32ToField rfl rfl rfl
      | w64 =>
        obtain ⟨_, s1, h1, hco⟩ := tBind_step_inv hco
        have hs1 := tMark_inv h1 (fun _ _ => rfl)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps
          (hdem.needU64Bitwise (by rw [hs1]))
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
          Aiur.Generic.Expr.map, List.map] at ev
        obtain ⟨_, vf, hm, _, evU32, cal⟩ := evalExprN_call1_inv ev
        have hExt : Heap.Extends hm h' := cal.toEvalFn.heap_extends
        obtain ⟨n, hvQ, hn32, rfl, ext1⟩ := eval_u32ToFieldE_word (ww.u32Lib (Or.inr hu64)) evU32
          (fun w0 h0 ext0 ev0 => he w0 h0 (ext0.trans hExt) ev0)
        obtain ⟨m, hmLim, hfeq, hwu, rfl⟩ := (ww.lw.u64 hu64).from_field _ hm r h' cal.toEvalFn
        have hnm : n = m := fc.toFieldCompatible.natCast_inj56 (Nat.lt_trans hn32 (by decide)) hmLim (Aiur.Value.field.inj hfeq)
        subst hnm
        exact ⟨.lit (.nat n), hvQ, .w64 hwu, ext1⟩
      | obj =>
        obtain ⟨_, s1, _, hco⟩ := tBind_step_inv hco
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        have ht32 := hu32Tier (Or.inl rfl)
        simp only [natE, mk, qualifyExprF, qualifyExpr,
          show qualifyName objName = objQName from rfl,
          Aiur.Generic.Expr.map, List.map] at ev
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
        cases hargs with | cons evU32 htl =>
        cases htl
        obtain ⟨n, hvQ, hn32, rfl, ext1⟩ := eval_u32ToFieldE_word (ww.u32Lib ht32) evU32
          (fun w0 h0 ext0 ev0 => he w0 h0 ext0 ev0)
        exact ⟨.lit (.nat n), hvQ, .obj (.nat (Nat.lt_trans hn32 (by decide))), ext1⟩
      | w32 => simp at hEq
      | irr | «enum» _ | data _ => exact False.elim (tLift_err_false (st := st) hco (fun _ _ => rfl))
    | w64 =>
      cases toR with
      | nat b | w8 | w16 =>
        obtain ⟨_, s1, h1, hco⟩ := tBind_step_inv hco
        have hs1 := tMark_inv h1 (fun _ _ => rfl)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        exact hU64ToField rfl rfl (by rw [hs1]) rfl
      | w32 =>
        obtain ⟨_, s1, h1, hco⟩ := tBind_step_inv hco
        have hs1 := tMark_inv h1 (fun _ _ => rfl)
        obtain ⟨tmp, s2, h2, hco⟩ := tBind_step_inv hco
        have hs2 := tFreshLocal_inv h2 (fun _ => rfl)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps
          (hdem.needU64Bitwise (by rw [hs2, hs1]))
        simp only [letE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
          show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        obtain ⟨w0, hm, evE, evBody⟩ := evalExprN_let_bind_inv ev
        obtain ⟨_, varr, h1, _, evArr, cal⟩ := evalExprN_call1_inv evBody
        obtain ⟨u0, u1, u2, u3, h0a, h1a, h2a, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv evArr
        have hIdx : ∀ {i : Nat} {ha hb : Heap F} {ui : SourceValue F},
            EvalExprN world dDepth [] ((tmp, w0) :: locals) (.index (.var tmp) i) ha ui hb →
            hb = ha ∧ ∃ vs, w0 = .tuple vs ∧ vs[i]? = some ui := by
          intro i ha hb ui evI
          obtain ⟨vArr, evV, hproj⟩ := evalExprN_index_inv evI
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨_, rfl⟩ := hl
          cases w0 with
          | tuple vs =>
            simp only [projectValue] at hproj
            cases hget : vs[i]? with
            | none => simp [hget, throw, throwThe, MonadExceptOf.throw] at hproj
            | some x =>
              simp only [hget, pure, Except.pure, Except.ok.injEq] at hproj
              subst hproj
              exact ⟨rfl, vs, rfl, hget⟩
          | field _ | ptr _ _ | construct _ _ _ =>
            simp [projectValue, throw, throwThe, MonadExceptOf.throw] at hproj
        obtain ⟨h0eq, vs0, hvs0, hg0⟩ := hIdx e0
        obtain ⟨h1eq, vs1, hvs1, hg1⟩ := hIdx e1
        obtain ⟨h2eq, vs2, hvs2, hg2⟩ := hIdx e2
        obtain ⟨h3eq, vs3, hvs3, hg3⟩ := hIdx e3
        subst h0eq; subst h1eq; subst h2eq; subst h3eq
        obtain ⟨v, hvQ, hb, ext1⟩ := he w0 _ cal.toEvalFn.heap_extends evE
        obtain ⟨n, hwu, rfl⟩ := BTVR_w64_inv hb
        obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hn, hwEq, hwu32⟩ :=
          isU32Word_low4_of_u64 hwu
        rw [hwEq] at hvs0 hvs1 hvs2 hvs3
        cases hvs0; cases hvs1; cases hvs2; cases hvs3
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hg0 hg1 hg2 hg3
        subst hg0; subst hg1; subst hg2; subst hg3
        obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).from_bytes (n % U32.base) _ _ r h' hwu32 cal.toEvalFn
        have hn32 : n < U32.base := TypedBackward.WordSupport.coerceTargetOk_toWord (hTarget _ hvQ)
        rw [Nat.mod_eq_of_lt hn32] at hwu32
        exact ⟨.lit (.nat n), hvQ, .w32 hwu32, ext1⟩
      | obj => exact False.elim (hNotBigSpecial.2.1 rfl rfl)
      | w64 => simp at hEq
      | irr | «enum» _ | data _ => exact False.elim (tLift_err_false (st := st) hco (fun _ _ => rfl))
    | «enum» ind =>
      cases toR with
      | obj =>
        obtain ⟨_, s1, _, hco⟩ := tBind_step_inv hco
        cases hE : cert.enum? ind with
        | none => simp only [hE] at hco; exact False.elim (tLift_err_false (st := st) hco (fun _ _ => rfl))
        | some ks =>
          simp only [hE] at hco
          obtain ⟨arms, s2, harms, hco⟩ := tBind_step_inv hco
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
          have hsel' : SourceSemantics.selectArm world [] hm w0
              (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) := by
            simpa only [List.map_map, Function.comp_def, qualifyPatF, qualifyExprF] using hsel
          obtain ⟨v, hvQ, hb, ext1⟩ := he w0 hm (by
            -- `evB` constructs an `Obj` with 0 args, so `h' = hm`!
            have hArms : ∀ (errM : TLowerM (Lower.Pat × Lower.Expr)) (l : List CtorKey) (sa sb : TState)
                (as0 : List (Lower.Pat × Lower.Expr)),
                l.mapM (m := TLowerM) (fun k => do
                  match cx.ctorEntry? k with
                  | some (idx', entry') =>
                    pure (.construct (.named (enumName ind) []) (ctorNameOf idx' entry'.key) [],
                          mk (ctorNameOf idx' entry'.key) [])
                  | _ => errM) sa = .ok (as0, sb) →
                (∀ s, ∃ msg, errM s = .error msg) →
                ∀ a ∈ as0, ∃ nm, a = (.construct (.named (enumName ind) []) nm [], mk nm []) := by
              intro errM l; induction l with
              | nil =>
                intro sa sb as0 hm0 _; simp only [List.mapM, List.mapM.loop, pure, StateT.pure,
                  Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
                obtain ⟨rfl, _⟩ := hm0; intro _ hmem; cases hmem
              | cons k kt ihl =>
                intro sa sb as0 hm0 herr; rw [List.mapM_cons] at hm0
                obtain ⟨a1, sm1, h1, hm0⟩ := tBind_step_inv hm0
                obtain ⟨at1, sm2, h2, hm0⟩ := tBind_step_inv hm0
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hm0)
                cases hce : cx.ctorEntry? k with
                | none =>
                  simp only [hce] at h1
                  obtain ⟨_, herrEq⟩ := herr sa; rw [herrEq] at h1; cases h1
                | some ie =>
                  rcases ie with ⟨idx', entry'⟩
                  simp only [hce] at h1
                  obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj h1)
                  intro a ha; rcases List.mem_cons.mp ha with rfl | hat
                  · exact ⟨ctorNameOf idx' entry'.key, rfl⟩
                  · exact ihl _ _ _ h2 herr a hat
            have hBodyMem : ∀ (l : List (Lower.Pat × Lower.Expr)),
                SourceSemantics.selectArm world [] hm w0
                  (l.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
                ∃ a ∈ l, body = qualifyExprF F a.2 := by
              intro l; induction l with
              | nil => intro hs0; simp [SourceSemantics.selectArm] at hs0
              | cons arm tl iha =>
                intro hs0
                simp only [List.map_cons, SourceSemantics.selectArm] at hs0
                cases hm0 : World.matchPattern world [] hm (qualifyPatF F arm.1) w0 with
                | error _ => rw [hm0] at hs0; cases hs0
                | ok o =>
                  cases o with
                  | some bs' =>
                    rw [hm0] at hs0
                    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs0
                    exact ⟨arm, List.mem_cons_self, hs0.2.symm⟩
                  | none =>
                    rw [hm0] at hs0
                    simp only [bind, Except.bind] at hs0
                    obtain ⟨a, ha, rfl⟩ := iha hs0
                    exact ⟨a, List.mem_cons_of_mem _ ha, rfl⟩
            obtain ⟨arm, harmMem, rfl⟩ := hBodyMem arms hsel'
            obtain ⟨nm, rfl⟩ := hArms _ ks _ _ arms harms (fun _ => ⟨_, rfl⟩) arm harmMem
            simp only [mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at evB
            obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
            cases hargs; exact Heap.Extends.refl _) evE
          obtain ⟨ks', c, idx, entry, hE', _, hget, hkey, har, rfl, rfl⟩ := BTVR_enum_inv hb
          have hksEq : ks' = ks := by rw [hE] at hE'; exact Option.some.inj hE'.symm
          subst ks'
          have hselArm : ∀ (errM : TLowerM (Lower.Pat × Lower.Expr)) (l : List CtorKey) (sa sb : TState)
              (as0 : List (Lower.Pat × Lower.Expr)),
              l.mapM (m := TLowerM) (fun k => do
                match cx.ctorEntry? k with
                | some (idx', entry') =>
                  pure (.construct (.named (enumName ind) []) (ctorNameOf idx' entry'.key) [],
                        mk (ctorNameOf idx' entry'.key) [])
                | _ => errM) sa = .ok (as0, sb) →
              (∀ s, ∃ msg, errM s = .error msg) →
              SourceSemantics.selectArm world [] hm (.construct (enumQName ind) (ctorNameOf idx c.key) [])
                (as0.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
              ∃ idx' entry', P.ctors[idx']? = some entry' ∧ entry'.key = c.key ∧
                ctorNameOf idx' entry'.key = ctorNameOf idx c.key ∧
                body = qualifyExprF F (mk (ctorNameOf idx' entry'.key) []) := by
            intro errM l; induction l with
            | nil =>
              intro sa sb as0 hm0 _ hs
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at hm0
              obtain ⟨rfl, _⟩ := hm0; cases hs
            | cons k kt ihl =>
              intro sa sb as0 hm0 herr hs; rw [List.mapM_cons] at hm0
              obtain ⟨a1, sm1, h1, hm0⟩ := tBind_step_inv hm0
              obtain ⟨at1, sm2, h2, hm0⟩ := tBind_step_inv hm0
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hm0)
              cases hce : cx.ctorEntry? k with
              | none =>
                simp only [hce] at h1
                obtain ⟨_, herrEq⟩ := herr sa; rw [herrEq] at h1; cases h1
              | some ie =>
                rcases ie with ⟨idx', entry'⟩
                simp only [hce] at h1
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj h1)
                have hqE : qualifyName (enumName ind) = enumQName ind := TypedBackward.qualifyName_enumName ind
                simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat, qualifyTy, hqE,
                  Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName,
                  Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte,
                  List.length_nil, bne_self_eq_false, Bool.false_or, Bool.or_false,
                  bind, Except.bind, pure, Except.pure] at hs
                by_cases hcn : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = true
                · simp only [hcn, ↓reduceIte] at hs; exact ihl _ _ _ h2 herr hs
                · have hcnf : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = false :=
                    Bool.eq_false_iff.mpr hcn
                  rw [hcnf] at hs; simp [matchListWith] at hs
                  obtain ⟨_, rfl⟩ := hs
                  have hnmEq : ctorNameOf idx c.key = ctorNameOf idx' entry'.key := bne_eq_false_iff_eq.mp hcnf
                  obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
                  obtain ⟨_, hkeq⟩ := objCtorNames_idx_inj_w_w hnd hget hget' hkey rfl hnmEq
                  exact ⟨idx', entry', hget', hkeq.symm, hnmEq.symm, rfl⟩
          obtain ⟨idx', entry', _, _, hnmEq, rfl⟩ := hselArm _ ks _ _ arms harms (fun _ => ⟨_, rfl⟩) hsel'
          simp only [mk, qualifyExprF, qualifyExpr, show qualifyName objName = objQName from rfl,
            Aiur.Generic.Expr.map, List.map] at evB
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
          cases hargs; rw [hnmEq]
          exact ⟨.ctor c [], hvQ, .obj (.ctor hget hkey (by simp [har]) .nil), ext1⟩
      | «enum» _ => exact False.elim (tLift_err_false (st := st) hco (fun _ _ => rfl))
      | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
        exact False.elim (tLift_err_false (st := st) hco (fun _ _ => rfl))
    | data d =>
      cases toR with
      | obj => exact False.elim ((hNotBigSpecial.2.2 d).elim (fun h => h rfl) (fun h => h rfl))
      | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
        exact False.elim (tLift_err_false (st := st) hco (fun _ _ => rfl))
    | obj =>
      rcases hNotBigSpecial.1 rfl with rfl | ⟨ind, rfl⟩ | rfl
      · -- `.obj → .irr`
        obtain ⟨_, s1, _, hco⟩ := tBind_step_inv hco
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        simp only [matchE, pC, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
          show qualifyName objName = objQName from rfl,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
        have hcn := constructorName_objQName_w
        have hB : body = .tuple [] := by
          cases w0 with
          | field _ | tuple _ | ptr _ _ =>
            simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at hsel
          | construct en cn ps0 =>
            simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn,
              List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
            by_cases hc0 : (en != objQName || cn != "E" || (0 != ps0.length)) = true
            · simp only [hc0, ↓reduceIte] at hsel; cases hsel
            · have hcf0 := Bool.eq_false_iff.mpr hc0
              rw [hcf0] at hsel
              have hlen0 : ps0 = [] := List.eq_nil_of_length_eq_zero
                (bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp hcf0).2).symm
              subst hlen0; simp [matchListWith, pure, Except.pure] at hsel; exact hsel.2.symm
        subst hB
        obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv_w evB
        obtain ⟨v, hvQ, hb, ext1⟩ := he w0 _ (Heap.Extends.refl _) evE
        have hvr := BTVR_obj_inv hb
        cases hvr with
        | erased => exact ⟨.erased, hvQ, .irr, ext1⟩
        | nat _ | natBig _ | str _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
        | @ctor c idx _ _ _ _ _ _ _ =>
          have hne := bne_iff_ne.mpr (Lower.ctorNameOf_ne_E idx c.key)
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn, hne] at hsel
      · -- `.obj → .enum ind`
        obtain ⟨_, s1, _, hco⟩ := tBind_step_inv hco
        cases hE : cert.enum? ind with
        | none => simp only [hE] at hco; exact False.elim (tLift_err_false (st := st) hco (fun _ _ => rfl))
        | some ks =>
          simp only [hE] at hco
          obtain ⟨arms, s2, harms, hco⟩ := tBind_step_inv hco
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
          have hsel' : SourceSemantics.selectArm world [] hm w0
              (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) := by
            simpa only [List.map_map, Function.comp_def, qualifyPatF, qualifyExprF] using hsel
          have hselArm : ∀ (errM : TLowerM (Lower.Pat × Lower.Expr)) (l : List CtorKey) (sa sb : TState)
              (as0 : List (Lower.Pat × Lower.Expr)),
              l.mapM (m := TLowerM) (fun k => do
                match cx.ctorEntry? k with
                | some (idx', entry') =>
                  pure (pC (ctorNameOf idx' entry'.key) [],
                        .construct (enumName ind) (some []) (ctorNameOf idx' entry'.key) [])
                | _ => errM) sa = .ok (as0, sb) →
              (∀ s, ∃ msg, errM s = .error msg) →
              (∀ k ∈ l, k ∈ ks) →
              SourceSemantics.selectArm world [] hm w0
                (as0.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
              ∃ k idx' entry', k ∈ ks ∧ P.ctors[idx']? = some entry' ∧ entry'.key = k ∧
                w0 = .construct objQName (ctorNameOf idx' entry'.key) [] ∧
                body = qualifyExprF F (.construct (enumName ind) (some []) (ctorNameOf idx' entry'.key) []) := by
            intro errM l; induction l with
            | nil =>
              intro sa sb as0 hm0 _ _ hs
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at hm0
              obtain ⟨rfl, _⟩ := hm0; cases hs
            | cons k kt ihl =>
              intro sa sb as0 hm0 herr hsub hs; rw [List.mapM_cons] at hm0
              obtain ⟨a1, sm1, h1, hm0⟩ := tBind_step_inv hm0
              obtain ⟨at1, sm2, h2, hm0⟩ := tBind_step_inv hm0
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hm0)
              cases hce : cx.ctorEntry? k with
              | none =>
                simp only [hce] at h1
                obtain ⟨_, herrEq⟩ := herr sa; rw [herrEq] at h1; cases h1
              | some ie =>
                rcases ie with ⟨idx', entry'⟩
                simp only [hce] at h1
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj h1)
                have hqObj : qualifyName objName = objQName := rfl
                cases w0 with
                | field _ | tuple _ | ptr _ _ =>
                  simp only [List.map_cons, SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat,
                    qualifyTy, objTy, hqObj, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, bind, Except.bind, pure, Except.pure] at hs
                  exact ihl _ _ _ h2 herr (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
                | construct en cn ps0 =>
                  simp only [List.map_cons, SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat,
                    qualifyTy, objTy, hqObj, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                    List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil,
                    bind, Except.bind, pure, Except.pure] at hs
                  by_cases hcond : (en != objQName || cn != ctorNameOf idx' entry'.key || (0 != ps0.length)) = true
                  · simp only [hcond, ↓reduceIte] at hs
                    exact ihl _ _ _ h2 herr (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
                  · have hcf0 := Bool.eq_false_iff.mpr hcond
                    rw [hcf0] at hs
                    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
                    obtain ⟨⟨rfl, rfl⟩, hlen0⟩ := hcf0
                    have hpsNil : ps0 = [] := List.eq_nil_of_length_eq_zero hlen0.symm
                    subst hpsNil; simp [matchListWith] at hs
                    obtain ⟨_, rfl⟩ := hs
                    obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
                    exact ⟨k, idx', entry', hsub k List.mem_cons_self, hget', hkey', rfl, rfl⟩
          obtain ⟨k, idx', entry', hkMem, hget', hkey', rfl, rfl⟩ :=
            hselArm _ ks _ _ arms harms (fun _ => ⟨_, rfl⟩) (fun _ hx => hx) hsel'
          simp only [qualifyExprF, qualifyExpr, TypedBackward.qualifyName_enumName, Aiur.Generic.Expr.map, List.map] at evB
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
          cases hargs
          obtain ⟨v, hvQ, hb, ext1⟩ := he _ _ (Heap.Extends.refl _) evE
          obtain ⟨c1, fs1, rfl, hc1Key, hflen1, _⟩ := BVR_ctor_inv hnd hget' (BTVR_obj_inv hb)
          have hfsNil : fs1 = [] := by
            have := (hTarget _ hvQ).enum_inv
            obtain ⟨_, _, _, _, hEq⟩ := this
            exact (Fir.Val.ctor.inj hEq).2
          subst hfsNil
          have har0 : entry'.arity = 0 := by simpa using hflen1.symm
          rw [← hc1Key]
          exact ⟨.ctor c1 [], hvQ, .enumVal hE (hc1Key.symm ▸ hkey'.symm ▸ hkMem) hget' hc1Key.symm har0, ext1⟩
      · simp at hEq

/-! ### Full 10×10 `BigNatLower.coerceBigE` Word Backward Soundness -/

/-- Full 10×10-rep backward simulation of `BigNatLower.coerceBigE` over `EvalExprN`,
handling ALL word reps (`.w8`/`.w16`/`.w32`/`.w64`), `.bigNat`, `.data d`, `.enum`, `.irr`, `.obj`! -/
theorem eval_coerceBigE_word_ext {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {fromR toR : BigRep} {e : Lower.Expr} {st st' : BState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Fir.Val → Prop}
    (hu32Tier : (fromR = .base .w32 ∨ toR = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (hco : coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fromR toR e st = .ok (res, st'))
    (hdem : DemandLe st'.base.demand lp.demand) (hfl : BFlagsLe st' ps.stFinal)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, Heap.Extends hm h' → EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) hm fromR v w0 ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Q v → BCoerceTargetOkWord P cert (scanFeatures P) toR v) :
    ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) h' toR v r ∧ Heap.Extends h h' := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  have kp : KernelPrimContracts world := ww.lw.kprim ps.planNe
  unfold coerceBigE at hco
  by_cases hEq : (fromR == toR) = true
  · simp only [hEq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl⟩ := hco
    have hfrEq : fromR = toR := beq_iff_eq.mp hEq
    subst hfrEq
    exact he r h' (Heap.Extends.refl _) ev
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hco
    have hMarkObj2F : ∀ {fM : BLowerM Unit} {s0 s1 : BState},
        fM s0 = .ok ((), s1) →
        (∀ s, fM s = .ok ((), { s with
          needBigNat := true, needObjToField := true,
          base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
        s1.needObjToField = true := fun hf hd => by
      rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
    have hMarkObj2U32 : ∀ {fM : BLowerM Unit} {s0 s1 : BState},
        fM s0 = .ok ((), s1) →
        (∀ s, fM s = .ok ((), { s with
          needBigNat := true, needObjToU32 := true,
          base := { s.base with demand := { s.base.demand with needObj := true, needU32OfField := true, needU64Bitwise := true } } })) →
        s1.needObjToU32 = true ∧ s1.base.demand.needU32OfField = true := fun hf hd => by
      rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); exact ⟨rfl, rfl⟩
    have hMarkObj2U64 : ∀ {fM : BLowerM Unit} {s0 s1 : BState},
        fM s0 = .ok ((), s1) →
        (∀ s, fM s = .ok ((), { s with
          needBigNat := true, needObjToU64 := true,
          base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
        s1.needObjToU64 = true := fun hf hd => by
      rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
    have hMarkU642Obj : ∀ {fM : BLowerM Unit} {s0 s1 : BState},
        fM s0 = .ok ((), s1) →
        (∀ s, fM s = .ok ((), { s with
          needBigNat := true, needU64ToObj := true,
          base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
        s1.needU64ToObj = true := fun hf hd => by
      rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
    have hMarkObj2K : ∀ {fM : BLowerM Unit} {s0 s1 : BState},
        fM s0 = .ok ((), s1) →
        (∀ s, fM s = .ok ((), { s with
          needBigNat := true, needObjToKlimbs := true,
          base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
        s1.needObjToKlimbs = true := fun hf hd => by
      rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
    have hMarkK2Obj : ∀ {fM : BLowerM Unit} {s0 s1 : BState},
        fM s0 = .ok ((), s1) →
        (∀ s, fM s = .ok ((), { s with
          needBigNat := true, needKlimbsToObj := true,
          base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
        s1.needKlimbsToObj = true := fun hf hd => by
      rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
    have hLiftBase : ∀ {fL : TLowerM Lower.Expr → BLowerM Lower.Expr} {r1 r2 : Rep},
        fromR = .base r1 → toR = .base r2 →
        fL (TypedLower.coerceE cx.base r1 r2 e) st = .ok (res, st') →
        (∀ m s, fL m s = liftBasePub m s) →
        (r1 = .obj → r2 = .irr ∨ (∃ ind, r2 = .enum ind) ∨ r2 = .obj) →
        (r1 = .w64 → r2 ≠ .obj) →
        (∀ d, r1 ≠ .data d ∨ r2 ≠ .obj) →
        ∃ v, Q v ∧ BTVR P cert plan fast h' (.base r2) v r ∧ Heap.Extends h h' := by
      intro fL r1 r2 hfR htR h0 hfL hNS1 hNS2 hNS3
      subst hfR; subst htR
      rw [hfL] at h0; unfold liftBasePub at h0
      cases hb0 : TypedLower.coerceE cx.base r1 r2 e st.base with
      | error _ => simp [hb0] at h0
      | ok p =>
        rcases p with ⟨res0, b'⟩
        simp only [hb0, Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        exact eval_coerceE_base_word fc ww ps ⟨hNS1, hNS2, hNS3⟩
          (fun h32 => hu32Tier (by rcases h32 with h1 | h2; exact Or.inl (congrArg BigRep.base h1); exact Or.inr (congrArg BigRep.base h2)))
          hb0 hdem ev he hTarget
    cases fromR with
    | bigNat =>
      cases toR with
      | bigNat => simp at hEq
      | base rb =>
        cases rb with
        | irr | «enum» _ | data _ =>
          dsimp only at hco
          exact False.elim (bLift_throw_false hco (fun _ _ => rfl))
        | nat b =>
          obtain ⟨_, s1, _, hco⟩ := bBind_inv hco
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "KernelPrim::klimbs_to_field" = "KernelPrim::klimbs_to_field" from rfl,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
          obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hb
          obtain ⟨ext2, hn, rfl⟩ := kp.klimbs_to_field n vw hm r h' hp cal.toEvalFn
          exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound hn), ext1.trans ext2⟩
        | w8 =>
          obtain ⟨_, s1, _, hco⟩ := bBind_inv hco
          obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
          obtain ⟨hs2, _⟩ := bMark_stateLe h2 (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco
          obtain ⟨_, hs3, _⟩ := bFreshLocal_stateLe h3 (fun _ => rfl)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          have hdu56 : lp.demand.needCheckU56 = true := by
            apply hdem.needCheckU56; rw [hs3, hs2]
          simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
            show qualifyName "KernelPrim::klimbs_to_field" = "KernelPrim::klimbs_to_field" from rfl,
            show qualifyName "check_u8" = qualified "check_u8" from rfl,
            Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, evK2F, evK⟩ := evalExprN_let_bind_inv ev
          obtain ⟨_, h1, evChk, evRet⟩ := evalExprN_let_wildcard_inv evK
          obtain ⟨_, v1, h2, _, evV1, calChk⟩ := evalExprN_call1_inv evChk
          obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
          obtain ⟨_, rfl⟩ := hl1
          have hchkFn := ps.hasCheckU8 ww.lw (Or.inl hdu56)
          obtain ⟨rfl, h1Eq, ⟨m, hm256, rfl⟩⟩ := TypedGadgets.eval_check_u8
            (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdu56]))) hchkFn calChk.toEvalFn
          subst h1Eq
          obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
          obtain ⟨_, rfl⟩ := hl2
          obtain ⟨_, vp, h0, _, evE, calK⟩ := evalExprN_call1_inv evK2F
          obtain ⟨v, hvQ, hb, ext1⟩ := he vp h0 calK.toEvalFn.heap_extends evE
          obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hb
          obtain ⟨ext2, hn, hfeq⟩ := kp.klimbs_to_field n vp h0 _ _ hp calK.toEvalFn
          have hnm : n = m := fc.toFieldCompatible.natCast_inj56 hn (Nat.lt_trans hm256 (by decide)) (Aiur.Value.field.inj hfeq.symm)
          subst hnm
          exact ⟨.lit (.nat n), hvQ, .w8 hm256, ext1.trans ext2⟩
        | w16 =>
          obtain ⟨_, s1, _, hco⟩ := bBind_inv hco
          obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
          obtain ⟨hs2, _⟩ := bMark_stateLe h2 (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco
          obtain ⟨_, hs3, _⟩ := bFreshLocal_stateLe h3 (fun _ => rfl)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          have hdu16 : lp.demand.needCheckU16 = true := by
            apply hdem.needCheckU16; rw [hs3, hs2]
          simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
            show qualifyName "KernelPrim::klimbs_to_field" = "KernelPrim::klimbs_to_field" from rfl,
            show qualifyName "check_u16" = qualified "check_u16" from rfl,
            Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, evK2F, evK⟩ := evalExprN_let_bind_inv ev
          obtain ⟨_, h1, evChk, evRet⟩ := evalExprN_let_wildcard_inv evK
          obtain ⟨_, v1, h2, _, evV1, calChk⟩ := evalExprN_call1_inv evChk
          obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
          obtain ⟨_, rfl⟩ := hl1
          have hchkFn := ps.hasCheckU16 ww.lw hdu16
          obtain ⟨rfl, h1Eq, ⟨m, hm65, rfl⟩⟩ := TypedGadgets.eval_check_u16
            (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdu16]))) hchkFn calChk.toEvalFn
          subst h1Eq
          obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
          obtain ⟨_, rfl⟩ := hl2
          obtain ⟨_, vp, h0, _, evE, calK⟩ := evalExprN_call1_inv evK2F
          obtain ⟨v, hvQ, hb, ext1⟩ := he vp h0 calK.toEvalFn.heap_extends evE
          obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hb
          obtain ⟨ext2, hn, hfeq⟩ := kp.klimbs_to_field n vp h0 _ _ hp calK.toEvalFn
          have hnm : n = m := fc.toFieldCompatible.natCast_inj56 hn (Nat.lt_trans hm65 (by decide)) (Aiur.Value.field.inj hfeq.symm)
          subst hnm
          exact ⟨.lit (.nat n), hvQ, .w16 hm65, ext1.trans ext2⟩
        | w32 =>
          obtain ⟨_, s1, _, hco⟩ := bBind_inv hco
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "KernelPrim::klimbs_to_u32" = "KernelPrim::klimbs_to_u32" from rfl,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
          obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hb
          obtain ⟨ext2, _, hwu⟩ := kp.klimbs_to_u32 n vw hm r h' hp cal.toEvalFn
          exact ⟨.lit (.nat n), hvQ, .w32 hwu, ext1.trans ext2⟩
        | w64 =>
          obtain ⟨_, s1, _, hco⟩ := bBind_inv hco
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "KernelPrim::klimbs_to_u64" = "KernelPrim::klimbs_to_u64" from rfl,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
          obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hb
          obtain ⟨ext2, _, hwu⟩ := kp.klimbs_to_u64 n vw hm r h' hp cal.toEvalFn
          exact ⟨.lit (.nat n), hvQ, .w64 hwu, ext1.trans ext2⟩
        | obj =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
          have hk2o := hMarkK2Obj h1 (fun _ => rfl)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "klimbs_to_obj" = qualified "klimbs_to_obj" from rfl,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
          obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hb
          obtain ⟨rfl, hbvr⟩ := eval_klimbsToObj kp
            (ps.hasKlimbsSingleToObj ww.lw (Or.inl (hfl.needKlimbsToObj hk2o)))
            (ps.hasKlimbsToObj ww.lw (Or.inl (hfl.needKlimbsToObj hk2o))) hp cal.toEvalFn
          exact ⟨.lit (.nat n), hvQ, .obj hbvr, ext1⟩
    | base rf =>
      cases toR with
      | bigNat =>
        cases rf with
        | nat _ | w8 | w16 =>
          obtain ⟨_, s1, _, hco⟩ := bBind_inv hco
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" from rfl,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
          obtain ⟨n, _, hn, rfl, rfl⟩ := hb.fieldNat_inv rfl
          obtain ⟨ext2, m, hmLim, hfeq, hlimbs⟩ := kp.klimbs_of_field _ hm r h' cal.toEvalFn
          have hnm : n = m := fc.toFieldCompatible.natCast_inj56 hn hmLim (Aiur.Value.field.inj hfeq)
          subst hnm
          exact ⟨.lit (.nat n), hvQ, .bigNat hlimbs.toRepLimbs, ext1.trans ext2⟩
        | w32 =>
          obtain ⟨_, s1, _, hco⟩ := bBind_inv hco
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "KernelPrim::klimbs_of_u32" = "KernelPrim::klimbs_of_u32" from rfl,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
          obtain ⟨n, hwu, rfl⟩ := BTVR_w32_inv hb
          obtain ⟨ext2, hlimbs⟩ := kp.klimbs_of_u32 n vw hm r h' hwu cal.toEvalFn
          exact ⟨.lit (.nat n), hvQ, .bigNat hlimbs.toRepLimbs, ext1.trans ext2⟩
        | w64 =>
          obtain ⟨_, s1, _, hco⟩ := bBind_inv hco
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "KernelPrim::klimbs_of_u64" = "KernelPrim::klimbs_of_u64" from rfl,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
          obtain ⟨n, hwu, rfl⟩ := BTVR_w64_inv hb
          obtain ⟨ext2, hlimbs⟩ := kp.klimbs_of_u64 n vw hm r h' hwu cal.toEvalFn
          exact ⟨.lit (.nat n), hvQ, .bigNat hlimbs.toRepLimbs, ext1.trans ext2⟩
        | obj =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
          have ho2k := hMarkObj2K h1 (fun _ => rfl)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "obj_to_klimbs" = qualified "obj_to_klimbs" from rfl,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
          obtain ⟨n, rfl, ext2, hlimbs⟩ := eval_objToKlimbs fc kp
            (ps.hasObjToKlimbs ww.lw (Or.inl (hfl.needObjToKlimbs ho2k))) (BTVR_obj_inv hb) cal.toEvalFn
          exact ⟨.lit (.nat n), hvQ, .bigNat hlimbs, ext1.trans ext2⟩
        | irr | «enum» _ | data _ =>
          dsimp only at hco
          exact False.elim (bLift_throw_false hco (fun _ _ => rfl))
      | base rt =>
        cases rf with
        | obj =>
          cases rt with
          | nat b =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
            have ho2f := hMarkObj2F h1 (fun _ => rfl)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            simp only [callE, qualifyExprF, qualifyExpr,
              show qualifyName "obj_to_field" = qualified "obj_to_field" from rfl,
              Aiur.Generic.Expr.map, List.map] at ev
            obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
            obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
            obtain ⟨n, rfl, hn, rfl, ext2⟩ := eval_objToField kp
              (ps.hasObjToField ww.lw (Or.inl (hfl.needObjToField ho2f))) (BTVR_obj_inv hb) cal.toEvalFn
            exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound hn), ext1.trans ext2⟩
          | w8 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
            have ho2f := hMarkObj2F h1 (fun _ => rfl)
            obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
            obtain ⟨hs2, _⟩ := bMark_stateLe h2 (fun _ _ => rfl)
              (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco
            obtain ⟨_, hs3, _⟩ := bFreshLocal_stateLe h3 (fun _ => rfl)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            have hdu56 : lp.demand.needCheckU56 = true := by
              apply hdem.needCheckU56; rw [hs3, hs2]
            have ho2fF : ps.stFinal.needObjToField = true := by
              apply hfl.needObjToField; rw [hs3, hs2]; exact ho2f
            simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              show qualifyName "obj_to_field" = qualified "obj_to_field" from rfl,
              show qualifyName "check_u8" = qualified "check_u8" from rfl,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, evO2F, evK⟩ := evalExprN_let_bind_inv ev
            obtain ⟨_, h1, evChk, evRet⟩ := evalExprN_let_wildcard_inv evK
            obtain ⟨_, v1, h2, _, evV1, calChk⟩ := evalExprN_call1_inv evChk
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
            obtain ⟨_, rfl⟩ := hl1
            have hchkFn := ps.hasCheckU8 ww.lw (Or.inl hdu56)
            obtain ⟨rfl, h1Eq, ⟨m, hm256, rfl⟩⟩ := TypedGadgets.eval_check_u8
              (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdu56]))) hchkFn calChk.toEvalFn
            subst h1Eq
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            obtain ⟨_, vp, h0, _, evE, calO⟩ := evalExprN_call1_inv evO2F
            obtain ⟨v, hvQ, hb, ext1⟩ := he vp h0 calO.toEvalFn.heap_extends evE
            obtain ⟨n, rfl, hn, hfeq, ext2⟩ := eval_objToField kp
              (ps.hasObjToField ww.lw (Or.inl ho2fF)) (BTVR_obj_inv hb) calO.toEvalFn
            have hnm : n = m := fc.toFieldCompatible.natCast_inj56 hn (Nat.lt_trans hm256 (by decide)) (Aiur.Value.field.inj hfeq.symm)
            subst hnm
            exact ⟨.lit (.nat n), hvQ, .w8 hm256, ext1.trans ext2⟩
          | w16 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
            have ho2f := hMarkObj2F h1 (fun _ => rfl)
            obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
            obtain ⟨hs2, _⟩ := bMark_stateLe h2 (fun _ _ => rfl)
              (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco
            obtain ⟨_, hs3, _⟩ := bFreshLocal_stateLe h3 (fun _ => rfl)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            have hdu16 : lp.demand.needCheckU16 = true := by
              apply hdem.needCheckU16; rw [hs3, hs2]
            have ho2fF : ps.stFinal.needObjToField = true := by
              apply hfl.needObjToField; rw [hs3, hs2]; exact ho2f
            simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              show qualifyName "obj_to_field" = qualified "obj_to_field" from rfl,
              show qualifyName "check_u16" = qualified "check_u16" from rfl,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, evO2F, evK⟩ := evalExprN_let_bind_inv ev
            obtain ⟨_, h1, evChk, evRet⟩ := evalExprN_let_wildcard_inv evK
            obtain ⟨_, v1, h2, _, evV1, calChk⟩ := evalExprN_call1_inv evChk
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
            obtain ⟨_, rfl⟩ := hl1
            have hchkFn := ps.hasCheckU16 ww.lw hdu16
            obtain ⟨rfl, h1Eq, ⟨m, hm65, rfl⟩⟩ := TypedGadgets.eval_check_u16
              (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdu16]))) hchkFn calChk.toEvalFn
            subst h1Eq
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            obtain ⟨_, vp, h0, _, evE, calO⟩ := evalExprN_call1_inv evO2F
            obtain ⟨v, hvQ, hb, ext1⟩ := he vp h0 calO.toEvalFn.heap_extends evE
            obtain ⟨n, rfl, hn, hfeq, ext2⟩ := eval_objToField kp
              (ps.hasObjToField ww.lw (Or.inl ho2fF)) (BTVR_obj_inv hb) calO.toEvalFn
            have hnm : n = m := fc.toFieldCompatible.natCast_inj56 hn (Nat.lt_trans hm65 (by decide)) (Aiur.Value.field.inj hfeq.symm)
            subst hnm
            exact ⟨.lit (.nat n), hvQ, .w16 hm65, ext1.trans ext2⟩
          | w32 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
            obtain ⟨ho2u, hdu32⟩ := hMarkObj2U32 h1 (fun _ => rfl)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            simp only [callE, qualifyExprF, qualifyExpr,
              show qualifyName "obj_to_u32" = qualified "obj_to_u32" from rfl,
              Aiur.Generic.Expr.map, List.map] at ev
            obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
            obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
            obtain ⟨ext2, hb32⟩ := eval_objToU32_btvr fc
              (TypedBackward.WordSupport.u32Contracts_of_lib (ww.u32Lib (hu32Tier (Or.inr rfl)))) kp
              (hasU32OfField_big ww.lw ps (hdem.needU32OfField hdu32))
              (hasObjToU32_big ww.lw ps (Or.inl (hfl.needObjToU32 ho2u)))
              hb (fun _ hv => by subst hv; exact TypedBackward.WordSupport.coerceTargetOk_toWord (hTarget _ hvQ)) cal.toEvalFn
            exact ⟨v, hvQ, hb32, ext1.trans ext2⟩
          | w64 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
            have ho2u := hMarkObj2U64 h1 (fun _ => rfl)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            simp only [callE, qualifyExprF, qualifyExpr,
              show qualifyName "obj_to_u64" = qualified "obj_to_u64" from rfl,
              Aiur.Generic.Expr.map, List.map] at ev
            obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
            obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
            obtain ⟨ext2, hb64⟩ := eval_objToU64_btvr fc kp
              (hasObjToU64_big ww.lw ps (Or.inl (hfl.needObjToU64 ho2u))) hb cal.toEvalFn
            exact ⟨v, hvQ, hb64, ext1.trans ext2⟩
          | data d =>
            dsimp only at hco
            by_cases hvd : (bigFast P cert).validDataArr.getD d false = true
            · simp only [hvd, ↓reduceIte] at hco
              obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
              obtain ⟨hs1, _⟩ := bMark_stateLe h1 (fun _ _ => rfl)
                (fun _ => by constructor <;> first | exact id | (intro _; rfl) | (intro h'; simp [h']))
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
              have hdemDC : lp.demand.needDataCoerce = true := by
                apply hdem.needDataCoerce; rw [hs1]
              have hdemU32Of : fast.datasHasW32 = true → lp.demand.needU32OfField = true := fun hdh => by
                apply hdem.needU32OfField; rw [hs1]; exact Bool.or_eq_true_iff.mpr (Or.inr hdh)
              simp only [callE, qualifyExprF, qualifyExpr,
                TypedGadgets.qualifyName_objToDataFnName, Aiur.Generic.Expr.map, List.map] at ev
              obtain ⟨dSub, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
              obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
              obtain ⟨hbData, ext2⟩ :=
                (eval_bigDataCoerce_word_N fc ww ps hbw hwf hdemDC hdemU32Of dSub).2 d vw r hm h' v
                  hvd hb (hTarget v hvQ) cal
              exact ⟨v, hvQ, hbData, ext1.trans ext2⟩
            · simp only [hvd, Bool.false_eq_true, ↓reduceIte] at hco
              exact False.elim (bLift_throw_false hco (fun _ _ => rfl))
          | irr => exact hLiftBase rfl rfl hco (fun _ _ => rfl) (fun _ => Or.inl rfl) (fun h => by cases h) (fun _ => Or.inl (fun h => by cases h))
          | «enum» ind => exact hLiftBase rfl rfl hco (fun _ _ => rfl) (fun _ => Or.inr (Or.inl ⟨ind, rfl⟩)) (fun h => by cases h) (fun _ => Or.inl (fun h => by cases h))
          | obj => simp at hEq
        | w64 =>
          cases rt with
          | obj =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
            have hu2o := hMarkU642Obj h1 (fun _ => rfl)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            simp only [callE, qualifyExprF, qualifyExpr,
              show qualifyName "u64_to_obj" = qualified "u64_to_obj" from rfl,
              Aiur.Generic.Expr.map, List.map] at ev
            obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
            obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
            obtain ⟨ext2, hbObj⟩ := eval_u64ToObj_btvr fc kp
              (hasU64ToObj_big ww.lw ps (Or.inl (hfl.needU64ToObj hu2o))) hb cal.toEvalFn
            exact ⟨v, hvQ, hbObj, ext1.trans ext2⟩
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
            exact hLiftBase rfl rfl hco (fun _ _ => rfl) (fun h => by cases h) (fun _ h => by cases h) (fun _ => Or.inl (fun h => by cases h))
        | data d =>
          cases rt with
          | obj =>
            dsimp only at hco
            by_cases hvd : (bigFast P cert).validDataArr.getD d false = true
            · simp only [hvd, ↓reduceIte] at hco
              obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
              obtain ⟨hs1, _⟩ := bMark_stateLe h1 (fun _ _ => rfl)
                (fun _ => by constructor <;> first | exact id | (intro _; rfl) | (intro h'; simp [h']))
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
              have hdemDC : lp.demand.needDataCoerce = true := by
                apply hdem.needDataCoerce; rw [hs1]
              have hdemU32Of : fast.datasHasW32 = true → lp.demand.needU32OfField = true := fun hdh => by
                apply hdem.needU32OfField; rw [hs1]; exact Bool.or_eq_true_iff.mpr (Or.inr hdh)
              simp only [callE, qualifyExprF, qualifyExpr,
                TypedGadgets.qualifyName_dataToObjFnName, Aiur.Generic.Expr.map, List.map] at ev
              obtain ⟨dSub, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
              obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm cal.toEvalFn.heap_extends evE
              obtain ⟨hbObj, ext2⟩ :=
                (eval_bigDataCoerce_word_N fc ww ps hbw hwf hdemDC hdemU32Of dSub).1 d vw r hm h' v
                  hvd hb cal
              exact ⟨v, hvQ, hbObj, ext1.trans ext2⟩
            · simp only [hvd, Bool.false_eq_true, ↓reduceIte] at hco
              exact False.elim (bLift_throw_false hco (fun _ _ => rfl))
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
            exact hLiftBase rfl rfl hco (fun _ _ => rfl) (fun h => by cases h) (fun h => by cases h) (fun _ => Or.inr (fun h => by cases h))
        | irr | nat _ | w8 | w16 | w32 | «enum» _ =>
          exact hLiftBase rfl rfl hco (fun _ _ => rfl) (fun h => by cases h) (fun h => by cases h) (fun _ => Or.inl (fun h => by cases h))

/-- Non-ext convenient corollary of `eval_coerceBigE_word_ext`. -/
theorem eval_coerceBigE_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {fromR toR : BigRep} {e : Lower.Expr} {st st' : BState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Fir.Val → Prop}
    (hu32Tier : (fromR = .base .w32 ∨ toR = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (hco : coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fromR toR e st = .ok (res, st'))
    (hdem : DemandLe st'.base.demand lp.demand) (hfl : BFlagsLe st' ps.stFinal)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) hm fromR v w0 ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Q v → BCoerceTargetOkWord P cert (scanFeatures P) toR v) :
    ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) h' toR v r ∧ Heap.Extends h h' :=
  eval_coerceBigE_word_ext fc ww ps hbw hwf hu32Tier hco hdem hfl ev (fun w0 hm _ ev0 => he w0 hm ev0) hTarget

/-! ### `EvalExprSplit` Extraction for `coerceBigE` -/

private theorem isUserOrJpName_dataToObj_false (d : Nat) :
    isUserOrJpName (qualifyName (dataToObjFnName d)) = false := by
  have hq := TypedGadgets.qualifyName_dataToObjFnName d
  rw [hq]
  unfold isUserOrJpName qualified dataToObjFnName
  simp [String.toList_append, moduleName]

private theorem isUserOrJpName_objToData_false (d : Nat) :
    isUserOrJpName (qualifyName (objToDataFnName d)) = false := by
  have hq := TypedGadgets.qualifyName_objToDataFnName d
  rw [hq]
  unfold isUserOrJpName qualified objToDataFnName
  simp [String.toList_append, moduleName]

/-- Peel the inner expression `e` out of ANY `BigNatLower.coerceBigE cx fromR toR e` evaluated
under `EvalExprSplit`, delegating base pairs to `TypedBackward.coerceE_split_extract`! -/
theorem coerceBigE_split_extract {cx : BigCx} {world : World F} {u : Nat}
    {fromR toR : BigRep} {e res : Lower.Expr} {st st' : BState}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hco : coerceBigE cx fromR toR e st = .ok (res, st'))
    (ev : EvalExprSplit world isUserOrJpName u locals (qualifyExprF F res) h r h') :
    ∃ w0 hm dCo resVar,
      EvalExprSplit world isUserOrJpName u locals (qualifyExprF F e) h w0 hm ∧
      coerceBigE cx fromR toR (vE "__co") st = .ok (resVar, st') ∧
      EvalExprN world dCo [] (("__co", w0) :: locals) (qualifyExprF F resVar) hm r h' ∧
      Heap.Extends hm h' := by
  have hcoFind : ∀ w0 : SourceValue F,
      (("__co", w0) :: locals).find? (·.1 == "__co") = some ("__co", w0) := fun _ => by simp
  have hCall1 : ∀ {r0 h0'} (nm : String), isUserOrJpName (qualifyName nm) = false →
      EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (callE nm [e])) h r0 h0' →
      ∃ w0 hm dCo, EvalExprSplit world isUserOrJpName u locals (qualifyExprF F e) h w0 hm ∧
        EvalExprN world dCo [] (("__co", w0) :: locals) (qualifyExprF F (callE nm [vE "__co"])) hm r0 h0' ∧
        Heap.Extends hm h0' := by
    intro r0 h0' nm hnot evC
    simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
    obtain ⟨w0, hm, evE, cal⟩ := evalExprSplit_callOther1_inv hnot evC
    obtain ⟨d0, calN⟩ := EvalFnN.ofEvalFn cal
    refine ⟨w0, hm, d0 + 1, evE, ?_, cal.heap_extends⟩
    simp only [callE, vE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map]
    exact .call (Nat.lt_succ_self d0) (.cons (.var (hcoFind w0)) .nil)
      (by simpa [instanceName, Instance.symbol] using calN)
  have hLetCheck : ∀ {r0 h0'} (nm1 nm2 tmp : String),
      isUserOrJpName (qualifyName nm1) = false → isUserOrJpName (qualifyName nm2) = false →
      EvalExprSplit world isUserOrJpName u locals
        (qualifyExprF F (letE tmp (callE nm1 [e]) (seqE (callE nm2 [vE tmp]) (vE tmp)))) h r0 h0' →
      ∃ w0 hm dCo, EvalExprSplit world isUserOrJpName u locals (qualifyExprF F e) h w0 hm ∧
        EvalExprN world dCo [] (("__co", w0) :: locals)
          (qualifyExprF F (letE tmp (callE nm1 [vE "__co"]) (seqE (callE nm2 [vE tmp]) (vE tmp)))) hm r0 h0' ∧
        Heap.Extends hm h0' := by
    intro r0 h0' nm1 nm2 tmp hnot1 hnot2 evL
    simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
      Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evL
    obtain ⟨v1, h1, ev1, evK⟩ := evalExprSplit_let_bind_inv evL
    obtain ⟨w0, hm, evE, cal1⟩ := evalExprSplit_callOther1_inv hnot1 ev1
    obtain ⟨_, h2, ev2, evRet⟩ := evalExprSplit_let_wildcard_inv evK
    obtain ⟨v1', h1', evV1, cal2⟩ := evalExprSplit_callOther1_inv hnot2 ev2
    obtain ⟨hl1, rfl⟩ := evalExprSplit_var_inv evV1
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
    obtain ⟨_, rfl⟩ := hl1
    obtain ⟨hl2, rfl⟩ := evalExprSplit_var_inv evRet
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
    obtain ⟨_, rfl⟩ := hl2
    obtain ⟨d1, cal1N⟩ := EvalFnN.ofEvalFn cal1
    obtain ⟨d2, cal2N⟩ := EvalFnN.ofEvalFn cal2
    let dMax := max d1 d2 + 1
    refine ⟨w0, hm, dMax, evE, ?_, cal1.heap_extends.trans cal2.heap_extends⟩
    simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
      Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
    refine .letValue (bindings := [(tmp, v1)]) (.call (Nat.lt_of_le_of_lt (Nat.le_max_left d1 d2) (Nat.lt_succ_self _))
      (.cons (.var (hcoFind w0)) .nil) (by simpa [instanceName, Instance.symbol] using cal1N))
      (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]) ?_
    refine .letValue (bindings := []) (.call (Nat.lt_of_le_of_lt (Nat.le_max_right d1 d2) (Nat.lt_succ_self _))
      (.cons (.var (value := v1) (by simp only [List.cons_append, List.find?_cons, beq_self_eq_true])) .nil)
      (by simpa [instanceName, Instance.symbol] using cal2N))
      (by simp [World.matchPattern, matchPatternWith, pure, Except.pure])
      (.var (by simp only [List.nil_append, List.cons_append, List.find?_cons, beq_self_eq_true]))
  unfold coerceBigE at hco ⊢
  by_cases hEq : (fromR == toR) = true
  · simp only [hEq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco ⊢
    obtain ⟨rfl, rfl⟩ := hco
    exact ⟨r, h', 0, vE "__co", ev, ⟨rfl, rfl⟩,
      by simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (hcoFind r),
      Heap.Extends.refl _⟩
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hco ⊢
    have hLiftSplit : ∀ {fL : TLowerM Lower.Expr → BLowerM Lower.Expr} {r1 r2 : Rep},
        fL (TypedLower.coerceE cx.base r1 r2 e) st = .ok (res, st') →
        (∀ m s, fL m s = liftBasePub m s) →
        ∃ w0 hm dCo resVar,
          EvalExprSplit world isUserOrJpName u locals (qualifyExprF F e) h w0 hm ∧
          fL (TypedLower.coerceE cx.base r1 r2 (vE "__co")) st = .ok (resVar, st') ∧
          EvalExprN world dCo [] (("__co", w0) :: locals) (qualifyExprF F resVar) hm r h' ∧
          Heap.Extends hm h' := by
      intro fL r1 r2 h0 hfL
      rw [hfL] at h0 ⊢; unfold liftBasePub at h0 ⊢
      cases hb0 : TypedLower.coerceE cx.base r1 r2 e st.base with
      | error _ => simp [hb0] at h0
      | ok p =>
        rcases p with ⟨res0, b'⟩
        simp only [hb0, Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        obtain ⟨w0, hm, dCo, resVar, evE, hcoVar, evCo, ext⟩ :=
          TypedBackward.coerceE_split_extract hb0 ev
        exact ⟨w0, hm, dCo, resVar, evE, by simp [hcoVar], evCo, ext⟩
    cases fromR with
    | bigNat =>
      cases toR with
      | bigNat => simp at hEq
      | base rb =>
        cases rb with
        | irr | «enum» _ | data _ =>
          dsimp only at hco
          exact False.elim (bLift_throw_false hco (fun _ _ => rfl))
        | nat _ =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 "KernelPrim::klimbs_to_field" (by decide) ev
          exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
        | w8 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
          obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hLetCheck "KernelPrim::klimbs_to_field" "check_u8" tmp (by decide) (by decide) ev
          exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, h2, h3, pure, StateT.pure, Except.pure], evCo, ext⟩
        | w16 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
          obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hLetCheck "KernelPrim::klimbs_to_field" "check_u16" tmp (by decide) (by decide) ev
          exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, h2, h3, pure, StateT.pure, Except.pure], evCo, ext⟩
        | w32 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 "KernelPrim::klimbs_to_u32" (by decide) ev
          exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
        | w64 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 "KernelPrim::klimbs_to_u64" (by decide) ev
          exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
        | obj =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 "klimbs_to_obj" (by decide) ev
          exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
    | base rf =>
      cases toR with
      | bigNat =>
        cases rf with
        | nat _ | w8 | w16 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 "KernelPrim::klimbs_of_field" (by decide) ev
          exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
        | w32 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 "KernelPrim::klimbs_of_u32" (by decide) ev
          exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
        | w64 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 "KernelPrim::klimbs_of_u64" (by decide) ev
          exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
        | obj =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 "obj_to_klimbs" (by decide) ev
          exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
        | irr | «enum» _ | data _ =>
          dsimp only at hco
          exact False.elim (bLift_throw_false hco (fun _ _ => rfl))
      | base rt =>
        cases rf with
        | obj =>
          cases rt with
          | nat _ =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 "obj_to_field" (by decide) ev
            exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
          | w8 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
            obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hLetCheck "obj_to_field" "check_u8" tmp (by decide) (by decide) ev
            exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, h2, h3, pure, StateT.pure, Except.pure], evCo, ext⟩
          | w16 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
            obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hLetCheck "obj_to_field" "check_u16" tmp (by decide) (by decide) ev
            exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, h2, h3, pure, StateT.pure, Except.pure], evCo, ext⟩
          | w32 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 "obj_to_u32" (by decide) ev
            exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
          | w64 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 "obj_to_u64" (by decide) ev
            exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
          | data d =>
            by_cases hvd : cx.fast.validDataArr.getD d false = true
            · simp only [hvd, ↓reduceIte] at hco ⊢
              obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
              obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 (objToDataFnName d) (isUserOrJpName_objToData_false d) ev
              exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
            · simp only [hvd, Bool.false_eq_true, ↓reduceIte] at hco
              exact False.elim (bLift_throw_false hco (fun _ _ => rfl))
          | irr | «enum» _ => dsimp only at hco ⊢; exact hLiftSplit hco (fun _ _ => rfl)
          | obj => simp at hEq
        | w64 =>
          cases rt with
          | obj =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 "u64_to_obj" (by decide) ev
            exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ => dsimp only at hco ⊢; exact hLiftSplit hco (fun _ _ => rfl)
        | data d =>
          cases rt with
          | obj =>
            by_cases hvd : cx.fast.validDataArr.getD d false = true
            · simp only [hvd, ↓reduceIte] at hco ⊢
              obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
              obtain ⟨w0, hm, dCo, evE, evCo, ext⟩ := hCall1 (dataToObjFnName d) (isUserOrJpName_dataToObj_false d) ev
              exact ⟨w0, hm, dCo, _, evE, by simp [bind, StateT.bind, Except.bind, h1, pure, StateT.pure, Except.pure], evCo, ext⟩
            · simp only [hvd, Bool.false_eq_true, ↓reduceIte] at hco
              exact False.elim (bLift_throw_false hco (fun _ _ => rfl))
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ => dsimp only at hco ⊢; exact hLiftSplit hco (fun _ _ => rfl)
        | irr | nat _ | w8 | w16 | w32 | «enum» _ => dsimp only at hco ⊢; exact hLiftSplit hco (fun _ _ => rfl)

/-- Full 10×10-rep backward simulation of `BigNatLower.coerceBigE` over `EvalExprSplit`. -/
theorem eval_coerceBigE_word_split {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {u : Nat} {fromR toR : BigRep} {e : Lower.Expr} {st st' : BState} {res : Lower.Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Fir.Val → Prop}
    (hu32Tier : (fromR = .base .w32 ∨ toR = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64)
    (hco : coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fromR toR e st = .ok (res, st'))
    (hdem : DemandLe st'.base.demand lp.demand) (hfl : BFlagsLe st' ps.stFinal)
    (ev : EvalExprSplit world isUserOrJpName u locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, Heap.Extends hm h' → EvalExprSplit world isUserOrJpName u locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) hm fromR v w0 ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Q v → BCoerceTargetOkWord P cert (scanFeatures P) toR v) :
    ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) h' toR v r ∧ Heap.Extends h h' := by
  obtain ⟨w0, hm, dCo, resVar, evE, hcoVar, evCo, extCo⟩ := coerceBigE_split_extract hco ev
  obtain ⟨v, hvQ, hb0, extE⟩ := he w0 hm extCo evE
  obtain ⟨v', hv'Q, hb', _⟩ := eval_coerceBigE_word fc ww ps hbw hwf hu32Tier hcoVar hdem hfl evCo
    (fun w1 h1 evV => by
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evV
      obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨_, rfl⟩ := hl
      exact ⟨v, hvQ, hb0, Heap.Extends.refl _⟩)
    hTarget
  exact ⟨v', hv'Q, hb', extE.trans extCo⟩

/-! ### Word-Capable `tArgBigE` and `tArgBigEs` Backward Soundness -/

/-- Backward simulation of `BigNatLower.tArgBigE` over `EvalExprN` for ALL 10 `BigRep`s
(including `.lit (.nat n), .base .w64` via `WordSupport.eval_u64LitExpr`!). -/
theorem eval_tArgBigE_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {target : BigRep}
    {st st' : BState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hu32Tier : ((∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ target = .base .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : tArgBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm a target st = .ok (e, st'))
    (hdem : DemandLe st'.base.demand lp.demand) (hfl : BFlagsLe st' ps.stFinal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hTarget : ∀ v, a.eval ρ = some v → BCoerceTargetOkWord P cert (scanFeatures P) target v) :
    ∃ v, a.eval ρ = some v ∧ BTVR P cert plan (bigFast P cert) h' target v w ∧ Heap.Extends h h' := by
  have kp : KernelPrimContracts world := ww.lw.kprim ps.planNe
  have hFromRaw : ∀ {ea : Lower.Expr} {ra : BigRep} {s1 : BState},
      tArgBigRaw vm a st = .ok ((ea, ra), s1) →
      coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
        ra target ea s1 = .ok (e, st') →
      ∃ v, a.eval ρ = some v ∧ BTVR P cert plan (bigFast P cert) h' target v w ∧ Heap.Extends h h' := by
    intro ea ra s1 hraw hco
    have hu32' : (ra = .base .w32 ∨ target = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
      intro h32
      rcases h32 with rfl | h2
      · apply hu32Tier; left
        cases a with
        | var x =>
          unfold tArgBigRaw at hraw
          cases hl : vm.lookup x with
          | none => simp [hl] at hraw; exact False.elim (bLift_throw_false hraw (fun _ _ => rfl))
          | some nr =>
            rcases nr with ⟨nx, rx⟩
            simp only [hl] at hraw
            obtain ⟨h1, _⟩ := Prod.mk.inj (Except.ok.inj hraw)
            obtain ⟨_, rfl⟩ := Prod.mk.inj h1
            exact ⟨x, nx, rfl, hl⟩
        | lit l =>
          cases l with
          | nat n =>
            unfold tArgBigRaw at hraw
            by_cases hlt : n < natLimit <;> simp only [hlt, ↓reduceIte] at hraw
            · obtain ⟨h1, _⟩ := Prod.mk.inj (Except.ok.inj hraw); cases (Prod.mk.inj h1).2
            · obtain ⟨_, _, _, hraw⟩ := bBind_inv hraw
              obtain ⟨h1, _⟩ := Prod.mk.inj (Except.ok.inj hraw); cases (Prod.mk.inj h1).2
          | str s =>
            unfold tArgBigRaw at hraw
            obtain ⟨_, _, _, hraw⟩ := bBind_inv hraw
            obtain ⟨h1, _⟩ := Prod.mk.inj (Except.ok.inj hraw); cases (Prod.mk.inj h1).2
        | erased =>
          unfold tArgBigRaw at hraw
          obtain ⟨h1, _⟩ := Prod.mk.inj (Except.ok.inj hraw); cases (Prod.mk.inj h1).2
      · exact hu32Tier (Or.inr h2)
    exact eval_coerceBigE_word fc ww ps hbw hwf hu32' hco hdem hfl ev
      (fun w0 hm ev0 => eval_tArgBigRaw fc kp hraw henv ev0) hTarget
  unfold tArgBigE at ha
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      cases target with
      | bigNat =>
        obtain ⟨_, s1, _, ha⟩ := bBind_inv ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ha)
        obtain ⟨ext, hlimbs⟩ := BigNatProof.evalExprN_bigNatLit_sound fc.toFieldCompatible kp n ev
        exact ⟨.lit (.nat n), rfl, .bigNat hlimbs.toRepLimbs, ext⟩
      | base tr =>
        cases tr with
        | w64 =>
          by_cases hlt : n < 2 ^ 64
          · simp only [hlt, ↓reduceIte] at ha
            obtain ⟨_, s1, h1, ha⟩ := bBind_inv ha
            obtain ⟨hs1, _⟩ := bMark_stateLe h1 (fun _ _ => rfl)
              (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ha)
            have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps
              (hdem.needU64Bitwise (by rw [hs1]))
            obtain ⟨hwu, rfl⟩ := TypedBackward.WordSupport.eval_u64LitExpr fc (ww.u64Extra hu64) ev
            rw [Nat.mod_eq_of_lt (show n < U64.base from hlt)] at hwu
            exact ⟨.lit (.nat n), rfl, .w64 hwu, Heap.Extends.refl _⟩
          · simp only [hlt, ↓reduceIte] at ha
            exact False.elim (bLift_throw_false ha (fun _ _ => rfl))
        | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
          obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := bBind_inv ha
          exact hFromRaw hraw hco
    | str _ =>
      obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := bBind_inv ha
      exact hFromRaw hraw hco
  | var _ | erased =>
    obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := bBind_inv ha
    exact hFromRaw hraw hco

/-- `EvalExprSplit` version of `eval_tArgBigE_word` (since `tArgBigE` emits no user/jp calls,
it peels cleanly via `coerceBigE_split_extract`!). -/
theorem eval_tArgBigE_word_split {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {u : Nat} {vm : BVarMap} {a : Arg} {target : BigRep}
    {st st' : BState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hu32Tier : ((∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ target = .base .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : tArgBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm a target st = .ok (e, st'))
    (hdem : DemandLe st'.base.demand lp.demand) (hfl : BFlagsLe st' ps.stFinal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprSplit world isUserOrJpName u locals (qualifyExprF F e) h w h')
    (hTarget : ∀ v, a.eval ρ = some v → BCoerceTargetOkWord P cert (scanFeatures P) target v) :
    ∃ v, a.eval ρ = some v ∧ BTVR P cert plan (bigFast P cert) h' target v w ∧ Heap.Extends h h' := by
  -- Every expression emitted by `tArgBigRaw` (`vE`, `litE`, `natToKlimbsExpr`, `strE`, `.tuple []`)
  -- and `u64LitExpr` makes only stdlib/KernelPrim calls (`isUserOrJpName = false`), so we convert
  -- via `eval_coerceBigE_word_split` and `EvalExprSplit.toEvalExprN`!
  obtain ⟨dN, evN⟩ := EvalExprN.ofEvalExpr ev.toEvalExpr
  exact eval_tArgBigE_word fc ww ps hbw hwf hu32Tier ha hdem hfl henv evN hTarget

/-- Backward evaluation of a sequence `(as.zip rs).mapM (fun (a, r) => tArgBigE cx vm a r)`
over `EvalArgsN` for ALL 10 `BigRep`s! -/
theorem eval_tArgBigEs_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    (hu32Tier : ∀ (a : Arg) (r : BigRep),
      ((∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ r = .base .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64) :
    ∀ {as : List Arg} {rs : List BigRep} {st st' : BState} {es : List Lower.Expr}
      {h h' : Heap F} {ws : List (SourceValue F)},
      as.length = rs.length →
      (as.zip rs).mapM (m := BLowerM) (fun (a, r) =>
        tArgBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
          vm a r) st = .ok (es, st') →
      DemandLe st'.base.demand lp.demand →
      BFlagsLe st' ps.stFinal →
      BEnvRel P cert plan (bigFast P cert) h vm ρ locals →
      EvalArgsN world dDepth [] locals (es.map (qualifyExprF F)) h ws h' →
      (∀ (i : Nat) (a : Arg) (r : BigRep) (v : Fir.Val), as[i]? = some a → rs[i]? = some r → a.eval ρ = some v →
        BCoerceTargetOkWord P cert (scanFeatures P) r v) →
      ∃ vs, as.mapM (Arg.eval ρ) = some vs ∧
        BTVRs P cert plan (bigFast P cert) h' rs vs ws ∧ Heap.Extends h h' := by
  intro as
  induction as with
  | nil =>
    intro rs st st' es h h' ws hlen hmap _ _ _ evs _
    cases rs with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.zip_nil_left, List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      cases evs
      exact ⟨[], rfl, .nil, Heap.Extends.refl _⟩
  | cons a at_ ih =>
    intro rs st st' es h h' ws hlen hmap hdem hfl henv evs hT
    cases rs with
    | nil => simp at hlen
    | cons r rt =>
      simp only [List.zip_cons_cons, List.mapM_cons] at hmap
      obtain ⟨ea, s1, ha, hmap⟩ := bBind_inv hmap
      obtain ⟨et, s2, ht, hmap⟩ := bBind_inv hmap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hmap)
      have hleTl : BStateLe s1 s2 := mapM_stateLe_B (fun _ _ _ _ _ hm => (tArgBigE_spec hm).1) ht
      cases evs with
      | cons evA evTl =>
        rename_i wa hMid wt
        obtain ⟨va, hva, hbtvrA, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Tier a r) ha
          (hleTl.base.demand.trans hdem) (hleTl.flags.trans hfl) henv evA
          (fun v hv => hT 0 a r v rfl rfl hv)
        obtain ⟨vt, hvt, hbtvrTl, ext2⟩ := ih (by simpa using hlen) ht hdem hfl (henv.extend ext1) evTl
          (fun i a' r' v ha' hr' hv => hT (i + 1) a' r' v ha' hr' hv)
        exact ⟨va :: vt, by simp [hva, hvt], .cons (hbtvrA.extend ext2) hbtvrTl, ext1.trans ext2⟩

end BigWordCoerce


section SharedWordHelpers

variable {F : Type} [Field F] [DecidableEq F]

private def wordRepOfW : IxCC.Src.Width → Rep
  | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64

omit [Field F] [DecidableEq F] in
private theorem mem_of_lookup_eq_some_w {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {a : α} {b : β} (h : xs.lookup a = some b) : (a, b) ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons p tl ih =>
    rcases p with ⟨k, v⟩
    simp only [List.lookup_cons] at h
    by_cases hka : (a == k) = true
    · simp only [hka, Option.some.injEq] at h
      subst h; rw [beq_iff_eq.mp hka]; exact List.mem_cons_self
    · have hkf : (a == k) = false := Bool.eq_false_iff.mpr hka
      simp only [hkf] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem liftBase_inv_w {α : Type} {fL : TLowerM α → BLowerM α} {m : TLowerM α}
    {s0 s1 : BState} {a : α}
    (h : fL m s0 = .ok (a, s1))
    (hf : ∀ (m' : TLowerM α) s, fL m' s =
      match m' s.base with | .ok (x, sb') => .ok (x, { s with base := sb' }) | .error e => .error e) :
    ∃ sb', m s0.base = .ok (a, sb') ∧ s1 = { s0 with base := sb' } := by
  rw [hf] at h
  cases hm : m s0.base with
  | error e => rw [hm] at h; cases h
  | ok p =>
    rcases p with ⟨x, sb'⟩; rw [hm] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨sb', rfl, rfl⟩

/-- Public duplicate of `BigNatLower.wordOutRep` for matcher-free rewriting. -/
private def wordOutRepPubW (w : IxCC.Src.Width) : IxCC.Src.WordOp → Option Rep
  | .convert w' => some (wordRepOfW w')
  | .decEq | .decLt | .decLe | .toNat => none
  | _ => some (wordRepOfW w)

omit [Field F] [DecidableEq F] in
private theorem varBigRep_eq_base_inv_w {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {fid : FunId} {x : Var} {rb : Rep}
    (h : varBigRep cert plan fast fid x = .base rb) :
    fast.repOf ((cert.fn fid).var x) = rb := by
  unfold BigNatWholeProof.varBigRep at h
  cases hr : fast.repOf ((cert.fn fid).var x) with
  | nat _ =>
    rw [hr] at h
    by_cases hb : plan.isBigVar fid x = true
    · simp [hb] at h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, BigRep.base.injEq] at h; exact h
  | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => rw [hr] at h; cases h; rfl


private theorem filterMapM_pure_stateT_w {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (s : BState), (xs.filterMapM (m := BLowerM) (fun a => pure (f a))) s = .ok (xs.filterMap f, s)
  | [], _ => rfl
  | x :: xs, s => by
    rw [List.filterMapM_cons]; simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
    cases hf : f x with
    | none => simp only [List.filterMap_cons, hf]; exact filterMapM_pure_stateT_w f xs s
    | some b =>
      have hrec := filterMapM_pure_stateT_w f xs s
      change (xs.filterMapM (m := BLowerM) (fun a => pure (f a)) s).bind _ = _
      rw [List.filterMap_cons, hf, hrec]; rfl

omit [Field F] [DecidableEq F] in
private theorem repOf_eq_data_inv_w {P : Program} {cert : ShapeCert} {feat : Features}
    {σ : Shape} {d : Nat} (h : repOf P cert feat σ = .data d) :
    σ = .data d ∧ validData P cert d = true := by
  cases σ with
  | data d' =>
    simp only [repOf] at h; split at h
    · cases h; exact ⟨rfl, ‹_›⟩
    · cases h
  | natLt _ =>
    simp only [repOf] at h; split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  | «enum» _ => simp only [repOf] at h; split at h <;> cases h
  | word w => cases w <;> cases h
  | any | irr | nat | «fn» _ _ | inter _ _ | arr _ _ => cases h

end SharedWordHelpers

end IxCC.AiurBackend.BigNatWordBackward
