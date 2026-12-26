import IxCCAiur.BigNatWordRhsCase
import IxCCAiur.BigNatWordPeep
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false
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

open private bLiftPub liftBasePub bFreshLocalPub bMarkPub bMarkBigNatPub bBind_inv bFreshLocal_stateLe bMark_stateLe bLift_throw_false markBigRep_stateLe forIn_markBigRep_stateLe withUnboxedWordArgs_poly tRhsBigE_stateLe tCodeBigE_stateLe tAltsBigE_stateLe tOptBigE_stateLe liftBase_inv_w wordOutRepPubW varBigRep_eq_base_inv_w filterMapM_pure_stateT_w repOf_eq_data_inv_w from IxCCAiur.BigNatWordCore
open private isBigVarArgPub eval_tArgE_w32_w BEnvRel.cons_unused from IxCCAiur.BigNatWordPrim
open private withUnboxedWordArgsPub_go_stateLe matchListWith_attach_eq_w from IxCCAiur.BigNatWordRhsCase
open private PeepLeaf_toPeepInv_w allLitsLtList_iff_w PeepLeaf_var_w PeepInv_callNonTakes_w takesU32Args_of_head_w funName_head_w jpFunName_head_w tBind_inv_w tLift_throw_false_w tMark_inv_w peepLeaf_tArgE_w isTakesU32PrimOp peepInv_tPrimE_w32_w peepLeaf_coerceBigE_w peepInv_coerceBigE_w peepLeaf_tArgBigE_w peepLeaf_mapM_tArgBigE_w peepLeaf_bTrapE_w peepInv_tPrimBigE_w peepInv_tRhsBigE_w collectBigJpCaptures_sub_w bFreshLocals_inv_w retBigRep_eq_base_inv_w from IxCCAiur.BigNatWordPeep

/-! ### Section 7C: BigNat `U32ExprSafeSplit` & `BU32CodeSafeAt` -/

section BigU32Safety

variable {F : Type} [Field F] [DecidableEq F]

private theorem u32ExprSafeSplit_coerceE_w32_w {cx : TCx} {world : World F} {u : Nat}
    {target : Rep} {e0 res : Lower.Expr} {st st' : TState}
    {loc : Environment F Nat} {h : Heap F}
    (he0 : U32ExprSafeSplit world isUserOrJpName u e0 loc h)
    (hco : TypedLower.coerceE cx .w32 target e0 st = .ok (res, st')) :
    U32ExprSafeSplit world isUserOrJpName u res loc h := by
  have hToF : U32ExprSafeSplit world isUserOrJpName u
      (callE "UInt32::compact_field" [callE "UInt32::compact" [e0]]) loc h :=
    ⟨⟨⟨⟨he0, fun _ _ _ => trivial⟩, fun h0 => by simp [Peephole.takesU32Args] at h0⟩,
      fun _ _ _ => trivial⟩, fun h0 => by simp [Peephole.takesU32Args] at h0⟩
  unfold TypedLower.coerceE at hco
  cases target with
  | w32 =>
    simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl⟩ := hco; exact he0
  | nat _ | w8 | w16 =>
    simp [pure] at hco; obtain ⟨rfl, rfl⟩ := hco; exact hToF
  | w64 =>
    obtain ⟨_, s1, _, hco⟩ := tBind_inv_w hco
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
    exact ⟨⟨hToF, fun _ _ _ => trivial⟩, fun h0 => by simp [Peephole.takesU32Args] at h0⟩
  | obj =>
    obtain ⟨_, s1, _, hco⟩ := tBind_inv_w hco
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
    exact ⟨hToF, fun _ _ _ => trivial⟩
  | irr | «enum» _ | data _ =>
    dsimp only at hco; exact False.elim (tLift_throw_false_w (st := st) hco (fun _ _ => rfl))

private theorem u32ExprSafeSplit_coerceBigE_w32_w {cx : BigCx} {world : World F} {u : Nat}
    {toR : BigRep} {e0 res : Lower.Expr} {st st' : BState}
    {loc : Environment F Nat} {h : Heap F}
    (he0 : U32ExprSafeSplit world isUserOrJpName u e0 loc h)
    (hco : coerceBigE cx (.base .w32) toR e0 st = .ok (res, st')) :
    U32ExprSafeSplit world isUserOrJpName u res loc h := by
  unfold coerceBigE at hco
  by_cases heq : (BigRep.base .w32 == toR) = true
  · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl⟩ := hco; exact he0
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hco
    cases toR with
    | bigNat =>
      obtain ⟨_, _, _, hco⟩ := bBind_inv hco
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      exact ⟨⟨he0, fun _ _ _ => trivial⟩, fun h0 => by simp [Peephole.takesU32Args] at h0⟩
    | base rb =>
      dsimp only at hco
      obtain ⟨b', hcoB, rfl⟩ := liftBase_inv_w (fL := liftBasePub) hco (fun _ _ => rfl)
      exact u32ExprSafeSplit_coerceE_w32_w he0 hcoB

private theorem wordArgBoundOk_lt_w32 {cert : ShapeCert} {fsh : FunShapes} {ρ : Env} {a : Arg}
    (hEnvOk : EnvOk cert dummyEnc fsh ρ) (hb : wordArgBoundOk fsh .w32 a = true) :
    ∀ n, a.eval ρ = some (.lit (.nat n)) → n < U32.base := by
  intro n haEv
  cases a with
  | var x =>
    simp only [Arg.eval] at haEv
    have hvok := hEnvOk x (.lit (.nat n)) haEv
    have hlt := Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hb hvok
    cases hlt with | natLt hn => exact hn
  | lit l =>
    cases l with
    | nat m =>
      simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lit.nat.injEq] at haEv; subst haEv
      simp only [wordArgBoundOk, decide_eq_true_eq] at hb; exact hb
    | str _ => simp [wordArgBoundOk] at hb
  | erased => simp [wordArgBoundOk] at hb

private theorem u32ExprSafeSplit_tPrimE_w32_w {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {u : Nat} {fsh : FunShapes} {vm : BVarMap} {wop : IxCC.Src.WordOp}
    {as : List Arg} {target : Rep} {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h : Heap F}
    (hnoBig : ∀ a ∈ as, isBigVarArgPub vm a = false)
    (hnoObj : ∀ a ∈ as, isObjArgPub vm a = false)
    (htier : lp.tier = .u32 ∨ lp.tier = .u64)
    (hWordOk : wordRhsOk fsh (.prim (.word .w32 wop) as) = true)
    (hEnvOk : EnvOk cert dummyEnc fsh ρ)
    (hprim : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm)
      (.word .w32 wop) as target st = .ok (res, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals) :
    U32ExprSafeSplit world isUserOrJpName u res locals h := by
  by_cases h7 : isTakesU32PrimOp (.word .w32 wop) = false
  · obtain ⟨_, _, hnt, _⟩ := peepInv_tPrimE_w32_w (noW32 := false) (fun h0 => by cases h0)
      (fun h0 => by cases h0) (fun h0 => by cases h0) hprim
    exact u32ExprSafeSplit_of_noTakesU32Args (hnt h7)
  · set feat := scanFeatures P
    set cx : TCx := { P, cert, feat, sched }
    have hArgsAllW32 : ∀ {a b : Arg} {xa xb : Lower.Expr} {s1 s2 : TState},
        as = [a, b] → wop ≠ .ofNat →
        TypedLower.tArgE cx (bvmToTvmPub vm) a .w32 st = .ok (xa, s1) →
        TypedLower.tArgE cx (bvmToTvmPub vm) b .w32 s1 = .ok (xb, s2) →
        DemandLe s2.demand lp.demand →
        U32ArgsSafeSplit world isUserOrJpName u [xa, xb] locals h ∧
        U32ArgsAllWordsSplit world isUserOrJpName u [xa, xb] locals h := by
      intro a b xa xb s1 s2 has hne ha hb hdem2
      have hplA := (peepLeaf_tArgE_w (noW32 := false) (fun h0 => by cases h0) (fun h0 => by cases h0) ha).2
      have hplB := (peepLeaf_tArgE_w (noW32 := false) (fun h0 => by cases h0) (fun h0 => by cases h0) hb).2
      have hdem1 : DemandLe s1.demand lp.demand := (TypedBackward.tArgE_spec hb).1.demand.trans hdem2
      have hbd : as.all (wordArgBoundOk fsh .w32) = true := by
        unfold wordRhsOk at hWordOk
        have hneB : (wop == .ofNat) = false := beq_false_of_ne hne
        simp only [Bool.and_eq_true, hneB, Bool.false_or] at hWordOk; exact hWordOk.2
      rw [has] at hbd; simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hbd
      have hMemA : a ∈ as := by rw [has]; exact List.mem_cons_self
      have hMemB : b ∈ as := by rw [has]; exact List.mem_cons_of_mem _ List.mem_cons_self
      refine ⟨⟨u32ExprSafeSplit_of_noTakesU32Args hplA.noTakes,
        fun _ _ _ => ⟨u32ExprSafeSplit_of_noTakesU32Args hplB.noTakes, fun _ _ _ => trivial⟩⟩, ?_⟩
      intro vs h' evArgs
      simp only [List.map_cons, List.map_nil] at evArgs
      cases evArgs with
      | cons evA evRest =>
        cases evRest with
        | cons evB evNil =>
          cases evNil
          obtain ⟨_, evAN⟩ := evA.toEvalExprN
          obtain ⟨_, evBN⟩ := evB.toEvalExprN
          obtain ⟨na, _, hua, ext1⟩ := eval_tArgE_w32_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA)
            htier ha hdem1 henv evAN (wordArgBoundOk_lt_w32 hEnvOk hbd.1)
          obtain ⟨nb, _, hub, _⟩ := eval_tArgE_w32_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB)
            htier hb hdem2 (henv.extend ext1) evBN (wordArgBoundOk_lt_w32 hEnvOk hbd.2)
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨na, hua⟩
          · exact ⟨nb, hub⟩
    unfold TypedLower.tPrimE at hprim
    cases wop with
    | add | sub | lor | xor =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · dsimp only at hprim; exact False.elim (tLift_throw_false_w hprim (fun _ _ => rfl))
      · dsimp only at hprim; exact False.elim (tLift_throw_false_w hprim (fun _ _ => rfl))
      · dsimp only at hprim
        obtain ⟨xa, s1, ha, hprim⟩ := tBind_inv_w hprim
        obtain ⟨xb, s2, hb, hco⟩ := tBind_inv_w hprim
        have hdem2 : DemandLe s2.demand lp.demand := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        obtain ⟨hSafe, hWords⟩ := hArgsAllW32 rfl (by decide) ha hb hdem2
        refine u32ExprSafeSplit_coerceE_w32_w ?_ hco
        exact ⟨hSafe, fun _ => hWords⟩
      · dsimp only at hprim; exact False.elim (tLift_throw_false_w hprim (fun _ _ => rfl))
    | shiftLeft | shiftRight =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · dsimp only at hprim; exact False.elim (tLift_throw_false_w hprim (fun _ _ => rfl))
      · dsimp only at hprim; exact False.elim (tLift_throw_false_w hprim (fun _ _ => rfl))
      · dsimp only at hprim
        obtain ⟨xa, s1, ha, hprim⟩ := tBind_inv_w hprim
        obtain ⟨xb, s2, hb, hprim⟩ := tBind_inv_w hprim
        obtain ⟨_, sM, hM, hco⟩ := tBind_inv_w hprim
        obtain ⟨_, hleM⟩ := tMark_inv_w hM (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        have hdem2 : DemandLe s2.demand lp.demand := (hleM.demand.trans (TypedBackward.coerceE_spec hco).1.demand).trans hdem
        obtain ⟨hSafe, hWords⟩ := hArgsAllW32 rfl (by decide) ha hb hdem2
        refine u32ExprSafeSplit_coerceE_w32_w ?_ hco
        exact ⟨hSafe, fun _ => hWords⟩
      · dsimp only at hprim; exact False.elim (tLift_throw_false_w hprim (fun _ _ => rfl))
    | neg =>
      rcases as with _ | ⟨a, _ | _⟩
      · dsimp only at hprim; exact False.elim (tLift_throw_false_w hprim (fun _ _ => rfl))
      · dsimp only at hprim
        obtain ⟨xa, s1, ha, hco⟩ := tBind_inv_w hprim
        have hplA := (peepLeaf_tArgE_w (noW32 := false) (fun h0 => by cases h0) (fun h0 => by cases h0) ha).2
        have hdem1 : DemandLe s1.demand lp.demand := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hbd : wordArgBoundOk fsh .w32 a = true := by
          simp only [wordRhsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hWordOk; exact hWordOk.2
        refine u32ExprSafeSplit_coerceE_w32_w ?_ hco
        refine ⟨⟨u32ExprSafeSplit_of_noTakesU32Args (by decide),
          fun _ _ _ => ⟨u32ExprSafeSplit_of_noTakesU32Args hplA.noTakes, fun _ _ _ => trivial⟩⟩,
          fun _ vs h' evArgs => ?_⟩
        simp only [List.map_cons, List.map_nil] at evArgs
        cases evArgs with
        | cons ev0 evRest =>
          cases evRest with
          | cons evA evNil =>
            cases evNil
            obtain ⟨_, ev0N⟩ := ev0.toEvalExprN
            have hqf : qualifyName "UInt32::from_field" = "UInt32::from_field" := by decide
            simp only [callE, litE, qualifyExprF, qualifyExpr, hqf,
              Option.map_some, Aiur.Generic.Expr.map, List.map_cons, List.map_nil] at ev0N
            obtain ⟨_, args0, hm0, _, evArgs0, evCall0⟩ := evalExprN_call_inv ev0N
            cases evArgs0 with
            | cons evLit evNil0 =>
              cases evNil0
              obtain ⟨rfl, hhm0⟩ := evalExprN_literal_inv evLit
              rw [hhm0] at evCall0
              obtain ⟨n0, _, _, hu0, hh1⟩ := (ww.u32Lib htier).from_field _ h _ _ (EvalFnN.toEvalFn evCall0)
              rw [hh1] at evA
              obtain ⟨_, evAN⟩ := evA.toEvalExprN
              obtain ⟨na, _, hua, _⟩ := eval_tArgE_w32_w fc ww ps (hnoBig a List.mem_cons_self)
                (hnoObj a List.mem_cons_self) htier ha hdem1 henv evAN (wordArgBoundOk_lt_w32 hEnvOk hbd)
              intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact ⟨n0, hu0⟩
              · exact ⟨na, hua⟩
      · dsimp only at hprim; exact False.elim (tLift_throw_false_w hprim (fun _ _ => rfl))
    | ofNat | toNat | mul | div | mod | land | complement | decEq | decLt | decLe | convert _
    | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
      exact False.elim (h7 rfl)

private theorem u32ExprSafeSplit_tPrimBigE_w32_w {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {u : Nat} {fsh : FunShapes} {vm : BVarMap} {wop : IxCC.Src.WordOp}
    {as : List Arg} {target : BigRep} {st st' : BState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h : Heap F}
    (htier : lp.tier = .u32 ∨ lp.tier = .u64)
    (hWordOk : wordRhsOk fsh (.prim (.word .w32 wop) as) = true)
    (hEnvOk : EnvOk cert dummyEnc fsh ρ)
    (hlocVm : AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1))
    (hprim : tPrimBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm (.word .w32 wop) as target st = .ok (res, st'))
    (hdem : DemandLe st'.base.demand lp.demand) (hfl : BFlagsLe st' ps.stFinal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals) :
    U32ExprSafeSplit world isUserOrJpName u res locals h := by
  by_cases h7 : isTakesU32PrimOp (.word .w32 wop) = false
  · obtain ⟨_, _, hnt⟩ := peepInv_tPrimBigE_w (noW32 := false) (fsh := fsh) (fun h0 => by cases h0)
      (fun h0 => by cases h0) (fun h0 => by cases h0) (fun h0 => by cases h0) hprim
    exact u32ExprSafeSplit_of_noTakesU32Args (hnt h7)
  · set feat := scanFeatures P
    set fast := bigFast P cert
    set cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    have hneOf : wop ≠ .ofNat := fun heq => by subst heq; exact h7 rfl
    have hneTo : wop ≠ .toNat := fun heq => by subst heq; exact h7 rfl
    have hout32 : wordOutRepPubW .w32 wop = some .w32 := by
      cases wop <;> first | rfl | exact False.elim (h7 rfl)
    have hAllBd : ∀ a ∈ as, wordArgBoundOk fsh .w32 a = true := by
      have hbd : as.all (wordArgBoundOk fsh .w32) = true := by
        unfold wordRhsOk at hWordOk
        have hneB : (wop == .ofNat) = false := beq_false_of_ne hneOf
        simp only [Bool.and_eq_true, hneB, Bool.false_or] at hWordOk; exact hWordOk.2
      exact List.all_eq_true.mp hbd
    have hTarget32 : ∀ a ∈ as, ∀ v, a.eval ρ = some v → BCoerceTargetOkWord P cert feat (.base .w32) v := by
      intro a ha v hav
      cases a with
      | var x =>
        simp only [Arg.eval] at hav
        have hlt := Fir.Proof.Shape.leSound dummyEnc cert _ _ _ (hAllBd (.var x) ha) (hEnvOk x v hav)
        cases hlt with | natLt hn => exact Or.inr (Or.inr ⟨.word .w32, rfl, .word hn⟩)
      | lit l =>
        cases l with
        | nat m =>
          simp only [Arg.eval, Option.some.injEq] at hav; subst hav
          have hm := hAllBd (.lit (.nat m)) ha; simp only [wordArgBoundOk, decide_eq_true_eq] at hm
          exact Or.inr (Or.inr ⟨.word .w32, rfl, .word hm⟩)
        | str _ => have := hAllBd (.lit (.str _)) ha; simp [wordArgBoundOk] at this
      | erased => have := hAllBd .erased ha; simp [wordArgBoundOk] at this
    have hGen : ∀ {fUnbox : BigCx → BVarMap → IxCC.Src.Width → List Arg → (BVarMap → List Arg → BLowerM Lower.Expr) → BLowerM Lower.Expr}
        {fWO : IxCC.Src.Width → IxCC.Src.WordOp → Option Rep}
        {fLBw : {α : Type} → TLowerM α → BLowerM α}
        {fErr : {α : Type} → Except String α → BLowerM α}
        {fObj fBig : BVarMap → Arg → Bool},
        (let lowerWord (vm' : BVarMap) (as' : List Arg) : BLowerM Lower.Expr :=
           match fWO .w32 wop with
           | some outR => do
             let e ← fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word .w32 wop) as' outR)
             coerceBigE cx (.base outR) target e
           | none =>
             match (generalizing := false) target with
             | .base tr => fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word .w32 wop) as' tr)
             | .bigNat => fErr (throw "bool word prim targeting bigNat")
         (if as.any (fun a => fObj vm a || fBig vm a) then
           fUnbox cx vm .w32 as lowerWord
         else lowerWord vm as) st = .ok (res, st')) →
        (∀ cx' vm' w' as' k', fUnbox cx' vm' w' as' k' = withUnboxedWordArgsPub cx' vm' w' as' k') →
        (∀ w' o', fWO w' o' = wordOutRepPubW w' o') →
        (∀ {α} (m : TLowerM α) s0, fLBw m s0 = match m s0.base with | .ok (a, sb') => .ok (a, { s0 with base := sb' }) | .error err => .error err) →
        (∀ {α} (x : Except String α) s0, fErr x s0 = match x with | .ok a => .ok (a, s0) | .error err => .error err) →
        (∀ vm' a, fObj vm' a = isObjArgPub vm' a) →
        (∀ vm' a, fBig vm' a = isBigArgPub vm' a) →
        U32ExprSafeSplit world isUserOrJpName u res locals h := by
      intro fUnbox fWO fLBw fErr fObj fBig h0 hfU hfWO hfLBw _ hfObj hfBig
      have hLW : ∀ {vm1 : BVarMap} {as1 : List Arg} {sA sB : BState} {eB : Lower.Expr}
          {locA : Environment F Nat} {hA : Heap F},
          as1 = as →
          (∀ a ∈ as1, isBigVarArgPub vm1 a = false ∧ isObjArgPub vm1 a = false) →
          (match fWO .w32 wop with
           | some outR => do
             let e ← fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm1) (.word .w32 wop) as1 outR)
             coerceBigE cx (.base outR) target e
           | none =>
             match (generalizing := false) target with
             | .base tr => fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm1) (.word .w32 wop) as1 tr)
             | .bigNat => fErr (throw "bool word prim targeting bigNat")) sA = .ok (eB, sB) →
          DemandLe sB.base.demand lp.demand →
          BEnvRel P cert plan fast hA vm1 ρ locA →
          U32ExprSafeSplit world isUserOrJpName u eB locA hA := by
        intro vm1 as1 sA sB eB locA hA has1 hclean hlw hdemB henvA
        subst has1; rw [hfWO, hout32] at hlw; dsimp only at hlw
        obtain ⟨e1, s1, hlb, hco⟩ := bBind_inv hlw
        obtain ⟨b1, hp1, rfl⟩ := liftBase_inv_w (fL := fLBw) hlb hfLBw
        have hdem1 : DemandLe b1.demand lp.demand := (coerceBigE_spec hco).1.base.demand.trans hdemB
        exact u32ExprSafeSplit_coerceBigE_w32_w
          (u32ExprSafeSplit_tPrimE_w32_w fc ww ps (fun a ha => (hclean a ha).1) (fun a ha => (hclean a ha).2)
            htier hWordOk hEnvOk hp1 hdem1 henvA) hco
      have hLWLe : ∀ vm1 as1 sA sB eB,
          (match fWO .w32 wop with
           | some outR => do
             let e ← fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm1) (.word .w32 wop) as1 outR)
             coerceBigE cx (.base outR) target e
           | none =>
             match (generalizing := false) target with
             | .base tr => fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm1) (.word .w32 wop) as1 tr)
             | .bigNat => fErr (throw "bool word prim targeting bigNat")) sA = .ok (eB, sB) →
          BStateLe sA sB := by
        intro vm1 as1 sA sB eB hlw; rw [hfWO, hout32] at hlw; dsimp only at hlw
        obtain ⟨e1, s1, hlb, hco⟩ := bBind_inv hlw
        obtain ⟨b1, hp1, rfl⟩ := liftBase_inv_w (fL := fLBw) hlb hfLBw
        exact BStateLe.trans ⟨(TypedBackward.tPrimE_spec hp1).1, BFlagsLe.withBase _ _⟩ (coerceBigE_spec hco).1
      dsimp only at h0
      by_cases hany : as.any (fun a => fObj vm a || fBig vm a) = true
      · simp only [hany, ↓reduceIte] at h0; rw [hfU] at h0
        have hGo : ∀ (rem : List Arg) (rev : List Arg) (v1 : BVarMap) (sA sB : BState) (eB : Lower.Expr)
            (locA : Environment F Nat) (hA : Heap F),
            rev.reverse ++ rem = as →
            (∀ a ∈ rev, isBigVarArgPub v1 a = false ∧ isObjArgPub v1 a = false) →
            AllLocalLt sA.base.nextLocal (v1.map fun p => p.2.1) →
            withUnboxedWordArgsPub.go cx .w32
              (fun vm' as' => match fWO .w32 wop with
                | some outR => do
                  let e ← fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word .w32 wop) as' outR)
                  coerceBigE cx (.base outR) target e
                | none => match (generalizing := false) target with
                  | .base tr => fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word .w32 wop) as' tr)
                  | .bigNat => fErr (throw "bool word prim targeting bigNat"))
              v1 rev rem sA = .ok (eB, sB) →
            DemandLe sB.base.demand lp.demand → BFlagsLe sB ps.stFinal →
            BEnvRel P cert plan fast hA v1 ρ locA →
            U32ExprSafeSplit world isUserOrJpName u eB locA hA := by
          intro rem; induction rem with
          | nil =>
            intro rev v1 sA sB eB locA hA hrevEq hclean _ hgo hdemB _ henvA
            unfold withUnboxedWordArgsPub.go at hgo
            rw [List.append_nil] at hrevEq
            exact hLW hrevEq (fun a ha => hclean a (List.mem_reverse.mp ha)) hgo hdemB henvA
          | cons a rest ih =>
            intro rev v1 sA sB eB locA hA hrevEq hclean hlocV hgo hdemB hflB henvA
            unfold withUnboxedWordArgsPub.go at hgo
            have hrevNext : (a :: rev).reverse ++ rest = as := by simpa [List.reverse_cons, List.append_assoc] using hrevEq
            have haMem : a ∈ as := by rw [← hrevEq]; simp
            have hStepUnbox : ∀ (x : Var) (nx : String) (rx : BigRep),
                a = .var x → v1.lookup x = some (nx, rx) →
                (do let ux ← bFreshLocalPub
                    let unboxed ← coerceBigE cx rx (.base .w32) (vE nx)
                    let body ← withUnboxedWordArgsPub.go cx .w32
                      (fun vm' as' => match fWO .w32 wop with
                        | some outR => do
                          let e ← fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word .w32 wop) as' outR)
                          coerceBigE cx (.base outR) target e
                        | none => match (generalizing := false) target with
                          | .base tr => fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word .w32 wop) as' tr)
                          | .bigNat => fErr (throw "bool word prim targeting bigNat"))
                      ((x, ux, .base .w32) :: v1) (.var x :: rev) rest
                    pure (letE ux unboxed body)) sA = .ok (eB, sB) →
                U32ExprSafeSplit world isUserOrJpName u eB locA hA := by
              intro x nx rx haEq hlu hdo; subst haEq
              obtain ⟨ux, sF, hf, hdo⟩ := bBind_inv hdo
              obtain ⟨rfl, rfl, hleF⟩ := bFreshLocal_stateLe hf (fun _ => rfl)
              obtain ⟨unb, sU, hu, hdo⟩ := bBind_inv hdo
              obtain ⟨bd, sBd, hbd, hret⟩ := bBind_inv hdo
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
              have hleU := (coerceBigE_spec hu).1
              have hleBd := withUnboxedWordArgsPub_go_stateLe hLWLe rest _ _ _ _ _ hbd
              have hplU := (peepLeaf_coerceBigE_w (noW32 := false) (le_refl _) (fun h0 => by cases h0) (fun h0 => by cases h0)
                (PeepLeaf_var_w nx) hu).2
              refine ⟨u32ExprSafeSplit_of_noTakesU32Args hplU.noTakes, fun w1 hm bs evU hmp => ?_⟩
              simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmp; subst hmp
              obtain ⟨v1Fir, hv1Eq, hb1, ext1⟩ := eval_coerceBigE_word_split fc ww ps hbw hwf (fun _ => htier) hu
                (hleBd.base.demand.trans hdemB) (hleBd.flags.trans hflB) evU
                (fun w0 hm0 _ evV => by
                  obtain ⟨hlx, rfl⟩ := evalExprSplit_var_inv
                    (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evV)
                  obtain ⟨v0, hρ0, hb0⟩ := henvA.rel x nx rx w0 hlu hlx
                  exact ⟨v0, hρ0, hb0, Heap.Extends.refl _⟩)
                (fun v hv => hTarget32 (.var x) haMem v (by simpa [Arg.eval] using hv))
              have hfreshV : localName sA.base.nextLocal ∉ v1.map (fun p => p.2.1) := hlocV.not_mem (le_refl _)
              have hclean' : ∀ b ∈ (Arg.var x :: rev),
                  isBigVarArgPub ((x, localName sA.base.nextLocal, .base .w32) :: v1) b = false ∧
                  isObjArgPub ((x, localName sA.base.nextLocal, .base .w32) :: v1) b = false := by
                intro b hb; rcases List.mem_cons.mp hb with rfl | htl
                · simp [isBigVarArgPub, isObjArgPub]
                · cases b with
                  | lit _ | erased => simp [isBigVarArgPub, isObjArgPub]
                  | var y =>
                    by_cases hyx : y = x
                    · subst hyx; simp [isBigVarArgPub, isObjArgPub]
                    · have hne : (y == x) = false := beq_false_of_ne hyx
                      simpa [isBigVarArgPub, isObjArgPub, List.lookup, hne] using hclean (.var y) htl
              have hlocV' : AllLocalLt sU.base.nextLocal (((x, localName sA.base.nextLocal, .base .w32) :: v1).map fun p => p.2.1) := by
                have hleSU : sA.base.nextLocal + 1 ≤ sU.base.nextLocal := hleU.base.nextLocal
                intro s hs; simp only [List.map_cons, List.mem_cons] at hs
                rcases hs with rfl | htl
                · exact ⟨sA.base.nextLocal, by omega, rfl⟩
                · exact hlocV.mono (by omega) s htl
              exact ih (.var x :: rev) _ sU sBd bd ((localName sA.base.nextLocal, w1) :: locA) hm
                hrevNext hclean' hlocV' hbd hdemB hflB ((henvA.extend ext1).cons_rebind hfreshV hv1Eq hb1)
            cases a with
            | lit l =>
              have hclean' : ∀ b ∈ (Arg.lit l :: rev), isBigVarArgPub v1 b = false ∧ isObjArgPub v1 b = false := by
                intro b hb; rcases List.mem_cons.mp hb with rfl | htl
                · exact ⟨rfl, rfl⟩
                · exact hclean b htl
              exact ih _ v1 sA sB eB locA hA hrevNext hclean' hlocV hgo hdemB hflB henvA
            | erased =>
              have hclean' : ∀ b ∈ (Arg.erased :: rev), isBigVarArgPub v1 b = false ∧ isObjArgPub v1 b = false := by
                intro b hb; rcases List.mem_cons.mp hb with rfl | htl
                · exact ⟨rfl, rfl⟩
                · exact hclean b htl
              exact ih _ v1 sA sB eB locA hA hrevNext hclean' hlocV hgo hdemB hflB henvA
            | var x =>
              cases hlu : v1.lookup x with
              | none =>
                simp only [hlu] at hgo
                have hclean' : ∀ b ∈ (Arg.var x :: rev), isBigVarArgPub v1 b = false ∧ isObjArgPub v1 b = false := by
                  intro b hb; rcases List.mem_cons.mp hb with rfl | htl
                  · simp [isBigVarArgPub, isObjArgPub, hlu]
                  · exact hclean b htl
                exact ih _ v1 sA sB eB locA hA hrevNext hclean' hlocV hgo hdemB hflB henvA
              | some p =>
                rcases p with ⟨nx, rx⟩; simp only [hlu] at hgo
                cases rx with
                | bigNat => exact hStepUnbox x nx .bigNat rfl hlu hgo
                | base rb =>
                  cases rb with
                  | obj => exact hStepUnbox x nx (.base .obj) rfl hlu hgo
                  | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
                    have hclean' : ∀ b ∈ (Arg.var x :: rev), isBigVarArgPub v1 b = false ∧ isObjArgPub v1 b = false := by
                      intro b hb; rcases List.mem_cons.mp hb with rfl | htl
                      · simp [isBigVarArgPub, isObjArgPub, hlu]
                      · exact hclean b htl
                    exact ih _ v1 sA sB eB locA hA hrevNext hclean' hlocV hgo hdemB hflB henvA
        exact hGo as [] vm st st' res locals h rfl (fun _ hm => by cases hm) hlocVm h0 hdem hfl henv
      · simp only [hany, Bool.false_eq_true, ↓reduceIte] at h0
        have hclean : ∀ a ∈ as, isBigVarArgPub vm a = false ∧ isObjArgPub vm a = false := by
          intro a ha
          have hf := Bool.eq_false_iff.mpr hany
          rw [List.any_eq_false] at hf
          have h1 := hf a ha; rw [hfObj, hfBig] at h1
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h1
          refine ⟨?_, h1.1⟩
          cases a with
          | var x =>
            have hb := h1.2; simp only [isBigArgPub, isBigVarArgPub] at hb ⊢
            cases hlu : vm.lookup x with
            | none => rfl
            | some p =>
              simp only [hlu] at hb ⊢
              cases p with
              | mk _ r =>
                cases r with
                | bigNat => simp at hb
                | base _ => rfl
          | lit _ | erased => rfl
        exact hLW rfl hclean h0 hdem henv
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · exact False.elim (hneOf rfl)
    · exact False.elim (hneOf rfl)
    · exact False.elim (hneTo rfl)
    · refine hGen hprim ?_ (fun w' o' => by cases o' <;> cases w' <;> rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      exact withUnboxedWordArgs_poly _ fun _ _ w' _ _ => by cases w' <;> exact ⟨_, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

private theorem u32ArmsSafeSplit_of_forall_w {world : World F} {isUser : String → Bool} {u : Nat}
    {loc : Environment F Nat} {h : Heap F} {vs : SourceValue F} :
    ∀ {arms : List (Lower.Pat × Lower.Expr)},
      (∀ p b, (p, b) ∈ arms → ∀ bs,
        world.matchPattern [] h (qualifyPatF F p) vs = .ok (some bs) →
        U32ExprSafeSplit world isUser u b (bs ++ loc) h) →
      U32ArmsSafeSplit world isUser u arms loc h vs
  | [], _ => trivial
  | (p, b) :: _rest, hall =>
    ⟨fun bs hm => hall p b List.mem_cons_self bs hm,
     fun _ => u32ArmsSafeSplit_of_forall_w fun p' b' hp' => hall p' b' (List.mem_cons_of_mem _ hp')⟩

omit [Field F] in
private theorem matchListWith_wild_w {world : World F} {h : Heap F} :
    ∀ {n : Nat} {vs : List (SourceValue F)} {bs : Environment F Nat},
      matchListWith (World.matchPattern world [] h)
        (List.replicate n (.wildcard : Aiur.Generic.Pattern F)) vs = .ok (some bs) →
      bs = []
  | 0, [], _, hm => by
    simp only [List.replicate_zero, matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm; exact hm.symm
  | 0, _ :: _, _, hm => by simp [matchListWith] at hm
  | _ + 1, [], _, hm => by simp [matchListWith] at hm
  | n + 1, v :: vs, bs, hm => by
    have hwild : World.matchPattern world [] h .wildcard v = .ok (some []) := by
      simp [World.matchPattern, matchPatternWith, pure, Except.pure]
    simp only [List.replicate_succ, matchListWith, hwild, bind, Except.bind] at hm
    cases hr : matchListWith (World.matchPattern world [] h) (List.replicate n .wildcard) vs with
    | error _ => rw [hr] at hm; cases hm
    | ok o =>
      cases o with
      | none => rw [hr] at hm; cases hm
      | some bs' =>
        rw [hr] at hm; simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, List.nil_append] at hm
        rw [← hm]; exact matchListWith_wild_w hr

private theorem matchPattern_construct_wild_w {world : World F} {h : Heap F}
    {enName nm : String} {n : Nat} {vs : SourceValue F} {bs : Environment F Nat}
    (hm : world.matchPattern [] h (qualifyPatF F (.construct (.named enName []) nm (List.replicate n .wildcard))) vs = .ok (some bs)) :
    bs = [] := by
  have hrep : ∀ m, ((List.replicate m (.wildcard : Lower.Pat)).map qualifyPat).map (Aiur.Generic.Pattern.map (Nat.cast (R := F))) =
      List.replicate m (.wildcard : Aiur.Generic.Pattern F) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp only [List.replicate_succ, List.map_cons, qualifyPat, Aiur.Generic.Pattern.map, ih]
  cases vs with
  | field _ | tuple _ | ptr _ _ =>
    simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith] at hm
  | construct en cn args =>
    simp only [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, List.map_nil, hrep, List.length_replicate] at hm
    by_cases hcond : (en != constructorName [] (Ty.named (qualifyName enName) []) || cn != nm || n != args.length) = true
    · simp [hcond, pure, Except.pure] at hm
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hm
      rw [matchListWith_attach_eq_w] at hm; exact matchListWith_wild_w hm

private theorem matchPattern_literal_w {world : World F} {h : Heap F} {k : Nat}
    {v : SourceValue F} {bs : Environment F Nat}
    (hm : world.matchPattern [] h (qualifyPatF F (.literal k)) v = .ok (some bs)) :
    v = .field (k : F) ∧ bs = [] := by
  simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
    matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
  cases v with
  | field x =>
    simp only [Aiur.Pattern.bindings] at hm
    split at hm
    · rename_i heq; simp only [Option.some.injEq] at hm; exact ⟨congrArg Value.field heq.symm, hm.symm⟩
    · cases hm
  | _ => simp [Aiur.Pattern.bindings] at hm

private theorem matchPattern_objBind1_w {world : World F} {h : Heap F} {cn0 nm : String}
    {vs : SourceValue F} {bs : Environment F Nat}
    (hm : world.matchPattern [] h (qualifyPatF F (pC cn0 [.bind nm])) vs = .ok (some bs)) :
    ∃ wq, vs = .construct objQName cn0 [wq] ∧ bs = [(nm, wq)] := by
  cases vs with
  | field _ | tuple _ | ptr _ _ =>
    simp [pC, qualifyPatF, qualifyPat, qualifyTy, objTy, qualifyName_obj,
      Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith] at hm
  | construct en cn args =>
    simp only [pC, qualifyPatF, qualifyPat, qualifyTy, objTy, qualifyName_obj,
      Aiur.Generic.Pattern.map, List.map_cons, List.map_nil, World.matchPattern,
      matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
      List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil] at hm
    by_cases hcond : (en != objQName || cn != cn0 || 1 != args.length) = true
    · simp [hcond, pure, Except.pure] at hm
    · have hcf : (en != objQName || cn != cn0 || 1 != args.length) = false := Bool.eq_false_iff.mpr hcond
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hm
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf
      rcases args with _ | ⟨wq, _ | _⟩
      · simp at hcf
      · rw [matchListWith_attach_eq_w] at hm
        simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
        exact ⟨wq, by rw [hcf.1.1, hcf.1.2], hm.symm⟩
      · simp at hcf

private theorem firstPerKey_nil_subset_w {xs : List (CtorKey × Lower.Expr)} {p : CtorKey × Lower.Expr}
    (hp : p ∈ Lower.firstPerKey [] xs) : p ∈ xs := by
  have aux : ∀ (acc ys : List (CtorKey × Lower.Expr)), p ∈ Lower.firstPerKey acc ys → p ∈ acc ∨ p ∈ ys := by
    intro acc ys; induction ys generalizing acc with
    | nil => intro hm; unfold Lower.firstPerKey at hm; exact Or.inl (List.mem_reverse.mp hm)
    | cons hd tl ih =>
      intro hm; unfold Lower.firstPerKey at hm; split at hm
      · rcases ih acc hm with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · rcases ih (hd :: acc) hm with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h1'
        · exact Or.inr (List.mem_cons_of_mem _ h2)
  exact (aux [] xs hp).elim (fun h0 => by cases h0) id

private theorem u32ExprSafeSplit_tCaseBigE_w {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {world : World F} {boundFids : List FunId}
    (_fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true)
    {u : Nat} {nx : String} {rx retR : BigRep}
    {altEs : List (CtorKey × Lower.Expr)} {dE : Option Lower.Expr}
    {st st' : BState} {res : Lower.Expr}
    {vx : Fir.Val} {wx : SourceValue F} {loc : Environment F Nat} {h : Heap F}
    (hRetValid : ∀ d, retR = .base (.data d) → validData P cert d = true)
    (hu32Tier : rx = .base .w32 → lp.tier = .u32 ∨ lp.tier = .u64)
    (hcase : tCaseBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      nx rx retR altEs dE st = .ok (res, st'))
    (hdem : DemandLe st'.base.demand lp.demand)
    (hloc : loc.find? (·.1 == nx) = some (nx, wx))
    (hbtvr : BTVRScrut P cert plan (bigFast P cert) h rx vx wx)
    (hAltSafe : ∀ k be, (k, be) ∈ altEs →
      ((rx == .bigNat || rx.isFieldNat) = true → P.known.natSucc = some k → ∃ n, vx = .lit (.nat n) ∧ 0 < n) →
      ∀ loc', (loc' = loc ∨ (rx = .base .obj ∧ ∃ kq wq, st.base.nextLocal ≤ kq ∧ loc' = (localName kq, wq) :: loc)) →
      U32ExprSafeSplit world isUserOrJpName u be loc' h)
    (hDSafe : ∀ de, dE = some de →
      ∀ loc', (loc' = loc ∨ (rx = .base .obj ∧ ∃ kq wq, st.base.nextLocal ≤ kq ∧ loc' = (localName kq, wq) :: loc)) →
      U32ExprSafeSplit world isUserOrJpName u de loc' h) :
    U32ExprSafeSplit world isUserOrJpName u res loc h := by
  have hfok := bigWordCoreProgram_fastOk hbw
  have hnp := bigWordCoreProgram_natPinsDistinct hbw
  have kp : KernelPrimContracts world := ww.lw.kprim ps.planNe
  set feat := scanFeatures P
  set fast := bigFast P cert
  set cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  set firsts := Lower.firstPerKey [] altEs
  have hTrapSafe : ∀ {fT : BigCx → BigRep → String → BLowerM Lower.Expr} {msg : String} {s0 s1 : BState} {e0 : Lower.Expr},
      fT cx retR msg s0 = .ok (e0, s1) →
      (∃ fD : Nat → BigCx → BigRep → BLowerM Lower.Expr,
        fT cx retR msg s0 = (do let dv ← fD (cx.base.cert.datas.length + 2) cx retR; pure (seqE (.builtin (.assertEq (assertion msg)) [litE 0, litE 1]) dv)) s0 ∧
        ∀ fuel r' st0, fD fuel cx r' st0 =
          (match r' with
           | .bigNat => do bMarkBigNatPub; pure (callE "KernelPrim::klimbs_nil" [])
           | .base .irr => pure (.tuple [])
           | .base (.nat _) | .base .w8 | .base .w16 => pure (litE 0)
           | .base .w32 => pure (callE "UInt32::from_field" [litE 0])
           | .base .w64 => do bMarkPub fun d => { d with needU64Bitwise := true }; pure (callE "UInt64::from_field" [litE 0])
           | .base (.enum ind) => do
             let some (k :: _) := cx.base.cert.enum? ind | bLiftPub (throw s!"dummy: empty enum {ind}")
             let some (idx, e) := cx.fast.ctorEntry? cx.base.P k | bLiftPub (throw "dummy: missing enum ctor")
             pure (.construct (enumName ind) (some []) (ctorNameOf idx e.key) [])
           | .base (.data d) =>
             match fuel with
             | 0 => bLiftPub (throw s!"dummy: data {d} exceeded depth")
             | fuel' + 1 => do
               let some D := cx.fast.datasArr[d]? | bLiftPub (throw s!"dummy: missing data {d}")
               let indexed := D.ctors.zipIdx
               let basePick :=
                 indexed.find? (fun (((_ : CtorKey), (fl : List Shape)), (_ : Nat)) => fl.all fun s => match cx.fast.repOf s with | .data _ => false | _ => true)
                 |>.orElse fun _ => indexed.find? (fun (((_ : CtorKey), (fl : List Shape)), (_ : Nat)) => fl.all fun s => cx.fast.repOf s != Rep.data d)
               let some ((k, fl), ci) := basePick | bLiftPub (throw s!"dummy: data {d} has no base constructor")
               let some (idx, e) := cx.fast.ctorEntry? cx.base.P k | bLiftPub (throw "dummy: missing data ctor")
               let args ← fl.zipIdx.mapM fun (s, fi) => do
                 let fr := cx.dataFieldRep d ci fi s
                 let dv ← fD fuel' cx fr
                 pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store dv else dv)
               let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx e.key) args
               pure (if cx.isPtrData d then Aiur.Generic.Expr.store node else node)
           | .base .obj => do bMarkPub fun d => { d with needObj := true }; pure erasedE) st0) →
      BStateLe s0 s1 ∧ s1.base.nextLocal = s0.base.nextLocal ∧ ∀ lo' hi', PeepLeaf false lo' hi' e0 :=
    fun ht ⟨_, hTDef, hDDef⟩ => peepLeaf_bTrapE_w hfok (fun h0 => by cases h0) (fun h0 => by cases h0) hRetValid ht hTDef hDDef
  unfold tCaseBigE at hcase
  have hFb : ∀ {fK : Lower.Expr → BLowerM Lower.Expr} {fT : BigCx → BigRep → String → BLowerM Lower.Expr},
      (match dE with | some e => (pure e : BLowerM Lower.Expr) >>= fK | none => fT cx retR "no alternative" >>= fK) st = .ok (res, st') →
      (∀ s0 s1 e0, fT cx retR "no alternative" s0 = .ok (e0, s1) → BStateLe s0 s1 ∧ s1.base.nextLocal = s0.base.nextLocal ∧ ∀ lo' hi', PeepLeaf false lo' hi' e0) →
      ∃ fb s1, BStateLe st s1 ∧ s1.base.nextLocal = st.base.nextLocal ∧
        (∀ loc', (loc' = loc ∨ (rx = .base .obj ∧ ∃ kq wq, st.base.nextLocal ≤ kq ∧ loc' = (localName kq, wq) :: loc)) →
          U32ExprSafeSplit world isUserOrJpName u fb loc' h) ∧ fK fb s1 = .ok (res, st') := by
    intro fK fT h0 hTr; cases dE with
    | some de =>
      obtain ⟨fb, s1, h1, hk⟩ := bBind_inv h0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
      exact ⟨de, st, BStateLe.refl _, rfl, fun loc' hloc' => hDSafe de rfl loc' hloc', hk⟩
    | none =>
      obtain ⟨fb, s1, h1, hk⟩ := bBind_inv h0; obtain ⟨hle1, hnl1, hpl1⟩ := hTr st s1 fb h1
      exact ⟨fb, s1, hle1, hnl1, fun _ _ => u32ExprSafeSplit_of_noTakesU32Args (hpl1 0 0).noTakes, hk⟩
  obtain ⟨fb, sFb, _, hnlFb, hfbS, hcase⟩ := hFb hcase fun _ _ _ ht => hTrapSafe ht
    ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
  dsimp +zetaHave only at hcase
  have hPickSafe : ∀ {ok : Option CtorKey} {sA sB : BState} {eP : Lower.Expr} {fT : BigCx → BigRep → String → BLowerM Lower.Expr},
      ((rx == .bigNat || rx.isFieldNat) = true → ∀ k, ok = some k → P.known.natSucc = some k → ∃ n, vx = .lit (.nat n) ∧ 0 < n) →
      (match ok with
       | some k => pure (((firsts.find? (fun p : CtorKey × Lower.Expr => p.1 == k)).map (fun p : CtorKey × Lower.Expr => p.2)).getD fb)
       | none => fT cx retR "unpinned Nat literal under case") sA = .ok (eP, sB) →
      (∀ s0 s1 e0, fT cx retR "unpinned Nat literal under case" s0 = .ok (e0, s1) → BStateLe s0 s1 ∧ s1.base.nextLocal = s0.base.nextLocal ∧ ∀ lo' hi', PeepLeaf false lo' hi' e0) →
      BStateLe sA sB ∧
      ∀ loc', (loc' = loc ∨ (rx = .base .obj ∧ ∃ kq wq, st.base.nextLocal ≤ kq ∧ loc' = (localName kq, wq) :: loc)) →
        U32ExprSafeSplit world isUserOrJpName u eP loc' h := by
    intro ok sA sB eP _ hNz hp hTr; cases ok with
    | none => obtain ⟨hle, _, hpl⟩ := hTr sA sB eP hp; exact ⟨hle, fun _ _ => u32ExprSafeSplit_of_noTakesU32Args (hpl 0 0).noTakes⟩
    | some k =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
      refine ⟨BStateLe.refl _, fun loc' hloc' => ?_⟩
      cases hfd : firsts.find? (fun p : CtorKey × Lower.Expr => p.1 == k) with
      | none => exact hfbS loc' hloc'
      | some p =>
        simp only [Option.map_some, Option.getD_some]
        have hpk : p.1 = k := beq_iff_eq.mp (by simpa using List.find?_some hfd)
        exact hAltSafe p.1 p.2 (firstPerKey_nil_subset_w (List.mem_of_find?_eq_some hfd))
          (fun hfn hks => hNz hfn k rfl (by rw [← hpk, hks])) loc' hloc'
  cases rx with
  | bigNat =>
    obtain ⟨_, sB, _, hcase⟩ := bBind_inv hcase
    obtain ⟨zBody, sZ, hz, hcase⟩ := bBind_inv hcase
    obtain ⟨sBody, sS, hs, hcase⟩ := bBind_inv hcase
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
    have hzSafe := (hPickSafe (fun _ k hkz hks => by dsimp only [cx] at hkz; simp [natPinsDistinct, hkz, hks] at hnp) hz fun _ _ _ ht =>
      hTrapSafe ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2 loc (Or.inl rfl)
    refine ⟨u32ExprSafeSplit_of_noTakesU32Args (by
      simp [callE, vE, noTakesU32Args, noTakesU32ArgsList, Peephole.takesU32Args]), fun vs h1 evS => ?_⟩
    simp only [callE, vE, qualifyExprF, qualifyExpr,
      show qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" from rfl,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at evS
    obtain ⟨wx0, hm0, evV, calIz⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evS
    obtain ⟨hlu, hhm0⟩ := evalExprSplit_var_inv evV
    rw [hhm0] at calIz; rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlu; obtain ⟨_, rfl⟩ := hlu
    obtain ⟨n0, rfl, hlimbs⟩ := BTVR_bigNat_inv hbtvr
    obtain ⟨rfl, hh1⟩ := kp.nat_is_zero n0 wx h vs h1 hlimbs calIz
    rw [hh1]
    refine ⟨fun bs hm => ?_, fun _ => ⟨fun bs hm => ?_, fun _ => trivial⟩⟩
    · obtain ⟨hf0, rfl⟩ := matchPattern_literal_w hm
      have hpos : 0 < n0 := by
        cases n0 with
        | zero => simp at hf0
        | succ m => exact Nat.succ_pos m
      have hsSafe := (hPickSafe (fun _ _ _ _ => ⟨n0, rfl, hpos⟩) hs fun _ _ _ ht =>
        hTrapSafe ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2 loc (Or.inl rfl)
      simpa using hsSafe
    · simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
      subst hm; simpa using hzSafe
  | base rb =>
    cases rb with
    | irr =>
      dsimp only at hcase
      exact u32ExprSafeSplit_of_noTakesU32Args ((hTrapSafe hcase ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2.2 0 0).noTakes
    | nat _ | w8 | w16 =>
      obtain ⟨zBody, sZ, hz, hcase⟩ := bBind_inv hcase
      obtain ⟨sBody, sS, hs, hcase⟩ := bBind_inv hcase
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
      have hzSafe := (hPickSafe (fun _ k hkz hks => by dsimp only [cx] at hkz; simp [natPinsDistinct, hkz, hks] at hnp) hz fun _ _ _ ht =>
        hTrapSafe ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2 loc (Or.inl rfl)
      refine ⟨trivial, fun vs h1 evS => ?_⟩
      obtain ⟨hlu, hh1⟩ := evalExprSplit_var_inv (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evS)
      rw [hh1]; rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlu; obtain ⟨_, rfl⟩ := hlu
      refine ⟨fun bs hm => ?_, fun hnone => ⟨fun bs hm => ?_, fun _ => trivial⟩⟩
      · obtain ⟨_, rfl⟩ := matchPattern_literal_w hm; simpa using hzSafe
      · simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm; subst hm
        have hpos : ∃ n, vx = .lit (.nat n) ∧ 0 < n := by
          obtain ⟨n, _, _, rfl, rfl⟩ := BTVR.fieldNat_inv rfl hbtvr
          cases n with
          | zero => simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hnone
          | succ m => exact ⟨m + 1, rfl, Nat.succ_pos m⟩
        have hsSafe := (hPickSafe (fun _ _ _ _ => hpos) hs fun _ _ _ ht =>
          hTrapSafe ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2 loc (Or.inl rfl)
        simpa using hsSafe
    | w32 =>
      obtain ⟨zBody, sZ, hz, hcase⟩ := bBind_inv hcase
      obtain ⟨sBody, sS, hs, hcase⟩ := bBind_inv hcase
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
      have hzS := (hPickSafe (fun hfn => by simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn) hz fun _ _ _ ht =>
        hTrapSafe ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2 loc (Or.inl rfl)
      have hsS := (hPickSafe (fun hfn => by simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn) hs fun _ _ _ ht =>
        hTrapSafe ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2 loc (Or.inl rfl)
      have htier := hu32Tier rfl
      refine ⟨u32ExprSafeSplit_of_noTakesU32Args (by
        show noTakesU32Args (callE "UInt32::compact_field" [callE "UInt32::compact" [vE nx]]) = true
        simp [callE, vE, noTakesU32Args, noTakesU32ArgsList, Peephole.takesU32Args]), fun vs h1 evS => ?_⟩
      change EvalExprSplit world isUserOrJpName u loc
        (qualifyExprF F (callE "UInt32::compact_field" [callE "UInt32::compact" [vE nx]])) h vs h1 at evS
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
        show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evS
      obtain ⟨vc, hmid, evC, calCf⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evS
      obtain ⟨wx0, hm0, evV, calC⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evC
      obtain ⟨hlu, hhm0⟩ := evalExprSplit_var_inv evV
      rw [hhm0] at calC; rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlu; obtain ⟨_, rfl⟩ := hlu
      obtain ⟨n0, hu0, _⟩ := BTVR_w32_inv hbtvr
      obtain ⟨rfl, hhmid⟩ := (ww.u32Lib htier).compact n0 _ h vc hmid hu0 calC
      rw [hhmid] at calCf
      obtain ⟨rfl, hh1⟩ := (ww.u32Lib htier).compact_field (.field (n0 : F)) h vs h1 calCf
      rw [hh1]
      refine ⟨fun bs hm => ?_, fun _ => ⟨fun bs hm => ?_, fun _ => trivial⟩⟩
      · obtain ⟨_, rfl⟩ := matchPattern_literal_w hm; simpa using hzS
      · simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm; subst hm; simpa using hsS
    | w64 =>
      obtain ⟨_, sM, hM, hcase⟩ := bBind_inv hcase
      obtain ⟨hdemM, _⟩ := bMark_stateLe hM (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨zBody, sZ, hz, hcase⟩ := bBind_inv hcase
      obtain ⟨sBody, sS, hs, hcase⟩ := bBind_inv hcase
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
      obtain ⟨hle2, hzS⟩ := hPickSafe (fun hfn => by simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn) hz fun _ _ _ ht =>
        hTrapSafe ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
      obtain ⟨hle3, hsS⟩ := hPickSafe (fun hfn => by simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn) hs fun _ _ _ ht =>
        hTrapSafe ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
      have ht64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps
        (((hle2.trans hle3).base.demand.trans hdem).needU64Bitwise (by rw [hdemM]))
      refine ⟨u32ExprSafeSplit_of_noTakesU32Args (by
        simp [callE, vE, noTakesU32Args, noTakesU32ArgsList, Peephole.takesU32Args]), fun vs h1 evS => ?_⟩
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::is_zero" = "UInt64::is_zero" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evS
      obtain ⟨wx0, hm0, evV, calIz⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evS
      obtain ⟨hlu, hhm0⟩ := evalExprSplit_var_inv evV
      rw [hhm0] at calIz; rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlu; obtain ⟨_, rfl⟩ := hlu
      obtain ⟨n0, hu0, _⟩ := BTVR_w64_inv hbtvr
      obtain ⟨rfl, hh1⟩ := (ww.lw.u64 ht64).is_zero n0 _ h vs h1 hu0 calIz
      rw [hh1]
      refine ⟨fun bs hm => ?_, fun _ => ⟨fun bs hm => ?_, fun _ => trivial⟩⟩
      · obtain ⟨_, rfl⟩ := matchPattern_literal_w hm; simpa using hzS loc (Or.inl rfl)
      · simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm; subst hm; simpa using hsS loc (Or.inl rfl)
    | «enum» ind =>
      cases hE : cx.base.cert.enum? ind with
      | none => simp only [hE] at hcase; exact False.elim (bLift_throw_false hcase (fun _ _ => rfl))
      | some ks =>
        simp only [hE] at hcase; obtain ⟨arms, sA, hmap, hcase⟩ := bBind_inv hcase
        let g : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
          if ks.contains k then match cx.fast.ctorEntry? cx.base.P k with
            | some (idx, entry) => some (.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body)
            | none => none
          else none
        have hfn : (fun (k, body) => (if ks.contains k then match cx.fast.ctorEntry? cx.base.P k with
            | some (idx, entry) => pure (some (.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body))
            | none => pure none else pure none : BLowerM (Option (Lower.Pat × Lower.Expr)))) = fun x => pure (g x) := by
          funext ⟨k, b⟩; dsimp only [g]; cases ks.contains k <;> [rfl; cases cx.fast.ctorEntry? cx.base.P k <;> rfl]
        have hm1 : (firsts.filterMapM (m := BLowerM) fun x => pure (g x)) sFb = .ok (arms, sA) := by rw [← hfn]; exact hmap
        rw [filterMapM_pure_stateT_w] at hm1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm1)
        let dfltArm : List (Lower.Pat × Lower.Expr) := match (generalizing := false) dE with | some e => [(.wildcard, e)] | none => []
        change ((if (firsts.filterMap g ++ dfltArm).isEmpty = true then _ else pure (matchE (vE nx) (firsts.filterMap g ++ dfltArm))) : BLowerM Lower.Expr) sFb = .ok (res, st') at hcase
        by_cases hemp : (firsts.filterMap g ++ dfltArm).isEmpty = true
        · simp only [hemp, ↓reduceIte] at hcase
          exact u32ExprSafeSplit_of_noTakesU32Args ((hTrapSafe hcase ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2.2 0 0).noTakes
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hcase; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
          refine ⟨trivial, fun vs h1 evS => ?_⟩
          obtain ⟨_, rfl⟩ := evalExprSplit_var_inv (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evS)
          refine u32ArmsSafeSplit_of_forall_w fun p b hp bs hm => ?_
          rcases List.mem_append.mp hp with hp1 | hp2
          · obtain ⟨⟨k, body⟩, hkMem, hga⟩ := List.mem_filterMap.mp hp1; dsimp only [g] at hga
            split at hga
            · cases hce : cx.fast.ctorEntry? cx.base.P k with
              | none => simp [hce] at hga
              | some ie =>
                rcases ie with ⟨idx, entry⟩; simp only [hce, Option.some.injEq, Prod.mk.injEq] at hga
                obtain ⟨rfl, rfl⟩ := hga
                have hbs := matchPattern_construct_wild_w (n := 0) hm; subst hbs
                simpa using hAltSafe k body (firstPerKey_nil_subset_w hkMem) (fun hfn => by simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn) loc (Or.inl rfl)
            · cases hga
          · dsimp only [dfltArm] at hp2; cases dE with
            | none => cases hp2
            | some de =>
              simp only [List.mem_singleton, Prod.mk.injEq] at hp2; obtain ⟨rfl, rfl⟩ := hp2
              simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
              subst hm; simpa using hDSafe b rfl loc (Or.inl rfl)
    | data did =>
      cases hD0 : cx.fast.datasArr[did]? with
      | none => simp only [hD0] at hcase; exact False.elim (bLift_throw_false hcase (fun _ _ => rfl))
      | some D =>
        simp only [hD0] at hcase; obtain ⟨arms, sA, hmap, hcase⟩ := bBind_inv hcase
        let g : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
          if D.ctors.any (·.1 == k) then match cx.fast.ctorEntry? cx.base.P k with
            | some (idx, entry) => some (.construct (.named (dataName did) []) (ctorNameOf idx entry.key) (List.replicate entry.arity .wildcard), body)
            | none => none
          else none
        have hfn : (fun (k, body) => (if D.ctors.any (·.1 == k) then match cx.fast.ctorEntry? cx.base.P k with
            | some (idx, entry) => pure (some (.construct (.named (dataName did) []) (ctorNameOf idx entry.key) (List.replicate entry.arity .wildcard), body))
            | none => pure none else pure none : BLowerM (Option (Lower.Pat × Lower.Expr)))) = fun x => pure (g x) := by
          funext ⟨k, b⟩; dsimp only [g]; cases D.ctors.any (·.1 == k) <;> [rfl; cases cx.fast.ctorEntry? cx.base.P k <;> rfl]
        have hm1 : (firsts.filterMapM (m := BLowerM) fun x => pure (g x)) sFb = .ok (arms, sA) := by rw [← hfn]; exact hmap
        rw [filterMapM_pure_stateT_w] at hm1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm1)
        let dfltArm : List (Lower.Pat × Lower.Expr) := match (generalizing := false) dE with | some e => [(.wildcard, e)] | none => []
        change ((if (firsts.filterMap g ++ dfltArm).isEmpty = true then _ else pure (matchE (vE nx) (firsts.filterMap g ++ dfltArm))) : BLowerM Lower.Expr) sFb = .ok (res, st') at hcase
        by_cases hemp : (firsts.filterMap g ++ dfltArm).isEmpty = true
        · simp only [hemp, ↓reduceIte] at hcase
          exact u32ExprSafeSplit_of_noTakesU32Args ((hTrapSafe hcase ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2.2 0 0).noTakes
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hcase; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
          refine ⟨trivial, fun vs h1 evS => ?_⟩
          obtain ⟨_, rfl⟩ := evalExprSplit_var_inv (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evS)
          refine u32ArmsSafeSplit_of_forall_w fun p b hp bs hm => ?_
          rcases List.mem_append.mp hp with hp1 | hp2
          · obtain ⟨⟨k, body⟩, hkMem, hga⟩ := List.mem_filterMap.mp hp1; dsimp only [g] at hga
            split at hga
            · cases hce : cx.fast.ctorEntry? cx.base.P k with
              | none => simp [hce] at hga
              | some ie =>
                rcases ie with ⟨idx, entry⟩; simp only [hce, Option.some.injEq, Prod.mk.injEq] at hga
                obtain ⟨rfl, rfl⟩ := hga
                have hbs := matchPattern_construct_wild_w hm; subst hbs
                simpa using hAltSafe k body (firstPerKey_nil_subset_w hkMem) (fun hfn => by simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn) loc (Or.inl rfl)
            · cases hga
          · dsimp only [dfltArm] at hp2; cases dE with
            | none => cases hp2
            | some de =>
              simp only [List.mem_singleton, Prod.mk.injEq] at hp2; obtain ⟨rfl, rfl⟩ := hp2
              simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
              subst hm; simpa using hDSafe b rfl loc (Or.inl rfl)
    | obj =>
      obtain ⟨_, sM, hM, hcase⟩ := bBind_inv hcase
      obtain ⟨rfl, _⟩ := bMark_stateLe hM (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨erTr, sE, her, hcase⟩ := bBind_inv hcase
      obtain ⟨stTr, sSt, hst, hcase⟩ := bBind_inv hcase
      obtain ⟨_, hnlE, hplEr⟩ := hTrapSafe her ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
      obtain ⟨_, hnlSt, hplSt⟩ := hTrapSafe hst ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
      have hCtorMem : ∀ (fs : List (CtorKey × Lower.Expr)), (∀ p ∈ fs, p ∈ altEs) →
          ∀ p b, (p, b) ∈ Lower.ctorArms ⟨cx.base.P⟩ fs →
            (∃ nm ar, p = .construct (.named "Obj" []) nm (List.replicate ar .wildcard)) ∧ ∃ k, (k, b) ∈ altEs := by
        intro fs; induction fs with
        | nil => intro _ _ _ h0; cases h0
        | cons q tl ih =>
          rcases q with ⟨k, body⟩; intro hfs p b hm; simp only [Lower.ctorArms] at hm
          cases hce : Lower.Cx.ctorEntry? ⟨cx.base.P⟩ k with
          | none => simp only [hce] at hm; exact ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx)) p b hm
          | some ie =>
            rcases ie with ⟨idx, entry⟩; simp only [hce, List.mem_cons, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩ | htl
            · exact ⟨⟨ctorNameOf idx entry.key, entry.arity, rfl⟩, k, hfs (k, b) List.mem_cons_self⟩
            · exact ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx)) p b htl
      have hCM := hCtorMem firsts fun _ hp => firstPerKey_nil_subset_w hp
      split at hcase
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
        refine ⟨trivial, fun vs h1 evS => ?_⟩
        obtain ⟨_, hh1⟩ := evalExprSplit_var_inv (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evS)
        rw [hh1]
        refine u32ArmsSafeSplit_of_forall_w fun p b hp bs hm => ?_
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with (hp1 | heq | heq) | hp2
        · obtain ⟨⟨nm, ar, rfl⟩, k, hkMem⟩ := hCM p b hp1
          have hbs := matchPattern_construct_wild_w hm; subst hbs
          simpa using hAltSafe k b hkMem (fun hfn => by simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn) loc (Or.inl rfl)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hbs := matchPattern_construct_wild_w (n := 0) hm; subst hbs
          simpa using u32ExprSafeSplit_of_noTakesU32Args (world := world) (isUser := isUserOrJpName) (u := u) (loc := loc) (h := h) (hplEr 0 0).noTakes
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hbs := matchPattern_construct_wild_w (n := 1) hm; subst hbs
          simpa using u32ExprSafeSplit_of_noTakesU32Args (world := world) (isUser := isUserOrJpName) (u := u) (loc := loc) (h := h) (hplSt 0 0).noTakes
        · cases hd : dE with
          | none => simp [hd] at hp2
          | some de =>
            simp only [hd, List.mem_singleton, Prod.mk.injEq] at hp2; obtain ⟨rfl, rfl⟩ := hp2
            simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
            subst hm; simpa using hDSafe b hd loc (Or.inl rfl)
      · obtain ⟨_, sB, hB, hcase⟩ := bBind_inv hcase
        have hnlB : sB.base.nextLocal = st.base.nextLocal := by
          have aux : ∀ (fM : BLowerM Unit), fM sSt = .ok ((), sB) → (∀ s, fM s = bMarkBigNatPub s) → sB.base.nextLocal = sSt.base.nextLocal :=
            fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
          rw [aux _ hB (fun _ => rfl), hnlSt, hnlE, hnlFb]
        obtain ⟨q, sQ, hq, hcase⟩ := bBind_inv hcase; obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe hq (fun _ => rfl)
        obtain ⟨qbn, sQbn, hqbn, hcase⟩ := bBind_inv hcase; obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe hqbn (fun _ => rfl)
        obtain ⟨zBody, sZ, hz, hcase⟩ := bBind_inv hcase
        obtain ⟨sBody, sS, hs, hcase⟩ := bBind_inv hcase
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
        have hzS := (hPickSafe (fun hfn => by simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn) hz fun _ _ _ ht =>
          hTrapSafe ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2
        have hsS := (hPickSafe (fun hfn => by simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn) hs fun _ _ _ ht =>
          hTrapSafe ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2
        refine ⟨trivial, fun vs h1 evS => ?_⟩
        obtain ⟨hlu, hh1⟩ := evalExprSplit_var_inv (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evS)
        rw [hh1]; rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlu; obtain ⟨_, rfl⟩ := hlu
        refine u32ArmsSafeSplit_of_forall_w fun p b hp bs hm => ?_
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with (hp1 | heq | heq | heq | heq) | hp2
        · obtain ⟨⟨nm, ar, rfl⟩, k, hkMem⟩ := hCM p b hp1
          have hbs := matchPattern_construct_wild_w hm; subst hbs
          simpa using hAltSafe k b hkMem (fun hfn => by simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn) loc (Or.inl rfl)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          obtain ⟨wq, _, rfl⟩ := matchPattern_objBind1_w (cn0 := "N") hm
          have hloc' : (localName sB.base.nextLocal, wq) :: loc = loc ∨
              (BigRep.base .obj = .base .obj ∧ ∃ kq wq', st.base.nextLocal ≤ kq ∧ (localName sB.base.nextLocal, wq) :: loc = (localName kq, wq') :: loc) :=
            Or.inr ⟨rfl, sB.base.nextLocal, wq, by omega, rfl⟩
          refine ⟨trivial, fun vs2 h2 ev2 => ?_⟩
          obtain ⟨_, hh2⟩ := evalExprSplit_var_inv (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using ev2)
          rw [hh2]
          refine ⟨fun bs2 hm2 => ?_, fun _ => ⟨fun bs2 hm2 => ?_, fun _ => trivial⟩⟩
          · obtain ⟨_, rfl⟩ := matchPattern_literal_w hm2; simpa using hzS _ hloc'
          · simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm2
            subst hm2; simpa using hsS _ hloc'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          obtain ⟨wq, hwxBN, rfl⟩ := matchPattern_objBind1_w (cn0 := "BN") hm
          have hloc' : (localName (sB.base.nextLocal + 1), wq) :: loc = loc ∨
              (BigRep.base .obj = .base .obj ∧ ∃ kq wq', st.base.nextLocal ≤ kq ∧ (localName (sB.base.nextLocal + 1), wq) :: loc = (localName kq, wq') :: loc) :=
            Or.inr ⟨rfl, sB.base.nextLocal + 1, wq, by omega, rfl⟩
          have hlimbs : ∃ n0, RepLimbs h n0 wq := by
            cases hbtvr with
            | obj hvr =>
              cases hvr with
              | natBig hl =>
                injection hwxBN with _ _ hargs
                injection hargs with hwqEq _
                exact ⟨_, hwqEq ▸ hl⟩
              | erased | nat _ | str _ =>
                injection hwxBN with _ hcn _
                exact False.elim (by exact absurd hcn (by decide))
              | ctor _ _ _ _ =>
                injection hwxBN with _ hcn _
                exact False.elim (ctorNameOf_ne_BN _ _ hcn)
          obtain ⟨n0, hlimbs⟩ := hlimbs
          refine ⟨u32ExprSafeSplit_of_noTakesU32Args (by
            simp [callE, vE, noTakesU32Args, noTakesU32ArgsList, Peephole.takesU32Args]), fun vs2 h2 ev2 => ?_⟩
          simp only [callE, vE, qualifyExprF, qualifyExpr,
            show qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at ev2
          obtain ⟨wq0, hm0, evV, calIz⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) ev2
          obtain ⟨hlu2, hhm0⟩ := evalExprSplit_var_inv evV
          rw [hhm0] at calIz
          simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlu2
          obtain ⟨_, rfl⟩ := hlu2
          obtain ⟨rfl, hh2⟩ := kp.nat_is_zero n0 wq h vs2 h2 hlimbs calIz
          rw [hh2]
          refine ⟨fun bs2 hm2 => ?_, fun _ => ⟨fun bs2 hm2 => ?_, fun _ => trivial⟩⟩
          · obtain ⟨_, rfl⟩ := matchPattern_literal_w hm2; simpa using hsS _ hloc'
          · simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm2
            subst hm2; simpa using hzS _ hloc'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hbs := matchPattern_construct_wild_w (n := 0) hm; subst hbs
          simpa using u32ExprSafeSplit_of_noTakesU32Args (world := world) (isUser := isUserOrJpName) (u := u) (loc := loc) (h := h) (hplEr 0 0).noTakes
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hbs := matchPattern_construct_wild_w (n := 1) hm; subst hbs
          simpa using u32ExprSafeSplit_of_noTakesU32Args (world := world) (isUser := isUserOrJpName) (u := u) (loc := loc) (h := h) (hplSt 0 0).noTakes
        · cases hd : dE with
          | none => simp [hd] at hp2
          | some de =>
            simp only [hd, List.mem_singleton, Prod.mk.injEq] at hp2; obtain ⟨rfl, rfl⟩ := hp2
            simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
            subst hm; simpa using hDSafe b hd loc (Or.inl rfl)

private theorem u32ExprSafeSplit_tCaseBigE_none_w {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan} {world : World F}
    (hfok : fastRepEnvWordOk P cert (scanFeatures P) (bigFast P cert) = true)
    {u : Nat} {nx : String} {rx retR : BigRep}
    {altEs : List (CtorKey × Lower.Expr)} {dE : Option Lower.Expr}
    {st st' : BState} {res : Lower.Expr} {loc : Environment F Nat} {h : Heap F}
    (hRetValid : ∀ d, retR = .base (.data d) → validData P cert d = true)
    (hcase : tCaseBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      nx rx retR altEs dE st = .ok (res, st'))
    (hnone : loc.find? (·.1 == nx) = none) :
    U32ExprSafeSplit world isUserOrJpName u res loc h := by
  set cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  have hvarFalse : ∀ {vs : SourceValue F} {h1 : Heap F},
      EvalExprSplit world isUserOrJpName u loc (.var nx) h vs h1 → False := fun evS => by
    obtain ⟨hlx, _⟩ := evalExprSplit_var_inv evS
    rw [hnone] at hlx; cases hlx
  have hvarFalseE : ∀ {vs : SourceValue F} {h1 : Heap F},
      EvalExprSplit world isUserOrJpName u loc (qualifyExprF F (vE nx)) h vs h1 → False := fun evS =>
    hvarFalse (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evS)
  have hTrapSafe : ∀ {fT : BigCx → BigRep → String → BLowerM Lower.Expr} {msg : String} {s0 s1 : BState} {e0 : Lower.Expr},
      fT cx retR msg s0 = .ok (e0, s1) →
      (∃ fD : Nat → BigCx → BigRep → BLowerM Lower.Expr,
        fT cx retR msg s0 = (do let dv ← fD (cx.base.cert.datas.length + 2) cx retR; pure (seqE (.builtin (.assertEq (assertion msg)) [litE 0, litE 1]) dv)) s0 ∧
        ∀ fuel r' st0, fD fuel cx r' st0 =
          (match r' with
           | .bigNat => do bMarkBigNatPub; pure (callE "KernelPrim::klimbs_nil" [])
           | .base .irr => pure (.tuple [])
           | .base (.nat _) | .base .w8 | .base .w16 => pure (litE 0)
           | .base .w32 => pure (callE "UInt32::from_field" [litE 0])
           | .base .w64 => do bMarkPub fun d => { d with needU64Bitwise := true }; pure (callE "UInt64::from_field" [litE 0])
           | .base (.enum ind) => do
             let some (k :: _) := cx.base.cert.enum? ind | bLiftPub (throw s!"dummy: empty enum {ind}")
             let some (idx, e) := cx.fast.ctorEntry? cx.base.P k | bLiftPub (throw "dummy: missing enum ctor")
             pure (.construct (enumName ind) (some []) (ctorNameOf idx e.key) [])
           | .base (.data d) =>
             match fuel with
             | 0 => bLiftPub (throw s!"dummy: data {d} exceeded depth")
             | fuel' + 1 => do
               let some D := cx.fast.datasArr[d]? | bLiftPub (throw s!"dummy: missing data {d}")
               let indexed := D.ctors.zipIdx
               let basePick :=
                 indexed.find? (fun (((_ : CtorKey), (fl : List Shape)), (_ : Nat)) => fl.all fun s => match cx.fast.repOf s with | .data _ => false | _ => true)
                 |>.orElse fun _ => indexed.find? (fun (((_ : CtorKey), (fl : List Shape)), (_ : Nat)) => fl.all fun s => cx.fast.repOf s != Rep.data d)
               let some ((k, fl), ci) := basePick | bLiftPub (throw s!"dummy: data {d} has no base constructor")
               let some (idx, e) := cx.fast.ctorEntry? cx.base.P k | bLiftPub (throw "dummy: missing data ctor")
               let args ← fl.zipIdx.mapM fun (s, fi) => do
                 let fr := cx.dataFieldRep d ci fi s
                 let dv ← fD fuel' cx fr
                 pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store dv else dv)
               let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx e.key) args
               pure (if cx.isPtrData d then Aiur.Generic.Expr.store node else node)
           | .base .obj => do bMarkPub fun d => { d with needObj := true }; pure erasedE) st0) →
      U32ExprSafeSplit world isUserOrJpName u e0 loc h :=
    fun ht ⟨_, hTDef, hDDef⟩ => u32ExprSafeSplit_of_noTakesU32Args
      ((peepLeaf_bTrapE_w (noW32 := false) hfok (fun h0 => by cases h0) (fun h0 => by cases h0) hRetValid ht hTDef hDDef).2.2 0 0).noTakes
  unfold tCaseBigE at hcase
  have hFb : ∀ {fK : Lower.Expr → BLowerM Lower.Expr} {fT : BigCx → BigRep → String → BLowerM Lower.Expr},
      (match dE with | some e => (pure e : BLowerM Lower.Expr) >>= fK | none => fT cx retR "no alternative" >>= fK) st = .ok (res, st') →
      ∃ fb s1, fK fb s1 = .ok (res, st') := fun h0 => by
    cases dE with
    | some _ => obtain ⟨fb, s1, _, hk⟩ := bBind_inv h0; exact ⟨fb, s1, hk⟩
    | none => obtain ⟨fb, s1, _, hk⟩ := bBind_inv h0; exact ⟨fb, s1, hk⟩
  obtain ⟨fb, sFb, hcase⟩ := hFb hcase; dsimp +zetaHave only at hcase
  cases rx with
  | bigNat =>
    obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase; obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
    obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
    refine ⟨u32ExprSafeSplit_of_noTakesU32Args (by
      simp [callE, vE, noTakesU32Args, noTakesU32ArgsList, Peephole.takesU32Args]), fun _ _ evS => ?_⟩
    simp only [callE, vE, qualifyExprF, qualifyExpr,
      show qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" from rfl,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at evS
    obtain ⟨_, _, evV, _⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evS
    exact False.elim (hvarFalse evV)
  | base rb =>
    cases rb with
    | irr =>
      dsimp only at hcase
      exact hTrapSafe hcase ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
    | nat _ | w8 | w16 =>
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase; obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
      exact ⟨trivial, fun _ _ evS => False.elim (hvarFalseE evS)⟩
    | w32 =>
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase; obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
      refine ⟨u32ExprSafeSplit_of_noTakesU32Args (by
        show noTakesU32Args (callE "UInt32::compact_field" [callE "UInt32::compact" [vE nx]]) = true
        simp [callE, vE, noTakesU32Args, noTakesU32ArgsList, Peephole.takesU32Args]), fun _ _ evS => ?_⟩
      change EvalExprSplit world isUserOrJpName u loc
        (qualifyExprF F (callE "UInt32::compact_field" [callE "UInt32::compact" [vE nx]])) h _ _ at evS
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
        show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evS
      obtain ⟨_, _, evC, _⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evS
      obtain ⟨_, _, evV, _⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evC
      exact False.elim (hvarFalse evV)
    | w64 =>
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase; obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
      refine ⟨u32ExprSafeSplit_of_noTakesU32Args (by
        simp [callE, vE, noTakesU32Args, noTakesU32ArgsList, Peephole.takesU32Args]), fun _ _ evS => ?_⟩
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::is_zero" = "UInt64::is_zero" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evS
      obtain ⟨_, _, evV, _⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evS
      exact False.elim (hvarFalse evV)
    | «enum» ind =>
      cases hE : cx.base.cert.enum? ind with
      | none => simp only [hE] at hcase; exact False.elim (bLift_throw_false hcase (fun _ _ => rfl))
      | some ks =>
        simp only [hE] at hcase; obtain ⟨arms, s1, _, hcase⟩ := bBind_inv hcase
        have hIte : ∀ {c : Bool} {a b : BLowerM Lower.Expr} {s0 s' : BState} {e0 : Lower.Expr},
            (if c then a else b) s0 = .ok (e0, s') → a s0 = .ok (e0, s') ∨ b s0 = .ok (e0, s') :=
          fun h => by split at h <;> simp [h]
        rcases hIte hcase with hcase | hcase
        · exact hTrapSafe hcase ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
          exact ⟨trivial, fun _ _ evS => False.elim (hvarFalseE evS)⟩
    | data did =>
      cases hD0 : cx.fast.datasArr[did]? with
      | none => simp only [hD0] at hcase; exact False.elim (bLift_throw_false hcase (fun _ _ => rfl))
      | some D =>
        simp only [hD0] at hcase; obtain ⟨arms, s1, _, hcase⟩ := bBind_inv hcase
        have hIte : ∀ {c : Bool} {a b : BLowerM Lower.Expr} {s0 s' : BState} {e0 : Lower.Expr},
            (if c then a else b) s0 = .ok (e0, s') → a s0 = .ok (e0, s') ∨ b s0 = .ok (e0, s') :=
          fun h => by split at h <;> simp [h]
        rcases hIte hcase with hcase | hcase
        · exact hTrapSafe hcase ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
          exact ⟨trivial, fun _ _ evS => False.elim (hvarFalseE evS)⟩
    | obj =>
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase; obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase; split at hcase
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
        exact ⟨trivial, fun _ _ evS => False.elim (hvarFalseE evS)⟩
      · obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase; obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
        obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase; obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
        obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
        exact ⟨trivial, fun _ _ evS => False.elim (hvarFalseE evS)⟩

omit [Field F] [DecidableEq F] in
private theorem tAltsBigE_find_sound_word {cx : BigCx} {fid : FunId} {retR : BigRep}
    {vm : BVarMap} {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {scrut : Var} {scrutR : BigRep} :
    ∀ {alts : List Alt} {st st1 : BState} {altEs : List (CtorKey × Lower.Expr)} {k : CtorKey},
      tAltsBigE cx fid retR vm jenv nz offs loaded scrut scrutR alts st = .ok (altEs, st1) →
      (∀ p, altEs.find? (·.1 == k) = some p →
        ∃ b stA stB,
          b.size ≤ Code.altsSize alts ∧
          tCodeBigE cx fid retR vm jenv
            (if (scrutR == .bigNat || scrutR.isFieldNat) && cx.base.P.known.natSucc == some k then
              if nz.contains scrut then nz else scrut :: nz
             else nz)
            offs loaded b stA = .ok (p.2, stB) ∧
          st.base.nextLocal ≤ stA.base.nextLocal ∧
          (∀ g ∈ stB.base.lifted, g ∈ st1.base.lifted) ∧
          DemandLe stB.base.demand st1.base.demand ∧
          BFlagsLe stB st1 ∧
          (AltsOk cx.base.P cx.base.cert (cx.base.cert.fn fid) alts → CodeOk cx.base.P cx.base.cert (cx.base.cert.fn fid) b) ∧
          (altsNarrowFree cx.base.P cx.base.cert (cx.base.cert.fn fid) alts = true →
            codeNarrowFree cx.base.P cx.base.cert (cx.base.cert.fn fid) b = true) ∧
          (TypedBackward.altsParamsNodup alts = true → TypedBackward.codeParamsNodup b = true) ∧
          (altsBigWordOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.cert.fn fid) alts = true →
            codeBigWordOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.cert.fn fid) b = true) ∧
          (altsUsesW32 cx.base.P cx.base.cert cx.base.feat (cx.base.cert.fn fid) alts = false →
            codeUsesW32 cx.base.P cx.base.cert cx.base.feat (cx.base.cert.fn fid) b = false) ∧
          ∀ kc ρ J d, Fir.evalAlts cx.base.P kc ρ J k alts d = Fir.eval cx.base.P kc ρ J b) ∧
      (altEs.find? (·.1 == k) = none →
        ∀ kc ρ J d, Fir.evalAlts cx.base.P kc ρ J k alts d =
          match d with | some dc => Fir.eval cx.base.P kc ρ J dc | none => .stuck) ∧
      (∀ ck be, (ck, be) ∈ altEs →
        ∃ b stA stB,
          b.size ≤ Code.altsSize alts ∧
          tCodeBigE cx fid retR vm jenv
            (if (scrutR == .bigNat || scrutR.isFieldNat) && cx.base.P.known.natSucc == some ck then
              if nz.contains scrut then nz else scrut :: nz
             else nz)
            offs loaded b stA = .ok (be, stB) ∧
          st.base.nextLocal ≤ stA.base.nextLocal ∧
          (∀ g ∈ stB.base.lifted, g ∈ st1.base.lifted) ∧
          DemandLe stB.base.demand st1.base.demand ∧
          BFlagsLe stB st1 ∧
          (AltsOk cx.base.P cx.base.cert (cx.base.cert.fn fid) alts → CodeOk cx.base.P cx.base.cert (cx.base.cert.fn fid) b) ∧
          (altsNarrowFree cx.base.P cx.base.cert (cx.base.cert.fn fid) alts = true →
            codeNarrowFree cx.base.P cx.base.cert (cx.base.cert.fn fid) b = true) ∧
          (TypedBackward.altsParamsNodup alts = true → TypedBackward.codeParamsNodup b = true) ∧
          (altsBigWordOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.cert.fn fid) alts = true →
            codeBigWordOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.cert.fn fid) b = true))
  | [], st, st1, altEs, k, h => by
    unfold tAltsBigE at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨fun _ hp => by simp at hp, fun _ kc ρ J d => Fir.evalAlts_nil cx.base.P kc ρ J k d, fun _ _ hm => by cases hm⟩
  | .mk k' b :: rest, st, st1, altEs, k, h => by
    unfold tAltsBigE at h
    obtain ⟨be, sMid, hb, h⟩ := bBind_inv h
    obtain ⟨re, sEnd, hr, hret⟩ := bBind_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
    have hleB := tCodeBigE_stateLe hb
    have hleR := tAltsBigE_stateLe hr
    obtain ⟨hSomeR, hNoneR, hMemR⟩ := tAltsBigE_find_sound_word (k := k) hr
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; simp only [List.find?_cons] at hp
      by_cases hkk' : (k' == k) = true
      · simp only [hkk', Option.some.injEq] at hp; subst hp
        have hkeq : k' = k := beq_iff_eq.mp hkk'; subst hkeq
        refine ⟨b, st, sMid, by simp [Code.altsSize], hb, le_refl _, hleR.base.lifted, hleR.base.demand, hleR.flags,
          (fun ha => by cases ha with | cons h1 _ => exact h1),
          (fun hnf => by simp only [altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf.1),
          (fun hn => by simp [TypedBackward.altsParamsNodup] at hn; exact hn.1),
          (fun hw => by simp [altsBigWordOk] at hw; exact hw.1.2),
          (fun h32 => by simp [altsUsesW32] at h32; exact h32.1),
          fun kc ρ J d => by rw [Fir.evalAlts_cons]; simp⟩
      · simp only [Bool.eq_false_iff.mpr hkk'] at hp
        obtain ⟨b0, stA, stB, hsz0, hc0, hleA, hlif0, hdem0, hfl0, hok0, hnf0, hnd0, hw0, h320, hev0⟩ := hSomeR p hp
        refine ⟨b0, stA, stB, by simp [Code.altsSize]; omega, hc0, Nat.le_trans hleB.base.nextLocal hleA,
          hlif0, hdem0, hfl0,
          (fun ha => by cases ha with | cons _ h2 => exact hok0 h2),
          (fun hnf => by simp only [altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf0 hnf.2),
          (fun hn => by simp [TypedBackward.altsParamsNodup] at hn; exact hnd0 hn.2),
          (fun hw => by simp [altsBigWordOk] at hw; exact hw0 hw.2),
          (fun h32 => by simp [altsUsesW32] at h32; exact h320 h32.2),
          fun kc ρ J d => by
            have hne' : k' ≠ k := fun h => hkk' (beq_iff_eq.mpr h)
            rw [Fir.evalAlts_cons]; simp only [hne', ↓reduceIte]; exact hev0 kc ρ J d⟩
    · intro hp; simp only [List.find?_cons] at hp
      by_cases hkk' : (k' == k) = true
      · simp [hkk'] at hp
      · simp only [Bool.eq_false_iff.mpr hkk'] at hp
        intro kc ρ J d
        have hne' : k' ≠ k := fun h => hkk' (beq_iff_eq.mpr h)
        rw [Fir.evalAlts_cons]; simp only [hne', ↓reduceIte]
        exact hNoneR hp kc ρ J d
    · intro ck be0 hm; rcases List.mem_cons.mp hm with heq | htl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨b, st, sMid, by simp [Code.altsSize], hb, le_refl _, hleR.base.lifted, hleR.base.demand, hleR.flags,
          (fun ha => by cases ha with | cons h1 _ => exact h1),
          (fun hnf => by simp only [altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf.1),
          (fun hn => by simp [TypedBackward.altsParamsNodup] at hn; exact hn.1),
          (fun hw => by simp [altsBigWordOk] at hw; exact hw.1.2)⟩
      · obtain ⟨b0, stA, stB, hsz0, hc0, hleA, hlif0, hdem0, hfl0, hok0, hnf0, hnd0, hw0⟩ := hMemR ck be0 htl
        exact ⟨b0, stA, stB, by simp [Code.altsSize]; omega, hc0, Nat.le_trans hleB.base.nextLocal hleA,
          hlif0, hdem0, hfl0,
          (fun ha => by cases ha with | cons _ h2 => exact hok0 h2),
          (fun hnf => by simp only [altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf0 hnf.2),
          (fun hn => by simp [TypedBackward.altsParamsNodup] at hn; exact hnd0 hn.2),
          (fun hw => by simp [altsBigWordOk] at hw; exact hw0 hw.2)⟩

omit [Field F] [DecidableEq F] in
private theorem tOptBigE_none_inv_w {cx : BigCx} {fid : FunId} {retR : BigRep}
    {vm : BVarMap} {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {st st' : BState} {dE : Option Lower.Expr}
    (h : tOptBigE cx fid retR vm jenv nz offs loaded none st = .ok (dE, st')) :
    dE = none ∧ st' = st := by
  unfold tOptBigE at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact ⟨rfl, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem tOptBigE_some_inv_w {cx : BigCx} {fid : FunId} {retR : BigRep}
    {vm : BVarMap} {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {dc : Code} {st st' : BState} {dE : Option Lower.Expr}
    (h : tOptBigE cx fid retR vm jenv nz offs loaded (some dc) st = .ok (dE, st')) :
    ∃ de, tCodeBigE cx fid retR vm jenv nz offs loaded dc st = .ok (de, st') ∧ dE = some de := by
  unfold tOptBigE at h; obtain ⟨de, s1, hc, hret⟩ := bBind_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret); exact ⟨de, hc, rfl⟩

private theorem evalExprSplit_load_ptr_data_w {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F} {u : Nat}
    {h h' : Heap F} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {z : Var} {nzNm : String} {dZ : Nat} {wNode : SourceValue F}
    (hlook : vm.lookup z = some (nzNm, .base (.data dZ)))
    (hptr : fast.isPtrData dZ = true)
    (henv : BEnvRel P cert plan fast h vm ρ locals)
    (ev : EvalExprSplit world isUserOrJpName u locals (.load (.var nzNm)) h wNode h') :
    h' = h ∧ ∃ vz, ρ.get? z = some vz ∧ BTVRDataNode P cert plan fast h dZ vz wNode := by
  obtain ⟨_, evN⟩ := ev.toEvalExprN
  obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv evN
  obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evV
  obtain ⟨vz, hρz, hb⟩ := henv.rel z nzNm (.base (.data dZ)) vp hlook hlx
  obtain ⟨addr, nd0, rfl, hatA, hnd0⟩ := BTVR_data_ptr_inv hptr hb
  have htyEq : nd0.type = .enum (dataQName dZ) := by
    rcases hnd0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    simp only [Value.type]
  simp [loadValue, hatA, htyEq] at hload
  subst hload
  exact ⟨rfl, vz, hρz, hnd0⟩

private theorem AllLocalLt_loaded_filter_w {n m : Nat} {loaded : LoadedMap} {x : Var}
    (h : AllLocalLt n (loaded.map fun p => p.2.1)) (hle : n ≤ m) :
    AllLocalLt m ((loaded.filter (·.1 != x)).map fun p => p.2.1) := by
  intro s hs; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  exact h.mono hle _ (List.mem_map.mpr ⟨p, List.mem_of_mem_filter hp, rfl⟩)

private theorem AllLocalLt_loaded_insert_w {n k m : Nat} {loaded : LoadedMap} {x : Var} {d : Nat}
    (h : AllLocalLt n (loaded.map fun p => p.2.1)) (hk : k < m) (hle : n ≤ m) :
    AllLocalLt m (((x, (localName k, d)) :: loaded.filter (·.1 != x)).map fun p => p.2.1) := by
  intro s hs; simp only [List.map_cons, List.mem_cons] at hs
  rcases hs with rfl | htl
  · exact ⟨k, hk, rfl⟩
  · exact AllLocalLt_loaded_filter_w h hle s htl

private theorem AllLocalLt_offs_update_w {n m : Nat} {vm : BVarMap} {offs : OffMap}
    {x : Var} {xOff? : Option (String × Nat)}
    (hvm : AllLocalLt n (vm.map fun p => p.2.1))
    (hoffs : AllLocalLt n (offs.map fun p => p.2.1))
    (hxOff : ∀ baseNm d, xOff? = some (baseNm, d) →
      baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1))
    (hle : n ≤ m) :
    AllLocalLt m (((match xOff? with
      | some off => (x, off) :: offs.filter (·.1 != x)
      | none => offs.filter (·.1 != x)) : OffMap).map fun p => p.2.1) := by
  intro s hs
  cases hxO : xOff? with
  | none =>
    simp only [hxO] at hs; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    exact hoffs.mono hle _ (List.mem_map.mpr ⟨p, List.mem_of_mem_filter hp, rfl⟩)
  | some off =>
    rcases off with ⟨baseNm, d⟩; simp only [hxO, List.map_cons, List.mem_cons] at hs
    rcases hs with rfl | htl
    · rcases hxOff s d hxO with h1 | h2
      · exact hvm.mono hle s h1
      · exact hoffs.mono hle s h2
    · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp htl
      exact hoffs.mono hle s (List.mem_map.mpr ⟨p, List.mem_of_mem_filter hp, hpeq⟩)

private theorem argsOk_getElem?_w {fsh : FunShapes} :
    ∀ {as : List Arg} {σs : List Shape} {i : Nat} {a : Arg} {σ : Shape},
      Fir.Shape.ArgsOk fsh as σs → as[i]? = some a → σs[i]? = some σ → Fir.Shape.ArgOk fsh a σ
  | [], _, _, _, _, h, ha, _ => by cases ha
  | _ :: _, [], _, _, _, h, _, _ => by cases h
  | _ :: _, _ :: _, 0, _, _, .cons ha _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1; subst h2; exact ha
  | _ :: _, _ :: _, i + 1, _, _, .cons _ htl, h1, h2 =>
    argsOk_getElem?_w htl (by simpa using h1) (by simpa using h2)

private theorem valsOk_of_argsOk_w {cert : ShapeCert} {fsh : FunShapes} {ρ : Env}
    (hEnvOk : EnvOk cert dummyEnc fsh ρ) :
    ∀ {as : List Arg} {σs : List Shape} {vs : List Fir.Val},
      Fir.Shape.ArgsOk fsh as σs → as.mapM (Arg.eval ρ) = some vs → ValsOk cert dummyEnc σs vs
  | [], _, _, .nil, h => by simp at h; subst h; exact .nil
  | a :: at_, σ :: σt, vs, .cons ha htl, h => by
    rw [List.mapM_cons] at h
    cases hva : a.eval ρ with
    | none => simp [hva] at h
    | some v =>
      simp only [hva, bind, Option.bind] at h
      cases hvt : at_.mapM (Arg.eval ρ) with
      | none => simp [hvt] at h
      | some vt =>
        simp only [hvt, pure, Option.some.injEq] at h; subst h
        exact .cons (Fir.Proof.Shape.argSound hEnvOk ha hva) (valsOk_of_argsOk_w hEnvOk htl hvt)

private theorem evalCall_valOk_w {P : Program} {cert : ShapeCert} (hchk : Checked P cert)
    {k : Nat} {f : FunId} {vs : List Fir.Val} {v : Fir.Val}
    (hsz : f < P.size) (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (hcall : Fir.evalCall P k f vs = .ok v) :
    ValOk cert dummyEnc (cert.fn f).ret v :=
  Fir.Proof.Shape.checkSound P cert hchk f k vs v hsz hvsOk (by rw [Fir.run_eq]; exact hcall)

/-- Depth-indexed `U32ExprSafeSplit` invariant for `BigNatLower.tCodeBigE` (needed when
`programUsesW32Any P cert = true`, where `lp.tier = .u32 ∨ lp.tier = .u64`!). -/
def BU32CodeSafeAt (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan) (world : World F)
    (ps : BigProgramState P cert sched lp plan) (d : Nat) : Prop :=
  programUsesW32Any P cert = true →
  ∀ (fid : FunId) (retR : BigRep)
    (vm : BVarMap) (jenv : List BJEntry) (nz : List Var) (offs : OffMap) (loaded : LoadedMap)
    (c : Code) (st st' : BState) (e : Lower.Expr)
    (ρ : Env) (locals : Environment F Nat) (h : Heap F),
    let feat := scanFeatures P
    let fast := bigFast P cert
    retR = retBigRep cert plan fast fid →
    fast.repOf (cert.fn fid).ret = repOf P cert feat (cert.fn fid).ret →
    Fir.Shape.CodeOk P cert (cert.fn fid) c →
    codeNarrowFree P cert (cert.fn fid) c = true →
    TypedBackward.codeParamsNodup c = true →
    codeBigWordOk P cert feat fast (cert.fn fid) c = true →
    (∀ y ny ry, vm.lookup y = some (ny, ry) →
      ry = varBigRep cert plan fast fid y ∧
      fast.repOf ((cert.fn fid).var y) = repOf P cert feat ((cert.fn fid).var y)) →
    (∀ p ∈ vm, ∀ d0, p.2.2 = .base (.data d0) → validData P cert d0 = true) →
    tCodeBigE { base := { P, cert, feat, sched }, bigPlan := plan, fast }
      fid retR vm jenv nz offs loaded c st = .ok (e, st') →
    DemandLe st'.base.demand lp.demand →
    BFlagsLe st' ps.stFinal →
    AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1) →
    AllLocalLt st.base.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
    AllLocalLt st.base.nextLocal (offs.map fun p => p.2.1) →
    AllLocalLt st.base.nextLocal (loaded.map fun p => p.2.1) →
    (∀ p ∈ offs, p.2.2 ≤ 256) →
    (∀ ji ∈ jenv, Peephole.takesU32Args ji.fnName = false ∧ isUserOrJpName (qualified ji.fnName) = true) →
    EnvOk cert dummyEnc (cert.fn fid) ρ →
    BEnvRel P cert plan fast h vm ρ locals →
    NzRel ρ nz →
    OffsRel ρ locals offs →
    BLoadedRel P cert plan fast h ρ vm locals loaded →
    U32ExprSafeSplit world isUserOrJpName d e locals h

/-- Inductive step for `BU32CodeSafeAt` at depth `d`, given function soundness at `< d`
(with `oH = none`, `oB = none`). -/
private theorem bU32CodeSafeAt_step {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) {d : Nat}
    (hFunNone : BFunSoundN P cert plan (bigFast P cert) world none none d) :
    BU32CodeSafeAt P cert sched lp plan world ps d := by
  intro hUses
  have hchk := bigWordCoreProgram_checked hbw
  have hwf := hchk.wf
  have hfok := bigWordCoreProgram_fastOk hbw
  have htier : lp.tier = .u32 ∨ lp.tier = .u64 :=
    tier_u32_or_u64_of_w32TierOk_big ps (bigWordCoreProgram_w32TierOk hbw) hUses
  set feat := scanFeatures P
  set fast := bigFast P cert
  set cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  have bySize : ∀ (n : Nat) (c : Code), c.size = n →
      ∀ fid retR vm jenv nz offs loaded st st' e ρ locals h,
        retR = retBigRep cert plan fast fid →
        fast.repOf (cert.fn fid).ret = repOf P cert feat (cert.fn fid).ret →
        Fir.Shape.CodeOk P cert (cert.fn fid) c →
        codeNarrowFree P cert (cert.fn fid) c = true →
        TypedBackward.codeParamsNodup c = true →
        codeBigWordOk P cert feat fast (cert.fn fid) c = true →
        (∀ y ny ry, vm.lookup y = some (ny, ry) →
          ry = varBigRep cert plan fast fid y ∧
          fast.repOf ((cert.fn fid).var y) = repOf P cert feat ((cert.fn fid).var y)) →
        (∀ p ∈ vm, ∀ d0, p.2.2 = .base (.data d0) → validData P cert d0 = true) →
        tCodeBigE cx fid retR vm jenv nz offs loaded c st = .ok (e, st') →
        DemandLe st'.base.demand lp.demand →
        BFlagsLe st' ps.stFinal →
        AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1) →
        AllLocalLt st.base.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
        AllLocalLt st.base.nextLocal (offs.map fun p => p.2.1) →
        AllLocalLt st.base.nextLocal (loaded.map fun p => p.2.1) →
        (∀ p ∈ offs, p.2.2 ≤ 256) →
        (∀ ji ∈ jenv, Peephole.takesU32Args ji.fnName = false ∧ isUserOrJpName (qualified ji.fnName) = true) →
        EnvOk cert dummyEnc (cert.fn fid) ρ →
        BEnvRel P cert plan fast h vm ρ locals →
        NzRel ρ nz →
        OffsRel ρ locals offs →
        BLoadedRel P cert plan fast h ρ vm locals loaded →
        U32ExprSafeSplit world isUserOrJpName d e locals h := by
    intro n; induction n using Nat.strongRecOn with
    | _ n ihS =>
      intro c hcsz fid retR vm jenv nz offs loaded st st' e ρ locals h
        hretEq hrepRet hCodeOk hnf hcpNd hwordC hvmRep hvmValid hcode hdemLp hflLp
        hlocVm hlocJ hlocOffs hlocLoaded hoffs256 hjNm hEnvOk henv hnz hoffs hloaded
      have hRetValid : ∀ d0, retR = .base (.data d0) → validData P cert d0 = true := fun d0 hd0 =>
        (repOf_eq_data_inv_w (hrepRet.symm.trans (retBigRep_eq_base_inv_w (hretEq.symm.trans hd0)))).2
      cases c with
      | ret a =>
        unfold tCodeBigE at hcode
        obtain ⟨_, hpl⟩ := peepLeaf_tArgBigE_w (noW32 := false) (fun h0 => by cases h0) (fun h0 => by cases h0) hcode
        exact u32ExprSafeSplit_of_noTakesU32Args hpl.noTakes
      | trap =>
        unfold tCodeBigE at hcode
        have hT : ∀ {fT : BigCx → BigRep → String → BLowerM Lower.Expr},
            fT cx retR "trap" st = .ok (e, st') →
            (∃ fD : Nat → BigCx → BigRep → BLowerM Lower.Expr,
              fT cx retR "trap" st = (do let dv ← fD (cx.base.cert.datas.length + 2) cx retR; pure (seqE (.builtin (.assertEq (assertion "trap")) [litE 0, litE 1]) dv)) st ∧
              ∀ fuel r' st0, fD fuel cx r' st0 =
                (match r' with
                 | .bigNat => do bMarkBigNatPub; pure (callE "KernelPrim::klimbs_nil" [])
                 | .base .irr => pure (.tuple [])
                 | .base (.nat _) | .base .w8 | .base .w16 => pure (litE 0)
                 | .base .w32 => pure (callE "UInt32::from_field" [litE 0])
                 | .base .w64 => do bMarkPub fun d => { d with needU64Bitwise := true }; pure (callE "UInt64::from_field" [litE 0])
                 | .base (.enum ind) => do
                   let some (k :: _) := cx.base.cert.enum? ind | bLiftPub (throw s!"dummy: empty enum {ind}")
                   let some (idx, e) := cx.fast.ctorEntry? cx.base.P k | bLiftPub (throw "dummy: missing enum ctor")
                   pure (.construct (enumName ind) (some []) (ctorNameOf idx e.key) [])
                 | .base (.data d) =>
                   match fuel with
                   | 0 => bLiftPub (throw s!"dummy: data {d} exceeded depth")
                   | fuel' + 1 => do
                     let some D := cx.fast.datasArr[d]? | bLiftPub (throw s!"dummy: missing data {d}")
                     let indexed := D.ctors.zipIdx
                     let basePick :=
                       indexed.find? (fun (((_ : CtorKey), (fl : List Shape)), (_ : Nat)) => fl.all fun s => match cx.fast.repOf s with | .data _ => false | _ => true)
                       |>.orElse fun _ => indexed.find? (fun (((_ : CtorKey), (fl : List Shape)), (_ : Nat)) => fl.all fun s => cx.fast.repOf s != Rep.data d)
                     let some ((k, fl), ci) := basePick | bLiftPub (throw s!"dummy: data {d} has no base constructor")
                     let some (idx, e) := cx.fast.ctorEntry? cx.base.P k | bLiftPub (throw "dummy: missing data ctor")
                     let args ← fl.zipIdx.mapM fun (s, fi) => do
                       let fr := cx.dataFieldRep d ci fi s
                       let dv ← fD fuel' cx fr
                       pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store dv else dv)
                     let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx e.key) args
                     pure (if cx.isPtrData d then Aiur.Generic.Expr.store node else node)
                 | .base .obj => do bMarkPub fun d => { d with needObj := true }; pure erasedE) st0) →
            U32ExprSafeSplit world isUserOrJpName d e locals h :=
          fun ht ⟨_, hTDef, hDDef⟩ => u32ExprSafeSplit_of_noTakesU32Args
            ((peepLeaf_bTrapE_w (noW32 := false) hfok (fun h0 => by cases h0) (fun h0 => by cases h0) hRetValid ht hTDef hDDef).2.2 0 0).noTakes
        exact hT hcode ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
      | jmp j as =>
        unfold tCodeBigE at hcode
        cases hf : jenv.find? (·.id == j) with
        | none => simp only [hf] at hcode; exact False.elim (bLift_throw_false hcode (fun _ _ => rfl))
        | some ji =>
          simp only [hf] at hcode
          by_cases har : (as.length == ji.paramReps.length) = true
          · simp only [har, ↓reduceIte] at hcode
            obtain ⟨argEs, s1, hmap, hret⟩ := bBind_inv hcode
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
            obtain ⟨_, hplArgs⟩ := peepLeaf_mapM_tArgBigE_w (noW32 := false) (fun h0 => by cases h0) (fun h0 => by cases h0) hmap
            have hnt : noTakesU32ArgsList (ji.capVars.map (fun (nm, _) => vE nm) ++ argEs) = true := by
              refine noTakesU32ArgsList_iff.mpr fun x hx => ?_
              rcases List.mem_append.mp hx with h1 | h2
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
              · exact (hplArgs x h2).noTakes
            have hArgsSafe : ∀ (es : List Lower.Expr) (h0 : Heap F),
                noTakesU32ArgsList es = true → U32ArgsSafeSplit world isUserOrJpName d es locals h0 := by
              intro es; induction es with
              | nil => intro _ _; trivial
              | cons hd tl ih =>
                intro h0 hnt0; simp only [noTakesU32ArgsList, Bool.and_eq_true] at hnt0
                exact ⟨u32ExprSafeSplit_of_noTakesU32Args hnt0.1, fun _ h1 _ => ih h1 hnt0.2⟩
            have hntJp := (hjNm ji (List.mem_of_find?_eq_some hf)).1
            exact ⟨hArgsSafe _ h hnt, fun htu => by rw [hntJp] at htu; cases htu⟩
          · simp only [har, Bool.false_eq_true, ↓reduceIte] at hcode
            obtain ⟨_, _, h1, _⟩ := bBind_inv hcode; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
      | tcall g as =>
        unfold tCodeBigE at hcode; dsimp only [cx] at hcode
        cases hfun : P.fun? g with
        | none => simp only [hfun] at hcode; exact False.elim (bLift_throw_false hcode (fun _ _ => rfl))
        | some gd =>
          simp only [hfun] at hcode
          by_cases hsz : g < P.size
          · simp only [hsz, ↓reduceIte] at hcode
            by_cases har : (as.length == gd.params.length) = true
            · simp only [har, ↓reduceIte] at hcode
              obtain ⟨argEs, s1, hmap, hco⟩ := bBind_inv hcode
              obtain ⟨hle1, hplArgs⟩ := peepLeaf_mapM_tArgBigE_w (noW32 := false) (fun h0 => by cases h0) (fun h0 => by cases h0) hmap
              have hhd := takesU32Args_of_head_w (funName_head_w g) (by decide) (by decide) (by decide)
              have hCallInv : PeepInv false st.base.nextLocal s1.base.nextLocal (callE (funName g) argEs) :=
                PeepInv_callNonTakes_w hhd.1 hhd.2.2.1 hhd.2.2.2.1 hhd.2.2.2.2 (fun h0 => by cases h0)
                  (fun x hx => PeepLeaf_toPeepInv_w (hplArgs x hx))
              have hCallL56 : Peephole.allLitsLt natLimit (callE (funName g) argEs) = true :=
                allLitsLtList_iff_w.mpr fun x hx => (hplArgs x hx).lits56
              have hCallNT : noTakesU32Args (callE (funName g) argEs) = true := by
                simp only [callE, noTakesU32Args, hhd.1, Bool.not_false, Bool.true_and]
                exact noTakesU32ArgsList_iff.mpr fun x hx => (hplArgs x hx).noTakes
              obtain ⟨_, _, hnt⟩ := peepInv_coerceBigE_w hle1.base.nextLocal (fun h0 => by cases h0) (fun h0 => by cases h0)
                hCallInv (fun _ _ => hCallL56) hco
              exact u32ExprSafeSplit_of_noTakesU32Args (hnt hCallNT)
            · simp only [har, Bool.false_eq_true, ↓reduceIte] at hcode
              obtain ⟨_, _, h1, _⟩ := bBind_inv hcode; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
          · simp only [hsz, ↓reduceIte] at hcode
            obtain ⟨_, _, h1, _⟩ := bBind_inv hcode; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
      | jp j psVars isRec body k =>
        cases hCodeOk with
        | jp hpsOk hbodyOk hkOk =>
          simp only [TypedBackward.codeParamsNodup, codeBigWordOk, Bool.and_eq_true] at hcpNd hwordC
          unfold tCodeBigE at hcode
          obtain ⟨uid, s1, h1, hcode⟩ := bBind_inv hcode
          have hle1 : uid = st.base.nextJp ∧ s1.base.nextLocal = st.base.nextLocal ∧ BStateLe st s1 := by
            have aux : ∀ (fJ : BLowerM Nat), fJ st = .ok (uid, s1) →
                (∀ s, fJ s = .ok (s.base.nextJp, { s with base := { s.base with nextJp := s.base.nextJp + 1 } })) →
                uid = st.base.nextJp ∧ s1.base.nextLocal = st.base.nextLocal ∧ BStateLe st s1 :=
              fun fJ hf hd => by rw [hd] at hf; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); exact ⟨rfl, rfl, ⟨⟨le_refl _, Nat.le_succ _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩⟩
            exact aux _ h1 (fun _ => rfl)
          obtain ⟨_, s2, h2, hcode⟩ := bBind_inv hcode
          obtain ⟨_, s3, h3, hcode⟩ := bBind_inv hcode
          obtain ⟨_, s4, h4, hcode⟩ := bBind_inv hcode
          obtain ⟨pns, s5, h5, hcode⟩ := bBind_inv hcode
          obtain ⟨bodyExpr, s6, hbody, hcode⟩ := bBind_inv hcode
          obtain ⟨_, s7, h7, hk⟩ := bBind_inv hcode
          have hle2 := (forIn_markBigRep_stateLe Prod.snd _ h2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)).2.2
          have hle3 := (forIn_markBigRep_stateLe id _ h3 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)).2.2
          obtain ⟨_, _, hle4⟩ := markBigRep_stateLe h4 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)
          obtain ⟨_, hs5Eq⟩ := bFreshLocals_inv_w h5 (fun _ => rfl) (fun _ _ => rfl)
          have hlePre : BStateLe st s4 := ((hle1.2.2.trans hle2).trans hle3).trans hle4
          have hCapStep : ∀ (fCap : BVarMap → List BJEntry → List Var → JoinId → Bool → Code → Bool → List (String × BigRep))
              (fE : Lower.Fn → BLowerM Unit),
              let capVars := fCap vm jenv psVars j isRec body cx.base.sched.filterJpCaptures
              let jpName := jpFunName fid uid
              let paramReps := psVars.map fun p => cx.varRep fid p
              let ji : BJEntry := ⟨j, jpName, capVars, paramReps, retR⟩
              let liftedFn : Lower.Fn := {
                name := jpName
                params := capVars.map (fun (nm, r) => (nm, cx.aiurTy r)) ++ (pns.zip paramReps).map (fun (nm, r) => (nm, cx.aiurTy r))
                result := cx.aiurTy retR
                body := bodyExpr
                isInline := shouldInlineJp cx.base.sched j isRec body k (cx.base.sched.forFun fid).splitFastpath
              }
              fE liftedFn s6 = .ok ((), s7) →
              tCodeBigE cx fid retR vm (ji :: jenv) nz offs loaded k s7 = .ok (e, st') →
              (∀ vm' jenv' ps' j' isRec' body' fc',
                ((fCap vm' jenv' ps' j' isRec' body' fc').map Prod.fst).Nodup ∧
                ∀ p ∈ fCap vm' jenv' ps' j' isRec' body' fc',
                  p ∈ (vm'.map fun q : Var × String × BigRep => q.2) ++ jenv'.flatMap BJEntry.capVars) →
              (∀ g' s, fE g' s = .ok ((), { s with base := { s.base with lifted := s.base.lifted ++ [g'] } })) →
              U32ExprSafeSplit world isUserOrJpName d e locals h := by
            intro fCap fE capVars jpName paramReps ji liftedFn hemit' hk' hCap hfE
            have hs7Eq : s7 = { s6 with base := { s6.base with lifted := s6.base.lifted ++ [liftedFn] } } := by
              rw [hfE] at hemit'; exact (Prod.mk.inj (Except.ok.inj hemit')).2.symm
            rw [hs7Eq] at hk'
            obtain ⟨_, hcapMem⟩ := hCap vm jenv psVars j isRec body cx.base.sched.filterJpCaptures
            have hle6 := tCodeBigE_stateLe hbody
            have hst6Ge : st.base.nextLocal ≤ s6.base.nextLocal := by
              have := hlePre.base.nextLocal; have := hle6.base.nextLocal; rw [hs5Eq] at this; simp at this; omega
            have hlocCap : AllLocalLt st.base.nextLocal (capVars.map Prod.fst) := by
              intro s hs; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
              rcases List.mem_append.mp (hcapMem p hp) with h1' | h2'
              · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp h1'; exact hlocVm _ (List.mem_map.mpr ⟨q, hq, congrArg Prod.fst hqEq⟩)
              · obtain ⟨je, hje, hpe⟩ := List.mem_flatMap.mp h2'; exact hlocJ _ (List.mem_flatMap.mpr ⟨je, hje, List.mem_map.mpr ⟨p, hpe, rfl⟩⟩)
            have hlocJK : AllLocalLt s6.base.nextLocal ((ji :: jenv).flatMap fun je => je.capVars.map Prod.fst) := by
              intro s hs; simp only [List.flatMap_cons, List.mem_append] at hs
              rcases hs with h1' | h2'
              · exact hlocCap.mono hst6Ge s h1'
              · exact hlocJ.mono hst6Ge s h2'
            have hjNmK : ∀ ji' ∈ (ji :: jenv), Peephole.takesU32Args ji'.fnName = false ∧ isUserOrJpName (qualified ji'.fnName) = true := by
              intro ji' hji'; rcases List.mem_cons.mp hji' with rfl | htl
              · exact ⟨(takesU32Args_of_head_w (jpFunName_head_w fid uid) (by decide) (by decide) (by decide)).1,
                  isUserOrJpName_jpFunName fid uid⟩
              · exact hjNm ji' htl
            have hkSize : k.size < n := by rw [← hcsz]; simp [Code.size]
            exact ihS k.size hkSize k rfl fid retR vm (ji :: jenv) nz offs loaded
              { s6 with base := { s6.base with lifted := s6.base.lifted ++ [liftedFn] } } st' e ρ locals h
              hretEq hrepRet hkOk (codeNarrowFree_jp hnf).2 hcpNd.2 hwordC.2 hvmRep hvmValid hk' hdemLp hflLp
              (hlocVm.mono hst6Ge) hlocJK (hlocOffs.mono hst6Ge) (hlocLoaded.mono hst6Ge)
              hoffs256 hjNmK hEnvOk henv hnz hoffs hloaded
          refine hCapStep _ _ h7 hk ?_ (fun _ _ => rfl)
          exact collectBigJpCaptures_sub_w _ fun _ _ _ _ _ _ _ => ⟨_, rfl⟩
      | bind x rhs k =>
        cases codeOk_bind_inv_of_narrowFree hCodeOk hnf with
        | intro hrhsOk hkOk =>
          simp only [TypedBackward.codeParamsNodup, codeBigWordOk, Bool.and_eq_true, beq_iff_eq] at hcpNd hwordC
          obtain ⟨⟨hrAllow, hrepBind⟩, hkWord⟩ := hwordC
          have hkSize : k.size < n := by rw [← hcsz]; simp [Code.size]
          unfold tCodeBigE at hcode
          obtain ⟨_, s1, hmr, hcode⟩ := bBind_inv hcode
          obtain ⟨_, _, hle1⟩ := markBigRep_stateLe hmr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)
          have hBindSafe :
              ∀ (sPre : BState) (loc0 : Environment F Nat) (ld0 : LoadedMap)
                (re : Lower.Expr) (xOff? : Option (String × Nat)) (s2 s4 : BState) (ke : Lower.Expr),
                tRhsBigE cx vm nz offs ld0 rhs (cx.varRep fid x) sPre = .ok ((re, xOff?), s2) →
                tCodeBigE cx fid retR ((x, localName s2.base.nextLocal, cx.varRep fid x) :: vm) jenv
                  (nz.filter (· != x))
                  (match xOff? with
                    | some off => (x, off) :: offs.filter (·.1 != x)
                    | none => offs.filter (·.1 != x))
                  (ld0.filter (·.1 != x)) k { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + 1 } } = .ok (ke, s4) →
                s4 = st' →
                AllLocalLt sPre.base.nextLocal (vm.map fun p => p.2.1) →
                AllLocalLt sPre.base.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
                AllLocalLt sPre.base.nextLocal (offs.map fun p => p.2.1) →
                AllLocalLt sPre.base.nextLocal (ld0.map fun p => p.2.1) →
                BEnvRel P cert plan fast h vm ρ loc0 →
                OffsRel ρ loc0 offs →
                BLoadedRel P cert plan fast h ρ vm loc0 ld0 →
                U32ExprSafeSplit world isUserOrJpName d (letE (localName s2.base.nextLocal) re ke) loc0 h := by
            intro sPre loc0 ld0 re xOff? s2 s4 ke hrhs hk hs4Eq
              hlocVm0 hlocJ0 hlocOffs0 hlocLoaded0 henv0 hoffs0 hloaded0
            subst hs4Eq
            have hle2 := tRhsBigE_stateLe hrhs
            have hle4 := tCodeBigE_stateLe hk
            have hle3 : BStateLe s2 { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + 1 } } :=
              ⟨⟨Nat.le_succ _, le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
            have hdemS2 : DemandLe s2.base.demand lp.demand := (hle3.base.demand.trans hle4.base.demand).trans hdemLp
            have hflS2 : BFlagsLe s2 ps.stFinal := (hle3.flags.trans hle4.flags).trans hflLp
            have hPreLeS2 : sPre.base.nextLocal ≤ s2.base.nextLocal := hle2.base.nextLocal
            have hfreshVm : localName s2.base.nextLocal ∉ vm.map (fun p => p.2.1) := (hlocVm0.mono hPreLeS2).not_mem (le_refl _)
            have hfreshOffs : localName s2.base.nextLocal ∉ offs.map (fun p => p.2.1) := (hlocOffs0.mono hPreLeS2).not_mem (le_refl _)
            have hfreshLoaded : localName s2.base.nextLocal ∉ ld0.map (fun p => p.2.1) := (hlocLoaded0.mono hPreLeS2).not_mem (le_refl _)
            have hvmRep' : ∀ y ny ry, ((x, localName s2.base.nextLocal, cx.varRep fid x) :: vm).lookup y = some (ny, ry) →
                ry = varBigRep cert plan fast fid y ∧ fast.repOf ((cert.fn fid).var y) = repOf P cert feat ((cert.fn fid).var y) := by
              intro y ny ry hl; by_cases hyx : y = x
              · subst hyx; simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
                obtain ⟨_, rfl⟩ := hl; exact ⟨rfl, hrepBind⟩
              · simp only [List.lookup, beq_false_of_ne hyx] at hl; exact hvmRep y ny ry hl
            have hlocVm' : AllLocalLt (s2.base.nextLocal + 1) (((x, localName s2.base.nextLocal, cx.varRep fid x) :: vm).map fun p => p.2.1) := by
              intro s hs; simp only [List.map_cons, List.mem_cons] at hs
              rcases hs with rfl | htl
              · exact ⟨s2.base.nextLocal, by omega, rfl⟩
              · exact hlocVm0.mono (by omega) s htl
            have hlocJ' : AllLocalLt (s2.base.nextLocal + 1) (jenv.flatMap fun je => je.capVars.map Prod.fst) := hlocJ0.mono (by omega)
            have hlocLoaded' : AllLocalLt (s2.base.nextLocal + 1) ((ld0.filter (·.1 != x)).map fun p => p.2.1) :=
              AllLocalLt_loaded_filter_w hlocLoaded0 (by omega)
            have hvmRepBase : ∀ y ny ry, vm.lookup y = some (ny, .base ry) → ry = cx.base.rep ((cert.fn fid).var y) := fun y ny ry hl => by
              obtain ⟨h1, h2⟩ := hvmRep y ny (.base ry) hl
              exact (varBigRep_eq_base_inv_w h1.symm).symm.trans h2
            have hvdX : ∀ d0, cx.varRep fid x = .base (.data d0) → validData P cert d0 = true := fun d0 hd0 =>
              (repOf_eq_data_inv_w (hrepBind.symm.trans (varBigRep_eq_base_inv_w hd0))).2
            have hvmValid' : ∀ p ∈ ((x, localName s2.base.nextLocal, cx.varRep fid x) :: vm), ∀ d0, p.2.2 = .base (.data d0) → validData P cert d0 = true := by
              intro p hp d0 hd0; rcases List.mem_cons.mp hp with rfl | htl
              · exact hvdX d0 hd0
              · exact hvmValid p htl d0 hd0
            obtain ⟨_, _, hoffR256, hnoTakesRhs⟩ := peepInv_tRhsBigE_w (noW32 := false) (fsh := cert.fn fid) hfok
              (fun h0 => by cases h0) (fun h0 => by cases h0) (fun h0 => by cases h0) hvmRepBase hvmValid
              (fun h0 => by cases h0) hvdX hoffs256 (fun h0 => by cases h0)
              (fun a b hrEq hx32 => ⟨(cert.fn fid).var x, (cert.fn fid).var x, hrEq ▸ hrhsOk, Shape.le_refl _,
                hrepBind.symm.trans (varBigRep_eq_base_inv_w hx32)⟩) hrhs
            have hoffs256' : ∀ p ∈ (match xOff? with | some off => (x, off) :: offs.filter (·.1 != x) | none => offs.filter (·.1 != x)), p.2.2 ≤ 256 := by
              intro p hp; cases hxO : xOff? with
              | none => simp only [hxO] at hp; exact hoffs256 p (List.mem_of_mem_filter hp)
              | some off =>
                rcases off with ⟨nm, d0⟩; simp only [hxO, List.mem_cons] at hp
                rcases hp with rfl | htl
                · exact hoffR256 nm d0 hxO
                · exact hoffs256 p (List.mem_of_mem_filter htl)
            have hReSafe : U32ExprSafeSplit world isUserOrJpName d re loc0 h := by
              by_cases hw32 : ∃ wop as0, rhs = .prim (.word .w32 wop) as0
              · obtain ⟨wop, as0, rfl⟩ := hw32
                unfold tRhsBigE at hrhs; dsimp only at hrhs
                obtain ⟨e0, sP, hprim, hret⟩ := bBind_inv hrhs; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                have hWordOk : wordRhsOk (cert.fn fid) (.prim (.word .w32 wop) as0) = true := by
                  unfold bigWordAllowedRhs at hrAllow; exact hrAllow
                exact u32ExprSafeSplit_tPrimBigE_w32_w fc ww ps hbw hwf htier hWordOk hEnvOk hlocVm0 hprim hdemS2 hflS2 henv0
              · exact u32ExprSafeSplit_of_noTakesU32Args (hnoTakesRhs fun wop as0 heq => False.elim (hw32 ⟨wop, as0, heq⟩))
            refine ⟨hReSafe, fun w1 hm bs evRhs hmp => ?_⟩
            simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmp; subst hmp
            by_cases hcall : ∃ g as, rhs = .call g as
            · obtain ⟨g, as, rfl⟩ := hcall
              unfold tRhsBigE at hrhs; dsimp only [cx] at hrhs
              cases hfun : P.fun? g with
              | none => simp only [hfun] at hrhs; exact False.elim (bLift_throw_false hrhs (fun _ _ => rfl))
              | some gd =>
                simp only [hfun] at hrhs
                by_cases hsz : g < P.size
                · simp only [hsz, ↓reduceIte] at hrhs
                  by_cases har : (as.length == gd.params.length) = true
                  · simp only [har, ↓reduceIte] at hrhs
                    obtain ⟨argEs, s2a, hmap, hrhs⟩ := bBind_inv hrhs
                    obtain ⟨eCo, s2b, hco, hret⟩ := bBind_inv hrhs; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                    obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv dummyEnc hrhsOk
                    obtain ⟨hgParamsOk, _⟩ := hchk.funs g gd hfun
                    have hgParamsEq : (cert.fn g).params = (gd.params.map Prod.fst).map (cert.fn g).var := paramsOk_eq_map_b hgParamsOk
                    obtain ⟨_, _, hgParamInfo, _, _⟩ := bigWordCoreProgram_funInfo hbw hfun hsz
                    have hleCo := (coerceBigE_spec hco).1
                    have hrsLen : as.length = (paramBigReps cert plan fast g gd).length := by
                      simp [paramBigReps, beq_iff_eq.mp har]
                    have hrsTarget : ∀ (idx : Nat) (a : Arg) (pr : BigRep) (v : Fir.Val),
                        as[idx]? = some a → (paramBigReps cert plan fast g gd)[idx]? = some pr → a.eval ρ = some v →
                        BCoerceTargetOkWord P cert feat pr v := by
                      intro idx a pr v haGet hprGet hav
                      rw [paramBigReps, List.getElem?_map] at hprGet
                      cases hpGet : (gd.params.map Prod.fst)[idx]? with
                      | none => simp [hpGet] at hprGet
                      | some p =>
                        rw [hpGet, Option.map_some, Option.some.injEq] at hprGet; subst hprGet
                        have hvOk : ValOk cert dummyEnc ((cert.fn g).var p) v := by
                          have h1 := argsOk_getElem?_w hArgsOk haGet (by rw [hgParamsEq, List.getElem?_map, hpGet]; rfl)
                          exact Fir.Proof.Shape.argSound hEnvOk h1 hav
                        exact BCoerceTargetOkWord.of_valOk_var hvOk (hgParamInfo p (List.mem_of_getElem? hpGet))
                    obtain ⟨v1, hv1Ok, hbtvr1, ext12⟩ :=
                      eval_coerceBigE_word_split fc ww ps hbw hwf (fun _ => htier) hco hdemS2 hflS2 evRhs
                        (Q := fun v => ValOk cert dummyEnc ((cert.fn fid).var x) v)
                        (fun w0 hm0 _ evCall => by
                          simp only [callE, qualifyExprF, qualifyExpr, Lower.qualifyName_funName,
                            Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evCall
                          obtain ⟨d', ws, hm1, hd', hargsEv, hcal⟩ :=
                            evalExprSplit_callUser_inv (isUser := isUserOrJpName)
                              (by simpa [instanceName, Instance.symbol] using isUserOrJpName_funName g) evCall
                          obtain ⟨_, hargsN⟩ := hargsEv.toEvalArgsN
                          obtain ⟨vs, hvs, hbtvrs, ext1⟩ :=
                            eval_tArgBigEs_word fc ww ps hbw hwf (fun _ _ _ => htier) hrsLen hmap
                              (hleCo.base.demand.trans hdemS2) (hleCo.flags.trans hflS2) henv0 hargsN hrsTarget
                          have hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs :=
                            valsOk_of_argsOk_w hEnvOk hArgsOk hvs
                          obtain ⟨_, v1, _, hcall1, hbtvr1⟩ :=
                            hFunNone d' hd' g gd hfun hsz vs ws hm1 w0 hm0 hbtvrs hvsOk hcal (HeapBelow.none _)
                          exact ⟨v1, hRetImp v1 (evalCall_valOk_w hchk hsz hvsOk hcall1), hbtvr1, ext1.trans hcal.heap_extends⟩)
                        (fun _ hvOk => BCoerceTargetOkWord.of_valOk_var hvOk hrepBind)
                    have henv' := (henv0.extend ext12).cons_fresh (x := x) hfreshVm hbtvr1
                    have hnz' := hnz.filter_ne x v1
                    have hoffs' := hoffs0.update (x := x) (nx := localName s2b.base.nextLocal) (v := v1)
                      (w1 := w1) (xOff? := none) hfreshOffs (fun _ _ h0 => by cases h0)
                    have hloaded' := (hloaded0.extend ext12).filter_bind (x := x)
                      (nx := localName s2b.base.nextLocal) (rx := cx.varRep fid x) (v := v1) (w1 := w1) hfreshLoaded
                    have hlocOffs' := AllLocalLt_offs_update_w (m := s2b.base.nextLocal + 1) hlocVm0 hlocOffs0
                      (x := x) (xOff? := none) (fun _ _ h0 => by cases h0) (by omega)
                    have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk hv1Ok
                    exact ihS k.size hkSize k rfl fid retR _ jenv _ _ _ _ s4 ke
                      (ρ.insert x v1) ((localName s2b.base.nextLocal, w1) :: loc0) hm
                      hretEq hrepRet hkOk (codeNarrowFree_bind hnf) hcpNd hkWord hvmRep' hvmValid' hk hdemLp hflLp
                      hlocVm' hlocJ' hlocOffs' hlocLoaded' hoffs256' hjNm hEnvOk' henv' hnz' hoffs' hloaded'
                  · simp only [har, Bool.false_eq_true, ↓reduceIte] at hrhs
                    obtain ⟨_, _, h1, _⟩ := bBind_inv hrhs; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
                · simp only [hsz, ↓reduceIte] at hrhs
                  obtain ⟨_, _, h1, _⟩ := bBind_inv hrhs; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
            · have hnotCall : ∀ g as, rhs ≠ .call g as := fun g as heq => hcall ⟨g, as, heq⟩
              obtain ⟨_, evRhsN⟩ := evRhs.toEvalExprN
              obtain ⟨v1, _, hv1Ok, hbtvr1, ext1, hxOff⟩ :=
                eval_tRhsBigE_word_noncall fc ww ps hbw hwf hrAllow hrhsOk hEnvOk hvmRep hlocVm0 hrepBind
                  (fun hno => by rw [hUses] at hno; cases hno) hrhs hdemS2 hflS2 henv0 hnz hoffs0 hloaded0 hnotCall evRhsN
              have henv' := (henv0.extend ext1).cons_fresh (x := x) hfreshVm hbtvr1
              have hnz' := hnz.filter_ne x v1
              have hoffs' := hoffs0.update (x := x) (nx := localName s2.base.nextLocal) (v := v1)
                (w1 := w1) (xOff? := xOff?) hfreshOffs (fun baseNm d0 ho => by
                  obtain ⟨hmem, n0, hvEq, hn0, hbase⟩ := hxOff baseNm d0 ho
                  have hneNx : localName s2.base.nextLocal ≠ baseNm := fun heq => by
                    subst heq; exact hmem.elim hfreshVm hfreshOffs
                  exact ⟨hneNx, n0, hvEq, hn0, hbase⟩)
              have hloaded' := (hloaded0.extend ext1).filter_bind (x := x)
                (nx := localName s2.base.nextLocal) (rx := cx.varRep fid x) (v := v1) (w1 := w1) hfreshLoaded
              have hlocOffs' := AllLocalLt_offs_update_w (m := s2.base.nextLocal + 1) hlocVm0 hlocOffs0
                (x := x) (xOff? := xOff?) (fun baseNm d0 ho => (hxOff baseNm d0 ho).1) (by omega)
              have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk hv1Ok
              cases xOff? <;>
                exact ihS k.size hkSize k rfl fid retR _ jenv _ _ _ _ s4 ke
                  (ρ.insert x v1) ((localName s2.base.nextLocal, w1) :: loc0) hm
                  hretEq hrepRet hkOk (codeNarrowFree_bind hnf) hcpNd hkWord hvmRep' hvmValid' hk hdemLp hflLp
                  hlocVm' hlocJ' hlocOffs' hlocLoaded' hoffs256' hjNm hEnvOk' henv' hnz' hoffs' hloaded'
          cases hpre : preloadBigProj? cx vm loaded x rhs k with
          | some znd =>
            rcases znd with ⟨z, nzNm, dZ⟩; simp only [hpre] at hcode
            obtain ⟨vx, s1a, hvx, hcode⟩ := bBind_inv hcode
            obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := bBind_inv hcode
            obtain ⟨nx, s3, hnx, hcode⟩ := bBind_inv hcode
            obtain ⟨ke, s4, hk, hret⟩ := bBind_inv hcode
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
            obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe hvx (fun _ => rfl)
            obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe hnx (fun _ => rfl)
            obtain ⟨hlookZ, hptrZ⟩ := BigNatProof.preloadBigProj?_some hpre
            have hle1Nl : st.base.nextLocal ≤ s1.base.nextLocal := hle1.base.nextLocal
            have hle1Succ : st.base.nextLocal ≤ s1.base.nextLocal + 1 := Nat.le_trans hle1Nl (Nat.le_succ _)
            have hfreshVm0 : localName s1.base.nextLocal ∉ vm.map (fun p => p.2.1) := (hlocVm.mono hle1Nl).not_mem (le_refl _)
            have hfreshOffs0 : localName s1.base.nextLocal ∉ offs.map (fun p => p.2.1) := (hlocOffs.mono hle1Nl).not_mem (le_refl _)
            have hfreshLoaded0 : localName s1.base.nextLocal ∉ loaded.map (fun p => p.2.1) := (hlocLoaded.mono hle1Nl).not_mem (le_refl _)
            refine ⟨u32ExprSafeSplit_of_noTakesU32Args (by simp [vE, noTakesU32Args]), fun wNode hm0 bs evLoad hmp => ?_⟩
            simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmp; subst hmp
            obtain ⟨hhm0, vz, hρz, hnodeZ⟩ := evalExprSplit_load_ptr_data_w hlookZ hptrZ henv
              (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad)
            rw [hhm0]
            exact hBindSafe { s1 with base := { s1.base with nextLocal := s1.base.nextLocal + 1 } }
              ((localName s1.base.nextLocal, wNode) :: locals)
              ((z, (localName s1.base.nextLocal, dZ)) :: loaded.filter (·.1 != z))
              re xOff? s2 s4 ke hrhs hk rfl
              (hlocVm.mono hle1Succ) (hlocJ.mono hle1Succ) (hlocOffs.mono hle1Succ)
              (AllLocalLt_loaded_insert_w hlocLoaded (Nat.lt_succ_self _) hle1Succ)
              (henv.cons_unused hfreshVm0) (hoffs.cons_unused hfreshOffs0)
              (hloaded.insert hlookZ hptrZ hρz hnodeZ hfreshLoaded0)
          | none =>
            simp only [hpre] at hcode
            obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := bBind_inv hcode
            obtain ⟨nx, s3, hnx, hcode⟩ := bBind_inv hcode
            obtain ⟨ke, s4, hk, hret⟩ := bBind_inv hcode
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
            obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe hnx (fun _ => rfl)
            exact hBindSafe s1 locals loaded re xOff? s2 s4 ke hrhs hk rfl
              (hlocVm.mono hle1.base.nextLocal) (hlocJ.mono hle1.base.nextLocal)
              (hlocOffs.mono hle1.base.nextLocal) (hlocLoaded.mono hle1.base.nextLocal)
              henv hoffs hloaded
      | case x alts dOpt =>
        cases hCodeOk with
        | case hAltsOk hOptOk =>
          simp only [TypedBackward.codeParamsNodup, codeBigWordOk, Bool.and_eq_true] at hcpNd hwordC
          unfold tCodeBigE at hcode
          cases hlook : vm.lookup x with
          | none => simp only [hlook] at hcode; exact False.elim (bLift_throw_false hcode (fun _ _ => rfl))
          | some nr =>
            rcases nr with ⟨nx, rx⟩; simp only [hlook] at hcode
            have hCaseSafe :
                ∀ (scrutNm : String) (ld0 : LoadedMap) (s0 s1 s2 : BState)
                  (altEs : List (CtorKey × Lower.Expr)) (dE : Option Lower.Expr) (ce : Lower.Expr)
                  (loc0 : Environment F Nat) (wx : SourceValue F) (vx : Fir.Val),
                  tAltsBigE cx fid retR vm jenv nz offs ld0 x rx alts s0 = .ok (altEs, s1) →
                  tOptBigE cx fid retR vm jenv nz offs ld0 dOpt s1 = .ok (dE, s2) →
                  tCaseBigE cx scrutNm rx retR altEs dE s2 = .ok (ce, st') →
                  ρ.get? x = some vx →
                  loc0.find? (·.1 == scrutNm) = some (scrutNm, wx) →
                  BTVRScrut P cert plan fast h rx vx wx →
                  AllLocalLt s0.base.nextLocal (vm.map fun p => p.2.1) →
                  AllLocalLt s0.base.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
                  AllLocalLt s0.base.nextLocal (offs.map fun p => p.2.1) →
                  AllLocalLt s0.base.nextLocal (ld0.map fun p => p.2.1) →
                  BEnvRel P cert plan fast h vm ρ loc0 →
                  OffsRel ρ loc0 offs →
                  BLoadedRel P cert plan fast h ρ vm loc0 ld0 →
                  U32ExprSafeSplit world isUserOrJpName d ce loc0 h := by
              intro scrutNm ld0 s0 s1 s2 altEs dE ce loc0 wx vx
                halts hdOpt hcase hρx hlocx hbtvrX
                hlocVm0 hlocJ0 hlocOffs0 hlocLoaded0 henv0 hoffs0 hloaded0
              have hleAlts := tAltsBigE_stateLe halts
              have hleOpt := tOptBigE_stateLe hdOpt
              have hleCase := (tCaseBigE_spec hcase).1
              have hdemS2 : DemandLe s2.base.demand lp.demand := hleCase.base.demand.trans hdemLp
              have hdemS1 : DemandLe s1.base.demand lp.demand := hleOpt.base.demand.trans hdemS2
              have hflS2 : BFlagsLe s2 ps.stFinal := hleCase.flags.trans hflLp
              have hflS1 : BFlagsLe s1 ps.stFinal := hleOpt.flags.trans hflS2
              have hLocPres : ∀ loc',
                  (loc' = loc0 ∨ (rx = .base .obj ∧ ∃ kq wq, s2.base.nextLocal ≤ kq ∧ loc' = (localName kq, wq) :: loc0)) →
                  BEnvRel P cert plan fast h vm ρ loc' ∧ OffsRel ρ loc' offs ∧ BLoadedRel P cert plan fast h ρ vm loc' ld0 := by
                intro loc' hlr; rcases hlr with rfl | ⟨_, kq, wq, hkqGe, rfl⟩
                · exact ⟨henv0, hoffs0, hloaded0⟩
                · have hs0LeKq : s0.base.nextLocal ≤ kq := Nat.le_trans (hleAlts.trans hleOpt).base.nextLocal hkqGe
                  exact ⟨henv0.cons_unused (hlocVm0.not_mem hs0LeKq),
                         hoffs0.cons_unused (hlocOffs0.not_mem hs0LeKq),
                         hloaded0.cons_unused (hlocLoaded0.not_mem hs0LeKq)⟩
              refine u32ExprSafeSplit_tCaseBigE_w fc ww ps hbw hRetValid (fun _ => htier) hcase hdemLp hlocx hbtvrX ?_ ?_
              · intro ck be hmem hpos loc' hloc'
                obtain ⟨_, _, hAltMem⟩ := tAltsBigE_find_sound_word (k := ck) halts
                obtain ⟨b, stA, stB, hbSz, hbCode, hleA, _, hdemB, hflB, hbOk, hbNf, hbNd, hbWord⟩ := hAltMem ck be hmem
                obtain ⟨henv', hoffs', hloaded'⟩ := hLocPres loc' hloc'
                have hnzB : NzRel ρ (if (rx == .bigNat || rx.isFieldNat) && P.known.natSucc == some ck then
                    if nz.contains x then nz else x :: nz else nz) := by
                  by_cases hcond : ((rx == .bigNat || rx.isFieldNat) && P.known.natSucc == some ck) = true
                  · simp only [hcond, ↓reduceIte]
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    obtain ⟨n0, rfl, hn0Pos⟩ := hpos hcond.1 hcond.2
                    split
                    · exact hnz
                    · exact hnz.cons hρx hn0Pos
                  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hnz
                have hbLt : b.size < n := by rw [← hcsz]; simp only [Code.size]; omega
                exact ihS b.size hbLt b rfl fid retR vm jenv _ offs ld0 stA stB be ρ loc' h
                  hretEq hrepRet (hbOk hAltsOk) (hbNf (codeNarrowFree_case hnf).1) (hbNd hcpNd.1) (hbWord hwordC.1) hvmRep hvmValid hbCode
                  (hdemB.trans hdemS1) (hflB.trans hflS1)
                  (hlocVm0.mono hleA) (hlocJ0.mono hleA) (hlocOffs0.mono hleA) (hlocLoaded0.mono hleA)
                  hoffs256 hjNm hEnvOk henv' hnzB hoffs' hloaded'
              · intro de hdEq loc' hloc'
                cases dOpt with
                | none => obtain ⟨hdN, _⟩ := tOptBigE_none_inv_w hdOpt; rw [hdN] at hdEq; cases hdEq
                | some dc =>
                  obtain ⟨de', hcodeD, hdS⟩ := tOptBigE_some_inv_w hdOpt
                  rw [hdS, Option.some.injEq] at hdEq; subst hdEq
                  cases hOptOk with
                  | present hdcOk =>
                    obtain ⟨henv', hoffs', hloaded'⟩ := hLocPres loc' hloc'
                    have hdcLt : dc.size < n := by rw [← hcsz]; simp only [Code.size, Code.optSize]; omega
                    exact ihS dc.size hdcLt dc rfl fid retR vm jenv nz offs ld0 s1 s2 de' ρ loc' h
                      hretEq hrepRet hdcOk (codeNarrowFree_case hnf).2 hcpNd.2 hwordC.2 hvmRep hvmValid hcodeD hdemS2 hflS2
                      (hlocVm0.mono hleAlts.base.nextLocal) (hlocJ0.mono hleAlts.base.nextLocal)
                      (hlocOffs0.mono hleAlts.base.nextLocal) (hlocLoaded0.mono hleAlts.base.nextLocal)
                      hoffs256 hjNm hEnvOk henv' hnz hoffs' hloaded'
            have hCaseDirect : ∀ {altEs : List (CtorKey × Lower.Expr)} {dE : Option Lower.Expr} {s1 s2 : BState},
                (∀ v w, BTVR P cert plan fast h rx v w → BTVRScrut P cert plan fast h rx v w) →
                tAltsBigE cx fid retR vm jenv nz offs loaded x rx alts st = .ok (altEs, s1) →
                tOptBigE cx fid retR vm jenv nz offs loaded dOpt s1 = .ok (dE, s2) →
                tCaseBigE cx nx rx retR altEs dE s2 = .ok (e, st') →
                U32ExprSafeSplit world isUserOrJpName d e locals h := by
              intro altEs dE s1 s2 hToScrut halts hdOpt hcase
              cases hlocx : locals.find? (·.1 == nx) with
              | none => exact u32ExprSafeSplit_tCaseBigE_none_w hfok hRetValid hcase hlocx
              | some p =>
                rcases p with ⟨nx', wx⟩
                have hnxEq : nx' = nx := beq_iff_eq.mp (by simpa using List.find?_some hlocx)
                rw [hnxEq] at hlocx
                obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx rx wx hlook hlocx
                exact hCaseSafe nx loaded st s1 s2 altEs dE e locals wx vxFir
                  halts hdOpt hcase hρx hlocx (hToScrut vxFir wx hbtvrX)
                  hlocVm hlocJ hlocOffs hlocLoaded henv hoffs hloaded
            cases rx with
            | bigNat =>
              obtain ⟨altEs, s1, halts, hcode⟩ := bBind_inv hcode
              obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_inv hcode
              exact hCaseDirect (fun _ _ hb => hb) halts hdOpt hcase
            | base rb =>
              cases rb with
              | data did =>
                by_cases hptr : fast.isPtrData did = true
                · simp only [cx, BigCx.isPtrData, hptr, ↓reduceIte] at hcode
                  cases hll : lookupLoaded loaded x did with
                  | some vxNm =>
                    simp only [hll] at hcode
                    obtain ⟨altEs, s1, halts, hcode⟩ := bBind_inv hcode
                    obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_inv hcode
                    obtain ⟨_, vxFir, nd0, _, _, hρx, hlocVx, hnd0⟩ := hloaded x vxNm did (lookupLoaded_eq_some hll)
                    exact hCaseSafe vxNm loaded st s1 s2 altEs dE e locals nd0 vxFir
                      halts hdOpt hcase hρx hlocVx hnd0 hlocVm hlocJ hlocOffs hlocLoaded henv hoffs hloaded
                  | none =>
                    simp only [hll] at hcode
                    obtain ⟨vx, s0, hvx, hcode⟩ := bBind_inv hcode
                    obtain ⟨altEs, s1, halts, hcode⟩ := bBind_inv hcode
                    obtain ⟨dE, s2, hdOpt, hcode⟩ := bBind_inv hcode
                    obtain ⟨ce, s3, hcase, hret⟩ := bBind_inv hcode
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                    obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe hvx (fun _ => rfl)
                    have hfreshVm0 : localName st.base.nextLocal ∉ vm.map (fun p => p.2.1) := hlocVm.not_mem (le_refl _)
                    have hfreshOffs0 : localName st.base.nextLocal ∉ offs.map (fun p => p.2.1) := hlocOffs.not_mem (le_refl _)
                    have hfreshLoaded0 : localName st.base.nextLocal ∉ loaded.map (fun p => p.2.1) := hlocLoaded.not_mem (le_refl _)
                    refine ⟨u32ExprSafeSplit_of_noTakesU32Args (by simp [vE, noTakesU32Args]), fun wNode hm0 bs evLoad hmp => ?_⟩
                    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmp; subst hmp
                    obtain ⟨hhm0, vxFir, hρx, hnd0⟩ := evalExprSplit_load_ptr_data_w hlook hptr henv
                      (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad)
                    rw [hhm0]
                    exact hCaseSafe (localName st.base.nextLocal)
                      ((x, (localName st.base.nextLocal, did)) :: loaded.filter (·.1 != x))
                      { st with base := { st.base with nextLocal := st.base.nextLocal + 1 } } s1 s2 altEs dE ce
                      ((localName st.base.nextLocal, wNode) :: locals) wNode vxFir
                      halts hdOpt hcase hρx (by simp) hnd0
                      (hlocVm.mono (Nat.le_succ _)) (hlocJ.mono (Nat.le_succ _))
                      (hlocOffs.mono (Nat.le_succ _))
                      (AllLocalLt_loaded_insert_w hlocLoaded (Nat.lt_succ_self _) (Nat.le_succ _))
                      (henv.cons_unused hfreshVm0) (hoffs.cons_unused hfreshOffs0)
                      (hloaded.insert hlook hptr hρx hnd0 hfreshLoaded0)
                · have hptrf : fast.isPtrData did = false := Bool.eq_false_iff.mpr hptr
                  simp only [cx, BigCx.isPtrData, hptrf, Bool.false_eq_true, ↓reduceIte] at hcode
                  obtain ⟨altEs, s1, halts, hcode⟩ := bBind_inv hcode
                  obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_inv hcode
                  exact hCaseDirect (fun _ _ hb => BTVR_data_noPtr_inv hptrf hb) halts hdOpt hcase
              | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
                obtain ⟨altEs, s1, halts, hcode⟩ := bBind_inv hcode
                obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_inv hcode
                exact hCaseDirect (fun _ _ hb => hb) halts hdOpt hcase
  intro fid retR vm jenv nz offs loaded c st st' e ρ locals h
  exact bySize c.size c rfl fid retR vm jenv nz offs loaded st st' e ρ locals h

end BigU32Safety


end IxCC.AiurBackend.BigNatWordBackward
