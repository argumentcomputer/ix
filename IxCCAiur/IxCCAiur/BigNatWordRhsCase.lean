import IxCCAiur.BigNatWordPrim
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

open private wordRepPub liftBasePub bFreshLocalPub bMarkPub bBind_inv bFreshLocal_stateLe bMark_stateLe bLift_throw_false withUnboxedWordArgs_poly dataCtorIdx_poly tBind_step_inv tLift_err_false wordRepOfW mem_of_lookup_eq_some_w liftBase_inv_w wordOutRepPubW varBigRep_eq_base_inv_w filterMapM_pure_stateT_w repOf_eq_data_inv_w from IxCCAiur.BigNatWordCore
open private evalExprN_index_w coerceTargetOk_word_w evalRhs_word1_w isBigVarArgPub isBigVarArgPub_of_isBigArgPub allLocalLt_not_mem_w BEnvRel.cons_unused eval_tPrimE_nat_word evalExprN_array4_w wordOutRepW eval_tPrimE_word_base from IxCCAiur.BigNatWordPrim

/-! ## 6B. `withUnboxedWordArgs`, `tPrimBigE`, `tRhsBigE`, and `tCaseBigE` Word Soundness -/

section BigPrimRhsCaseWord

variable {F : Type} [Field F] [DecidableEq F]



/-- Helper: `wordOutRepPubW` agrees with `wordOutRepW` on all non-decision, non-`toNat` word ops. -/
private theorem wordOutRep_eq_some_w (w : IxCC.Src.Width) (wop : IxCC.Src.WordOp)
    (hndec : wop ≠ .decEq ∧ wop ≠ .decLt ∧ wop ≠ .decLe) (hntn : wop ≠ .toNat) :
    wordOutRepPubW w wop = some (wordOutRepW w wop) := by
  cases wop <;> first | rfl | exact False.elim (hndec.1 rfl) | exact False.elim (hndec.2.1 rfl) |
    exact False.elim (hndec.2.2 rfl) | exact False.elim (hntn rfl)

private theorem withUnboxedWordArgsPub_go_stateLe {cx : BigCx} {w : IxCC.Src.Width}
    {k : BVarMap → List Arg → BLowerM Lower.Expr}
    (hk : ∀ vm' as' sa sb ea, k vm' as' sa = .ok (ea, sb) → BStateLe sa sb) :
    ∀ as0 vm0 rev0 sa sb ea,
      withUnboxedWordArgsPub.go cx w k vm0 rev0 as0 sa = .ok (ea, sb) → BStateLe sa sb
  | [], _, _, _, _, _, h0 => hk _ _ _ _ _ h0
  | a :: rest, vm0, rev0, sa, sb, ea, h0 => by
    unfold withUnboxedWordArgsPub.go at h0
    cases a with
    | lit _ | erased => exact withUnboxedWordArgsPub_go_stateLe hk rest _ _ _ _ _ h0
    | var x =>
      cases hl : vm0.lookup x with
      | none => simp only [hl] at h0; exact withUnboxedWordArgsPub_go_stateLe hk rest _ _ _ _ _ h0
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
          exact (hle2.trans (coerceBigE_spec hco3).1).trans (withUnboxedWordArgsPub_go_stateLe hk rest _ _ _ _ _ hgo4)
        | base rb =>
          cases rb with
          | obj =>
            simp only [hl] at h0
            obtain ⟨ux, s2, hf2, h0⟩ := bBind_inv h0
            obtain ⟨_, _, hle2⟩ := bFreshLocal_stateLe hf2 (fun _ => rfl)
            obtain ⟨unb, s3, hco3, h0⟩ := bBind_inv h0
            obtain ⟨bd, s4, hgo4, h0⟩ := bBind_inv h0
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
            exact (hle2.trans (coerceBigE_spec hco3).1).trans (withUnboxedWordArgsPub_go_stateLe hk rest _ _ _ _ _ hgo4)
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
            simp only [hl] at h0; exact withUnboxedWordArgsPub_go_stateLe hk rest _ _ _ _ _ h0

/-- Coercion from `.base .obj` to a word rep `.base (wordRepPub w)` needs only a range bound
on `.lit (.nat n)` (not `CoerceTargetOk` on non-Nat values, since all four coercions fail on
non-Nat objects!). -/
private theorem eval_coerceBigE_obj_to_word_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {w : IxCC.Src.Width} {e res : Lower.Expr} {st st' : BState}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Fir.Val → Prop}
    (hu32Tier : w = .w32 → lp.tier = .u32 ∨ lp.tier = .u64)
    (hco : coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      (.base .obj) (.base (wordRepPub w)) e st = .ok (res, st'))
    (hdem : DemandLe st'.base.demand lp.demand) (hfl : BFlagsLe st' ps.stFinal)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) hm (.base .obj) v w0 ∧ Heap.Extends h hm)
    (hBound : ∀ n, Q (.lit (.nat n)) → n < w.size) :
    ∃ n, Q (.lit (.nat n)) ∧
      BTVR P cert plan (bigFast P cert) h' (.base (wordRepPub w)) (.lit (.nat n)) r ∧
      Heap.Extends h h' := by
  have kp : KernelPrimContracts world := ww.lw.kprim ps.planNe
  have hMarkObj2F : ∀ {fM : BLowerM Unit} {s0 s1 : BState},
      fM s0 = .ok ((), s1) →
      (∀ s, fM s = .ok ((), { s with needBigNat := true, needObjToField := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
      s1.needObjToField = true := fun hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
  have hMarkObj2U32 : ∀ {fM : BLowerM Unit} {s0 s1 : BState},
      fM s0 = .ok ((), s1) →
      (∀ s, fM s = .ok ((), { s with needBigNat := true, needObjToU32 := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true, needU32OfField := true } } })) →
      s1.needObjToU32 = true ∧ s1.base.demand.needU32OfField = true := fun hf hd => by
    rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); exact ⟨rfl, rfl⟩
  have hMarkObj2U64 : ∀ {fM : BLowerM Unit} {s0 s1 : BState},
      fM s0 = .ok ((), s1) →
      (∀ s, fM s = .ok ((), { s with needBigNat := true, needObjToU64 := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
      s1.needObjToU64 = true := fun hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
  unfold coerceBigE at hco
  cases w with
  | w8 =>
    dsimp only [wordRepPub] at hco
    obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
    have ho2f := hMarkObj2F h1 (fun _ => rfl)
    obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
    obtain ⟨hs2, _⟩ := bMark_stateLe h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco
    obtain ⟨_, hs3, _⟩ := bFreshLocal_stateLe h3 (fun _ => rfl)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
    have hdu56 : lp.demand.needCheckU56 = true := by apply hdem.needCheckU56; rw [hs3, hs2]
    have ho2fF : ps.stFinal.needObjToField = true := by apply hfl.needObjToField; rw [hs3, hs2]; exact ho2f
    simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
      show qualifyName "obj_to_field" = qualified "obj_to_field" from rfl,
      show qualifyName "check_u8" = qualified "check_u8" from rfl,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
    obtain ⟨w0, hm, evO2F, evK⟩ := evalExprN_let_bind_inv ev
    obtain ⟨_, h1, evChk, evRet⟩ := evalExprN_let_wildcard_inv evK
    obtain ⟨_, v1, h2, _, evV1, calChk⟩ := evalExprN_call1_inv evChk
    obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1; obtain ⟨_, rfl⟩ := hl1
    obtain ⟨rfl, h1Eq, ⟨m, hm256, rfl⟩⟩ := TypedGadgets.eval_check_u8
      (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdu56]))) (ps.hasCheckU8 ww.lw (Or.inl hdu56)) calChk.toEvalFn
    subst h1Eq
    obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2; obtain ⟨_, rfl⟩ := hl2
    obtain ⟨_, vp, h0, _, evE, calO⟩ := evalExprN_call1_inv evO2F
    obtain ⟨v, hvQ, hb, ext1⟩ := he vp h0 evE
    obtain ⟨n, rfl, hn, hfeq, ext2⟩ := eval_objToField kp (ps.hasObjToField ww.lw (Or.inl ho2fF)) (BTVR_obj_inv hb) calO.toEvalFn
    have hnm : n = m := fc.toFieldCompatible.natCast_inj56 hn (Nat.lt_trans hm256 (by decide)) (Aiur.Value.field.inj hfeq.symm)
    subst hnm; exact ⟨n, hvQ, .w8 hm256, ext1.trans ext2⟩
  | w16 =>
    dsimp only [wordRepPub] at hco
    obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
    have ho2f := hMarkObj2F h1 (fun _ => rfl)
    obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
    obtain ⟨hs2, _⟩ := bMark_stateLe h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco
    obtain ⟨_, hs3, _⟩ := bFreshLocal_stateLe h3 (fun _ => rfl)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
    have hdu16 : lp.demand.needCheckU16 = true := by apply hdem.needCheckU16; rw [hs3, hs2]
    have ho2fF : ps.stFinal.needObjToField = true := by apply hfl.needObjToField; rw [hs3, hs2]; exact ho2f
    simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
      show qualifyName "obj_to_field" = qualified "obj_to_field" from rfl,
      show qualifyName "check_u16" = qualified "check_u16" from rfl,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
    obtain ⟨w0, hm, evO2F, evK⟩ := evalExprN_let_bind_inv ev
    obtain ⟨_, h1, evChk, evRet⟩ := evalExprN_let_wildcard_inv evK
    obtain ⟨_, v1, h2, _, evV1, calChk⟩ := evalExprN_call1_inv evChk
    obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1; obtain ⟨_, rfl⟩ := hl1
    obtain ⟨rfl, h1Eq, ⟨m, hm65, rfl⟩⟩ := TypedGadgets.eval_check_u16
      (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdu16]))) (ps.hasCheckU16 ww.lw hdu16) calChk.toEvalFn
    subst h1Eq
    obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2; obtain ⟨_, rfl⟩ := hl2
    obtain ⟨_, vp, h0, _, evE, calO⟩ := evalExprN_call1_inv evO2F
    obtain ⟨v, hvQ, hb, ext1⟩ := he vp h0 evE
    obtain ⟨n, rfl, hn, hfeq, ext2⟩ := eval_objToField kp (ps.hasObjToField ww.lw (Or.inl ho2fF)) (BTVR_obj_inv hb) calO.toEvalFn
    have hnm : n = m := fc.toFieldCompatible.natCast_inj56 hn (Nat.lt_trans hm65 (by decide)) (Aiur.Value.field.inj hfeq.symm)
    subst hnm; exact ⟨n, hvQ, .w16 hm65, ext1.trans ext2⟩
  | w32 =>
    dsimp only [wordRepPub] at hco
    obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
    obtain ⟨ho2u, hdu32⟩ := hMarkObj2U32 h1 (fun _ => rfl)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
    simp only [callE, qualifyExprF, qualifyExpr,
      show qualifyName "obj_to_u32" = qualified "obj_to_u32" from rfl,
      Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
    obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm evE
    obtain ⟨ext2, hb32⟩ := eval_objToU32_btvr fc
      (TypedBackward.WordSupport.u32Contracts_of_lib (ww.u32Lib (hu32Tier rfl))) kp
      (hasU32OfField_big ww.lw ps (hdem.needU32OfField hdu32))
      (hasObjToU32_big ww.lw ps (Or.inl (hfl.needObjToU32 ho2u)))
      hb (fun n hv => by subst hv; simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using hBound n hvQ) cal.toEvalFn
    obtain ⟨n, hwu, rfl⟩ := BTVR_w32_inv hb32
    exact ⟨n, hvQ, .w32 hwu, ext1.trans ext2⟩
  | w64 =>
    dsimp only [wordRepPub] at hco
    obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
    have ho2u := hMarkObj2U64 h1 (fun _ => rfl)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
    simp only [callE, qualifyExprF, qualifyExpr,
      show qualifyName "obj_to_u64" = qualified "obj_to_u64" from rfl,
      Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨_, vw, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
    obtain ⟨v, hvQ, hb, ext1⟩ := he vw hm evE
    obtain ⟨ext2, hb64⟩ := eval_objToU64_btvr fc kp
      (hasObjToU64_big ww.lw ps (Or.inl (hfl.needObjToU64 ho2u))) hb cal.toEvalFn
    obtain ⟨n, hwu, rfl⟩ := BTVR_w64_inv hb64
    exact ⟨n, hvQ, .w64 hwu, ext1.trans ext2⟩

/-- `tArgBigE` targeting a word rep `.base (wordRepPub w)` needs only a range bound on `.lit (.nat n)`. -/
private theorem eval_tArgBigE_to_word_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {w : IxCC.Src.Width}
    {st st' : BState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hu32Tier : ((∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ w = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : tArgBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm a (.base (wordRepPub w)) st = .ok (res, st'))
    (hdem : DemandLe st'.base.demand lp.demand) (hfl : BFlagsLe st' ps.stFinal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hBound : ∀ n, a.eval ρ = some (.lit (.nat n)) → n < w.size) :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧
      BTVR P cert plan (bigFast P cert) h' (.base (wordRepPub w)) (.lit (.nat n)) r ∧
      Heap.Extends h h' := by
  have kp : KernelPrimContracts world := ww.lw.kprim ps.planNe
  have hFallback : (∀ n, a ≠ .lit (.nat n)) →
      ∃ n, a.eval ρ = some (.lit (.nat n)) ∧
        BTVR P cert plan (bigFast P cert) h' (.base (wordRepPub w)) (.lit (.nat n)) r ∧
        Heap.Extends h h' := by
    intro hNotNat
    have haRaw : (tArgBigRaw vm a >>=
        fun p => coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
          p.2 (.base (wordRepPub w)) p.1) st = Except.ok (res, st') := by
      cases a with
      | var _ | erased => exact ha
      | lit l => cases l with | nat n => exact absurd rfl (hNotNat n) | str _ => exact ha
    obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := bBind_inv haRaw
    have hcoU32 : (ra = .base .w32 ∨ BigRep.base (wordRepPub w) = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
      rintro (h1 | h2)
      · apply hu32Tier; left
        cases a with
        | var x =>
          unfold tArgBigRaw at hraw
          cases hlu : vm.lookup x with
          | none => simp [hlu] at hraw; exact False.elim (bLift_throw_false hraw (fun _ _ => rfl))
          | some p => rcases p with ⟨nx, rx⟩; simp [hlu] at hraw; obtain ⟨⟨_, rfl⟩, _⟩ := Prod.mk.inj (Except.ok.inj hraw); exact ⟨x, nx, rfl, h1 ▸ hlu⟩
        | lit l => cases l with
          | nat n => exact absurd rfl (hNotNat n)
          | str _ => unfold tArgBigRaw at hraw; obtain ⟨_, _, _, h⟩ := bBind_inv hraw; obtain ⟨⟨_, rfl⟩, _⟩ := Prod.mk.inj (Except.ok.inj h); cases h1
        | erased => unfold tArgBigRaw at hraw; obtain ⟨⟨_, rfl⟩, _⟩ := Prod.mk.inj (Except.ok.inj hraw); cases h1
      · apply hu32Tier; right; cases w <;> simp [wordRepPub] at h2 ⊢
    cases ra with
    | bigNat =>
      obtain ⟨v, ⟨hav, n, hvEq⟩, hbt, ext⟩ := eval_coerceBigE_word fc ww ps hbw hwf hcoU32 hco hdem hfl ev
        (Q := fun v => a.eval ρ = some v ∧ ∃ n, v = .lit (.nat n))
        (fun w0 hm ev0 => by
          obtain ⟨v, hav, hb, ext0⟩ := eval_tArgBigRaw fc kp hraw henv ev0
          obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hb
          exact ⟨.lit (.nat n), ⟨hav, n, rfl⟩, .bigNat hp, ext0⟩)
        (fun v ⟨hav, n, hvEq⟩ => by subst hvEq; cases w <;> exact coerceTargetOk_word_w (hBound n hav))
      subst hvEq; exact ⟨n, hav, hbt, ext⟩
    | base rb =>
      cases rb with
      | obj =>
        exact eval_coerceBigE_obj_to_word_w fc ww ps (fun hw32 => hu32Tier (Or.inr hw32)) hco hdem hfl ev
          (fun w0 hm ev0 => eval_tArgBigRaw fc kp hraw henv ev0) hBound
      | nat _ | w8 | w16 | w32 | w64 =>
        obtain ⟨v, ⟨hav, n, hvEq⟩, hbt, ext⟩ := eval_coerceBigE_word fc ww ps hbw hwf hcoU32 hco hdem hfl ev
          (Q := fun v => a.eval ρ = some v ∧ ∃ n, v = .lit (.nat n))
          (fun w0 hm ev0 => by
            obtain ⟨v, hav, hb, ext0⟩ := eval_tArgBigRaw fc kp hraw henv ev0
            have hnat : ∃ n, v = .lit (.nat n) := by cases hb; exact ⟨_, rfl⟩
            exact ⟨v, ⟨hav, hnat⟩, hb, ext0⟩)
          (fun v ⟨hav, n, hvEq⟩ => by subst hvEq; cases w <;> exact coerceTargetOk_word_w (hBound n hav))
        subst hvEq; exact ⟨n, hav, hbt, ext⟩
      | irr | «enum» _ | data _ =>
        cases w <;> (
          unfold coerceBigE at hco
          simp only [wordRepPub, beq_iff_eq, BigRep.base.injEq, reduceCtorEq, ↓reduceIte] at hco
          obtain ⟨_, ht, _⟩ := liftBase_inv_w hco (fun _ _ => rfl)
          unfold TypedLower.coerceE at ht; dsimp only at ht
          exact False.elim (tLift_err_false (st := s1.base) ht (fun _ _ => rfl)))
  cases a with
  | var _ | erased => exact hFallback (fun _ h => by cases h)
  | lit l =>
    cases l with
    | str _ => exact hFallback (fun _ h => by cases h)
    | nat n =>
      obtain ⟨v, hav, hbt, ext⟩ := eval_tArgBigE_word fc ww ps hbw hwf
        (fun h32 => hu32Tier (by rcases h32 with ⟨_, _, h, _⟩ | h; cases h; right; cases w <;> simp [wordRepPub] at h ⊢))
        ha hdem hfl henv ev
        (fun v hv => by
          have hvEq : v = .lit (.nat n) := Option.some.inj hv.symm
          subst hvEq; cases w <;> exact coerceTargetOk_word_w (hBound n rfl))
      have hvEq : v = .lit (.nat n) := Option.some.inj hav.symm
      subst hvEq; exact ⟨n, hav, hbt, ext⟩

/-- Backward simulation for `withUnboxedWordArgsPub.go` across ALL 4 widths (`w8`, `w16`, `w32`, `w64`):
peels every `letE ux (coerceBigE ... (vE nx))` binding for `.base .obj` / `.bigNat` args,
producing an extended `(vm', locals', h1, st1)` where NO arg in `rev.reverse ++ as` is `.obj` or `.bigNat`. -/
private theorem eval_withUnboxedWordArgsPub_go_word {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {w : IxCC.Src.Width}
    {k : BVarMap → List Arg → BLowerM Lower.Expr}
    (hkLe : ∀ vm' as' s0 s1 e, k vm' as' s0 = .ok (e, s1) → BStateLe s0 s1)
    {ρ : Env}
    (hu32Tier : w = .w32 → lp.tier = .u32 ∨ lp.tier = .u64) :
    ∀ (as rev : List Arg) (vm : BVarMap) (st st' : BState) (res : Lower.Expr)
      (locals : Environment F Nat) (h h' : Heap F) (r : SourceValue F),
      (∀ a ∈ rev, isBigVarArgPub vm a = false ∧ isObjArgPub vm a = false) →
      (∀ a ∈ as, ∀ n, a.eval ρ = some (.lit (.nat n)) → n < w.size) →
      AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1) →
      withUnboxedWordArgsPub.go
        { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
        w k vm rev as st = .ok (res, st') →
      DemandLe st'.base.demand lp.demand →
      BFlagsLe st' ps.stFinal →
      BEnvRel P cert plan (bigFast P cert) h vm ρ locals →
      EvalExprN world dDepth [] locals (qualifyExprF F res) h r h' →
      ∃ vm' st1 res' locals' h1,
        k vm' (rev.reverse ++ as) st1 = .ok (res', st') ∧
        BStateLe st st1 ∧
        AllLocalLt st1.base.nextLocal (vm'.map fun p => p.2.1) ∧
        (∀ a ∈ rev.reverse ++ as, isBigVarArgPub vm' a = false ∧ isObjArgPub vm' a = false) ∧
        (∀ y ny, vm'.lookup y = some (ny, .base .w32) → w = .w32 ∨ vm.lookup y = some (ny, .base .w32)) ∧
        BEnvRel P cert plan (bigFast P cert) h1 vm' ρ locals' ∧
        Heap.Extends h h1 ∧
        EvalExprN world dDepth [] locals' (qualifyExprF F res') h1 r h'
  | [], rev, vm, st, st', res, locals, h, h', r, hrev, _, hloc, hgo, _, _, henv, ev => by
    simp only [withUnboxedWordArgsPub.go] at hgo
    exact ⟨vm, st, res, locals, h, by simpa using hgo, BStateLe.refl _, hloc,
      fun a ha => hrev a (by simpa using ha), fun _ _ hlu => Or.inr hlu, henv, Heap.Extends.refl _, ev⟩
  | a :: rest, rev, vm, st, st', res, locals, h, h', r, hrev, hlt, hloc, hgo, hdem, hfl, henv, ev => by
    have hgoLe := withUnboxedWordArgsPub_go_stateLe (cx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }) (w := w) hkLe
    have hltRest : ∀ a0 ∈ rest, ∀ n, a0.eval ρ = some (.lit (.nat n)) → n < w.size :=
      fun a0 ha0 => hlt a0 (List.mem_cons_of_mem _ ha0)
    have hNoChange : (isBigVarArgPub vm a = false ∧ isObjArgPub vm a = false) →
        withUnboxedWordArgsPub.go
          { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
          w k vm (a :: rev) rest st = .ok (res, st') →
        ∃ vm' st1 res' locals' h1,
          k vm' (rev.reverse ++ a :: rest) st1 = .ok (res', st') ∧
          BStateLe st st1 ∧
          AllLocalLt st1.base.nextLocal (vm'.map fun p => p.2.1) ∧
          (∀ a0 ∈ rev.reverse ++ a :: rest, isBigVarArgPub vm' a0 = false ∧ isObjArgPub vm' a0 = false) ∧
          (∀ y ny, vm'.lookup y = some (ny, .base .w32) → w = .w32 ∨ vm.lookup y = some (ny, .base .w32)) ∧
          BEnvRel P cert plan (bigFast P cert) h1 vm' ρ locals' ∧
          Heap.Extends h h1 ∧
          EvalExprN world dDepth [] locals' (qualifyExprF F res') h1 r h' := by
      intro haClean hgo'
      have hrev' : ∀ a0 ∈ a :: rev, isBigVarArgPub vm a0 = false ∧ isObjArgPub vm a0 = false := by
        intro a0 ha0; rcases List.mem_cons.mp ha0 with rfl | hmem
        · exact haClean
        · exact hrev a0 hmem
      have hres := eval_withUnboxedWordArgsPub_go_word fc ww ps hbw hwf hkLe hu32Tier
        rest (a :: rev) vm st st' res locals h h' r hrev' hltRest hloc hgo' hdem hfl henv ev
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hres
    unfold withUnboxedWordArgsPub.go at hgo
    cases a with
    | lit l => exact hNoChange (by simp [isBigVarArgPub, isObjArgPub]) hgo
    | erased => exact hNoChange (by simp [isBigVarArgPub, isObjArgPub]) hgo
    | var x =>
      cases hl : vm.lookup x with
      | none => simp only [hl] at hgo; exact hNoChange (by simp [isBigVarArgPub, isObjArgPub, hl]) hgo
      | some nr =>
        rcases nr with ⟨nx, rx⟩
        cases rx with
        | bigNat =>
          simp only [hl] at hgo
          obtain ⟨ux, s1, h1, hgo⟩ := bBind_inv hgo
          obtain ⟨unboxed, s2, hco, hgo⟩ := bBind_inv hgo
          obtain ⟨body, s3, hbody, hret⟩ := bBind_inv hgo
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
          obtain ⟨rfl, rfl⟩ := hret
          unfold bFreshLocalPub at h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
          have hleCo := (coerceBigE_spec hco).1
          have hleGo := hgoLe _ _ _ _ _ _ hbody
          have hle1 : BStateLe st { st with base := { st.base with nextLocal := st.base.nextLocal + 1 } } :=
            ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase st _⟩
          have hdem2 : DemandLe s2.base.demand lp.demand := hleGo.base.demand.trans hdem
          have hfl2 : BFlagsLe s2 ps.stFinal := hleGo.flags.trans hfl
          simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev
          obtain ⟨wu, h1, evU, evB⟩ := evalExprN_let_bind_inv ev
          have hcoU32 : (BigRep.bigNat = .base .w32 ∨ BigRep.base (wordRepPub w) = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
            rintro (habs | hw32); · cases habs
            · apply hu32Tier; cases w <;> simp [wordRepPub] at hw32 ⊢
          obtain ⟨vu, hρx, hbu, ext1⟩ := eval_coerceBigE_word fc ww ps hbw hwf hcoU32 hco hdem2 hfl2 evU
            (Q := fun v => ρ.get? x = some v ∧ ∃ n, v = .lit (.nat n) ∧ n < w.size)
            (fun w0 hm evV => by
              simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evV
              obtain ⟨hlocNx, rfl⟩ := evalExprN_var_inv evV
              obtain ⟨v, hρ, hbt⟩ := henv.rel x nx .bigNat w0 hl hlocNx
              obtain ⟨n, rfl, hlim⟩ := BTVR_bigNat_inv hbt
              exact ⟨.lit (.nat n), ⟨hρ, n, rfl, hlt (.var x) List.mem_cons_self n hρ⟩, .bigNat hlim, Heap.Extends.refl _⟩)
            (fun v ⟨_, n, hv, hnLt⟩ => by subst hv; cases w <;> exact coerceTargetOk_word_w hnLt)
          have huxNotVm : localName st.base.nextLocal ∉ vm.map (fun p => p.2.1) :=
            allLocalLt_not_mem_w hloc (Nat.le_refl _)
          have henv' : BEnvRel P cert plan (bigFast P cert) h1 ((x, localName st.base.nextLocal, .base (wordRepPub w)) :: vm) ρ
              ((localName st.base.nextLocal, wu) :: locals) :=
            BEnvRel.cons_rebind (henv.extend ext1) huxNotVm hρx.1 hbu
          have hloc2 : AllLocalLt s2.base.nextLocal (((x, localName st.base.nextLocal, .base (wordRepPub w)) :: vm).map fun p => p.2.1) := by
            intro s hs; rcases List.mem_cons.mp hs with rfl | hmem
            · exact ⟨st.base.nextLocal, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hleCo.base.nextLocal, rfl⟩
            · obtain ⟨idx, hidx, rfl⟩ := hloc s hmem
              exact ⟨idx, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hidx) hleCo.base.nextLocal, rfl⟩
          have hrev' : ∀ a0 ∈ (.var x : Arg) :: rev,
              isBigVarArgPub ((x, localName st.base.nextLocal, .base (wordRepPub w)) :: vm) a0 = false ∧
              isObjArgPub ((x, localName st.base.nextLocal, .base (wordRepPub w)) :: vm) a0 = false := by
            intro a0 ha0; rcases List.mem_cons.mp ha0 with rfl | hmem
            · cases w <;> simp [isBigVarArgPub, isObjArgPub, wordRepPub]
            · cases a0 with
              | lit _ | erased => exact hrev _ hmem
              | var y =>
                by_cases hxy : y = x
                · subst hxy; cases w <;> simp [isBigVarArgPub, isObjArgPub, wordRepPub]
                · have hne : (y == x) = false := beq_false_of_ne hxy
                  simpa [isBigVarArgPub, isObjArgPub, List.lookup, hne] using hrev (.var y) hmem
          obtain ⟨vm', st1, res', locals', h2, hk, hle2, hloc1, hclean, hw32', henv2, ext2, ev2⟩ :=
            eval_withUnboxedWordArgsPub_go_word fc ww ps hbw hwf hkLe hu32Tier
              rest (.var x :: rev) ((x, localName st.base.nextLocal, .base (wordRepPub w)) :: vm)
              s2 s3 body ((localName st.base.nextLocal, wu) :: locals) h1 h' r
              hrev' hltRest hloc2 hbody hdem hfl henv' evB
          refine ⟨vm', st1, res', locals', h2,
            by simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hk,
            (hle1.trans hleCo).trans hle2, hloc1,
            by simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hclean,
            fun y ny hlu => ?_, henv2, ext1.trans ext2, ev2⟩
          rcases hw32' y ny hlu with hw32 | hlu'
          · exact Or.inl hw32
          · by_cases hxy : y = x
            · subst hxy; simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlu'
              left; cases w <;> simp [wordRepPub] at hlu' ⊢
            · simp only [List.lookup, beq_false_of_ne hxy] at hlu'; exact Or.inr hlu'
        | base rb =>
          cases rb with
          | obj =>
            simp only [hl] at hgo
            obtain ⟨ux, s1, h1, hgo⟩ := bBind_inv hgo
            obtain ⟨unboxed, s2, hco, hgo⟩ := bBind_inv hgo
            obtain ⟨body, s3, hbody, hret⟩ := bBind_inv hgo
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
            obtain ⟨rfl, rfl⟩ := hret
            unfold bFreshLocalPub at h1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
            have hleCo := (coerceBigE_spec hco).1
            have hleGo := hgoLe _ _ _ _ _ _ hbody
            have hle1 : BStateLe st { st with base := { st.base with nextLocal := st.base.nextLocal + 1 } } :=
              ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase st _⟩
            have hdem2 : DemandLe s2.base.demand lp.demand := hleGo.base.demand.trans hdem
            have hfl2 : BFlagsLe s2 ps.stFinal := hleGo.flags.trans hfl
            simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev
            obtain ⟨wu, h1, evU, evB⟩ := evalExprN_let_bind_inv ev
            obtain ⟨nu, hρx, hbu, ext1⟩ := eval_coerceBigE_obj_to_word_w fc ww ps hu32Tier hco hdem2 hfl2 evU
              (Q := fun v => ρ.get? x = some v)
              (fun w0 hm evV => by
                simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evV
                obtain ⟨hlocNx, rfl⟩ := evalExprN_var_inv evV
                obtain ⟨v, hρ, hbt⟩ := henv.rel x nx (.base .obj) w0 hl hlocNx
                exact ⟨v, hρ, hbt, Heap.Extends.refl _⟩)
              (fun n hρ => hlt (.var x) List.mem_cons_self n hρ)
            have huxNotVm : localName st.base.nextLocal ∉ vm.map (fun p => p.2.1) :=
              allLocalLt_not_mem_w hloc (Nat.le_refl _)
            have henv' : BEnvRel P cert plan (bigFast P cert) h1 ((x, localName st.base.nextLocal, .base (wordRepPub w)) :: vm) ρ
                ((localName st.base.nextLocal, wu) :: locals) :=
              BEnvRel.cons_rebind (henv.extend ext1) huxNotVm hρx hbu
            have hloc2 : AllLocalLt s2.base.nextLocal (((x, localName st.base.nextLocal, .base (wordRepPub w)) :: vm).map fun p => p.2.1) := by
              intro s hs; rcases List.mem_cons.mp hs with rfl | hmem
              · exact ⟨st.base.nextLocal, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hleCo.base.nextLocal, rfl⟩
              · obtain ⟨idx, hidx, rfl⟩ := hloc s hmem
                exact ⟨idx, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hidx) hleCo.base.nextLocal, rfl⟩
            have hrev' : ∀ a0 ∈ (.var x : Arg) :: rev,
                isBigVarArgPub ((x, localName st.base.nextLocal, .base (wordRepPub w)) :: vm) a0 = false ∧
                isObjArgPub ((x, localName st.base.nextLocal, .base (wordRepPub w)) :: vm) a0 = false := by
              intro a0 ha0; rcases List.mem_cons.mp ha0 with rfl | hmem
              · cases w <;> simp [isBigVarArgPub, isObjArgPub, wordRepPub]
              · cases a0 with
                | lit _ | erased => exact hrev _ hmem
                | var y =>
                  by_cases hxy : y = x
                  · subst hxy; cases w <;> simp [isBigVarArgPub, isObjArgPub, wordRepPub]
                  · have hne : (y == x) = false := beq_false_of_ne hxy
                    simpa [isBigVarArgPub, isObjArgPub, List.lookup, hne] using hrev (.var y) hmem
            obtain ⟨vm', st1, res', locals', h2, hk, hle2, hloc1, hclean, hw32', henv2, ext2, ev2⟩ :=
              eval_withUnboxedWordArgsPub_go_word fc ww ps hbw hwf hkLe hu32Tier
                rest (.var x :: rev) ((x, localName st.base.nextLocal, .base (wordRepPub w)) :: vm)
                s2 s3 body ((localName st.base.nextLocal, wu) :: locals) h1 h' r
                hrev' hltRest hloc2 hbody hdem hfl henv' evB
            refine ⟨vm', st1, res', locals', h2,
              by simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hk,
              (hle1.trans hleCo).trans hle2, hloc1,
              by simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hclean,
              fun y ny hlu => ?_, henv2, ext1.trans ext2, ev2⟩
            rcases hw32' y ny hlu with hw32 | hlu'
            · exact Or.inl hw32
            · by_cases hxy : y = x
              · subst hxy; simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlu'
                left; cases w <;> simp [wordRepPub] at hlu' ⊢
              · simp only [List.lookup, beq_false_of_ne hxy] at hlu'; exact Or.inr hlu'
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
            simp only [hl] at hgo
            exact hNoChange (by simp [isBigVarArgPub, isObjArgPub, hl]) hgo

private theorem eval_withUnboxedWordArgsPub_word {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {w : IxCC.Src.Width} {as : List Arg} {vm : BVarMap}
    {k : BVarMap → List Arg → BLowerM Lower.Expr}
    (hkLe : ∀ vm' as' s0 s1 e, k vm' as' s0 = .ok (e, s1) → BStateLe s0 s1)
    {st st' : BState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hu32Tier : w = .w32 → lp.tier = .u32 ∨ lp.tier = .u64)
    (hlt : ∀ a ∈ as, ∀ n, a.eval ρ = some (.lit (.nat n)) → n < w.size)
    (hloc : AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1))
    (hgo : withUnboxedWordArgsPub
      { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm w as k st = .ok (res, st'))
    (hdem : DemandLe st'.base.demand lp.demand)
    (hfl : BFlagsLe st' ps.stFinal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ vm' st1 res' locals' h1,
      k vm' as st1 = .ok (res', st') ∧
      BStateLe st st1 ∧
      AllLocalLt st1.base.nextLocal (vm'.map fun p => p.2.1) ∧
      (∀ a ∈ as, isBigVarArgPub vm' a = false ∧ isObjArgPub vm' a = false) ∧
      (∀ y ny, vm'.lookup y = some (ny, .base .w32) → w = .w32 ∨ vm.lookup y = some (ny, .base .w32)) ∧
      BEnvRel P cert plan (bigFast P cert) h1 vm' ρ locals' ∧
      Heap.Extends h h1 ∧
      EvalExprN world dDepth [] locals' (qualifyExprF F res') h1 r h' := by
  simpa only [List.reverse_nil, List.nil_append] using
    eval_withUnboxedWordArgsPub_go_word fc ww ps hbw hwf hkLe hu32Tier as [] vm st st' res locals h h' r
      (fun _ hmem => by cases hmem) hlt hloc hgo hdem hfl henv ev

private theorem withUnboxedWordArgsPub_go_err_false {cx : BigCx} {w : IxCC.Src.Width}
    {k : BVarMap → List Arg → BLowerM Lower.Expr}
    (hkErr : ∀ vm' as' s0, 2 ≤ as'.length → ∀ res s1, k vm' as' s0 ≠ .ok (res, s1)) :
    ∀ (as rev : List Arg) (vm : BVarMap) (st st' : BState) (res : Lower.Expr),
      2 ≤ rev.length + as.length →
      withUnboxedWordArgsPub.go cx w k vm rev as st = .ok (res, st') → False
  | [], rev, vm, st, st', res, hlen, hgo => by
    simp only [withUnboxedWordArgsPub.go] at hgo
    exact hkErr vm rev.reverse st (by simp at hlen ⊢; omega) res st' hgo
  | a :: rest, rev, vm, st, st', res, hlen, hgo => by
    have hlen' : 2 ≤ (a :: rev).length + rest.length := by simp at hlen ⊢; omega
    unfold withUnboxedWordArgsPub.go at hgo
    cases a with
    | lit _ | erased => exact withUnboxedWordArgsPub_go_err_false hkErr rest _ vm st st' res hlen' hgo
    | var x =>
      cases hl : vm.lookup x with
      | none => simp only [hl] at hgo; exact withUnboxedWordArgsPub_go_err_false hkErr rest _ vm st st' res hlen' hgo
      | some nr =>
        rcases nr with ⟨nx, rx⟩
        cases rx with
        | bigNat =>
          simp only [hl] at hgo
          obtain ⟨ux, s1, _, hgo⟩ := bBind_inv hgo
          obtain ⟨_, s2, _, hgo⟩ := bBind_inv hgo
          obtain ⟨body, s3, hbody, _⟩ := bBind_inv hgo
          exact withUnboxedWordArgsPub_go_err_false hkErr rest _ _ s2 s3 body hlen' hbody
        | base rb =>
          cases rb with
          | obj =>
            simp only [hl] at hgo
            obtain ⟨ux, s1, _, hgo⟩ := bBind_inv hgo
            obtain ⟨_, s2, _, hgo⟩ := bBind_inv hgo
            obtain ⟨body, s3, hbody, _⟩ := bBind_inv hgo
            exact withUnboxedWordArgsPub_go_err_false hkErr rest _ _ s2 s3 body hlen' hbody
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
            simp only [hl] at hgo; exact withUnboxedWordArgsPub_go_err_false hkErr rest _ vm st st' res hlen' hgo

private theorem tArgBigE_w64_var_inv_w {cx : BigCx} {vm : BVarMap} {x : Var} {nx : String}
    {st st' : BState} {e : Lower.Expr}
    (hl : vm.lookup x = some (nx, .base .w64))
    (ha : tArgBigE cx vm (.var x) (.base .w64) st = .ok (e, st')) :
    e = vE nx ∧ st' = st := by
  unfold tArgBigE at ha
  obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := bBind_inv ha
  unfold tArgBigRaw at hraw
  simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hraw
  unfold coerceBigE at hco
  simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at hco
  exact ⟨hco.1.symm, hco.2.symm⟩

/-- Helper: `evalRhs` for binary `Nat` primitives with `Sem.Result.ok` (covering all 12 arithmetic/bitwise ops). -/
private theorem evalRhs_natBin_w {P : Program} {ρ : Env} {op : Prim} {a b : Arg} {n1 n2 : Nat}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2)))
    (hop : op = .natAdd ∨ op = .natSub ∨ op = .natMul ∨ op = .natDiv ∨ op = .natMod ∨ op = .natPow ∨
      op = .natGcd ∨ op = .natLand ∨ op = .natLor ∨ op = .natXor ∨ op = .natShl ∨ op = .natShr) :
    Fir.evalRhs P ρ (.prim op [a, b]) = .ok (.lit (.nat (match op with
      | .natAdd => n1 + n2 | .natSub => n1 - n2 | .natMul => n1 * n2 | .natDiv => n1 / n2
      | .natMod => n1 % n2 | .natPow => n1 ^ n2 | .natGcd => Nat.gcd n1 n2
      | .natLand => n1 &&& n2 | .natLor => n1 ||| n2 | .natXor => n1 ^^^ n2
      | .natShl => n1 <<< n2 | _ => n1 >>> n2))) := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs]
  · simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs]
  · simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs]
  · simp only [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs,
      Option.map_some, Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2]; cases n2 <;> simp
  · simp only [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs,
      Option.map_some, Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2]; cases n2 <;> simp
  · simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs]
  · simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs]
  · simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs]
  · simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs]
  · simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs]
  · simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs, Nat.shiftLeft_eq]
  · simp only [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs, Option.map_some,
      Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq, Fir.Val.lit.injEq,
      Lam.Lit.nat.injEq]
    change (if n1.log2 < n2 then 0 else n1 / 2 ^ n2) = n1 >>> n2
    rw [Nat.shiftRight_eq_div_pow]; split
    · rename_i hlog; cases n1 with | zero => simp | succ m => exact (Nat.div_eq_of_lt ((Nat.log2_lt (by omega)).mp hlog)).symm
    · rfl

private theorem evalRhs_natCmp_w {P : Program} {ρ : Env} {op : Prim} {a b : Arg} {n1 n2 : Nat} {v : Fir.Val}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2)))
    (hop : op = .natBeq ∨ op = .natBle ∨ op = .natBlt)
    (hv : Fir.boolVal P (match op with | .natBeq => decide (n1 = n2) | .natBle => decide (n1 ≤ n2) | _ => decide (n1 < n2)) = some v) :
    Fir.evalRhs P ρ (.prim op [a, b]) = .ok v := by
  rcases hop with rfl | rfl | rfl
  · have hv' : Fir.boolVal P (n1 == n2) = some v := by
      have hEq : (n1 == n2) = decide (n1 = n2) := by by_cases h : n1 = n2 <;> simp [h]
      rw [hEq]; exact hv
    simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs, hv', Sem.Result.ofOption]
  · simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs, hv, Sem.Result.ofOption]
  · simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs, hv, Sem.Result.ofOption]

set_option maxHeartbeats 1600000 in
/-- **Full word-capable backward simulation of `BigNatLower.tPrimBigE`**: covers ALL 16 `Nat` primitives
(arbitrary-precision `KernelPrim::klimbs_*`, `obj_nat_*` fast paths, and `TypedLower.tPrimE` base fallthrough)
AND ALL 62 fixed-width word primitives (`.w8`/`.w16`/`.w32`/`.w64`, including `.ofNat` from literal/`bigNat`/`w64`/`obj`/base,
`.toNat`, and `withUnboxedWordArgs` unboxing of `.obj`/`.bigNat` operands) across ALL 10 `BigRep`s! -/
theorem eval_tPrimBigE_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {vm : BVarMap} {op : Prim} {as : List Arg} {target : BigRep}
    {st st' : BState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hu32Tier : ((∃ a ∈ as, ∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨
        target = .base .w32 ∨
        (∃ w wop, op = .word w wop ∧ (w = .w32 ∨ wop.resultWidth w = .w32))) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1))
    (hWordArgsOk : ∀ w wop, op = .word w wop → TypedBackward.WordSupport.WordArgsOk w wop ρ as)
    (hprim : tPrimBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm op as target st = .ok (res, st'))
    (hdem : DemandLe st'.base.demand lp.demand)
    (hfl : BFlagsLe st' ps.stFinal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, Fir.evalRhs P ρ (.prim op as) = .ok v →
      BCoerceTargetOkWord P cert (scanFeatures P) target v) :
    ∃ v, Fir.evalRhs P ρ (.prim op as) = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' target v r ∧ Heap.Extends h h' := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  have kp : KernelPrimContracts world := ww.lw.kprim ps.planNe
  have hkeys := ps.keysNd
  have hu32Arg : ∀ {a0 : Arg} {r0 : BigRep}, a0 ∈ as → r0 ≠ .base .w32 →
      ((∃ x nx, a0 = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ r0 = .base .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64 := by
    intro a0 r0 ha0 hr0 h32
    rcases h32 with h1 | h2
    · exact hu32Tier (Or.inl ⟨a0, ha0, h1⟩)
    · exact False.elim (hr0 h2)
  have hu32Co : ∀ {fromR : BigRep}, fromR ≠ .base .w32 →
      (fromR = .base .w32 ∨ target = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
    intro fromR hfr h32
    rcases h32 with h1 | h2
    · exact False.elim (hfr h1)
    · exact hu32Tier (Or.inr (Or.inl h2))
  have hMarkStEq : ∀ {fM : (BState → BState) → BLowerM Unit} {u : BState → BState} {x : Unit} {s0 s1 : BState},
      fM u s0 = .ok (x, s1) → (∀ u' s, fM u' s = .ok ((), u' s)) → s1 = u s0 :=
    fun hf hd => by rw [hd] at hf; exact (Prod.mk.inj (Except.ok.inj hf)).2.symm
  have hMarkK2OEq : ∀ {fM : BLowerM Unit} {x : Unit} {s0 s1 : BState},
      fM s0 = .ok (x, s1) →
      (∀ s, fM s = .ok ((), { s with needBigNat := true, needKlimbsToObj := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
      s1.needKlimbsToObj = true :=
    fun hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
  have hEvalBig1 : ∀ {op1 : Prim} {fNm : String} {a0 : Arg} {s1 : BState} {as1 : List Arg},
      a0 ∈ as →
      (tArgBigE cx vm a0 .bigNat >>= fun xa =>
        coerceBigE cx .bigNat target (callE fNm [xa])) s1 = .ok (res, st') →
      (∀ n1 vp hm1 w0 hm2, RepLimbs hm1 n1 vp →
        EvalFn world (qualifyName fNm) [vp] hm1 w0 hm2 →
        ∃ nOut, (a0.eval ρ = some (.lit (.nat n1)) → Fir.evalRhs P ρ (.prim op1 as1) = .ok (.lit (.nat nOut))) ∧
          RepLimbs hm2 nOut w0 ∧ Heap.Extends hm1 hm2) →
      (∀ v, Fir.evalRhs P ρ (.prim op1 as1) = .ok v → BCoerceTargetOkWord P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim op1 as1) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro op1 fNm a0 s1 as1 ha0 hp hcall hT1
    obtain ⟨xa, s2, hxa, hco⟩ := bBind_inv hp
    have hleCo := (coerceBigE_spec hco).1
    refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by decide)) hco hdem hfl ev
      (Q := fun v => Fir.evalRhs P ρ (.prim op1 as1) = .ok v)
      (fun w0 hm evC => ?_) hT1
    simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
    obtain ⟨_, vp, hm1, _, evA, hcal⟩ := evalExprN_call1_inv evC
    obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg ha0 (by decide))
      hxa (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evA (fun _ _ => trivial)
    obtain ⟨n1, rfl, hp1⟩ := BTVR_bigNat_inv hb1
    obtain ⟨nOut, hRhs, hLimbs, ext2⟩ := hcall n1 vp hm1 w0 hm hp1 hcal.toEvalFn
    exact ⟨.lit (.nat nOut), hRhs haEv, .bigNat hLimbs, ext1.trans ext2⟩
  have hEvalBig1P : ∀ {op1 : Prim} {fNm : String} {a0 : Arg} {s1 : BState} {as1 : List Arg},
      a0 ∈ as →
      (tArgBigE cx vm a0 .bigNat >>= fun xa =>
        pure (callE fNm [xa]) >>= fun e0 =>
        coerceBigE cx .bigNat target e0) s1 = .ok (res, st') →
      (∀ n1 vp hm1 w0 hm2, RepLimbs hm1 n1 vp →
        EvalFn world (qualifyName fNm) [vp] hm1 w0 hm2 →
        ∃ nOut, (a0.eval ρ = some (.lit (.nat n1)) → Fir.evalRhs P ρ (.prim op1 as1) = .ok (.lit (.nat nOut))) ∧
          RepLimbs hm2 nOut w0 ∧ Heap.Extends hm1 hm2) →
      (∀ v, Fir.evalRhs P ρ (.prim op1 as1) = .ok v → BCoerceTargetOkWord P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim op1 as1) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro op1 fNm a0 s1 as1 ha0 hp hcall hT1
    obtain ⟨xa, s2, hxa, hp⟩ := bBind_inv hp
    obtain ⟨e0, s2', hpure, hco⟩ := bBind_inv hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hpure)
    exact hEvalBig1 (s1 := s1) ha0 (by simp only [bind, StateT.bind, Except.bind, hxa]; exact hco) hcall hT1
  have hEvalBig2 : ∀ {op2 : Prim} {fNm : String} {a0 b0 : Arg} {s1 : BState},
      a0 ∈ as → b0 ∈ as →
      (tArgBigE cx vm a0 .bigNat >>= fun xa =>
        tArgBigE cx vm b0 .bigNat >>= fun xb =>
        pure (callE fNm [xa, xb]) >>= fun e0 =>
        coerceBigE cx .bigNat target e0) s1 = .ok (res, st') →
      (∀ n1 n2 va vb hm2 w0 hm, RepLimbs hm2 n1 va → RepLimbs hm2 n2 vb →
        EvalFn world (qualifyName fNm) [va, vb] hm2 w0 hm →
        ∃ nOut, (a0.eval ρ = some (.lit (.nat n1)) → b0.eval ρ = some (.lit (.nat n2)) →
          Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok (.lit (.nat nOut))) ∧
          RepLimbs hm nOut w0 ∧ Heap.Extends hm2 hm) →
      (∀ v, Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v → BCoerceTargetOkWord P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro op2 fNm a0 b0 s1 ha0 hb0 hp hcall hT2
    obtain ⟨xa, s2, hxa, hp⟩ := bBind_inv hp
    obtain ⟨xb, s3, hxb, hp⟩ := bBind_inv hp
    obtain ⟨e0, s3', hpure, hco⟩ := bBind_inv hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hpure)
    have hleXb := (tArgBigE_spec hxb).1
    have hleCo := (coerceBigE_spec hco).1
    have hdem3 := hleCo.base.demand.trans hdem
    have hfl3 := hleCo.flags.trans hfl
    refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by decide)) hco hdem hfl ev
      (Q := fun v => Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v)
      (fun w0 hm evC => ?_) hT2
    simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
    obtain ⟨_, va, vb, hm1, hm2, _, evA, evB, hcal⟩ := TypedBackward.evalExprN_call2_inv evC
    obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg ha0 (by decide))
      hxa (hleXb.base.demand.trans hdem3) (hleXb.flags.trans hfl3) henv evA (fun _ _ => trivial)
    obtain ⟨v2, hbEv, hb2, ext2⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hb0 (by decide))
      hxb hdem3 hfl3 (henv.extend ext1) evB (fun _ _ => trivial)
    obtain ⟨n1, rfl, hp1⟩ := BTVR_bigNat_inv (hb1.extend ext2)
    obtain ⟨n2, rfl, hp2⟩ := BTVR_bigNat_inv hb2
    obtain ⟨nOut, hRhs, hLimbs, ext3⟩ := hcall n1 n2 va vb hm2 w0 hm hp1 hp2 hcal.toEvalFn
    exact ⟨.lit (.nat nOut), hRhs haEv hbEv, .bigNat hLimbs, (ext1.trans ext2).trans ext3⟩
  have hEvalObj1 : ∀ {op2 : Prim} {fNm : String} {a0 b0 : Arg}
      {fK2O fO2K : BLowerM Unit} {fM : (BState → BState) → BLowerM Unit} {u : BState → BState},
      a0 ∈ as → b0 ∈ as →
      (fK2O >>= fun _ => fO2K >>= fun _ =>
        tArgBigE cx vm a0 (.base .obj) >>= fun xa =>
        tArgBigE cx vm b0 (.base .obj) >>= fun xb =>
        fM u >>= fun _ =>
        pure fNm >>= fun fnName =>
        coerceBigE cx (.base .obj) target (callE fnName [xa, xb])) st = .ok (res, st') →
      (∀ s, fK2O s = .ok ((), { s with needBigNat := true, needKlimbsToObj := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
      (∀ s, fO2K s = .ok ((), { s with needBigNat := true, needObjToKlimbs := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
      (∀ u' s, fM u' s = .ok ((), u' s)) →
      (∀ s, BStateLe s (u s)) →
      (∀ (s4 : BState), ps.stFinal.needKlimbsToObj = true → ps.stFinal.needObjToKlimbs = true →
        ps.stFinal.needBigNat = true → BFlagsLe (u s4) ps.stFinal →
        ∀ v1 v2 va vb hm2 w0 hm,
          BVR P objQName bytesQName hm2 v1 va → BVR P objQName bytesQName hm2 v2 vb →
          EvalFn world (qualifyName fNm) [va, vb] hm2 w0 hm →
          ∃ n1 n2 nOut, v1 = .lit (.nat n1) ∧ v2 = .lit (.nat n2) ∧
            (a0.eval ρ = some (.lit (.nat n1)) → b0.eval ρ = some (.lit (.nat n2)) →
              Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok (.lit (.nat nOut))) ∧
            Heap.Extends hm2 hm ∧ BVR P objQName bytesQName hm (.lit (.nat nOut)) w0) →
      (∀ v, Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v → BCoerceTargetOkWord P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro op2 fNm a0 b0 fK2O fO2K fM u ha0 hb0 hp hK hO hS hu hcall hT2
    obtain ⟨_, s1, h1, hp⟩ := bBind_inv hp
    obtain ⟨_, s2, h2, hp⟩ := bBind_inv hp
    obtain ⟨xa, s3, hxa, hp⟩ := bBind_inv hp
    obtain ⟨xb, s4, hxb, hp⟩ := bBind_inv hp
    obtain ⟨_, s5, hm, hp⟩ := bBind_inv hp
    obtain ⟨fnNm, s6, hfn0, hco⟩ := bBind_inv hp
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfn0
    obtain ⟨rfl, rfl⟩ := hfn0
    rw [hK] at h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
    rw [hO] at h2; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h2)
    rw [hS] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
    have hleXa := (tArgBigE_spec hxa).1
    have hleXb := (tArgBigE_spec hxb).1
    have hleM := hu s4
    have hleCo := (coerceBigE_spec hco).1
    have hfl5 : BFlagsLe (u s4) ps.stFinal := hleCo.flags.trans hfl
    have hfl4 : BFlagsLe s4 ps.stFinal := hleM.flags.trans hfl5
    have hfl3 : BFlagsLe s3 ps.stFinal := hleXb.flags.trans hfl4
    have hfl2 : BFlagsLe _ ps.stFinal := hleXa.flags.trans hfl3
    have hdem4 : DemandLe s4.base.demand lp.demand := (hleM.base.demand.trans hleCo.base.demand).trans hdem
    have hdem3 : DemandLe s3.base.demand lp.demand := hleXb.base.demand.trans hdem4
    refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by decide)) hco hdem hfl ev
      (Q := fun v => Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v)
      (fun w0 hm evC => ?_) hT2
    simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
    obtain ⟨_, va, vb, hm1, hm2, _, evA, evB, hcal⟩ := TypedBackward.evalExprN_call2_inv evC
    obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg ha0 (by decide)) hxa hdem3 hfl3 henv evA (fun _ _ => Or.inl rfl)
    obtain ⟨v2, hbEv, hb2, ext2⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hb0 (by decide)) hxb hdem4 hfl4 (henv.extend ext1) evB (fun _ _ => Or.inl rfl)
    obtain ⟨n1, n2, nOut, rfl, rfl, hRhs, ext3, hbvr⟩ :=
      hcall s4 (hfl2.needKlimbsToObj rfl) (hfl2.needObjToKlimbs rfl) (hfl2.needBigNat rfl) hfl5
        _ _ va vb hm2 w0 hm ((BTVR_obj_inv hb1).extend ext2) (BTVR_obj_inv hb2) hcal.toEvalFn
    exact ⟨.lit (.nat nOut), hRhs haEv hbEv, .obj hbvr, (ext1.trans ext2).trans ext3⟩
  have hEvalObj2 : ∀ {op2 : Prim} {fNm : String} {a0 b0 : Arg}
      {fK2O fO2K : BLowerM Unit}
      {fD : (Demand → Demand) → BLowerM Unit} {ud : Demand → Demand}
      {fM : (BState → BState) → BLowerM Unit} {u : BState → BState},
      a0 ∈ as → b0 ∈ as →
      (fK2O >>= fun _ => fO2K >>= fun _ =>
        tArgBigE cx vm a0 (.base .obj) >>= fun xa =>
        tArgBigE cx vm b0 (.base .obj) >>= fun xb =>
        fD ud >>= fun _ =>
        fM u >>= fun _ =>
        pure fNm >>= fun fnName =>
        coerceBigE cx (.base .obj) target (callE fnName [xa, xb])) st = .ok (res, st') →
      (∀ s, fK2O s = .ok ((), { s with needBigNat := true, needKlimbsToObj := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
      (∀ s, fO2K s = .ok ((), { s with needBigNat := true, needObjToKlimbs := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
      (∀ u' s, fD u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
      (∀ d, DemandLe d (ud d)) →
      (∀ u' s, fM u' s = .ok ((), u' s)) →
      (∀ s, BStateLe s (u s)) →
      (∀ (s4 : BState), ps.stFinal.needKlimbsToObj = true → ps.stFinal.needObjToKlimbs = true →
        ps.stFinal.needBigNat = true → lp.tier ≠ .none →
        DemandLe (ud s4.base.demand) lp.demand →
        BFlagsLe (u { s4 with base := { s4.base with demand := ud s4.base.demand } }) ps.stFinal →
        ∀ v1 v2 va vb hm2 w0 hm,
          BVR P objQName bytesQName hm2 v1 va → BVR P objQName bytesQName hm2 v2 vb →
          EvalFn world (qualifyName fNm) [va, vb] hm2 w0 hm →
          ∃ n1 n2 nOut, v1 = .lit (.nat n1) ∧ v2 = .lit (.nat n2) ∧
            (a0.eval ρ = some (.lit (.nat n1)) → b0.eval ρ = some (.lit (.nat n2)) →
              Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok (.lit (.nat nOut))) ∧
            Heap.Extends hm2 hm ∧ BVR P objQName bytesQName hm (.lit (.nat nOut)) w0) →
      (∀ v, Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v → BCoerceTargetOkWord P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro op2 fNm a0 b0 fK2O fO2K fD ud fM u ha0 hb0 hp hK hO hD hud hS hu hcall hT2
    obtain ⟨_, s1, h1, hp⟩ := bBind_inv hp
    obtain ⟨_, s2, h2, hp⟩ := bBind_inv hp
    obtain ⟨xa, s3, hxa, hp⟩ := bBind_inv hp
    obtain ⟨xb, s4, hxb, hp⟩ := bBind_inv hp
    obtain ⟨_, s5, hmD, hp⟩ := bBind_inv hp
    obtain ⟨_, s6, hmS, hp⟩ := bBind_inv hp
    obtain ⟨fnNm, s7, hfn0, hco⟩ := bBind_inv hp
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfn0
    obtain ⟨rfl, rfl⟩ := hfn0
    rw [hK] at h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
    rw [hO] at h2; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h2)
    rw [hD] at hmD; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hmD)
    rw [hS] at hmS; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hmS)
    have hleXa := (tArgBigE_spec hxa).1
    have hleXb := (tArgBigE_spec hxb).1
    have hleM := hu { s4 with base := { s4.base with demand := ud s4.base.demand } }
    have hleCo := (coerceBigE_spec hco).1
    have hfl6 : BFlagsLe (u { s4 with base := { s4.base with demand := ud s4.base.demand } }) ps.stFinal := hleCo.flags.trans hfl
    have hfl5 : BFlagsLe { s4 with base := { s4.base with demand := ud s4.base.demand } } ps.stFinal := hleM.flags.trans hfl6
    have hfl4 : BFlagsLe s4 ps.stFinal := (BFlagsLe.withBase s4 _).trans hfl5
    have hfl3 : BFlagsLe s3 ps.stFinal := hleXb.flags.trans hfl4
    have hfl2 : BFlagsLe _ ps.stFinal := hleXa.flags.trans hfl3
    have hdem5 : DemandLe (ud s4.base.demand) lp.demand := (hleM.base.demand.trans hleCo.base.demand).trans hdem
    have hdem4 : DemandLe s4.base.demand lp.demand := (hud s4.base.demand).trans hdem5
    have hdem3 : DemandLe s3.base.demand lp.demand := hleXb.base.demand.trans hdem4
    have hneedBig : ps.stFinal.needBigNat = true := hfl2.needBigNat rfl
    have hneNone : lp.tier ≠ .none := by rw [ps.tier_eq_u64_of_needU64 (Or.inr hneedBig)]; simp
    refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by decide)) hco hdem hfl ev
      (Q := fun v => Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v)
      (fun w0 hm evC => ?_) hT2
    simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
    obtain ⟨_, va, vb, hm1, hm2, _, evA, evB, hcal⟩ := TypedBackward.evalExprN_call2_inv evC
    obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg ha0 (by decide)) hxa hdem3 hfl3 henv evA (fun _ _ => Or.inl rfl)
    obtain ⟨v2, hbEv, hb2, ext2⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hb0 (by decide)) hxb hdem4 hfl4 (henv.extend ext1) evB (fun _ _ => Or.inl rfl)
    obtain ⟨n1, n2, nOut, rfl, rfl, hRhs, ext3, hbvr⟩ :=
      hcall s4 (hfl2.needKlimbsToObj rfl) (hfl2.needObjToKlimbs rfl) hneedBig hneNone hdem5 hfl6
        _ _ va vb hm2 w0 hm ((BTVR_obj_inv hb1).extend ext2) (BTVR_obj_inv hb2) hcal.toEvalFn
    exact ⟨.lit (.nat nOut), hRhs haEv hbEv, .obj hbvr, (ext1.trans ext2).trans ext3⟩
  let fLB : {α : Type} → Except String α → BLowerM α := fun x s0 =>
    match x with | .ok a => .ok (a, s0) | .error e => .error e
  let fMB : (Demand → Demand) → BLowerM Unit := fun u s0 =>
    .ok ((), { s0 with base := { s0.base with demand := u s0.base.demand } })
  have hWrapBigScrut : ∀ {fW : BigCx → Lower.Expr → BigRep → BLowerM Lower.Expr}
      {ce : Lower.Expr} {s0 : BState},
      fW cx ce target s0 = .ok (res, st') →
      (∀ cx' ce' tgt s, fW cx' ce' tgt s =
        (match tgt with
         | .base (.enum ind) =>
           match cx'.base.boolEnum? with
           | some (bind_, tt, ff) =>
             if bind_ == ind then
               pure (matchE ce'
                 [(.literal 0, .construct (enumName ind) (some []) ff []),
                  (.wildcard, .construct (enumName ind) (some []) tt [])])
             else fLB (throw "wrapBigBool: enum mismatch")
           | none => fLB (throw "wrapBigBool: Bool enum missing")
         | .base .obj => do
           fMB fun d => { d with needObj := true }
           let some (tt, ff) := (Lower.Cx.mk cx'.base.P).boolNames
             | fLB (throw "wrapBigBool: Bool pins missing")
           pure (matchE ce' [(.literal 0, mk ff []), (.wildcard, mk tt [])])
         | _ => fLB (throw s!"wrapBigBool: unexpected target rep {reprStr tgt}")) s) →
      BStateLe s0 st' ∧ ∃ vc hm, EvalExprN world dDepth [] locals (qualifyExprF F ce) h vc hm := by
    intro fW ce s0 hw hfW
    rw [hfW] at hw
    cases target with
    | bigNat => simp [fLB, throw, throwThe, MonadExceptOf.throw] at hw
    | base tr =>
      cases tr with
      | «enum» ind =>
        cases hbe : cx.base.boolEnum? with
        | none => simp [hbe, fLB, throw, throwThe, MonadExceptOf.throw] at hw
        | some p =>
          rcases p with ⟨bind_, tt, ff⟩; simp only [hbe] at hw
          by_cases hbi : (bind_ == ind) = true
          · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
            obtain ⟨hres, hst⟩ := hw; rw [← hres] at ev
            simp only [matchE, qualifyExprF, qualifyExpr, qualifyPat, Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨vc, hm, evC, _⟩ := evalExprN_match_lit_wild_inv ev
            exact ⟨hst ▸ BStateLe.refl _, vc, hm, evC⟩
          · simp [hbi, fLB, throw, throwThe, MonadExceptOf.throw] at hw
      | obj =>
        obtain ⟨_, s1, h1, hw⟩ := bBind_inv hw
        simp only [fMB, Except.ok.injEq, Prod.mk.injEq] at h1; obtain ⟨_, rfl⟩ := h1
        cases hbn : (Lower.Cx.mk cx.base.P).boolNames with
        | none => simp [hbn, fLB, throw, throwThe, MonadExceptOf.throw] at hw
        | some p =>
          rcases p with ⟨tt, ff⟩
          simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
          obtain ⟨hres, hst⟩ := hw; rw [← hres] at ev
          simp only [matchE, mk, qualifyExprF, qualifyExpr, qualifyPat, Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨vc, hm, evC, _⟩ := evalExprN_match_lit_wild_inv ev
          exact ⟨hst ▸ ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl,
            by constructor <;> first | exact id | (intro _; rfl)⟩, BFlagsLe.withBase s0 _⟩, vc, hm, evC⟩
      | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
        simp [fLB, throw, throwThe, MonadExceptOf.throw] at hw
  have hBaseNat : ∀ {tr : Rep},
      (op.isWord = false ∧ ∀ aop, op ≠ .arr aop) →
      (∀ a ∈ as, isBigVarArgPub vm a = false) →
      (∀ a ∈ as, isObjArgPub vm a = false) →
      target = .base tr →
      TypedLower.tPrimE cx.base (bvmToTvmPub vm) op as tr st.base = .ok (res, st'.base) →
      ∃ v, Fir.evalRhs P ρ (.prim op as) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro tr hopNat hnb hno htg hm
    subst htg
    exact eval_tPrimE_nat_word fc ww ps hopNat hnb hno
      (fun h32 => hu32Tier (by rcases h32 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl (by rw [h2]))))
      hlocVm hm hdem henv ev (fun v hv => hTarget v hv)
  have hNoBig1 : ∀ {fB : BVarMap → Arg → Bool} {l : List Arg},
      ¬ (l.any (fB vm) = true) → (∀ a, fB vm a = isBigArgPub vm a) →
      ∀ a ∈ l, isBigVarArgPub vm a = false := fun h hfB a ha =>
    isBigVarArgPub_of_isBigArgPub (by rw [← hfB a]; exact Bool.eq_false_iff.mpr (List.any_eq_false.mp (Bool.eq_false_iff.mpr h) a ha))
  have hNoObj1 : ∀ {fO : BVarMap → Arg → Bool} {l : List Arg},
      ¬ (l.any (fO vm) = true) → (∀ a, fO vm a = isObjArgPub vm a) →
      ∀ a ∈ l, isObjArgPub vm a = false := fun h hfO a ha => by
    rw [← hfO a]; exact Bool.eq_false_iff.mpr (List.any_eq_false.mp (Bool.eq_false_iff.mpr h) a ha)
  have hNoBig3 : ∀ {fB : BVarMap → Arg → Bool} {b0 b1 : Bool} {l : List Arg},
      ¬ ((b0 || l.any (fB vm) || b1) = true) → (∀ a, fB vm a = isBigArgPub vm a) →
      ∀ a ∈ l, isBigVarArgPub vm a = false := by
    intro fB b0 b1 l h hfB a ha
    have hf := Bool.eq_false_iff.mpr h
    simp only [Bool.or_eq_false_iff, List.any_eq_false] at hf
    exact isBigVarArgPub_of_isBigArgPub (by rw [← hfB a]; exact Bool.eq_false_iff.mpr (hf.1.2 a ha))
  have hNoBig4 : ∀ {fB : BVarMap → Arg → Bool} {b0 b1 b2 : Bool} {l : List Arg},
      ¬ ((b0 || l.any (fB vm) || b1 || b2) = true) → (∀ a, fB vm a = isBigArgPub vm a) →
      ∀ a ∈ l, isBigVarArgPub vm a = false := by
    intro fB b0 b1 b2 l h hfB a ha
    have hf := Bool.eq_false_iff.mpr h
    simp only [Bool.or_eq_false_iff, List.any_eq_false] at hf
    exact isBigVarArgPub_of_isBigArgPub (by rw [← hfB a]; exact Bool.eq_false_iff.mpr (hf.1.1.2 a ha))
  have hEvalCmpBig : ∀ {opC : Prim} {fNm : String} {a0 b0 : Arg} {s1 : BState}
      {fW : BigCx → Lower.Expr → BigRep → BLowerM Lower.Expr}
      (cmp : Nat → Nat → Bool),
      a0 ∈ as → b0 ∈ as →
      (tArgBigE cx vm a0 .bigNat >>= fun xa =>
        tArgBigE cx vm b0 .bigNat >>= fun xb =>
        fW cx (callE fNm [xa, xb]) target) s1 = .ok (res, st') →
      (∀ cx' ce' tgt s, fW cx' ce' tgt s =
        (match tgt with
         | .base (.enum ind) =>
           match cx'.base.boolEnum? with
           | some (bind_, tt, ff) =>
             if bind_ == ind then
               pure (matchE ce'
                 [(.literal 0, .construct (enumName ind) (some []) ff []),
                  (.wildcard, .construct (enumName ind) (some []) tt [])])
             else fLB (throw "wrapBigBool: enum mismatch")
           | none => fLB (throw "wrapBigBool: Bool enum missing")
         | .base .obj => do
           fMB fun d => { d with needObj := true }
           let some (tt, ff) := (Lower.Cx.mk cx'.base.P).boolNames
             | fLB (throw "wrapBigBool: Bool pins missing")
           pure (matchE ce' [(.literal 0, mk ff []), (.wildcard, mk tt [])])
         | _ => fLB (throw s!"wrapBigBool: unexpected target rep {reprStr tgt}")) s) →
      (∀ n1 n2 va vb hm2 vc hm, RepLimbs hm2 n1 va → RepLimbs hm2 n2 vb →
        EvalFn world (qualifyName fNm) [va, vb] hm2 vc hm →
        Heap.Extends hm2 hm ∧ vc = .field (if cmp n1 n2 then (1 : F) else 0)) →
      (∀ n1 n2 v, a0.eval ρ = some (.lit (.nat n1)) → b0.eval ρ = some (.lit (.nat n2)) →
        Fir.boolVal P (cmp n1 n2) = some v → Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v) →
      (∀ v, Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v → BCoerceTargetOkWord P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro opC fNm a0 b0 s1 fW cmp ha0 hb0 hp hfW hcall hRhs hTC
    obtain ⟨xa, s2, hxa, hp⟩ := bBind_inv hp
    obtain ⟨xb, s3, hxb, hw⟩ := bBind_inv hp
    have hleXb := (tArgBigE_spec hxb).1
    obtain ⟨hleW, vc0, hm0, evC0⟩ := hWrapBigScrut hw hfW
    have hdem3 := hleW.base.demand.trans hdem
    have hfl3 := hleW.flags.trans hfl
    have hEvalC : ∀ vc hm, EvalExprN world dDepth [] locals (qualifyExprF F (callE fNm [xa, xb])) h vc hm →
        ∃ n1 n2, a0.eval ρ = some (.lit (.nat n1)) ∧ b0.eval ρ = some (.lit (.nat n2)) ∧
          vc = .field (if cmp n1 n2 then (1 : F) else 0) ∧ Heap.Extends h hm := by
      intro vc hm evC
      simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, va, vb, hm1, hm2, _, evA, evB, hcal⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg ha0 (by decide))
        hxa (hleXb.base.demand.trans hdem3) (hleXb.flags.trans hfl3) henv evA (fun _ _ => trivial)
      obtain ⟨v2, hbEv, hb2, ext2⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hb0 (by decide))
        hxb hdem3 hfl3 (henv.extend ext1) evB (fun _ _ => trivial)
      obtain ⟨n1, rfl, hp1⟩ := BTVR_bigNat_inv (hb1.extend ext2)
      obtain ⟨n2, rfl, hp2⟩ := BTVR_bigNat_inv hb2
      obtain ⟨ext3, rfl⟩ := hcall n1 n2 va vb hm2 vc hm hp1 hp2 hcal.toEvalFn
      exact ⟨n1, n2, haEv, hbEv, rfl, (ext1.trans ext2).trans ext3⟩
    obtain ⟨n1, n2, haEv, hbEv, _, _⟩ := hEvalC vc0 hm0 evC0
    rw [hfW] at hw
    obtain ⟨v, hbv, hbtvr, ext⟩ := eval_wrapBigBool_poly hkeys hw (fun _ _ => rfl) (fun _ _ => rfl) ev (b := cmp n1 n2)
      (fun vc hm evC => by
        obtain ⟨n1', n2', ha', hb', hvc, ext⟩ := hEvalC vc hm evC
        have h1 : n1' = n1 := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (ha'.symm.trans haEv)))
        have h2 : n2' = n2 := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (hb'.symm.trans hbEv)))
        subst h1; subst h2; exact ⟨hvc, ext⟩)
      (fun v hbv => (hTC v (hRhs n1 n2 v haEv hbEv hbv)).toBCoerceTargetOk)
    exact ⟨v, hRhs n1 n2 v haEv hbEv hbv, hbtvr, ext⟩
  have hEvalCmpObj : ∀ {opC : Prim} {fNm : String} {a0 b0 : Arg} {s1 : BState}
      {fM : (BState → BState) → BLowerM Unit} {u : BState → BState}
      {fW : BigCx → Lower.Expr → BigRep → BLowerM Lower.Expr}
      (cmp : Nat → Nat → Bool),
      a0 ∈ as → b0 ∈ as →
      (tArgBigE cx vm a0 (.base .obj) >>= fun xa =>
        tArgBigE cx vm b0 (.base .obj) >>= fun xb =>
        fM u >>= fun _ =>
        pure fNm >>= fun fnName =>
        fW cx (callE fnName [xa, xb]) target) s1 = .ok (res, st') →
      (∀ u' s, fM u' s = .ok ((), u' s)) →
      (∀ s, BStateLe s (u s)) →
      (∀ cx' ce' tgt s, fW cx' ce' tgt s =
        (match tgt with
         | .base (.enum ind) =>
           match cx'.base.boolEnum? with
           | some (bind_, tt, ff) =>
             if bind_ == ind then
               pure (matchE ce'
                 [(.literal 0, .construct (enumName ind) (some []) ff []),
                  (.wildcard, .construct (enumName ind) (some []) tt [])])
             else fLB (throw "wrapBigBool: enum mismatch")
           | none => fLB (throw "wrapBigBool: Bool enum missing")
         | .base .obj => do
           fMB fun d => { d with needObj := true }
           let some (tt, ff) := (Lower.Cx.mk cx'.base.P).boolNames
             | fLB (throw "wrapBigBool: Bool pins missing")
           pure (matchE ce' [(.literal 0, mk ff []), (.wildcard, mk tt [])])
         | _ => fLB (throw s!"wrapBigBool: unexpected target rep {reprStr tgt}")) s) →
      (∀ (s3 : BState), BFlagsLe s1 ps.stFinal → BFlagsLe (u s3) ps.stFinal →
        DemandLe (u s3).base.demand lp.demand →
        ∀ v1 v2 va vb hm2 vc hm, BVR P objQName bytesQName hm2 v1 va → BVR P objQName bytesQName hm2 v2 vb →
          EvalFn world (qualifyName fNm) [va, vb] hm2 vc hm →
          ∃ n1 n2, v1 = .lit (.nat n1) ∧ v2 = .lit (.nat n2) ∧
            Heap.Extends hm2 hm ∧ vc = .field (if cmp n1 n2 then (1 : F) else 0)) →
      (∀ n1 n2 v, a0.eval ρ = some (.lit (.nat n1)) → b0.eval ρ = some (.lit (.nat n2)) →
        Fir.boolVal P (cmp n1 n2) = some v → Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v) →
      (∀ v, Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v → BCoerceTargetOkWord P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro opC fNm a0 b0 s1 fM u fW cmp ha0 hb0 hp hS hu hfW hcall hRhs hTC
    obtain ⟨xa, s2, hxa, hp⟩ := bBind_inv hp
    obtain ⟨xb, s3, hxb, hp⟩ := bBind_inv hp
    obtain ⟨_, s4, hm, hp⟩ := bBind_inv hp
    obtain ⟨fnNm, s5, hfn0, hw⟩ := bBind_inv hp
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfn0
    obtain ⟨rfl, rfl⟩ := hfn0
    rw [hS] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
    have hleXa := (tArgBigE_spec hxa).1
    have hleXb := (tArgBigE_spec hxb).1
    have hleM := hu s3
    obtain ⟨hleW, vc0, hm0, evC0⟩ := hWrapBigScrut hw hfW
    have hfl4 : BFlagsLe (u s3) ps.stFinal := hleW.flags.trans hfl
    have hfl3 : BFlagsLe s3 ps.stFinal := hleM.flags.trans hfl4
    have hfl2 : BFlagsLe s2 ps.stFinal := hleXb.flags.trans hfl3
    have hfl1 : BFlagsLe s1 ps.stFinal := hleXa.flags.trans hfl2
    have hdem4 : DemandLe (u s3).base.demand lp.demand := hleW.base.demand.trans hdem
    have hdem3 : DemandLe s3.base.demand lp.demand := hleM.base.demand.trans hdem4
    have hdem2 : DemandLe s2.base.demand lp.demand := hleXb.base.demand.trans hdem3
    have hEvalC : ∀ vc hm, EvalExprN world dDepth [] locals (qualifyExprF F (callE fNm [xa, xb])) h vc hm →
        ∃ n1 n2, a0.eval ρ = some (.lit (.nat n1)) ∧ b0.eval ρ = some (.lit (.nat n2)) ∧
          vc = .field (if cmp n1 n2 then (1 : F) else 0) ∧ Heap.Extends h hm := by
      intro vc hm evC
      simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, va, vb, hm1, hm2, _, evA, evB, hcal⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg ha0 (by decide)) hxa hdem2 hfl2 henv evA (fun _ _ => Or.inl rfl)
      obtain ⟨v2, hbEv, hb2, ext2⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hb0 (by decide)) hxb hdem3 hfl3 (henv.extend ext1) evB (fun _ _ => Or.inl rfl)
      obtain ⟨n1, n2, rfl, rfl, ext3, hvc⟩ := hcall s3 hfl1 hfl4 hdem4 _ _ va vb hm2 vc hm
        ((BTVR_obj_inv hb1).extend ext2) (BTVR_obj_inv hb2) hcal.toEvalFn
      exact ⟨n1, n2, haEv, hbEv, hvc, (ext1.trans ext2).trans ext3⟩
    obtain ⟨n1, n2, haEv, hbEv, _, _⟩ := hEvalC vc0 hm0 evC0
    rw [hfW] at hw
    obtain ⟨v, hbv, hbtvr, ext⟩ := eval_wrapBigBool_poly hkeys hw (fun _ _ => rfl) (fun _ _ => rfl) ev (b := cmp n1 n2)
      (fun vc hm evC => by
        obtain ⟨n1', n2', ha', hb', hvc, ext⟩ := hEvalC vc hm evC
        have h1 : n1' = n1 := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (ha'.symm.trans haEv)))
        have h2 : n2' = n2 := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (hb'.symm.trans hbEv)))
        subst h1; subst h2; exact ⟨hvc, ext⟩)
      (fun v hbv => (hTC v (hRhs n1 n2 v haEv hbEv hbv)).toBCoerceTargetOk)
    exact ⟨v, hRhs n1 n2 v haEv hbEv hbv, hbtvr, ext⟩
  have hEvalCmpObj2 : ∀ {opC : Prim} {fNm : String} {a0 b0 : Arg} {s1 : BState}
      {fD : (Demand → Demand) → BLowerM Unit} {ud : Demand → Demand}
      {fM : (BState → BState) → BLowerM Unit} {u : BState → BState}
      {fW : BigCx → Lower.Expr → BigRep → BLowerM Lower.Expr}
      (cmp : Nat → Nat → Bool),
      a0 ∈ as → b0 ∈ as →
      (tArgBigE cx vm a0 (.base .obj) >>= fun xa =>
        tArgBigE cx vm b0 (.base .obj) >>= fun xb =>
        fD ud >>= fun _ =>
        fM u >>= fun _ =>
        pure fNm >>= fun fnName =>
        fW cx (callE fnName [xa, xb]) target) s1 = .ok (res, st') →
      (∀ u' s, fD u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
      (∀ d, DemandLe d (ud d)) →
      (∀ u' s, fM u' s = .ok ((), u' s)) →
      (∀ s, BStateLe s (u s)) →
      (∀ cx' ce' tgt s, fW cx' ce' tgt s =
        (match tgt with
         | .base (.enum ind) =>
           match cx'.base.boolEnum? with
           | some (bind_, tt, ff) =>
             if bind_ == ind then
               pure (matchE ce'
                 [(.literal 0, .construct (enumName ind) (some []) ff []),
                  (.wildcard, .construct (enumName ind) (some []) tt [])])
             else fLB (throw "wrapBigBool: enum mismatch")
           | none => fLB (throw "wrapBigBool: Bool enum missing")
         | .base .obj => do
           fMB fun d => { d with needObj := true }
           let some (tt, ff) := (Lower.Cx.mk cx'.base.P).boolNames
             | fLB (throw "wrapBigBool: Bool pins missing")
           pure (matchE ce' [(.literal 0, mk ff []), (.wildcard, mk tt [])])
         | _ => fLB (throw s!"wrapBigBool: unexpected target rep {reprStr tgt}")) s) →
      (∀ (s3 : BState), BFlagsLe s1 ps.stFinal →
        BFlagsLe (u { s3 with base := { s3.base with demand := ud s3.base.demand } }) ps.stFinal →
        DemandLe (ud s3.base.demand) lp.demand →
        ∀ v1 v2 va vb hm2 vc hm, BVR P objQName bytesQName hm2 v1 va → BVR P objQName bytesQName hm2 v2 vb →
          EvalFn world (qualifyName fNm) [va, vb] hm2 vc hm →
          ∃ n1 n2, v1 = .lit (.nat n1) ∧ v2 = .lit (.nat n2) ∧
            Heap.Extends hm2 hm ∧ vc = .field (if cmp n1 n2 then (1 : F) else 0)) →
      (∀ n1 n2 v, a0.eval ρ = some (.lit (.nat n1)) → b0.eval ρ = some (.lit (.nat n2)) →
        Fir.boolVal P (cmp n1 n2) = some v → Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v) →
      (∀ v, Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v → BCoerceTargetOkWord P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro opC fNm a0 b0 s1 fD ud fM u fW cmp ha0 hb0 hp hD hud hS hu hfW hcall hRhs hTC
    obtain ⟨xa, s2, hxa, hp⟩ := bBind_inv hp
    obtain ⟨xb, s3, hxb, hp⟩ := bBind_inv hp
    obtain ⟨_, s4, hmD, hp⟩ := bBind_inv hp
    obtain ⟨_, s5, hmS, hp⟩ := bBind_inv hp
    obtain ⟨fnNm, s6, hfn0, hw⟩ := bBind_inv hp
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfn0
    obtain ⟨rfl, rfl⟩ := hfn0
    rw [hD] at hmD; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hmD)
    rw [hS] at hmS; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hmS)
    have hleXa := (tArgBigE_spec hxa).1
    have hleXb := (tArgBigE_spec hxb).1
    have hleM := hu { s3 with base := { s3.base with demand := ud s3.base.demand } }
    obtain ⟨hleW, vc0, hm0, evC0⟩ := hWrapBigScrut hw hfW
    have hfl5 : BFlagsLe (u { s3 with base := { s3.base with demand := ud s3.base.demand } }) ps.stFinal := hleW.flags.trans hfl
    have hfl4 : BFlagsLe { s3 with base := { s3.base with demand := ud s3.base.demand } } ps.stFinal := hleM.flags.trans hfl5
    have hfl3 : BFlagsLe s3 ps.stFinal := (BFlagsLe.withBase s3 _).trans hfl4
    have hfl2 : BFlagsLe s2 ps.stFinal := hleXb.flags.trans hfl3
    have hfl1 : BFlagsLe s1 ps.stFinal := hleXa.flags.trans hfl2
    have hdem4 : DemandLe (ud s3.base.demand) lp.demand := (hleM.base.demand.trans hleW.base.demand).trans hdem
    have hdem3 : DemandLe s3.base.demand lp.demand := (hud s3.base.demand).trans hdem4
    have hdem2 : DemandLe s2.base.demand lp.demand := hleXb.base.demand.trans hdem3
    have hEvalC : ∀ vc hm, EvalExprN world dDepth [] locals (qualifyExprF F (callE fNm [xa, xb])) h vc hm →
        ∃ n1 n2, a0.eval ρ = some (.lit (.nat n1)) ∧ b0.eval ρ = some (.lit (.nat n2)) ∧
          vc = .field (if cmp n1 n2 then (1 : F) else 0) ∧ Heap.Extends h hm := by
      intro vc hm evC
      simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, va, vb, hm1, hm2, _, evA, evB, hcal⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg ha0 (by decide)) hxa hdem2 hfl2 henv evA (fun _ _ => Or.inl rfl)
      obtain ⟨v2, hbEv, hb2, ext2⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hb0 (by decide)) hxb hdem3 hfl3 (henv.extend ext1) evB (fun _ _ => Or.inl rfl)
      obtain ⟨n1, n2, rfl, rfl, ext3, hvc⟩ := hcall s3 hfl1 hfl5 hdem4 _ _ va vb hm2 vc hm
        ((BTVR_obj_inv hb1).extend ext2) (BTVR_obj_inv hb2) hcal.toEvalFn
      exact ⟨n1, n2, haEv, hbEv, hvc, (ext1.trans ext2).trans ext3⟩
    obtain ⟨n1, n2, haEv, hbEv, _, _⟩ := hEvalC vc0 hm0 evC0
    rw [hfW] at hw
    obtain ⟨v, hbv, hbtvr, ext⟩ := eval_wrapBigBool_poly hkeys hw (fun _ _ => rfl) (fun _ _ => rfl) ev (b := cmp n1 n2)
      (fun vc hm evC => by
        obtain ⟨n1', n2', ha', hb', hvc, ext⟩ := hEvalC vc hm evC
        have h1 : n1' = n1 := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (ha'.symm.trans haEv)))
        have h2 : n2' = n2 := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (hb'.symm.trans hbEv)))
        subst h1; subst h2; exact ⟨hvc, ext⟩)
      (fun v hbv => (hTC v (hRhs n1 n2 v haEv hbEv hbv)).toBCoerceTargetOk)
    exact ⟨v, hRhs n1 n2 v haEv hbEv hbv, hbtvr, ext⟩
  cases op with
  | arr _ =>
    unfold tPrimBigE at hprim; exact False.elim (bLift_throw_false (st := st) hprim (fun _ _ => rfl))
  | natPred =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalBig1 List.mem_cons_self hprim
          (fun n1 vp hm1 w0 hm2 hp1 hcal =>
            let ⟨ext2, hr⟩ := kp.nat_pred n1 vp hm1 w0 hm2 hp1 hcal
            ⟨n1 - 1, fun ha => by simp [Fir.evalRhs, Fir.evalArgs, ha, Fir.primResult, Fir.natArgs], hr.toRepLimbs, ext2⟩) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · obtain ⟨_, s1, hm1, hprim⟩ := bBind_inv hprim
          obtain ⟨_, s2, hm2, hprim⟩ := bBind_inv hprim
          obtain ⟨xa, s3, hxa, hco⟩ := bBind_inv hprim
          have hleCo := (coerceBigE_spec hco).1
          have hleXa := (tArgBigE_spec hxa).1
          have hs1K2O : s1.needKlimbsToObj = true := hMarkK2OEq (s0 := st) hm1 (fun _ => rfl)
          have hs2Eq := hMarkStEq hm2 (fun _ _ => rfl)
          have hneedK2O : ps.stFinal.needKlimbsToObj = true :=
            hfl.needKlimbsToObj (hleCo.flags.needKlimbsToObj (hleXa.flags.needKlimbsToObj (by rw [hs2Eq]; exact hs1K2O)))
          have hneedPred : ps.stFinal.needObjNatPred = true :=
            hfl.needObjNatPred (hleCo.flags.needObjNatPred (hleXa.flags.needObjNatPred (by rw [hs2Eq])))
          refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by decide)) hco hdem hfl ev
            (Q := fun v => Fir.evalRhs P ρ (.prim .natPred [a]) = .ok v) (fun w0 hm evP => ?_) hTarget
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "obj_nat_pred" = qualified "obj_nat_pred" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evP
          obtain ⟨_, vo, hm1, _, evXa, hcal⟩ := evalExprN_call1_inv evP
          obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg List.mem_cons_self (by decide))
            hxa (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evXa (fun _ _ => Or.inl rfl)
          obtain ⟨n1, rfl, ext2, hbvr⟩ := eval_objNatPred fc kp
            (ps.hasKlimbsSingleToObj ww.lw (Or.inl hneedK2O)) (ps.hasKlimbsToObj ww.lw (Or.inl hneedK2O))
            (ps.hasObjNatPred ww.lw hneedPred) (BTVR_obj_inv hb1) hcal.toEvalFn
          exact ⟨.lit (.nat (n1 - 1)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, Fir.primResult, Fir.natArgs],
            .obj hbvr, ext1.trans ext2⟩
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj
        cases target with
        | bigNat => exact False.elim (bLift_throw_false (st := st) hprim (fun _ _ => rfl))
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig3 hNotBig (fun _ => rfl))
            (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natAdd =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        have hMemA : a ∈ [a, b] := List.mem_cons_self
        have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
        have hAddBin : (tArgBigE cx vm a .bigNat >>= fun xa => tArgBigE cx vm b .bigNat >>= fun xb =>
            pure (callE "KernelPrim::klimbs_add" [xa, xb]) >>= fun e0 => coerceBigE cx .bigNat target e0) s1 = .ok (res, st') →
            ∃ v, Fir.evalRhs P ρ (.prim .natAdd [a, b]) = .ok v ∧ BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' :=
          fun h0 => hEvalBig2 hMemA hMemB h0 (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
            let ⟨ext3, hr⟩ := kp.nat_add n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
            ⟨n1 + n2, fun ha hb => evalRhs_natBin_w ha hb (Or.inl rfl), hr, ext3⟩) hTarget
        have hAddA : ∀ (ha1 : a = .lit (.nat 1)),
            (tArgBigE cx vm b .bigNat >>= fun xb => pure (callE "KernelPrim::klimbs_succ" [xb]) >>= fun e0 =>
              coerceBigE cx .bigNat target e0) s1 = .ok (res, st') →
            ∃ v, Fir.evalRhs P ρ (.prim .natAdd [a, b]) = .ok v ∧ BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' :=
          fun ha1 h0 => by
            subst ha1
            exact hEvalBig1P hMemB h0 (fun n2 vp hm1 w0 hm2 hp2 hcal =>
              let ⟨ext2, hr⟩ := kp.nat_succ n2 vp hm1 w0 hm2 hp2 hcal
              ⟨1 + n2, fun hb => evalRhs_natBin_w (a := .lit (.nat 1)) rfl hb (Or.inl rfl), by rw [Nat.add_comm]; exact hr, ext2⟩) hTarget
        have hAddB : ∀ (hb1 : b = .lit (.nat 1)),
            (tArgBigE cx vm a .bigNat >>= fun xa => pure (callE "KernelPrim::klimbs_succ" [xa]) >>= fun e0 =>
              coerceBigE cx .bigNat target e0) s1 = .ok (res, st') →
            ∃ v, Fir.evalRhs P ρ (.prim .natAdd [a, b]) = .ok v ∧ BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' :=
          fun hb1 h0 => by
            subst hb1
            exact hEvalBig1P hMemA h0 (fun n1 vp hm1 w0 hm2 hp1 hcal =>
              let ⟨ext2, hr⟩ := kp.nat_succ n1 vp hm1 w0 hm2 hp1 hcal
              ⟨n1 + 1, fun ha => evalRhs_natBin_w ha (b := .lit (.nat 1)) rfl (Or.inl rfl), hr, ext2⟩) hTarget
        have hAddNotB1 : (b ≠ .lit (.nat 1)) →
            (match a with
             | .lit (.nat 1) => tArgBigE cx vm b .bigNat >>= fun xb => pure (callE "KernelPrim::klimbs_succ" [xb]) >>= fun e0 => coerceBigE cx .bigNat target e0
             | _ => tArgBigE cx vm a .bigNat >>= fun xa => tArgBigE cx vm b .bigNat >>= fun xb => pure (callE "KernelPrim::klimbs_add" [xa, xb]) >>= fun e0 => coerceBigE cx .bigNat target e0) s1 = .ok (res, st') →
            ∃ v, Fir.evalRhs P ρ (.prim .natAdd [a, b]) = .ok v ∧ BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
          intro _ h0
          cases a with
          | var _ | erased => exact hAddBin h0
          | lit l => cases l with
            | str _ => exact hAddBin h0
            | nat m =>
              rcases m with _ | ⟨_ | _⟩
              · exact hAddBin h0
              · exact hAddA rfl h0
              · exact hAddBin h0
        cases b with
        | var _ | erased =>
          apply hAddNotB1 (by intro h; cases h)
          cases a with
          | var _ | erased => exact hprim
          | lit l => cases l with | str _ => exact hprim | nat m => rcases m with _ | ⟨_ | _⟩ <;> exact hprim
        | lit l => cases l with
          | str _ =>
            apply hAddNotB1 (by intro h; cases h)
            cases a with
            | var _ | erased => exact hprim
            | lit l => cases l with | str _ => exact hprim | nat m => rcases m with _ | ⟨_ | _⟩ <;> exact hprim
          | nat m =>
            rcases m with _ | ⟨_ | _⟩
            · apply hAddNotB1 (by intro h; cases h)
              cases a with
              | var _ | erased => exact hprim
              | lit l => cases l with | str _ => exact hprim | nat m => rcases m with _ | ⟨_ | _⟩ <;> exact hprim
            · exact hAddB rfl hprim
            · apply hAddNotB1 (by intro h; cases h)
              cases a with
              | var _ | erased => exact hprim
              | lit l => cases l with | str _ => exact hprim | nat m => rcases m with _ | ⟨_ | _⟩ <;> exact hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact hEvalObj1 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
            (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hK2O hO2K _ hfl5 _ _ _ _ _ _ _ h1 h2 hcal => by
              have hndA := hfl5.needObjNatAdd rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatAdd fc kp
                (ps.hasKlimbsSingleToObj ww.lw (Or.inl hK2O)) (ps.hasKlimbsToObj ww.lw (Or.inl hK2O))
                (ps.hasObjToKlimbs ww.lw (Or.inl hO2K)) (ps.hasObjAddNN ww.lw hndA) (ps.hasObjNatAdd ww.lw hndA) h1 h2 hcal
              exact ⟨n1, n2, n1 + n2, rfl, rfl, fun ha hb => evalRhs_natBin_w ha hb (Or.inl rfl), ext3, hbvr⟩) hTarget
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj; cases target with
        | bigNat => simp at hNotBig
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig4 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natSub =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        have hMemA : a ∈ [a, b] := List.mem_cons_self
        have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
        have hSubBin : (tArgBigE cx vm a .bigNat >>= fun xa => tArgBigE cx vm b .bigNat >>= fun xb =>
            pure (callE "KernelPrim::klimbs_sub" [xa, xb]) >>= fun e0 => coerceBigE cx .bigNat target e0) s1 = .ok (res, st') →
            ∃ v, Fir.evalRhs P ρ (.prim .natSub [a, b]) = .ok v ∧ BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' :=
          fun h0 => hEvalBig2 hMemA hMemB h0 (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
            let ⟨ext3, hr⟩ := kp.nat_sub n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
            ⟨n1 - n2, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inl rfl)), hr.toRepLimbs, ext3⟩) hTarget
        cases b with
        | var _ | erased => exact hSubBin hprim
        | lit l => cases l with
          | str _ => exact hSubBin hprim
          | nat m =>
            rcases m with _ | ⟨_ | _⟩
            · exact hSubBin hprim
            · exact hEvalBig1P hMemA hprim (fun n1 vp hm1 w0 hm2 hp1 hcal =>
                let ⟨ext2, hr⟩ := kp.nat_pred n1 vp hm1 w0 hm2 hp1 hcal
                ⟨n1 - 1, fun ha => evalRhs_natBin_w ha (b := .lit (.nat 1)) rfl (Or.inr (Or.inl rfl)), hr.toRepLimbs, ext2⟩) hTarget
            · exact hSubBin hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · have hMemA : a ∈ [a, b] := List.mem_cons_self
          have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
          have hSubObj : ∀ {fK2O fO2K : BLowerM Unit} {fD : (Demand → Demand) → BLowerM Unit}
              {fM : (BState → BState) → BLowerM Unit},
              (fK2O >>= fun _ => fO2K >>= fun _ =>
                tArgBigE cx vm a (.base .obj) >>= fun xa => tArgBigE cx vm b (.base .obj) >>= fun xb =>
                fD (fun d => { d with needSubBorrow56 := true }) >>= fun _ =>
                fM (fun s => { s with needObjNatSub := true }) >>= fun _ =>
                pure "obj_nat_sub" >>= fun fnName =>
                coerceBigE cx (.base .obj) target (callE fnName [xa, xb])) st = .ok (res, st') →
              (∀ s, fK2O s = .ok ((), { s with needBigNat := true, needKlimbsToObj := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
              (∀ s, fO2K s = .ok ((), { s with needBigNat := true, needObjToKlimbs := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
              (∀ u' s, fD u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
              (∀ u' s, fM u' s = .ok ((), u' s)) →
              ∃ v, Fir.evalRhs P ρ (.prim .natSub [a, b]) = .ok v ∧ BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' :=
            fun h0 hK hO hD hS => hEvalObj2 hMemA hMemB h0 hK hO hD
              (fun _ => by constructor <;> first | exact id | (intro _; rfl)) hS
              (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
              (fun _ hK2O hO2K _ hneNone hdem5 hfl6 _ _ _ _ _ _ _ h1 h2 hcal => by
                have hndS := hfl6.needObjNatSub rfl
                obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatSub fc (ww.lw.byteCheck hneNone) kp
                  (ps.hasSubBorrow56 ww.lw (hdem5.needSubBorrow56 rfl))
                  (ps.hasKlimbsSingleToObj ww.lw (Or.inl hK2O)) (ps.hasKlimbsToObj ww.lw (Or.inl hK2O))
                  (ps.hasObjToKlimbs ww.lw (Or.inl hO2K)) (ps.hasObjNatSub ww.lw hndS) h1 h2 hcal
                exact ⟨n1, n2, n1 - n2, rfl, rfl, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inl rfl)), ext3, hbvr⟩) hTarget
          cases b with
          | var _ | erased => exact hSubObj hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          | lit l => cases l with
            | str _ => exact hSubObj hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            | nat m =>
              rcases m with _ | ⟨_ | _⟩
              · exact hSubObj hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              · obtain ⟨_, s1, hm1, hprim⟩ := bBind_inv hprim
                obtain ⟨_, s2, hm2, hprim⟩ := bBind_inv hprim
                obtain ⟨xa, s3, hxa, hco⟩ := bBind_inv hprim
                have hleCo := (coerceBigE_spec hco).1; have hleXa := (tArgBigE_spec hxa).1
                have hs1K2O : s1.needKlimbsToObj = true := hMarkK2OEq (s0 := st) hm1 (fun _ => rfl)
                have hs2Eq := hMarkStEq hm2 (fun _ _ => rfl)
                have hneedK2O : ps.stFinal.needKlimbsToObj = true :=
                  hfl.needKlimbsToObj (hleCo.flags.needKlimbsToObj (hleXa.flags.needKlimbsToObj (by rw [hs2Eq]; exact hs1K2O)))
                have hneedPred : ps.stFinal.needObjNatPred = true :=
                  hfl.needObjNatPred (hleCo.flags.needObjNatPred (hleXa.flags.needObjNatPred (by rw [hs2Eq])))
                refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by decide)) hco hdem hfl ev
                  (Q := fun v => Fir.evalRhs P ρ (.prim .natSub [a, .lit (.nat 1)]) = .ok v) (fun w0 hm evP => ?_) hTarget
                simp only [callE, qualifyExprF, qualifyExpr,
                  show qualifyName "obj_nat_pred" = qualified "obj_nat_pred" from rfl,
                  Option.map_some, Aiur.Generic.Expr.map, List.map] at evP
                obtain ⟨_, vo, hm1, _, evXa, hcal⟩ := evalExprN_call1_inv evP
                obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hMemA (by decide))
                  hxa (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evXa (fun _ _ => Or.inl rfl)
                obtain ⟨n1, rfl, ext2, hbvr⟩ := eval_objNatPred fc kp
                  (ps.hasKlimbsSingleToObj ww.lw (Or.inl hneedK2O)) (ps.hasKlimbsToObj ww.lw (Or.inl hneedK2O))
                  (ps.hasObjNatPred ww.lw hneedPred) (BTVR_obj_inv hb1) hcal.toEvalFn
                exact ⟨.lit (.nat (n1 - 1)), evalRhs_natBin_w haEv (b := .lit (.nat 1)) rfl (Or.inr (Or.inl rfl)),
                  .obj hbvr, ext1.trans ext2⟩
              · exact hSubObj hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj; cases target with
        | bigNat => simp at hNotBig
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig4 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natMul =>
    unfold tPrimBigE at hprim; dsimp only at hprim; split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalBig2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
          (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
            let ⟨ext3, hr⟩ := kp.nat_mul n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
            ⟨n1 * n2, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inl rfl))), hr, ext3⟩) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact hEvalObj2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
            (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hK2O hO2K _ hneNone hdem5 hfl6 _ _ _ _ _ _ _ h1 h2 hcal => by
              have hndM := hfl6.needObjNatMul rfl; have hm56 := hdem5.needMul56 rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatMul fc (ww.lw.byteCheck hneNone) kp
                (ps.hasSplit32_24 ww.lw hm56)
                (ps.hasKlimbsSingleToObj ww.lw (Or.inl hK2O)) (ps.hasKlimbsToObj ww.lw (Or.inl hK2O))
                (ps.hasObjToKlimbs ww.lw (Or.inl hO2K)) (ps.hasObjMulU32 ww.lw hndM)
                (ps.hasObjMulNN ww.lw hndM) (ps.hasObjNatMul ww.lw hndM) h1 h2 hcal
              exact ⟨n1, n2, n1 * n2, rfl, rfl, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inl rfl))), ext3, hbvr⟩) hTarget
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj; cases target with
        | bigNat => simp at hNotBig
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig4 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natDiv =>
    unfold tPrimBigE at hprim; dsimp only at hprim; split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalBig2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
          (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
            let ⟨ext3, hr⟩ := kp.nat_div n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
            ⟨n1 / n2, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hr.toRepLimbs, ext3⟩) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact hEvalObj2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
            (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hK2O hO2K _ hneNone hdem5 hfl6 _ _ _ _ _ _ _ h1 h2 hcal => by
              have hndD := hfl6.needObjNatDiv rfl; have hm56 := hdem5.needMul56 rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatDiv fc (ww.lw.byteCheck hneNone) kp
                (ps.hasSplit32_24 ww.lw hm56) (ps.hasCheckU24 ww.lw (Or.inl (hdem5.needCheckU24 rfl)))
                (ps.hasCheckU56 ww.lw (Or.inl (hdem5.needCheckU56 rfl)))
                (ps.hasSubBorrow56 ww.lw (hdem5.needSubBorrow56 rfl)) (ps.hasMul56 ww.lw hm56)
                (ps.hasDivMod56 ww.lw (hdem5.needDivMod56 rfl))
                (ps.hasKlimbsSingleToObj ww.lw (Or.inl hK2O)) (ps.hasKlimbsToObj ww.lw (Or.inl hK2O))
                (ps.hasObjToKlimbs ww.lw (Or.inl hO2K)) (ps.hasObjDivNN ww.lw hndD) (ps.hasObjNatDiv ww.lw hndD) h1 h2 hcal
              exact ⟨n1, n2, n1 / n2, rfl, rfl, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ext3, hbvr⟩) hTarget
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj; cases target with
        | bigNat => simp at hNotBig
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig4 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natMod =>
    unfold tPrimBigE at hprim; dsimp only at hprim; split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalBig2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
          (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
            let ⟨ext3, hr⟩ := kp.nat_mod n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
            ⟨n1 % n2, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hr.toRepLimbs, ext3⟩) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact hEvalObj2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
            (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hK2O hO2K _ hneNone hdem5 hfl6 _ _ _ _ _ _ _ h1 h2 hcal => by
              have hndMo := hfl6.needObjNatMod rfl; have hm56 := hdem5.needMul56 rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatMod fc (ww.lw.byteCheck hneNone) kp
                (ps.hasSplit32_24 ww.lw hm56) (ps.hasCheckU24 ww.lw (Or.inl (hdem5.needCheckU24 rfl)))
                (ps.hasCheckU56 ww.lw (Or.inl (hdem5.needCheckU56 rfl)))
                (ps.hasSubBorrow56 ww.lw (hdem5.needSubBorrow56 rfl)) (ps.hasMul56 ww.lw hm56)
                (ps.hasDivMod56 ww.lw (hdem5.needDivMod56 rfl))
                (ps.hasKlimbsSingleToObj ww.lw (Or.inl hK2O)) (ps.hasKlimbsToObj ww.lw (Or.inl hK2O))
                (ps.hasObjToKlimbs ww.lw (Or.inl hO2K)) (ps.hasObjModNN ww.lw hndMo) (ps.hasObjNatMod ww.lw hndMo) h1 h2 hcal
              exact ⟨n1, n2, n1 % n2, rfl, rfl, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ext3, hbvr⟩) hTarget
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj; cases target with
        | bigNat => simp at hNotBig
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig4 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natPow =>
    unfold tPrimBigE at hprim; dsimp only at hprim; split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalBig2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
          (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
            let ⟨ext3, hr⟩ := kp.nat_pow n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
            ⟨n1 ^ n2, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), hr, ext3⟩) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rename_i hIsObj; exact False.elim (hNotBig (by simp [hIsObj]))
      · rename_i hNotObj; cases target with
        | bigNat => simp at hNotBig
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig4 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natGcd =>
    unfold tPrimBigE at hprim; dsimp only at hprim; split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalBig2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
          (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
            let ⟨ext3, hr⟩ := kp.nat_gcd n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
            ⟨Nat.gcd n1 n2, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), hr, ext3⟩) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact hEvalObj2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
            (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hK2O hO2K _ hneNone hdem5 hfl6 _ _ _ _ _ _ _ h1 h2 hcal => by
              have hndG := hfl6.needObjNatGcd rfl; have hm56 := hdem5.needMul56 rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatGcd fc (ww.lw.byteCheck hneNone) kp
                (ps.hasSplit32_24 ww.lw hm56) (ps.hasCheckU24 ww.lw (Or.inl (hdem5.needCheckU24 rfl)))
                (ps.hasCheckU56 ww.lw (Or.inl (hdem5.needCheckU56 rfl)))
                (ps.hasSubBorrow56 ww.lw (hdem5.needSubBorrow56 rfl)) (ps.hasMul56 ww.lw hm56)
                (ps.hasDivMod56 ww.lw (hdem5.needDivMod56 rfl)) (ps.hasGcd56 ww.lw (hdem5.needGcd56 rfl))
                (ps.hasKlimbsSingleToObj ww.lw (Or.inl hK2O)) (ps.hasKlimbsToObj ww.lw (Or.inl hK2O))
                (ps.hasObjToKlimbs ww.lw (Or.inl hO2K)) (ps.hasObjNatGcd ww.lw hndG) h1 h2 hcal
              exact ⟨n1, n2, Nat.gcd n1 n2, rfl, rfl, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), ext3, hbvr⟩) hTarget
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj; cases target with
        | bigNat => simp at hNotBig
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig4 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natLand =>
    unfold tPrimBigE at hprim; dsimp only at hprim; split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalBig2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
          (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
            let ⟨ext3, hr⟩ := kp.nat_land n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
            ⟨n1 &&& n2, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), hr, ext3⟩) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact hEvalObj1 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
            (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hK2O hO2K _ hfl5 _ _ _ _ _ _ _ h1 h2 hcal => by
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatBit (fnName := "obj_nat_land")
                (u64Op := "UInt64::and") (kpOp := "KernelPrim::klimbs_land") (op := (· &&& ·))
                fc kp rfl rfl kp.u64.and kp.nat_land
                (ps.hasKlimbsSingleToObj ww.lw (Or.inl hK2O)) (ps.hasKlimbsToObj ww.lw (Or.inl hK2O))
                (ps.hasObjToKlimbs ww.lw (Or.inl hO2K)) (ps.hasObjNatLand ww.lw (hfl5.needObjNatLand rfl)) h1 h2 hcal
              exact ⟨n1, n2, n1 &&& n2, rfl, rfl, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), ext3, hbvr⟩) hTarget
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj; cases target with
        | bigNat => simp at hNotBig
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig4 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natLor =>
    unfold tPrimBigE at hprim; dsimp only at hprim; split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalBig2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
          (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
            let ⟨ext3, hr⟩ := kp.nat_lor n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
            ⟨n1 ||| n2, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), hr, ext3⟩) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact hEvalObj1 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
            (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hK2O hO2K _ hfl5 _ _ _ _ _ _ _ h1 h2 hcal => by
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatBit (fnName := "obj_nat_lor")
                (u64Op := "UInt64::or") (kpOp := "KernelPrim::klimbs_lor") (op := (· ||| ·))
                fc kp rfl rfl kp.u64.or kp.nat_lor
                (ps.hasKlimbsSingleToObj ww.lw (Or.inl hK2O)) (ps.hasKlimbsToObj ww.lw (Or.inl hK2O))
                (ps.hasObjToKlimbs ww.lw (Or.inl hO2K)) (ps.hasObjNatLor ww.lw (hfl5.needObjNatLor rfl)) h1 h2 hcal
              exact ⟨n1, n2, n1 ||| n2, rfl, rfl, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), ext3, hbvr⟩) hTarget
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj; cases target with
        | bigNat => simp at hNotBig
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig4 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natXor =>
    unfold tPrimBigE at hprim; dsimp only at hprim; split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalBig2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
          (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
            let ⟨ext3, hr⟩ := kp.nat_xor n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
            ⟨n1 ^^^ n2, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))), hr, ext3⟩) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact hEvalObj1 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
            (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hK2O hO2K _ hfl5 _ _ _ _ _ _ _ h1 h2 hcal => by
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatBit (fnName := "obj_nat_xor")
                (u64Op := "UInt64::xor") (kpOp := "KernelPrim::klimbs_xor") (op := (· ^^^ ·))
                fc kp rfl rfl kp.u64.xor kp.nat_xor
                (ps.hasKlimbsSingleToObj ww.lw (Or.inl hK2O)) (ps.hasKlimbsToObj ww.lw (Or.inl hK2O))
                (ps.hasObjToKlimbs ww.lw (Or.inl hO2K)) (ps.hasObjNatXor ww.lw (hfl5.needObjNatXor rfl)) h1 h2 hcal
              exact ⟨n1, n2, n1 ^^^ n2, rfl, rfl, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))), ext3, hbvr⟩) hTarget
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj; cases target with
        | bigNat => simp at hNotBig
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig4 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natShl =>
    unfold tPrimBigE at hprim; dsimp only at hprim; split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalBig2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
          (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
            let ⟨ext3, hr⟩ := kp.nat_shl n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
            ⟨n1 <<< n2, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))), hr, ext3⟩) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rename_i hIsObj; exact False.elim (hNotBig (by simp [hIsObj]))
      · rename_i hNotObj; cases target with
        | bigNat => simp at hNotBig
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig4 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natShr =>
    unfold tPrimBigE at hprim; dsimp only at hprim; split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalBig2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
          (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
            let ⟨ext3, hr⟩ := kp.nat_shr n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
            ⟨n1 >>> n2, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))), hr.toRepLimbs, ext3⟩) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact hEvalObj2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim
            (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hK2O hO2K _ hneNone hdem5 hfl6 _ _ _ _ _ _ _ h1 h2 hcal => by
              have hndSh := hfl6.needObjNatShr rfl; have hm56 := hdem5.needMul56 rfl; have hp56 := hdem5.needPow56 rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatShr fc (ww.lw.byteCheck hneNone) kp
                (ps.hasSplit32_24 ww.lw hm56) (ps.hasCheckU24 ww.lw (Or.inl (hdem5.needCheckU24 rfl)))
                (ps.hasCheckU56 ww.lw (Or.inl (hdem5.needCheckU56 rfl)))
                (ps.hasSubBorrow56 ww.lw (hdem5.needSubBorrow56 rfl)) (ps.hasMul56 ww.lw hm56)
                (ps.hasDivMod56 ww.lw (hdem5.needDivMod56 rfl)) (ps.hasPow56Loop ww.lw hp56)
                (ps.hasPow56 ww.lw hp56) (ps.hasShr56 ww.lw (hdem5.needShr56 rfl))
                (ps.hasKlimbsSingleToObj ww.lw (Or.inl hK2O)) (ps.hasKlimbsToObj ww.lw (Or.inl hK2O))
                (ps.hasObjToKlimbs ww.lw (Or.inl hO2K)) (ps.hasObjNatShr ww.lw hndSh) h1 h2 hcal
              exact ⟨n1, n2, n1 >>> n2, rfl, rfl, fun ha hb => evalRhs_natBin_w ha hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))), ext3, hbvr⟩) hTarget
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj; cases target with
        | bigNat => simp at hNotBig
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig4 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natBeq =>
    unfold tPrimBigE at hprim; dsimp only at hprim; split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalCmpBig (fun n1 n2 => decide (n1 = n2)) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim (fun _ _ _ _ => rfl)
          (fun n1 n2 va vb hm2 vc hm hp1 hp2 hcal => by
            obtain ⟨ext3, rfl⟩ := kp.nat_beq n1 n2 va vb hm2 vc hm hp1 hp2 hcal
            exact ⟨ext3, by by_cases heq : n1 = n2 <;> simp [heq]⟩)
          (fun _ _ _ ha hb hbv => evalRhs_natCmp_w ha hb (Or.inl rfl) hbv) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · obtain ⟨_, s1, hO2K, hprim⟩ := bBind_inv hprim
          have hs1O2K : s1.needObjToKlimbs = true ∧ s1.needBigNat = true := by
            have h := (Prod.mk.inj (Except.ok.inj hO2K)).2; rw [← h]; exact ⟨rfl, rfl⟩
          exact hEvalCmpObj (fun n1 n2 => decide (n1 = n2)) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ _ _ _ => rfl)
            (fun _ hfl1 hfl4 _ _ _ _ _ _ _ _ h1 h2 hcal => by
              obtain ⟨n1, n2, rfl, rfl, ext3, hvc⟩ := eval_objNatBeq fc kp
                (ps.hasObjToKlimbs ww.lw (Or.inl (hfl1.needObjToKlimbs hs1O2K.1)))
                (ps.hasObjNatBeq ww.lw (hfl4.needObjNatBeq rfl)) h1 h2 hcal
              exact ⟨n1, n2, rfl, rfl, ext3, by by_cases heq : n1 = n2 <;> simp [heq] at hvc ⊢; exact hvc; exact hvc⟩)
            (fun _ _ _ ha hb hbv => evalRhs_natCmp_w ha hb (Or.inl rfl) hbv) hTarget
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj; cases target with
        | bigNat => exact False.elim (bLift_throw_false (st := st) hprim (fun _ _ => rfl))
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig1 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natBle =>
    unfold tPrimBigE at hprim; dsimp only at hprim; split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalCmpBig (fun n1 n2 => decide (n1 ≤ n2)) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim (fun _ _ _ _ => rfl)
          (fun n1 n2 va vb hm2 vc hm hp1 hp2 hcal => by
            obtain ⟨ext3, rfl⟩ := kp.nat_ble n1 n2 va vb hm2 vc hm hp1 hp2 hcal
            exact ⟨ext3, by by_cases hle : n1 ≤ n2 <;> simp [hle]⟩)
          (fun _ _ _ ha hb hbv => evalRhs_natCmp_w ha hb (Or.inr (Or.inl rfl)) hbv) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · obtain ⟨_, s1, hO2K, hprim⟩ := bBind_inv hprim
          have hs1O2K : s1.needObjToKlimbs = true ∧ s1.needBigNat = true := by
            have h := (Prod.mk.inj (Except.ok.inj hO2K)).2; rw [← h]; exact ⟨rfl, rfl⟩
          exact hEvalCmpObj2 (fun n1 n2 => decide (n1 ≤ n2)) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ _ _ _ => rfl)
            (fun _ hfl1 hfl5 hdem4 _ _ _ _ _ _ _ h1 h2 hcal => by
              have hneNone : lp.tier ≠ .none := by rw [ps.tier_eq_u64_of_needU64 (Or.inr (hfl1.needBigNat hs1O2K.2))]; simp
              obtain ⟨n1, n2, rfl, rfl, ext3, hvc⟩ := eval_objNatBle fc (ww.lw.byteCheck hneNone) kp
                (ps.hasSubBorrow56 ww.lw (hdem4.needSubBorrow56 rfl))
                (ps.hasObjToKlimbs ww.lw (Or.inl (hfl1.needObjToKlimbs hs1O2K.1)))
                (ps.hasObjNatBle ww.lw (hfl5.needObjNatBle rfl)) h1 h2 hcal
              exact ⟨n1, n2, rfl, rfl, ext3, by by_cases hle : n1 ≤ n2 <;> simp [hle] at hvc ⊢; exact hvc; exact hvc⟩)
            (fun _ _ _ ha hb hbv => evalRhs_natCmp_w ha hb (Or.inr (Or.inl rfl)) hbv) hTarget
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj; cases target with
        | bigNat => exact False.elim (bLift_throw_false (st := st) hprim (fun _ _ => rfl))
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig1 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | natBlt =>
    unfold tPrimBigE at hprim; dsimp only at hprim; split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        exact hEvalCmpBig (fun n1 n2 => decide (n1 < n2)) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim (fun _ _ _ _ => rfl)
          (fun n1 n2 va vb hm2 vc hm hp1 hp2 hcal => by
            obtain ⟨ext3, rfl⟩ := kp.nat_blt n1 n2 va vb hm2 vc hm hp1 hp2 hcal
            exact ⟨ext3, by by_cases hlt : n1 < n2 <;> simp [hlt]⟩)
          (fun _ _ _ ha hb hbv => evalRhs_natCmp_w ha hb (Or.inr (Or.inr rfl)) hbv) hTarget
      · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
    · rename_i hNotBig; split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
        · obtain ⟨_, s1, hO2K, hprim⟩ := bBind_inv hprim
          have hs1O2K : s1.needObjToKlimbs = true ∧ s1.needBigNat = true := by
            have h := (Prod.mk.inj (Except.ok.inj hO2K)).2; rw [← h]; exact ⟨rfl, rfl⟩
          exact hEvalCmpObj2 (fun n1 n2 => decide (n1 < n2)) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hprim (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ _ _ _ => rfl)
            (fun _ hfl1 hfl5 hdem4 _ _ _ _ _ _ _ h1 h2 hcal => by
              have hneNone : lp.tier ≠ .none := by rw [ps.tier_eq_u64_of_needU64 (Or.inr (hfl1.needBigNat hs1O2K.2))]; simp
              obtain ⟨n1, n2, rfl, rfl, ext3, hvc⟩ := eval_objNatBlt fc (ww.lw.byteCheck hneNone) kp
                (ps.hasSubBorrow56 ww.lw (hdem4.needSubBorrow56 rfl))
                (ps.hasObjToKlimbs ww.lw (Or.inl (hfl1.needObjToKlimbs hs1O2K.1)))
                (ps.hasObjNatBlt ww.lw (hfl5.needObjNatBlt rfl)) h1 h2 hcal
              exact ⟨n1, n2, rfl, rfl, ext3, by by_cases hlt : n1 < n2 <;> simp [hlt] at hvc ⊢; exact hvc; exact hvc⟩)
            (fun _ _ _ ha hb hbv => evalRhs_natCmp_w ha hb (Or.inr (Or.inr rfl)) hbv) hTarget
        · exact False.elim (bLift_throw_false hprim (fun _ _ => rfl))
      · rename_i hNotObj; cases target with
        | bigNat => exact False.elim (bLift_throw_false (st := st) hprim (fun _ _ => rfl))
        | base tr =>
          dsimp only at hprim; obtain ⟨b', hm, rfl⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
          exact hBaseNat ⟨rfl, fun _ h => nomatch h⟩ (hNoBig1 hNotBig (fun _ => rfl)) (hNoObj1 hNotObj (fun _ => rfl)) rfl hm
  | word w wop =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    have hGenWord : ∀ {wop0 : IxCC.Src.WordOp} {as0 : List Arg}
        {fUnbox : BigCx → BVarMap → IxCC.Src.Width → List Arg →
          (BVarMap → List Arg → BLowerM Lower.Expr) → BLowerM Lower.Expr}
        {fWO : IxCC.Src.Width → IxCC.Src.WordOp → Option Rep}
        {fLBw : {α : Type} → TLowerM α → BLowerM α}
        {fErr : {α : Type} → Except String α → BLowerM α}
        {fObj fBig : BVarMap → Arg → Bool},
        wop = wop0 → as = as0 →
        wop0 ≠ .toNat → wop0 ≠ .ofNat →
        (∀ cx' vm' w' as' k', fUnbox cx' vm' w' as' k' = withUnboxedWordArgsPub cx' vm' w' as' k') →
        (∀ w' o', fWO w' o' = wordOutRepPubW w' o') →
        (∀ {α} (m : TLowerM α) s0, fLBw m s0 = match m s0.base with | .ok (a, sb') => .ok (a, { s0 with base := sb' }) | .error err => .error err) →
        (∀ {α} (x : Except String α) s0, fErr x s0 = match x with | .ok a => .ok (a, s0) | .error err => .error err) →
        (∀ vm' a, fObj vm' a = isObjArgPub vm' a) →
        (∀ vm' a, fBig vm' a = isBigArgPub vm' a) →
        (let lowerWord (vm' : BVarMap) (as' : List Arg) : BLowerM Lower.Expr :=
           match fWO w wop0 with
           | some outR => do
             let e ← fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word w wop0) as' outR)
             coerceBigE cx (.base outR) target e
           | none =>
             match target with
             | .base tr => fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word w wop0) as' tr)
             | .bigNat => fErr (throw "bool word prim targeting bigNat")
         (if as0.any (fun a => fObj vm a || fBig vm a) then
           fUnbox cx vm w as0 lowerWord
         else
           lowerWord vm as0) st = .ok (res, st')) →
        ∃ v, Fir.evalRhs P ρ (.prim (.word w wop0) as0) = .ok v ∧
          BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
      intro wop0 as0 fUnbox fWO fLBw fErr fObj fBig hopEq hasEq hntn hneOfNat hfU hfWO hfLBw hfErr hfObj hfBig hgen
      subst wop; subst as
      have hLowerWord : ∀ {vm' : BVarMap} {s1 : BState} {res' : Lower.Expr} {locals' : Environment F Nat} {h1 : Heap F},
          AllLocalLt s1.base.nextLocal (vm'.map fun p => p.2.1) →
          (∀ a ∈ as0, isBigVarArgPub vm' a = false ∧ isObjArgPub vm' a = false) →
          (∀ y ny, vm'.lookup y = some (ny, .base .w32) → w = .w32 ∨ vm.lookup y = some (ny, .base .w32)) →
          (match fWO w wop0 with
           | some outR => do
             let e ← fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word w wop0) as0 outR)
             coerceBigE cx (.base outR) target e
           | none =>
             match target with
             | .base tr => fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word w wop0) as0 tr)
             | .bigNat => fErr (throw "bool word prim targeting bigNat")) s1 = .ok (res', st') →
          BEnvRel P cert plan fast h1 vm' ρ locals' →
          Heap.Extends h h1 →
          EvalExprN world dDepth [] locals' (qualifyExprF F res') h1 r h' →
          ∃ v, Fir.evalRhs P ρ (.prim (.word w wop0) as0) = .ok v ∧
            BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
        intro vm' s1 res' locals' h1 hloc1 hclean hw32' hlw henv1 ext0 ev1
        rw [hfWO] at hlw
        by_cases hdec : wop0 = .decEq ∨ wop0 = .decLt ∨ wop0 = .decLe
        · rcases hdec with rfl | rfl | rfl <;>
            (cases target with
             | bigNat => exact False.elim (bLift_throw_false hlw (fun _ _ => hfErr _ _))
             | base tr =>
               dsimp only at hlw
               obtain ⟨_, hte, _⟩ := liftBase_inv_w hlw (fun _ _ => hfLBw _ _)
               cases w with
               | w8 | w16 | w32 =>
                 unfold TypedLower.tPrimE at hte; dsimp only at hte
                 exact False.elim (tLift_err_false (st := s1.base) hte (fun _ _ => rfl))
               | w64 =>
                 unfold TypedLower.tPrimE at hte; obtain ⟨_, s0, _, hte⟩ := tBind_step_inv hte
                 dsimp only at hte; exact False.elim (tLift_err_false (st := s0) hte (fun _ _ => rfl)))
        · have hndec : wop0 ≠ .decEq ∧ wop0 ≠ .decLt ∧ wop0 ≠ .decLe :=
            ⟨fun h => hdec (Or.inl h), fun h => hdec (Or.inr (Or.inl h)), fun h => hdec (Or.inr (Or.inr h))⟩
          rw [wordOutRep_eq_some_w w wop0 hndec hntn] at hlw
          obtain ⟨e0, s2, he0, hco⟩ := bBind_inv hlw
          obtain ⟨sb2, hte, rfl⟩ := liftBase_inv_w he0 (fun _ _ => hfLBw _ _)
          have hleCo := (coerceBigE_spec hco).1
          have hcoU32 : (BigRep.base (wordOutRepW w wop0) = .base .w32 ∨ target = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
            rintro (h1' | h2')
            · apply hu32Tier; right; right; refine ⟨w, wop0, rfl, Or.inr ?_⟩
              have hrw : wordOutRepW w wop0 = .w32 := BigRep.base.inj h1'
              cases wop0 with
              | convert w' => cases w' <;> simp [wordOutRepW, wordRepOfW, IxCC.Src.WordOp.resultWidth] at hrw ⊢
              | decEq | decLt | decLe | toNat => exact False.elim (by first | exact hndec.1 rfl | exact hndec.2.1 rfl | exact hndec.2.2 rfl | exact hntn rfl)
              | _ => cases w <;> simp [wordOutRepW, wordRepOfW, IxCC.Src.WordOp.resultWidth] at hrw ⊢
            · exact hu32Tier (Or.inr (Or.inl h2'))
          have hprimU32 : (w = .w32 ∨ wop0.resultWidth w = .w32 ∨
              ∃ a ∈ as0, ∃ x nx, a = .var x ∧ vm'.lookup x = some (nx, .base .w32)) →
              lp.tier = .u32 ∨ lp.tier = .u64 := by
            rintro (h1' | h2' | ⟨a, ha, x, nx, rfl, hlu⟩)
            · exact hu32Tier (Or.inr (Or.inr ⟨w, wop0, rfl, Or.inl h1'⟩))
            · exact hu32Tier (Or.inr (Or.inr ⟨w, wop0, rfl, Or.inr h2'⟩))
            · rcases hw32' x nx hlu with hw32 | hlu0
              · exact hu32Tier (Or.inr (Or.inr ⟨w, wop0, rfl, Or.inl hw32⟩))
              · exact hu32Tier (Or.inl ⟨.var x, ha, x, nx, rfl, hlu0⟩)
          obtain ⟨v, hRhs, hbtvr, ext1⟩ := eval_coerceBigE_word fc ww ps hbw hwf hcoU32 hco hdem hfl ev1
            (Q := fun v => Fir.evalRhs P ρ (.prim (.word w wop0) as0) = .ok v)
            (fun w0 hm ev0 => eval_tPrimE_word_base fc ww ps hntn
              (fun a ha => (hclean a ha).1) (fun a ha => (hclean a ha).2) hprimU32 hloc1
              (hWordArgsOk w wop0 rfl) hte (hleCo.base.demand.trans hdem) henv1 ev0)
            hTarget
          exact ⟨v, hRhs, hbtvr, ext0.trans ext1⟩
      by_cases hany : as0.any (fun a => fObj vm a || fBig vm a) = true
      · dsimp only at hgen; simp only [hany, ↓reduceIte] at hgen
        rw [hfU] at hgen
        have hkLe : ∀ vm' as' s0 s1 e,
            (match fWO w wop0 with
             | some outR => do
               let e0 ← fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word w wop0) as' outR)
               coerceBigE cx (.base outR) target e0
             | none =>
               match target with
               | .base tr => fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word w wop0) as' tr)
               | .bigNat => fErr (throw "bool word prim targeting bigNat")) s0 = .ok (e, s1) →
            BStateLe s0 s1 := by
          intro vm' as' s0 s1 e hk
          cases hwo : fWO w wop0 with
          | some outR =>
            simp only [hwo] at hk
            obtain ⟨e0, sm, h1, h2⟩ := bBind_inv hk
            obtain ⟨_, hte, rfl⟩ := liftBase_inv_w h1 (fun _ _ => hfLBw _ _)
            exact (⟨(TypedBackward.tPrimE_spec hte).1, BFlagsLe.withBase s0 _⟩ : BStateLe s0 _).trans ((coerceBigE_spec h2).1)
          | none =>
            simp only [hwo] at hk
            cases target with
            | bigNat => simp [hfErr, throw, throwThe, MonadExceptOf.throw] at hk
            | base tr =>
              obtain ⟨_, hte, rfl⟩ := liftBase_inv_w hk (fun _ _ => hfLBw _ _)
              exact ⟨(TypedBackward.tPrimE_spec hte).1, BFlagsLe.withBase s0 _⟩
        obtain ⟨vm', st1, res', locals', h1, hlw, _, hloc1, hclean, hw32', henv1, ext1, ev1⟩ :=
          eval_withUnboxedWordArgsPub_word fc ww ps hbw hwf hkLe
            (fun hw32 => hu32Tier (Or.inr (Or.inr ⟨w, wop0, rfl, Or.inl hw32⟩)))
            (fun a ha n hn => hWordArgsOk w wop0 rfl hneOfNat a ha n hn)
            hlocVm hgen hdem hfl henv ev
        exact hLowerWord hloc1 hclean hw32' hlw henv1 ext1 ev1
      · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hgen
        have hall := List.any_eq_false.mp (Bool.eq_false_iff.mpr hany)
        exact hLowerWord hlocVm
          (fun a ha => by
            have h1 := hall a ha; rw [hfObj, hfBig] at h1; simp only [Bool.or_eq_true, not_or] at h1
            exact ⟨isBigVarArgPub_of_isBigArgPub (Bool.eq_false_iff.mpr h1.2), Bool.eq_false_iff.mpr h1.1⟩)
          (fun _ _ h => Or.inr h) hgen henv (Heap.Extends.refl _) ev
    have hPrimErr2 : ∀ {wop0 : IxCC.Src.WordOp} (vm' : BVarMap) (as' : List Arg) (tr : Rep)
        (s0 : TState) (r0 : Lower.Expr) (s1 : TState),
        (wop0 = .ofNat ∨ wop0 = .toNat) → 2 ≤ as'.length →
        TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word w wop0) as' tr s0 ≠ .ok (r0, s1) := by
      intro wop0 vm' as' tr s0 r0 s1 hwop0 hlen' ht
      rcases as' with _ | ⟨x0, _ | ⟨x1, tl'⟩⟩
      · simp at hlen'
      · simp at hlen'
      · rcases hwop0 with rfl | rfl <;>
          (cases w with
           | w8 | w16 | w32 =>
             unfold TypedLower.tPrimE at ht; dsimp only at ht
             exact tLift_err_false (st := s0) ht (fun _ _ => rfl)
           | w64 =>
             unfold TypedLower.tPrimE at ht; obtain ⟨_, s0', _, ht⟩ := tBind_step_inv ht
             dsimp only at ht; exact tLift_err_false (st := s0') ht (fun _ _ => rfl))
    have hUnboxErr2 : ∀ {as0 : List Arg}
        {fUnbox : BigCx → BVarMap → IxCC.Src.Width → List Arg →
          (BVarMap → List Arg → BLowerM Lower.Expr) → BLowerM Lower.Expr}
        {k : BVarMap → List Arg → BLowerM Lower.Expr},
        fUnbox cx vm w as0 k st = .ok (res, st') →
        (∀ cx' vm' w' as' k', fUnbox cx' vm' w' as' k' = withUnboxedWordArgsPub cx' vm' w' as' k') →
        2 ≤ as0.length →
        (∀ vm' as' s0, 2 ≤ as'.length → ∀ r0 s1, k vm' as' s0 ≠ .ok (r0, s1)) → False := by
      intro as0 fUnbox k h0 hfU hlen hkErr
      rw [hfU] at h0
      exact withUnboxedWordArgsPub_go_err_false hkErr as0 [] vm st st' res (by simpa using hlen) h0
    split at hprim
    · rename_i n
      cases w with
      | w8 =>
        obtain ⟨⟨raw, outR⟩, s1, h1, hco⟩ := bBind_inv hprim
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
        refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by intro h; cases h)) hco hdem hfl ev
          (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [.lit (.nat n)]) = .ok v)
          (fun w0 hm ev0 => by
            simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
            exact ⟨.lit (.nat (n % 256)),
              by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
                evalRhs_word1_w (P := P) (w := .w8) (wop := .ofNat) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl),
              .w8 (Nat.mod_lt n (by decide)), Heap.Extends.refl _⟩) hTarget
      | w16 =>
        obtain ⟨⟨raw, outR⟩, s1, h1, hco⟩ := bBind_inv hprim
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
        refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by intro h; cases h)) hco hdem hfl ev
          (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w16 .ofNat) [.lit (.nat n)]) = .ok v)
          (fun w0 hm ev0 => by
            simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
            exact ⟨.lit (.nat (n % 65536)),
              by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
                evalRhs_word1_w (P := P) (w := .w16) (wop := .ofNat) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl),
              .w16 (Nat.mod_lt n (by decide)), Heap.Extends.refl _⟩) hTarget
      | w32 =>
        obtain ⟨⟨raw, outR⟩, s1, h1, hco⟩ := bBind_inv hprim
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
        have hu32 := hu32Tier (Or.inr (Or.inr ⟨.w32, .ofNat, rfl, Or.inl rfl⟩))
        refine eval_coerceBigE_word fc ww ps hbw hwf (fun _ => hu32) hco hdem hfl ev
          (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w32 .ofNat) [.lit (.nat n)]) = .ok v)
          (fun w0 hm ev0 => by
            obtain ⟨hw, rfl⟩ := TypedBackward.WordSupport.eval_u32LitExpr fc (ww.u32Lib hu32) ev0
            exact ⟨.lit (.nat (n % U32.base)),
              by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
                evalRhs_word1_w (P := P) (w := .w32) (wop := .ofNat) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl),
              .w32 hw, Heap.Extends.refl _⟩) hTarget
      | w64 =>
        obtain ⟨_, s0, hm0, hprim⟩ := bBind_inv hprim
        obtain ⟨⟨raw, outR⟩, s1, h1, hco⟩ := bBind_inv hprim
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
        have hleCo := (coerceBigE_spec hco).1
        have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps
          (hdem.needU64Bitwise (hleCo.base.demand.needU64Bitwise (by
            have hEq := (Prod.mk.inj (Except.ok.inj hm0)).2; rw [← hEq])))
        refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by intro h; cases h)) hco hdem hfl ev
          (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w64 .ofNat) [.lit (.nat n)]) = .ok v)
          (fun w0 hm ev0 => by
            obtain ⟨hw, rfl⟩ := TypedBackward.WordSupport.eval_u64LitExpr fc (ww.u64Extra hu64) ev0
            exact ⟨.lit (.nat (n % U64.base)),
              by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
                evalRhs_word1_w (P := P) (w := .w64) (wop := .ofNat) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl),
              .w64 hw, Heap.Extends.refl _⟩) hTarget
    · rename_i a _
      have hMemA : a ∈ [a] := List.mem_cons_self
      split at hprim
      · -- `isBigArg vm a`
        obtain ⟨_, s1, _, hprim⟩ := bBind_inv hprim
        obtain ⟨xa, s2, hxa, hco⟩ := bBind_inv hprim
        have hleCo := (coerceBigE_spec hco).1
        have hcoU32 : (BigRep.base (wordRepOfW w) = .base .w32 ∨ target = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
          rintro (h1 | h2)
          · exact hu32Tier (Or.inr (Or.inr ⟨w, .ofNat, rfl, Or.inl (by cases w <;> simp [wordRepOfW] at h1 ⊢)⟩))
          · exact hu32Tier (Or.inr (Or.inl h2))
        cases w with
        | w8 =>
          refine eval_coerceBigE_word fc ww ps hbw hwf hcoU32 hco hdem hfl ev
            (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [a]) = .ok v) (fun w0 hm evC => ?_) hTarget
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "KernelPrim::klimbs_low_u8" = "KernelPrim::klimbs_low_u8" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
          obtain ⟨_, vp, hm1, _, evA, hcal⟩ := evalExprN_call1_inv evC
          obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hMemA (by decide))
            hxa (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evA (fun _ _ => trivial)
          obtain ⟨n1, rfl, hp1⟩ := BTVR_bigNat_inv hb1
          obtain ⟨rfl, rfl⟩ := kp.klimbs_low_u8 n1 vp hm1 w0 hm hp1 hcal.toEvalFn
          exact ⟨.lit (.nat (n1 % 256)),
            by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word1_w (P := P) (w := .w8) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
            .w8 (Nat.mod_lt n1 (by decide)), ext1⟩
        | w16 =>
          refine eval_coerceBigE_word fc ww ps hbw hwf hcoU32 hco hdem hfl ev
            (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w16 .ofNat) [a]) = .ok v) (fun w0 hm evC => ?_) hTarget
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "KernelPrim::klimbs_low_u16" = "KernelPrim::klimbs_low_u16" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
          obtain ⟨_, vp, hm1, _, evA, hcal⟩ := evalExprN_call1_inv evC
          obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hMemA (by decide))
            hxa (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evA (fun _ _ => trivial)
          obtain ⟨n1, rfl, hp1⟩ := BTVR_bigNat_inv hb1
          obtain ⟨rfl, rfl⟩ := kp.klimbs_low_u16 n1 vp hm1 w0 hm hp1 hcal.toEvalFn
          exact ⟨.lit (.nat (n1 % 65536)),
            by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word1_w (P := P) (w := .w16) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
            .w16 (Nat.mod_lt n1 (by decide)), ext1⟩
        | w32 =>
          refine eval_coerceBigE_word fc ww ps hbw hwf hcoU32 hco hdem hfl ev
            (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w32 .ofNat) [a]) = .ok v) (fun w0 hm evC => ?_) hTarget
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "KernelPrim::klimbs_low_u32" = "KernelPrim::klimbs_low_u32" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
          obtain ⟨_, vp, hm1, _, evA, hcal⟩ := evalExprN_call1_inv evC
          obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hMemA (by decide))
            hxa (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evA (fun _ _ => trivial)
          obtain ⟨n1, rfl, hp1⟩ := BTVR_bigNat_inv hb1
          obtain ⟨rfl, hw⟩ := kp.klimbs_low_u32 n1 vp hm1 w0 hm hp1 hcal.toEvalFn
          exact ⟨.lit (.nat (n1 % U32.base)),
            by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
              evalRhs_word1_w (P := P) (w := .w32) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
            .w32 hw, ext1⟩
        | w64 =>
          refine eval_coerceBigE_word fc ww ps hbw hwf hcoU32 hco hdem hfl ev
            (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w64 .ofNat) [a]) = .ok v) (fun w0 hm evC => ?_) hTarget
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "KernelPrim::klimbs_low_u64" = "KernelPrim::klimbs_low_u64" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
          obtain ⟨_, vp, hm1, _, evA, hcal⟩ := evalExprN_call1_inv evC
          obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hMemA (by decide))
            hxa (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evA (fun _ _ => trivial)
          obtain ⟨n1, rfl, hp1⟩ := BTVR_bigNat_inv hb1
          obtain ⟨rfl, hw⟩ := kp.klimbs_low_u64 n1 vp hm1 w0 hm hp1 hcal.toEvalFn
          exact ⟨.lit (.nat (n1 % U64.base)),
            by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
              evalRhs_word1_w (P := P) (w := .w64) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
            .w64 hw, ext1⟩
      · rename_i hNotBigA
        split at hprim
        · -- `isW64Arg vm a`
          rename_i hIsW64
          have hW64Inv : ∀ {f : BVarMap → Arg → Bool}, f vm a = true →
              (∀ vm' a', f vm' a' = match a' with
                | .var x => match vm'.lookup x with | some (_, .base .w64) => true | _ => false
                | _ => false) →
              ∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w64) := by
            intro f hf hdef; rw [hdef] at hf
            cases a with
            | lit _ | erased => cases hf
            | var x =>
              cases hlu : vm.lookup x with
              | none => simp [hlu] at hf
              | some nr =>
                rcases nr with ⟨nx, rx⟩
                cases rx with
                | bigNat => simp [hlu] at hf
                | base rb => cases rb <;> simp [hlu] at hf; exact ⟨x, nx, rfl, hlu⟩
          obtain ⟨x, nx, rfl, hlu⟩ := hW64Inv hIsW64 (fun _ _ => rfl)
          obtain ⟨_, s1, hm1, hprim1⟩ := bBind_inv hprim
          obtain ⟨xa, s2, hxa, hprim2⟩ := bBind_inv hprim1
          obtain ⟨rfl, rfl⟩ := tArgBigE_w64_var_inv_w hlu hxa
          have hs2U64 : s2.base.demand.needU64Bitwise = true := by
            have hEq := (Prod.mk.inj (Except.ok.inj hm1)).2; rw [← hEq]
          have hEvalX64 : ∀ {loc0 : Environment F Nat} {h0 hm : Heap F} {wa : SourceValue F},
              BEnvRel P cert plan fast h0 vm ρ loc0 →
              EvalExprN world dDepth [] loc0 (qualifyExprF F (vE nx)) h0 wa hm →
              ∃ b0 b1 b2 b3 b4 b5 b6 b7, b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
                b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧
                ρ.get? x = some (.lit (.nat (U64.pack b0 b1 b2 b3 b4 b5 b6 b7))) ∧
                wa = .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
                  .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)] ∧ hm = h0 := by
            intro loc0 h0 hm wa henv0 evX
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evX
            obtain ⟨hlocNx, rfl⟩ := evalExprN_var_inv evX
            obtain ⟨v, hρ, hbt⟩ := henv0.rel x nx (.base .w64) wa hlu hlocNx
            obtain ⟨n, hwu, rfl⟩ := BTVR_w64_inv hbt
            obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hwu
            exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hρ, rfl, rfl⟩
          cases w with
          | w8 =>
            obtain ⟨⟨raw, outR⟩, s3, hraw, hco⟩ := bBind_inv hprim2
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
            have hleCo := (coerceBigE_spec hco).1
            have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps (hdem.needU64Bitwise (hleCo.base.demand.needU64Bitwise hs2U64))
            refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by intro h; cases h)) hco hdem hfl ev
              (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [.var x]) = .ok v) (fun w0 hm ev0 => ?_) hTarget
            simp only [callE, qualifyExprF, qualifyExpr,
              show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
            obtain ⟨_, vi, _, _, evI, calTF⟩ := evalExprN_call1_inv ev0
            obtain ⟨vs, evX, hg⟩ := evalExprN_index_w evI
            obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hρ, hvsEq, rfl⟩ := hEvalX64 henv evX
            have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg
            obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_to_field _ _ _ _ calTF.toEvalFn
            have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 256 = b0 := by unfold U64.pack; omega
            exact ⟨.lit (.nat b0),
              by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hmod] using
                evalRhs_word1_w (P := P) (w := .w8) (wop := .ofNat) (a := .var x) hρ rfl rfl (Or.inl rfl),
              .w8 hb0, Heap.Extends.refl _⟩
          | w16 =>
            obtain ⟨tmp, s2', htmp, hprim3⟩ := bBind_inv hprim2
            obtain ⟨⟨raw, outR⟩, s3, hraw, hco⟩ := bBind_inv hprim3
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
            have hleCo := (coerceBigE_spec hco).1
            have hs2'Dem : s2'.base.demand = s2.base.demand := by
              have hEq := (Prod.mk.inj (Except.ok.inj htmp)).2; rw [← hEq]
            have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps
              (hdem.needU64Bitwise (hleCo.base.demand.needU64Bitwise (by rw [hs2'Dem]; exact hs2U64)))
            refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by intro h; cases h)) hco hdem hfl ev
              (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w16 .ofNat) [.var x]) = .ok v) (fun w0 hm ev0 => ?_) hTarget
            simp only [letE, addE, mulE, litE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
            obtain ⟨wa, _, evX, evAdd⟩ := evalExprN_let_bind_inv ev0
            obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hρ, rfl, rfl⟩ :=
              hEvalX64 henv (by simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evX)
            obtain ⟨vlo, vhi, _, evLo, evHi, hadd⟩ := evalExprN_binary_inv evAdd
            obtain ⟨_, vi0, _, _, evI0, cal0⟩ := evalExprN_call1_inv evLo
            obtain ⟨vs0, evV0, hg0⟩ := evalExprN_index_w evI0
            obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evV0
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl0
            have hvs0 := Aiur.Value.tuple.inj hl0.2; subst hvs0; simp at hg0; subst hg0
            obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_to_field _ _ _ _ cal0.toEvalFn
            obtain ⟨v256, v1, _, ev256, ev1, hmul⟩ := evalExprN_binary_inv evHi
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
            obtain ⟨_, vi1, _, _, evI1, cal1⟩ := evalExprN_call1_inv ev1
            obtain ⟨vs1, evV1, hg1⟩ := evalExprN_index_w evI1
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
            have hvs1 := Aiur.Value.tuple.inj hl1.2; subst hvs1; simp at hg1; subst hg1
            obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_to_field _ _ _ _ cal1.toEvalFn
            simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
            simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
            have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 65536 = b0 + 256 * b1 := by unfold U64.pack; omega
            have hlt16 : b0 + 256 * b1 < 65536 := by omega
            exact ⟨.lit (.nat (b0 + 256 * b1)),
              by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hmod] using
                evalRhs_word1_w (P := P) (w := .w16) (wop := .ofNat) (a := .var x) hρ rfl rfl (Or.inl rfl),
              by rw [show (b0 : F) + ((256 : Nat) : F) * (b1 : F) = ((b0 + 256 * b1 : Nat) : F) by simp [Nat.cast_add, Nat.cast_mul]]; exact .w16 hlt16,
              Heap.Extends.refl _⟩
          | w32 =>
            obtain ⟨tmp, s2', htmp, hprim3⟩ := bBind_inv hprim2
            obtain ⟨⟨raw, outR⟩, s3, hraw, hco⟩ := bBind_inv hprim3
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
            have hleCo := (coerceBigE_spec hco).1
            have hs2'Dem : s2'.base.demand = s2.base.demand := by
              have hEq := (Prod.mk.inj (Except.ok.inj htmp)).2; rw [← hEq]
            have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps
              (hdem.needU64Bitwise (hleCo.base.demand.needU64Bitwise (by rw [hs2'Dem]; exact hs2U64)))
            refine eval_coerceBigE_word fc ww ps hbw hwf (fun _ => Or.inr hu64) hco hdem hfl ev
              (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w32 .ofNat) [.var x]) = .ok v) (fun w0 hm ev0 => ?_) hTarget
            simp only [letE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev0
            obtain ⟨wa, _, evX, evB⟩ := evalExprN_let_bind_inv ev0
            obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hρ, rfl, rfl⟩ :=
              hEvalX64 henv (by simpa [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evX)
            obtain ⟨_, varr, _, _, evArr, cal⟩ := evalExprN_call1_inv evB
            obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_w evArr
            have hIdx : ∀ {i : Nat} {vi : SourceValue F} {ha hb : Heap F},
                EvalExprN world dDepth [] ((tmp, .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
                  .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)]) :: locals)
                  (.index (.var tmp) i) ha vi hb →
                (([Aiur.Value.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
                  .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)] : List (SourceValue F)))[i]? = some vi ∧ hb = ha := by
              intro i vi ha hb evI
              obtain ⟨vs, evV, hg⟩ := evalExprN_index_w evI
              obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evV
              simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hloc
              have hvs := Aiur.Value.tuple.inj hloc.2; subst hvs; exact ⟨hg, rfl⟩
            obtain ⟨h0', rfl⟩ := hIdx e0; simp at h0'; subst h0'
            obtain ⟨h1', rfl⟩ := hIdx e1; simp at h1'; subst h1'
            obtain ⟨h2', rfl⟩ := hIdx e2; simp at h2'; subst h2'
            obtain ⟨h3', rfl⟩ := hIdx e3; simp at h3'; subst h3'
            have hloW : isU32Word (U32.pack b0 b1 b2 b3)
                (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
              ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
            obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).from_bytes _ _ _ _ _ hloW cal.toEvalFn
            have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 4294967296 = U32.pack b0 b1 b2 b3 := by
              unfold U64.pack U32.pack; omega
            exact ⟨.lit (.nat (U32.pack b0 b1 b2 b3)),
              by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hmod] using
                evalRhs_word1_w (P := P) (w := .w32) (wop := .ofNat) (a := .var x) hρ rfl rfl (Or.inl rfl),
              .w32 hloW, Heap.Extends.refl _⟩
          | w64 =>
            obtain ⟨⟨raw, outR⟩, s3, hraw, hco⟩ := bBind_inv hprim2
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
            refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by intro h; cases h)) hco hdem hfl ev
              (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w64 .ofNat) [.var x]) = .ok v) (fun w0 hm evX => ?_) hTarget
            obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hρ, rfl, rfl⟩ := hEvalX64 henv evX
            have hnaLt := U64.pack_lt hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
            have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 18446744073709551616 = U64.pack b0 b1 b2 b3 b4 b5 b6 b7 :=
              Nat.mod_eq_of_lt (by simpa [U64.base] using hnaLt)
            exact ⟨.lit (.nat (U64.pack b0 b1 b2 b3 b4 b5 b6 b7)),
              by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hmod] using
                evalRhs_word1_w (P := P) (w := .w64) (wop := .ofNat) (a := .var x) hρ rfl rfl (Or.inl rfl),
              .w64 ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩,
              Heap.Extends.refl _⟩
        · rename_i hNotW64
          split at hprim
          · -- `isObjArg vm a`
            obtain ⟨_, s1, hm1, hprim⟩ := bBind_inv hprim
            obtain ⟨_, s2, hm2, hprim⟩ := bBind_inv hprim
            obtain ⟨xa, s3, hxa, hprim⟩ := bBind_inv hprim
            cases w with
            | w8 =>
              obtain ⟨_, s3', hm3, hprim⟩ := bBind_inv hprim
              obtain ⟨⟨fnName, outR⟩, s4, hfn, hco⟩ := bBind_inv hprim
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hfn)
              have hleCo := (coerceBigE_spec hco).1
              have hs3'Eq := hMarkStEq hm3 (fun _ _ => rfl)
              have hnd := hfl.needObjLowU8 (hleCo.flags.needObjLowU8 (by rw [hs3'Eq]))
              refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by intro h; cases h)) hco hdem hfl ev
                (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [a]) = .ok v) (fun w0 hm evC => ?_) hTarget
              simp only [callE, qualifyExprF, qualifyExpr,
                show qualifyName "obj_low_u8" = qualified "obj_low_u8" from rfl,
                Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
              obtain ⟨_, vo, hm1, _, evA, hcal⟩ := evalExprN_call1_inv evC
              obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hMemA (by decide))
                hxa (by rw [hs3'Eq] at hleCo; exact hleCo.base.demand.trans hdem)
                ((by rw [hs3'Eq]; constructor <;> first | exact id | (intro _; rfl) : BFlagsLe s3 s3').trans (hleCo.flags.trans hfl)) henv evA (fun _ _ => Or.inl rfl)
              obtain ⟨n1, rfl, rfl, rfl⟩ := eval_objLowU8 fc kp (ps.hasObjLowU8 ww.lw hnd) (BTVR_obj_inv hb1) hcal.toEvalFn
              exact ⟨.lit (.nat (n1 % 256)),
                by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
                  evalRhs_word1_w (P := P) (w := .w8) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
                .w8 (Nat.mod_lt n1 (by decide)), ext1⟩
            | w16 =>
              obtain ⟨_, s3', hm3, hprim⟩ := bBind_inv hprim
              obtain ⟨⟨fnName, outR⟩, s4, hfn, hco⟩ := bBind_inv hprim
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hfn)
              have hleCo := (coerceBigE_spec hco).1
              have hs3'Eq := hMarkStEq hm3 (fun _ _ => rfl)
              have hnd := hfl.needObjLowU16 (hleCo.flags.needObjLowU16 (by rw [hs3'Eq]))
              refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by intro h; cases h)) hco hdem hfl ev
                (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w16 .ofNat) [a]) = .ok v) (fun w0 hm evC => ?_) hTarget
              simp only [callE, qualifyExprF, qualifyExpr,
                show qualifyName "obj_low_u16" = qualified "obj_low_u16" from rfl,
                Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
              obtain ⟨_, vo, hm1, _, evA, hcal⟩ := evalExprN_call1_inv evC
              obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hMemA (by decide))
                hxa (by rw [hs3'Eq] at hleCo; exact hleCo.base.demand.trans hdem)
                ((by rw [hs3'Eq]; constructor <;> first | exact id | (intro _; rfl) : BFlagsLe s3 s3').trans (hleCo.flags.trans hfl)) henv evA (fun _ _ => Or.inl rfl)
              obtain ⟨n1, rfl, rfl, rfl⟩ := eval_objLowU16 fc kp (ps.hasObjLowU16 ww.lw hnd) (BTVR_obj_inv hb1) hcal.toEvalFn
              exact ⟨.lit (.nat (n1 % 65536)),
                by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
                  evalRhs_word1_w (P := P) (w := .w16) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
                .w16 (Nat.mod_lt n1 (by decide)), ext1⟩
            | w32 =>
              obtain ⟨_, s3', hm3d, hprim⟩ := bBind_inv hprim
              obtain ⟨_, s3'', hm3s, hprim⟩ := bBind_inv hprim
              obtain ⟨⟨fnName, outR⟩, s4, hfn, hco⟩ := bBind_inv hprim
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hfn)
              have hleCo := (coerceBigE_spec hco).1
              have hs3'Eq : s3' = { s3 with base := { s3.base with demand := { s3.base.demand with needU32OfField := true } } } :=
                (Prod.mk.inj (Except.ok.inj hm3d)).2.symm
              have hs3''Eq := hMarkStEq hm3s (fun _ _ => rfl)
              have hu32 := hu32Tier (Or.inr (Or.inr ⟨.w32, .ofNat, rfl, Or.inl rfl⟩))
              have hnd := hfl.needObjLowU32 (hleCo.flags.needObjLowU32 (by rw [hs3''Eq]))
              have hu32Of := hdem.needU32OfField (hleCo.base.demand.needU32OfField (by rw [hs3''Eq, hs3'Eq]))
              refine eval_coerceBigE_word fc ww ps hbw hwf (fun _ => hu32) hco hdem hfl ev
                (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w32 .ofNat) [a]) = .ok v) (fun w0 hm evC => ?_) hTarget
              simp only [callE, qualifyExprF, qualifyExpr,
                show qualifyName "obj_low_u32" = qualified "obj_low_u32" from rfl,
                Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
              obtain ⟨_, vo, hm1, _, evA, hcal⟩ := evalExprN_call1_inv evC
              have hdem3 : DemandLe s3.base.demand lp.demand :=
                ((by rw [hs3''Eq, hs3'Eq]; constructor <;> first | exact id | (intro _; rfl) : DemandLe s3.base.demand s3''.base.demand).trans hleCo.base.demand).trans hdem
              have hfl3 : BFlagsLe s3 ps.stFinal :=
                ((by rw [hs3''Eq, hs3'Eq]; constructor <;> first | exact id | (intro _; rfl) : BFlagsLe s3 s3'').trans hleCo.flags).trans hfl
              obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hMemA (by decide))
                hxa hdem3 hfl3 henv evA (fun _ _ => Or.inl rfl)
              obtain ⟨n1, rfl, rfl, hb32⟩ := eval_objLowU32_btvr fc
                (TypedBackward.WordSupport.u32Contracts_of_lib (ww.u32Lib hu32)) kp
                (hasU32OfField_big ww.lw ps hu32Of) (hasObjLowU32_big ww.lw ps hnd) hb1 hcal.toEvalFn
              exact ⟨.lit (.nat (n1 % U32.base)),
                by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
                  evalRhs_word1_w (P := P) (w := .w32) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
                hb32, ext1⟩
            | w64 =>
              obtain ⟨_, s3', hm3, hprim⟩ := bBind_inv hprim
              obtain ⟨⟨fnName, outR⟩, s4, hfn, hco⟩ := bBind_inv hprim
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hfn)
              have hleCo := (coerceBigE_spec hco).1
              have hs3'Eq := hMarkStEq hm3 (fun _ _ => rfl)
              have hnd := hfl.needObjLowU64 (hleCo.flags.needObjLowU64 (by rw [hs3'Eq]))
              refine eval_coerceBigE_word fc ww ps hbw hwf (hu32Co (by intro h; cases h)) hco hdem hfl ev
                (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w64 .ofNat) [a]) = .ok v) (fun w0 hm evC => ?_) hTarget
              simp only [callE, qualifyExprF, qualifyExpr,
                show qualifyName "obj_low_u64" = qualified "obj_low_u64" from rfl,
                Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
              obtain ⟨_, vo, hm1, _, evA, hcal⟩ := evalExprN_call1_inv evC
              obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf (hu32Arg hMemA (by decide))
                hxa (by rw [hs3'Eq] at hleCo; exact hleCo.base.demand.trans hdem)
                ((by rw [hs3'Eq]; constructor <;> first | exact id | (intro _; rfl) : BFlagsLe s3 s3').trans (hleCo.flags.trans hfl)) henv evA (fun _ _ => Or.inl rfl)
              obtain ⟨n1, rfl, rfl, hb64⟩ := eval_objLowU64_btvr fc kp (hasObjLowU64_big ww.lw ps hnd) hb1 hcal.toEvalFn
              exact ⟨.lit (.nat (n1 % U64.base)),
                by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
                  evalRhs_word1_w (P := P) (w := .w64) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
                hb64, ext1⟩
          · rename_i hNotObjA
            -- Fallthrough to `TypedLower.tPrimE ... (.word w .ofNat) [a] (wordRepOf w)` + `coerceBigE`
            obtain ⟨e0, s1, h1, hco⟩ := bBind_inv hprim
            obtain ⟨sb1, hte, rfl⟩ := liftBase_inv_w h1 (fun _ _ => rfl)
            have hleCo := (coerceBigE_spec hco).1
            have hcoU32 : (BigRep.base (wordRepOfW w) = .base .w32 ∨ target = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
              rintro (h1' | h2')
              · exact hu32Tier (Or.inr (Or.inr ⟨w, .ofNat, rfl, Or.inl (by cases w <;> simp [wordRepOfW] at h1' ⊢)⟩))
              · exact hu32Tier (Or.inr (Or.inl h2'))
            have hprimU32 : (w = .w32 ∨ IxCC.Src.WordOp.resultWidth w .ofNat = .w32 ∨
                ∃ a0 ∈ [a], ∃ x nx, a0 = .var x ∧ vm.lookup x = some (nx, .base .w32)) →
                lp.tier = .u32 ∨ lp.tier = .u64 := by
              rintro (h1' | h2' | ⟨a0, ha0, h32⟩)
              · exact hu32Tier (Or.inr (Or.inr ⟨w, .ofNat, rfl, Or.inl h1'⟩))
              · exact hu32Tier (Or.inr (Or.inr ⟨w, .ofNat, rfl, Or.inr h2'⟩))
              · exact hu32Tier (Or.inl ⟨a0, ha0, h32⟩)
            have hwoEq : wordRepOfW w = wordOutRepW w .ofNat := rfl
            exact eval_coerceBigE_word fc ww ps hbw hwf hcoU32 hco hdem hfl ev
              (Q := fun v => Fir.evalRhs P ρ (.prim (.word w .ofNat) [a]) = .ok v)
              (fun w0 hm ev0 => eval_tPrimE_word_base fc ww ps (by decide)
                (fun a0 ha0 => by
                  have haEq : a0 = a := List.mem_singleton.mp ha0; subst haEq
                  exact isBigVarArgPub_of_isBigArgPub (Bool.eq_false_iff.mpr hNotBigA))
                (fun a0 ha0 => by
                  have haEq : a0 = a := List.mem_singleton.mp ha0; subst haEq
                  exact Bool.eq_false_iff.mpr hNotObjA)
                hprimU32 hlocVm (hWordArgsOk w .ofNat rfl) hte (hleCo.base.demand.trans hdem) henv ev0)
              hTarget
    · rename_i a
      obtain ⟨xa, s1, hxa, hco⟩ := bBind_inv hprim
      have hleCo := (coerceBigE_spec hco).1
      have hcoU32 : (BigRep.base (wordRepOfW w) = .base .w32 ∨ target = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
        rintro (h1 | h2)
        · exact hu32Tier (Or.inr (Or.inr ⟨w, .toNat, rfl, Or.inl (by cases w <;> simp [wordRepOfW] at h1 ⊢)⟩))
        · exact hu32Tier (Or.inr (Or.inl h2))
      have hargU32 : ((∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ w = .w32) →
          lp.tier = .u32 ∨ lp.tier = .u64 := by
        rintro (h1 | h2)
        · exact hu32Tier (Or.inl ⟨a, List.mem_cons_self, h1⟩)
        · exact hu32Tier (Or.inr (Or.inr ⟨w, .toNat, rfl, Or.inl h2⟩))
      have hrepEq : wordRepOfW w = wordRepPub w := by cases w <;> rfl
      refine eval_coerceBigE_word fc ww ps hbw hwf hcoU32 hco hdem hfl ev
        (Q := fun v => Fir.evalRhs P ρ (.prim (.word w .toNat) [a]) = .ok v)
        (fun w0 hm evA => ?_) hTarget
      obtain ⟨n, haEv, hb, ext1⟩ := eval_tArgBigE_to_word_w fc ww ps hbw hwf hargU32
        (by rw [← hrepEq]; exact hxa) (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evA
        (fun n hav => hWordArgsOk w .toNat rfl (by decide) a List.mem_cons_self n hav)
      have hnLt : n < w.size := hWordArgsOk w .toNat rfl (by decide) a List.mem_cons_self n haEv
      exact ⟨.lit (.nat n),
        by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
          evalRhs_word1_w (P := P) (w := w) (wop := .toNat) haEv rfl rfl (Or.inr hnLt),
        by rw [hrepEq]; exact hb, ext1⟩
    · rename_i hNotOfLit hNotOf1 hNotTo1
      by_cases hof : wop = .ofNat
      · subst hof
        rcases as with _ | ⟨a, _ | ⟨b, tl⟩⟩
        · simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte] at hprim
          obtain ⟨_, _, h1, _⟩ := bBind_inv hprim
          obtain ⟨_, ht, _⟩ := liftBase_inv_w h1 (fun _ _ => rfl)
          cases w with
          | w8 | w16 | w32 => unfold TypedLower.tPrimE at ht; dsimp only at ht; exact False.elim (tLift_err_false (st := st.base) ht (fun _ _ => rfl))
          | w64 => unfold TypedLower.tPrimE at ht; obtain ⟨_, s0, _, ht⟩ := tBind_step_inv ht; dsimp only at ht; exact False.elim (tLift_err_false (st := s0) ht (fun _ _ => rfl))
        · exact False.elim (hNotOf1 a rfl rfl)
        · split at hprim
          · exact False.elim (hUnboxErr2 hprim
              (withUnboxedWordArgs_poly _ fun _ _ w' _ _ => by cases w' <;> exact ⟨_, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
              (by simp only [List.length_cons]; omega) fun vm' as' s0 hlen' r0 s1 hk => by
                have h1 : (do let e ← liftBasePub (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word w .ofNat) as' (wordRepOfW w)); coerceBigE cx (.base (wordRepOfW w)) target e) s0 = .ok (r0, s1) := by
                  cases w <;> exact hk
                obtain ⟨e0, sm, hlb, _⟩ := bBind_inv h1
                obtain ⟨sb1, hte, _⟩ := liftBase_inv_w hlb (fun _ _ => rfl)
                exact hPrimErr2 vm' as' (wordRepOfW w) s0.base e0 sb1 (Or.inl rfl) hlen' hte)
          · have h1 : (do let e ← liftBasePub (TypedLower.tPrimE cx.base (bvmToTvmPub vm) (.word w .ofNat) (a :: b :: tl) (wordRepOfW w)); coerceBigE cx (.base (wordRepOfW w)) target e) st = .ok (res, st') := by
              cases w <;> exact hprim
            obtain ⟨e0, sm, hlb, _⟩ := bBind_inv h1
            obtain ⟨sb1, hte, _⟩ := liftBase_inv_w hlb (fun _ _ => rfl)
            exact False.elim (hPrimErr2 vm (a :: b :: tl) (wordRepOfW w) st.base e0 sb1 (Or.inl rfl) (by simp only [List.length_cons]; omega) hte)
      · by_cases hto : wop = .toNat
        · subst hto
          rcases as with _ | ⟨a, _ | ⟨b, tl⟩⟩
          · simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte] at hprim
            cases target with
            | bigNat => exact False.elim (bLift_throw_false (st := st) hprim (fun _ _ => rfl))
            | base tr =>
              obtain ⟨_, ht, _⟩ := liftBase_inv_w hprim (fun _ _ => rfl)
              cases w with
              | w8 | w16 | w32 => unfold TypedLower.tPrimE at ht; dsimp only at ht; exact False.elim (tLift_err_false (st := st.base) ht (fun _ _ => rfl))
              | w64 => unfold TypedLower.tPrimE at ht; obtain ⟨_, s0, _, ht⟩ := tBind_step_inv ht; dsimp only at ht; exact False.elim (tLift_err_false (st := s0) ht (fun _ _ => rfl))
          · exact False.elim (hNotTo1 a rfl rfl)
          · split at hprim
            · exact False.elim (hUnboxErr2 hprim
                (withUnboxedWordArgs_poly _ fun _ _ w' _ _ => by cases w' <;> exact ⟨_, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
                (by simp only [List.length_cons]; omega) fun vm' as' s0 hlen' r0 s1 hk => by
                  cases target with
                  | bigNat => cases w <;> (dsimp only at hk; exact bLift_throw_false (st := s0) hk (fun _ _ => rfl))
                  | base tr =>
                    cases w <;> (
                      dsimp only at hk
                      obtain ⟨sb1, hte, _⟩ := liftBase_inv_w hk (fun _ _ => rfl)
                      exact hPrimErr2 vm' as' tr s0.base r0 sb1 (Or.inr rfl) hlen' hte))
            · cases target with
              | bigNat => cases w <;> (dsimp only at hprim; exact False.elim (bLift_throw_false (st := st) hprim (fun _ _ => rfl)))
              | base tr =>
                have h1 : liftBasePub (TypedLower.tPrimE cx.base (bvmToTvmPub vm) (.word w .toNat) (a :: b :: tl) tr) st = .ok (res, st') := by
                  cases w <;> exact hprim
                obtain ⟨sb1, hte, _⟩ := liftBase_inv_w h1 (fun _ _ => rfl)
                exact False.elim (hPrimErr2 vm (a :: b :: tl) tr st.base res sb1 (Or.inr rfl) (by simp only [List.length_cons]; omega) hte)
        · exact hGenWord rfl rfl hto hof
            (withUnboxedWordArgs_poly _ fun _ _ w' _ _ => by cases w' <;> exact ⟨_, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
            (fun w' o' => by cases o' <;> cases w' <;> rfl)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hprim

/-! ### Section 6B Part 2: `eval_tRhsBigE_word_noncall` & `eval_tCaseBigE_word` -/

omit [Field F] [DecidableEq F] in
private theorem bTrapE_poly_isTrap_w {cx : BigCx}
    {fT : BigCx → BigRep → String → BLowerM Lower.Expr}
    {r0 : BigRep} {msg : String} {s0 s1 : BState} {e0 : Lower.Expr}
    (ht : fT cx r0 msg s0 = .ok (e0, s1))
    (hD : ∀ r' msg' s', ∃ fD : BigRep → BLowerM Lower.Expr,
      fT cx r' msg' s' = (do let dv ← fD r'; return seqE (.builtin (.assertEq (assertion msg')) [litE 0, litE 1]) dv) s' ∧
      BigNatLower.tCaseBigE cx "__t" (.base .irr) r' [] (some (litE 0)) s' =
        (do let dv ← fD r'; return seqE (.builtin (.assertEq (assertion "case on erased value")) [litE 0, litE 1]) dv) s') :
    TypedBackward.isTrapExpr e0 ∧ BStateLe s0 s1 := by
  obtain ⟨fD, h1, h2⟩ := hD r0 msg s0
  rw [h1] at ht
  obtain ⟨dv, sD, hdv, hret⟩ := bBind_inv ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
  refine ⟨⟨msg, dv, rfl⟩, ?_⟩
  have hc : BigNatLower.tCaseBigE cx "__t" (.base .irr) r0 [] (some (litE 0)) s0 =
      .ok (seqE (.builtin (.assertEq (assertion "case on erased value")) [litE 0, litE 1]) dv, sD) := by
    rw [h2]; simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hdv]
  exact (tCaseBigE_spec hc).1

omit [Field F] [DecidableEq F] in
private theorem tCaseBigE_irr_isTrap_w {cx : BigCx} {retR : BigRep} {s0 s1 : BState} {e0 : Lower.Expr}
    (ht : BigNatLower.tCaseBigE cx "__t" (.base .irr) retR [] (some (litE 0)) s0 = .ok (e0, s1)) :
    TypedBackward.isTrapExpr e0 := by
  have h2 : ∀ {fD : BigRep → BLowerM Lower.Expr},
      (do let dv ← fD retR; return seqE (.builtin (.assertEq (assertion "case on erased value")) [litE 0, litE 1]) dv) s0 = .ok (e0, s1) →
      TypedBackward.isTrapExpr e0 := by
    intro fD h3; obtain ⟨dv, _, _, hret⟩ := bBind_inv h3; obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hret); exact ⟨_, dv, rfl⟩
  exact h2 ht


omit [Field F] [DecidableEq F] in
private theorem shape_le_data_inv_w {σ : Shape} {d : Nat} (hle : σ.le (.data d) = true) :
    σ = .data d := by
  cases σ <;> simp [Shape.le] at hle; subst hle; rfl

omit [Field F] [DecidableEq F] in
private theorem shape_le_enum_inv_w {σ : Shape} {ind : IxCC.Src.CId} (hle : σ.le (.enum ind) = true) :
    σ = .enum ind := by
  cases σ <;> simp [Shape.le] at hle; subst hle; rfl


omit [Field F] [DecidableEq F] in
private theorem repOf_eq_enum_inv_w {P : Program} {cert : ShapeCert} {feat : Features}
    {σ : Shape} {ind : IxCC.Src.CId} (h : repOf P cert feat σ = .enum ind) :
    σ = .enum ind ∧ validEnum P cert ind = true := by
  cases σ with
  | «enum» ind' =>
    simp only [repOf] at h; split at h
    · cases h; exact ⟨rfl, ‹_›⟩
    · cases h
  | natLt _ =>
    simp only [repOf] at h; split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  | data _ => simp only [repOf] at h; split at h <;> cases h
  | word w => cases w <;> cases h
  | any | irr | nat | «fn» _ _ | inter _ _ | arr _ _ => cases h

omit [Field F] [DecidableEq F] in
private theorem rhsOk_ctor_data_inv_w {P : Program} {cert : ShapeCert} {fsh : FunShapes}
    {c : CtorInfo} {as : List Arg} {d : Nat}
    (h : Fir.Shape.RhsOk P cert fsh (.ctor c as) (.data d)) :
    ∃ D fl, cert.data? d = some D ∧ (c.key, fl) ∈ D.ctors ∧ Fir.Shape.ArgsOk fsh as fl := by
  generalize hr : Rhs.ctor c as = r at h
  generalize hτ : Shape.data d = τ at h
  induction h with
  | ctorData hD hmem hargs => cases hr; cases hτ; exact ⟨_, _, hD, hmem, hargs⟩
  | weaken _ hle ih => subst hτ; exact ih hr (shape_le_data_inv_w hle).symm
  | _ => cases hr <;> cases hτ

omit [Field F] [DecidableEq F] in
private theorem rhsOk_ctor_enum_inv_w {P : Program} {cert : ShapeCert} {fsh : FunShapes}
    {c : CtorInfo} {as : List Arg} {ind : IxCC.Src.CId}
    (h : Fir.Shape.RhsOk P cert fsh (.ctor c as) (.enum ind)) :
    ∃ ks, as = [] ∧ cert.enum? ind = some ks ∧ c.key ∈ ks := by
  generalize hr : Rhs.ctor c as = r at h
  generalize hτ : Shape.enum ind = τ at h
  induction h with
  | ctorEnum hE hmem => cases hr; cases hτ; exact ⟨_, rfl, hE, hmem⟩
  | weaken _ hle ih => subst hτ; exact ih hr (shape_le_enum_inv_w hle).symm
  | _ => cases hr <;> cases hτ

omit [Field F] [DecidableEq F] in
private theorem objCtorNames_idx_inj_w {P : Program} (hnd : (objCtorNames P).Nodup)
    {idx₁ idx₂ : Nat} {e₁ e₂ : Lam.CtorInfo} {k₁ k₂ : CtorKey}
    (h1 : P.ctors[idx₁]? = some e₁) (h2 : P.ctors[idx₂]? = some e₂)
    (hk1 : e₁.key = k₁) (hk2 : e₂.key = k₂)
    (hnm : ctorNameOf idx₁ k₁ = ctorNameOf idx₂ k₂) : idx₁ = idx₂ ∧ k₁ = k₂ := by
  have hi1 : idx₁ < P.ctors.length := (List.getElem?_eq_some_iff.mp h1).1
  have hi2 : idx₂ < P.ctors.length := (List.getElem?_eq_some_iff.mp h2).1
  have hlen : (objCtorNames P).length = P.ctors.length := by simp [objCtorNames]
  have he1 : (objCtorNames P)[idx₁]'(by omega) = ctorNameOf idx₁ k₁ := by
    have hg := (List.getElem?_eq_some_iff.mp h1).2; simp [objCtorNames, hg, hk1]
  have he2 : (objCtorNames P)[idx₂]'(by omega) = ctorNameOf idx₂ k₂ := by
    have hg := (List.getElem?_eq_some_iff.mp h2).2; simp [objCtorNames, hg, hk2]
  have hidx : idx₁ = idx₂ := (List.Nodup.getElem_inj_iff hnd).mp (by rw [he1, he2]; exact hnm)
  subst hidx; rw [h1, Option.some.injEq] at h2; subst h2; exact ⟨rfl, hk1.symm.trans hk2⟩

omit [Field F] [DecidableEq F] in
private theorem ctorEntry?_eq_of_nodup_w {P : Program} (hkeys : (P.ctors.map (·.key)).Nodup)
    {idx : Nat} {entry : Lam.CtorInfo} {k : CtorKey}
    (hget : P.ctors[idx]? = some entry) (hkey : entry.key = k) :
    ctorEntry? P k = some (idx, entry) := by
  rw [← hkey]; exact Lower.ctorEntry?_complete hkeys hget

omit [Field F] [DecidableEq F] in
private theorem matchListWith_attach_eq_w
    {f : Aiur.Generic.Pattern F → SourceValue F → Except EvalError (Option (Environment F Nat))}
    {ps : List (Aiur.Generic.Pattern F)} {vs : List (SourceValue F)} :
    matchListWith (fun (p : {x // x ∈ ps}) v => f p.1 v) ps.attach vs = matchListWith f ps vs := by
  induction ps generalizing vs with
  | nil => cases vs <;> rfl
  | cons p pt ih =>
    cases vs with
    | nil => rfl
    | cons v vt =>
      simp only [List.attach_cons, matchListWith, bind, Except.bind]
      cases f p v with
      | error _ => rfl
      | ok o => cases o with
        | none => rfl
        | some b =>
          have hmap : matchListWith (fun (x : {x // x ∈ p :: pt}) v0 => f x.1 v0)
              (List.map (fun x => ⟨x.1, List.mem_cons_of_mem p x.2⟩) pt.attach) vt =
              matchListWith (fun (x : {x // x ∈ pt}) v0 => f x.1 v0) pt.attach vt := by
            clear ih; generalize pt.attach = l
            induction l generalizing vt with
            | nil => cases vt <;> rfl
            | cons x xt ihl =>
              cases vt with
              | nil => rfl
              | cons v1 vt1 =>
                simp only [List.map_cons, matchListWith, bind, Except.bind]
                cases f x.1 v1 with
                | error _ => rfl
                | ok o1 => cases o1 with
                  | none => rfl
                  | some _ => dsimp only; rw [ihl]
          dsimp only; rw [hmap, ih]

omit [Field F] in
private theorem matchListWith_replicate_wildcard_w {world : World F} {h : Heap F} :
    ∀ (n : Nat) (ps : List (SourceValue F)),
      ps.length = n →
      matchListWith (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
        (List.replicate n .wildcard) ps = .ok (some [])
  | 0, [], _ => rfl
  | 0, _ :: _, hlen => by simp at hlen
  | _ + 1, [], hlen => by simp at hlen
  | n + 1, _ :: ps, hlen => by
    have hlen' : ps.length = n := by simpa using hlen
    simp only [List.replicate_succ, matchListWith, bind, Except.bind, pure, Except.pure]
    have hw : matchPatternWith world.constant world.constDepth [] h .wildcard ‹_› = .ok (some []) := by
      simp [matchPatternWith, pure, Except.pure]
    rw [hw, matchListWith_replicate_wildcard_w n ps hlen']; rfl

omit [Field F] in
private theorem matchListWith_proj_w {world : World F} {h : Heap F} (q : String) :
    ∀ (n off i : Nat) (vs : List (SourceValue F)) (bs : Environment F Nat),
      vs.length = n →
      matchListWith (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
        ((List.range n).map fun j =>
          if off + j = i then (Aiur.Generic.Pattern.bind q : Aiur.Generic.Pattern F) else .wildcard) vs =
        .ok (some bs) →
      (i < off ∨ off + n ≤ i → bs = []) ∧
      (off ≤ i → i < off + n → ∃ w, vs[i - off]? = some w ∧ bs = [(q, w)])
  | 0, _, _, [], bs, _, hm => by
    simp only [List.range_zero, List.map_nil, matchListWith, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at hm
    subst hm; exact ⟨fun _ => rfl, fun h1 h2 => by omega⟩
  | 0, _, _, _ :: _, _, hlen, _ => by simp at hlen
  | _ + 1, _, _, [], _, hlen, _ => by simp at hlen
  | n + 1, off, i, v :: vt, bs, hlen, hm => by
    have hlen' : vt.length = n := by simpa using hlen
    have hr : ((List.range (n + 1)).map fun j =>
        if off + j = i then (Aiur.Generic.Pattern.bind q : Aiur.Generic.Pattern F) else .wildcard) =
        (if off = i then .bind q else .wildcard) ::
        ((List.range n).map fun j => if (off + 1) + j = i then .bind q else .wildcard) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1; apply List.map_congr_left; intro j _
      simp [Nat.add_assoc, Nat.add_comm 1 j]
    rw [hr] at hm
    by_cases hoi : off = i
    · subst hoi
      have h1 : matchPatternWith world.constant world.constDepth [] h (.bind q) v = .ok (some [(q, v)]) := by
        simp [matchPatternWith]
      simp only [↓reduceIte, matchListWith, h1, bind, Except.bind] at hm
      cases htl : matchListWith (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
          ((List.range n).map fun j => if (off + 1) + j = off then .bind q else .wildcard) vt with
      | error _ => rw [htl] at hm; cases hm
      | ok o => cases o with
        | none => rw [htl] at hm; simp only [pure, Except.pure] at hm; cases hm
        | some bt =>
          rw [htl] at hm; simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm; subst hm
          have hbt : bt = [] := (matchListWith_proj_w q n (off + 1) off vt bt hlen' htl).1 (Or.inl (by omega))
          subst hbt; exact ⟨fun h => by omega, fun _ _ => ⟨v, by simp, rfl⟩⟩
    · have h1 : matchPatternWith world.constant world.constDepth [] h .wildcard v = .ok (some []) := by
        simp [matchPatternWith]
      simp only [hoi, ↓reduceIte, matchListWith, h1, bind, Except.bind] at hm
      cases htl : matchListWith (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
          ((List.range n).map fun j => if (off + 1) + j = i then .bind q else .wildcard) vt with
      | error _ => rw [htl] at hm; cases hm
      | ok o => cases o with
        | none => rw [htl] at hm; simp only [pure, Except.pure] at hm; cases hm
        | some bt =>
          rw [htl] at hm; simp only [pure, Except.pure, List.nil_append, Except.ok.injEq, Option.some.injEq] at hm; subst hm
          have ih := matchListWith_proj_w q n (off + 1) i vt bt hlen' htl
          refine ⟨fun hout => ih.1 (by omega), fun h1 h2 => ?_⟩
          obtain ⟨w, hget, hbs⟩ := ih.2 (by omega) (by omega)
          have hpos : i - off = (i - (off + 1)) + 1 := by omega
          rw [hpos, List.getElem?_cons_succ]; exact ⟨w, hget, hbs⟩

private theorem eval_projE_w {P : Program} {world : World F} {dDepth : Nat}
    (hnd : (objCtorNames P).Nodup)
    {nx : String} {c : CtorKey} {i : Nat} {v : Fir.Val} {wx r : SourceValue F}
    {locals : Environment F Nat} {h h' : Heap F}
    (hnotSucc : (P.known.natSucc == some c && i == 0) = false)
    (hloc : locals.find? (·.1 == nx) = some (nx, wx))
    (hbvr : BVR P objQName bytesQName h v wx)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F (Lower.projE ⟨P⟩ nx c i)) h r h') :
    ∃ c' fs vi, v.asCtor P.known = some (c', fs) ∧ c' = c ∧ fs[i]? = some vi ∧
      BVR P objQName bytesQName h' vi r ∧ h' = h := by
  unfold Lower.projE at ev; dsimp only [Lower.Cx.ctorEntry?] at ev
  simp only [hnotSucc, Bool.false_eq_true, ↓reduceIte, List.append_nil] at ev
  cases hce : Lower.ctorEntry? P c with
  | none =>
    simp only [hce, List.isEmpty_nil, ↓reduceIte] at ev
    exact False.elim (evalExprN_assert01_elim ev)
  | some ie =>
    rcases ie with ⟨idx, entry⟩; simp only [hce] at ev
    by_cases hi : i < entry.arity
    · simp only [hi, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true] at ev
      simp only [matchE, pC, vE, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨w0, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv ev
      obtain ⟨hlx, hhm⟩ := evalExprN_var_inv evX; subst hm
      rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx; obtain ⟨_, hwx⟩ := hlx; subst w0
      have hqObj : qualifyName objName = objQName := rfl; rw [hqObj] at hsel
      obtain ⟨hget, hkey⟩ := ctorEntry?_sound hce
      cases hbvr with
      | erased =>
        have hne := bne_iff_ne.mpr (Ne.symm (Lower.ctorNameOf_ne_E idx entry.key))
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName, Ty.toCore, Instance.symbol, hne] at hsel
      | nat _ =>
        have hne := bne_iff_ne.mpr (Ne.symm (Lower.ctorNameOf_ne_N idx entry.key))
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName, Ty.toCore, Instance.symbol, hne] at hsel
      | natBig _ =>
        have hne := bne_iff_ne.mpr (Ne.symm (ctorNameOf_ne_BN idx entry.key))
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName, Ty.toCore, Instance.symbol, hne] at hsel
      | str _ =>
        have hne := bne_iff_ne.mpr (Ne.symm (Lower.ctorNameOf_ne_S idx entry.key))
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName, Ty.toCore, Instance.symbol, hne] at hsel
      | @ctor c0 idx0 entry0 fs0 ps0 hget0 hkey0 hflen0 hvrs0 =>
        have hpatMap :
            List.map (Aiur.Generic.Pattern.map Nat.cast)
              (List.map qualifyPat (List.map (fun j => if j = i then (Aiur.Generic.Pattern.bind "q" : Lower.Pat) else .wildcard) (List.range entry.arity))) =
            (List.range entry.arity).map fun j =>
              if 0 + j = i then (Aiur.Generic.Pattern.bind "q" : Aiur.Generic.Pattern F) else .wildcard := by
          rw [List.map_map, List.map_map]; apply List.map_congr_left
          intro j _; simp only [Function.comp_def, Nat.zero_add]; split <;> simp [qualifyPat, Aiur.Generic.Pattern.map]
        simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName,
          Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte,
          bne_self_eq_false, Bool.false_or, hpatMap, List.length_map, List.length_range,
          bind, Except.bind, pure, Except.pure] at hsel
        by_cases hcond : (ctorNameOf idx0 c0.key != ctorNameOf idx entry.key || entry.arity != ps0.length) = true
        · simp [hcond] at hsel
        · have hcf0 : (ctorNameOf idx0 c0.key != ctorNameOf idx entry.key || entry.arity != ps0.length) = false :=
            Bool.eq_false_iff.mpr hcond
          rw [hcf0] at hsel
          simp only [Bool.false_eq_true, ↓reduceIte, matchListWith_attach_eq_w] at hsel
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
          obtain ⟨hnmEq, harEq⟩ := hcf0
          cases hml : matchListWith (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
              ((List.range entry.arity).map fun j => if 0 + j = i then (Aiur.Generic.Pattern.bind "q" : Aiur.Generic.Pattern F) else .wildcard) ps0 with
          | error _ => rw [hml] at hsel; cases hsel
          | ok o => cases o with
            | none => rw [hml] at hsel; cases hsel
            | some bs0 =>
              rw [hml] at hsel; simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨wPtr, hpGet, rfl⟩ := (matchListWith_proj_w "q" entry.arity 0 i ps0 bs0 harEq.symm hml).2 (Nat.zero_le i) (by omega)
              simp only [Nat.sub_zero] at hpGet
              obtain ⟨rfl, hc0Eq⟩ := objCtorNames_idx_inj_w hnd hget0 hget hkey0 rfl hnmEq
              have hcKeyEq : c0.key = c := hc0Eq.trans hkey
              obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv evB
              obtain ⟨hlq, rfl⟩ := evalExprN_var_inv evV
              simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlq
              obtain ⟨_, rfl⟩ := hlq
              obtain ⟨vi, addr, wVal, hfsGet, rfl, hat, hbvrI⟩ := BVRs.getElem?_some hvrs0 hpGet
              have hty : wVal.type = .enum objQName := hbvrI.type_eq
              simp [loadValue, hat, hty] at hload; subst hload
              exact ⟨c0.key, fs0, vi, rfl, hcKeyEq, hfsGet, hbvrI, rfl⟩
    · simp only [hi, ↓reduceIte, List.isEmpty_nil] at ev
      exact False.elim (evalExprN_assert01_elim ev)

omit [Field F] in
private theorem selectArm_append_inv_w {world : World F} {h : Heap F} {v : SourceValue F}
    {l1 l2 : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bs : List (String × SourceValue F)} {body : Aiur.Generic.Expr F}
    (hs : SourceSemantics.selectArm world [] h v (l1 ++ l2) = .ok (some (bs, body))) :
    SourceSemantics.selectArm world [] h v l1 = .ok (some (bs, body)) ∨
    (SourceSemantics.selectArm world [] h v l1 = .ok none ∧
     SourceSemantics.selectArm world [] h v l2 = .ok (some (bs, body))) := by
  induction l1 with
  | nil => exact Or.inr ⟨rfl, hs⟩
  | cons a tl ih =>
    simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind] at hs ⊢
    cases hm : world.matchPattern [] h a.1 v with
    | error _ => rw [hm] at hs; cases hs
    | ok o => cases o with
      | some bs' => rw [hm] at hs; exact Or.inl (by simpa [hm] using hs)
      | none => rw [hm] at hs; exact ih hs

omit [Field F] in
private theorem selectArm_append_of_none_w {world : World F} {h : Heap F} {v : SourceValue F}
    {l1 l2 : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    (h1 : SourceSemantics.selectArm world [] h v l1 = .ok none)
    {res : Except EvalError (Option (List (String × SourceValue F) × Aiur.Generic.Expr F))}
    (h2 : SourceSemantics.selectArm world [] h v l2 = res) :
    SourceSemantics.selectArm world [] h v (l1 ++ l2) = res := by
  induction l1 with
  | nil => exact h2
  | cons a tl ih =>
    simp only [SourceSemantics.selectArm, bind, Except.bind] at h1
    simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind]
    cases hm : world.matchPattern [] h a.1 v with
    | error _ => rw [hm] at h1; cases h1
    | ok o => cases o with
      | some _ => rw [hm] at h1; cases h1
      | none => rw [hm] at h1; exact ih h1

omit [Field F] in
private theorem selectArm_append_none_inv_w {world : World F} {h : Heap F} {v : SourceValue F}
    {l1 l2 : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    (hs : SourceSemantics.selectArm world [] h v (l1 ++ l2) = .ok none) :
    SourceSemantics.selectArm world [] h v l1 = .ok none ∧
    SourceSemantics.selectArm world [] h v l2 = .ok none := by
  induction l1 with
  | nil => exact ⟨rfl, hs⟩
  | cons a tl ih =>
    simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind] at hs
    simp only [SourceSemantics.selectArm, bind, Except.bind]
    cases hm : world.matchPattern [] h a.1 v with
    | error _ => rw [hm] at hs; cases hs
    | ok o => cases o with
      | some _ => rw [hm] at hs; cases hs
      | none => rw [hm] at hs; exact ih hs

private theorem selectArm_ctorArms_miss_w {P : Program} {world : World F} {h : Heap F}
    {cname : String} {ps : List (SourceValue F)}
    (hmiss : ∀ idx k, ctorNameOf idx k ≠ cname) :
    ∀ (xs : List (CtorKey × Lower.Expr)),
      SourceSemantics.selectArm world [] h (.construct objQName cname ps)
        ((Lower.ctorArms ⟨P⟩ xs).map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none
  | [] => rfl
  | (k, body) :: rest => by
    unfold Lower.ctorArms
    cases hc : (Lower.Cx.mk P).ctorEntry? k with
    | none => exact selectArm_ctorArms_miss_w hmiss rest
    | some p =>
      rcases p with ⟨idx, entry⟩
      have hbne : (cname != ctorNameOf idx entry.key) = true := bne_iff_ne.mpr (Ne.symm (hmiss idx entry.key))
      simp only [List.map_cons, pC, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
        qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol, hbne,
        Bool.or_true, Bool.true_or, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      exact selectArm_ctorArms_miss_w hmiss rest

private theorem selectArm_ctorArms_ctor_w {P : Program} {world : World F} {h : Heap F}
    (hnd : (objCtorNames P).Nodup) (hkeys : (P.ctors.map (·.key)).Nodup)
    {idx : Nat} {entry : Lam.CtorInfo} {ps : List (SourceValue F)}
    (atIdx : P.ctors[idx]? = some entry) (hlen : ps.length = entry.arity) :
    ∀ (xs : List (CtorKey × Lower.Expr)),
      SourceSemantics.selectArm world [] h (.construct objQName (ctorNameOf idx entry.key) ps)
        ((Lower.ctorArms ⟨P⟩ xs).map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
      .ok ((xs.find? (·.1 == entry.key)).map fun p => ([], qualifyExprF F p.2))
  | [] => rfl
  | (k, body) :: rest => by
    unfold Lower.ctorArms
    by_cases hk : k = entry.key
    · subst hk
      have hce : (Lower.Cx.mk P).ctorEntry? entry.key = some (idx, entry) :=
        ctorEntry?_eq_of_nodup_w hkeys atIdx rfl
      rw [hce]
      have hrepWild : ∀ n : Nat,
          List.map (Aiur.Generic.Pattern.map Nat.cast) (List.map qualifyPat (List.replicate n (Aiur.Generic.Pattern.wildcard : Lower.Pat))) =
          List.replicate n (Aiur.Generic.Pattern.wildcard : Aiur.Generic.Pattern F) := by
        intro n; induction n with | zero => rfl | succ _ _ => simp [List.replicate_succ, qualifyPat, Aiur.Generic.Pattern.map]
      simp only [List.map_cons, pC, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
        qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
        List.isEmpty_nil, ↓reduceIte, hrepWild, List.length_replicate, hlen, bne_self_eq_false,
        Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure, List.find?_cons,
        beq_self_eq_true, Option.map_some]
      rw [matchListWith_attach_eq_w, matchListWith_replicate_wildcard_w entry.arity ps hlen]
    · have hneB : (k == entry.key) = false := beq_false_of_ne hk
      simp only [List.find?_cons, hneB]
      cases hc : (Lower.Cx.mk P).ctorEntry? k with
      | none => exact selectArm_ctorArms_ctor_w hnd hkeys atIdx hlen rest
      | some p =>
        rcases p with ⟨idx', entry'⟩
        obtain ⟨atIdx', hkey'⟩ := ctorEntry?_sound hc
        have hnmNe : ctorNameOf idx entry.key ≠ ctorNameOf idx' entry'.key := fun heq => by
          have ⟨_, hkEq⟩ := objCtorNames_idx_inj_w hnd atIdx atIdx' rfl rfl heq
          exact hk (hkey'.symm.trans hkEq.symm)
        have hnmNeB : (ctorNameOf idx entry.key != ctorNameOf idx' entry'.key) = true := bne_iff_ne.mpr hnmNe
        simp only [List.map_cons, pC, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
          List.map_nil, List.isEmpty_nil, ↓reduceIte, bne_self_eq_false, Bool.false_or,
          hnmNeB, Bool.true_or, bind, Except.bind, pure, Except.pure]
        exact selectArm_ctorArms_ctor_w hnd hkeys atIdx hlen rest


private theorem selectArm_enumCase_w {P : Program} {cert : ShapeCert} {fast : FastRepEnv}
    {world : World F} {h : Heap F}
    (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hfok : fastRepEnvWordOk P cert (scanFeatures P) fast = true)
    {ind : IxCC.Src.CId} {ks : List CtorKey} {k0 : CtorKey} {idx0 : Nat} {entry0 : Lam.CtorInfo}
    (hE : cert.enum? ind = some ks) (hk0Mem : k0 ∈ ks)
    (hget0 : P.ctors[idx0]? = some entry0) (hkey0 : entry0.key = k0) :
    ∀ (xs : List (CtorKey × Lower.Expr)) (sA sB : BState) (arms : List (Lower.Pat × Lower.Expr)),
      (xs.filterMapM (m := BLowerM) fun (k, body) => do
        if ks.contains k then
          match fast.ctorEntry? P k with
          | some (idx, entry) => pure (some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body))
          | none => pure none
        else pure none) sA = .ok (arms, sB) →
      (∀ bs body,
        SourceSemantics.selectArm world [] h (.construct (enumQName ind) (ctorNameOf idx0 k0) [])
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
        ∃ be, xs.find? (·.1 == k0) = some (k0, be) ∧ bs = [] ∧ body = qualifyExprF F be) ∧
      (SourceSemantics.selectArm world [] h (.construct (enumQName ind) (ctorNameOf idx0 k0) [])
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none →
        xs.find? (·.1 == k0) = none) := by
  intro xs sA sB arms hm
  let armFn : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
    if ks.contains k then
      match fast.ctorEntry? P k with
      | some (idx, entry) => some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body)
      | none => none
    else none
  have heqFn : (fun ((k, body) : CtorKey × Lower.Expr) =>
      if ks.contains k then
        match fast.ctorEntry? P k with
        | some (idx, entry) => (pure (some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body)) : BLowerM _)
        | none => pure none
      else pure none) = (fun p => pure (armFn p)) := by
    funext ⟨k, body⟩; dsimp only [armFn]; split
    · cases fast.ctorEntry? P k <;> rfl
    · rfl
  rw [heqFn, filterMapM_pure_stateT_w, Except.ok.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  induction xs with
  | nil => exact ⟨(fun _ _ hs => by cases hs), (fun _ => rfl)⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, be⟩
    by_cases hEqK : k = k0
    · subst hEqK
      have hceFast : fast.ctorEntry? P k = some (idx0, entry0) := by
        rw [fastRepEnvWordOk_enumCtor hfok hE hk0Mem]; exact ctorEntry?_eq_of_nodup_w hkeys hget0 hkey0
      have hfa : armFn (k, be) = some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx0 entry0.key) [], be) := by
        simp [armFn, hk0Mem, hceFast]
      simp only [List.filterMap_cons, hfa]; constructor
      · intro bs body hs
        simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
          List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, hkey0, bne_self_eq_false,
          Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure] at hs
        obtain ⟨rfl, rfl⟩ := hs; exact ⟨be, by simp, rfl, rfl⟩
      · intro hs
        simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
          List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, hkey0, bne_self_eq_false,
          Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure] at hs; cases hs
    · have hneB : (k == k0) = false := beq_false_of_ne hEqK
      cases hfa : armFn (k, be) with
      | none =>
        simp only [List.filterMap_cons, hfa]
        exact ⟨fun bs body hs => by obtain ⟨be', hf, rfl, rfl⟩ := ih.1 bs body hs; exact ⟨be', by simp [hneB, hf], rfl, rfl⟩,
          fun hs => by simp [hneB, ih.2 hs]⟩
      | some pa =>
        have hfa0 := hfa; simp only [armFn] at hfa; split at hfa
        · rename_i hkCont
          have hkMem : k ∈ ks := List.contains_iff_mem.mp hkCont
          cases hce : fast.ctorEntry? P k with
          | none => simp [hce] at hfa
          | some ie =>
            rcases ie with ⟨idx', entry'⟩; simp only [hce, Option.some.injEq] at hfa; subst hfa
            rw [fastRepEnvWordOk_enumCtor hfok hE hkMem] at hce
            obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
            have hnmNe : ctorNameOf idx0 k0 ≠ ctorNameOf idx' entry'.key := fun heq => by
              have ⟨_, hkEq⟩ := objCtorNames_idx_inj_w hnd hget0 hget' hkey0 rfl heq
              exact hEqK (hkey'.symm.trans hkEq.symm)
            have hnmNeB : (ctorNameOf idx0 k0 != ctorNameOf idx' entry'.key) = true := bne_iff_ne.mpr hnmNe
            simp only [List.filterMap_cons, hfa0]; constructor
            · intro bs body hs
              simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map, World.matchPattern,
                matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, bne_self_eq_false,
                Bool.false_or, Bool.or_false, hnmNeB, bind, Except.bind, pure, Except.pure] at hs
              obtain ⟨be', hf, rfl, rfl⟩ := ih.1 bs body hs; exact ⟨be', by simp [hneB, hf], rfl, rfl⟩
            · intro hs
              simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map, World.matchPattern,
                matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, bne_self_eq_false,
                Bool.false_or, Bool.or_false, hnmNeB, bind, Except.bind, pure, Except.pure] at hs
              simp [hneB, ih.2 hs]
        · cases hfa

private theorem selectArm_dataCase_w {P : Program} {cert : ShapeCert} {fast : FastRepEnv}
    {world : World F} {h : Heap F}
    (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hfok : fastRepEnvWordOk P cert (scanFeatures P) fast = true)
    {did : Nat} {D D2 : DataDecl CtorKey} {k0 : CtorKey} {fl0 : List Shape}
    {idx0 : Nat} {entry0 : Lam.CtorInfo} {ws : List (SourceValue F)}
    (hD2 : cert.data? did = some D2) (hctEq : D.ctors = D2.ctors)
    (hk0Mem : (k0, fl0) ∈ D2.ctors) (hget0 : P.ctors[idx0]? = some entry0)
    (hkey0 : entry0.key = k0) (hwsLen : ws.length = entry0.arity) :
    ∀ (xs : List (CtorKey × Lower.Expr)) (sA sB : BState) (arms : List (Lower.Pat × Lower.Expr)),
      (xs.filterMapM (m := BLowerM) fun (k, body) => do
        if D.ctors.any (·.1 == k) then
          match fast.ctorEntry? P k with
          | some (idx, entry) =>
            pure (some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
              (List.replicate entry.arity .wildcard), body))
          | none => pure none
        else pure none) sA = .ok (arms, sB) →
      (∀ bs body,
        SourceSemantics.selectArm world [] h (.construct (dataQName did) (ctorNameOf idx0 k0) ws)
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
        ∃ be, xs.find? (·.1 == k0) = some (k0, be) ∧ bs = [] ∧ body = qualifyExprF F be) ∧
      (SourceSemantics.selectArm world [] h (.construct (dataQName did) (ctorNameOf idx0 k0) ws)
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none →
        xs.find? (·.1 == k0) = none) := by
  intro xs sA sB arms hm
  have hrepWild : ∀ n : Nat,
      List.map (Aiur.Generic.Pattern.map Nat.cast) (List.map qualifyPat (List.replicate n (Aiur.Generic.Pattern.wildcard : Lower.Pat))) =
      List.replicate n (Aiur.Generic.Pattern.wildcard : Aiur.Generic.Pattern F) := by
    intro n; induction n with | zero => rfl | succ _ _ => simp [List.replicate_succ, qualifyPat, Aiur.Generic.Pattern.map]
  let armFn : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
    if D.ctors.any (·.1 == k) then
      match fast.ctorEntry? P k with
      | some (idx, entry) =>
        some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key) (List.replicate entry.arity .wildcard), body)
      | none => none
    else none
  have heqFn : (fun ((k, body) : CtorKey × Lower.Expr) =>
      if D.ctors.any (·.1 == k) then
        match fast.ctorEntry? P k with
        | some (idx, entry) =>
          (pure (some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key) (List.replicate entry.arity .wildcard), body)) : BLowerM _)
        | none => pure none
      else pure none) = (fun p => pure (armFn p)) := by
    funext ⟨k, body⟩; dsimp only [armFn]; split
    · cases fast.ctorEntry? P k <;> rfl
    · rfl
  rw [heqFn, filterMapM_pure_stateT_w, Except.ok.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  induction xs with
  | nil => exact ⟨(fun _ _ hs => by cases hs), (fun _ => rfl)⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, be⟩
    by_cases hEqK : k = k0
    · subst hEqK
      have hany : D.ctors.any (·.1 == k) = true := List.any_eq_true.mpr ⟨(k, fl0), hctEq ▸ hk0Mem, beq_self_eq_true k⟩
      have hceFast : fast.ctorEntry? P k = some (idx0, entry0) := by
        rw [(fastRepEnvWordOk_dataField hfok hD2 hk0Mem).1]; exact ctorEntry?_eq_of_nodup_w hkeys hget0 hkey0
      have hfa : armFn (k, be) = some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx0 entry0.key)
          (List.replicate entry0.arity .wildcard), be) := by simp only [armFn, hany, ↓reduceIte, hceFast]
      simp only [List.filterMap_cons, hfa]; constructor
      · intro bs body hs
        simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
          List.map_nil, List.isEmpty_nil, ↓reduceIte, hrepWild, List.length_replicate,
          hkey0, hwsLen, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
          bind, Except.bind, pure, Except.pure] at hs
        rw [matchListWith_attach_eq_w, matchListWith_replicate_wildcard_w entry0.arity ws hwsLen] at hs
        obtain ⟨rfl, rfl⟩ := hs; exact ⟨be, by simp, rfl, rfl⟩
      · intro hs
        simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
          List.map_nil, List.isEmpty_nil, ↓reduceIte, hrepWild, List.length_replicate,
          hkey0, hwsLen, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
          bind, Except.bind, pure, Except.pure] at hs
        rw [matchListWith_attach_eq_w, matchListWith_replicate_wildcard_w entry0.arity ws hwsLen] at hs; cases hs
    · have hneB : (k == k0) = false := beq_false_of_ne hEqK
      cases hfa : armFn (k, be) with
      | none =>
        simp only [List.filterMap_cons, hfa]
        exact ⟨fun bs body hs => by obtain ⟨be', hf, rfl, rfl⟩ := ih.1 bs body hs; exact ⟨be', by simp [hneB, hf], rfl, rfl⟩,
          fun hs => by simp [hneB, ih.2 hs]⟩
      | some pa =>
        have hfa0 := hfa; simp only [armFn] at hfa; split at hfa
        · rename_i hanyK
          obtain ⟨⟨k', fl'⟩, hk'Mem, hk'Eq⟩ := List.any_eq_true.mp hanyK
          have hkEq : k' = k := beq_iff_eq.mp hk'Eq; subst hkEq
          have hkMem2 : (k', fl') ∈ D2.ctors := hctEq ▸ hk'Mem
          cases hce : fast.ctorEntry? P k' with
          | none => simp [hce] at hfa
          | some ie =>
            rcases ie with ⟨idx', entry'⟩; simp only [hce, Option.some.injEq] at hfa; subst hfa
            rw [(fastRepEnvWordOk_dataField hfok hD2 hkMem2).1] at hce
            obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
            have hnmNe : ctorNameOf idx0 k0 ≠ ctorNameOf idx' entry'.key := fun heq => by
              have ⟨_, hkEq2⟩ := objCtorNames_idx_inj_w hnd hget0 hget' hkey0 rfl heq
              exact hEqK (hkey'.symm.trans hkEq2.symm)
            have hnmNeB : (ctorNameOf idx0 k0 != ctorNameOf idx' entry'.key) = true := bne_iff_ne.mpr hnmNe
            simp only [List.filterMap_cons, hfa0]; constructor
            · intro bs body hs
              simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
                matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                List.map_nil, List.isEmpty_nil, ↓reduceIte, hrepWild, List.length_replicate,
                bne_self_eq_false, Bool.false_or, hnmNeB, Bool.true_or, bind, Except.bind, pure, Except.pure] at hs
              obtain ⟨be', hf, rfl, rfl⟩ := ih.1 bs body hs; exact ⟨be', by simp [hneB, hf], rfl, rfl⟩
            · intro hs
              simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
                matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                List.map_nil, List.isEmpty_nil, ↓reduceIte, hrepWild, List.length_replicate,
                bne_self_eq_false, Bool.false_or, hnmNeB, Bool.true_or, bind, Except.bind, pure, Except.pure] at hs
              simp [hneB, ih.2 hs]
        · cases hfa

private theorem evalExprSplit_match_lit_wild_inv_w {world : World F} {u : Nat}
    {locals : Environment F Nat} {scrut eLit eWild : Lower.Expr} {k : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprSplit world isUserOrJpName u locals
      (qualifyExprF F (matchE scrut [(.literal k, eLit), (.wildcard, eWild)])) h r h') :
    ∃ v hm,
      EvalExprSplit world isUserOrJpName u locals (qualifyExprF F scrut) h v hm ∧
      ((v = .field (k : F) ∧ EvalExprSplit world isUserOrJpName u locals (qualifyExprF F eLit) hm r h') ∨
       (v ≠ .field (k : F) ∧ EvalExprSplit world isUserOrJpName u locals (qualifyExprF F eWild) hm r h')) := by
  simp only [matchE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  obtain ⟨v, hm, bs, body, evSc, hsel, evB⟩ := evalExprSplit_match_inv ev
  cases v with
  | field f =>
    by_cases hfk : f = (k : F)
    · subst hfk
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact ⟨.field (k : F), hm, evSc, Or.inl ⟨rfl, evB⟩⟩
    · have hkf : (k : F) ≠ f := Ne.symm hfk
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hkf] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact ⟨.field f, hm, evSc, Or.inr ⟨fun h0 => hfk (Value.field.inj h0), evB⟩⟩
  | tuple _ | construct _ _ _ | ptr _ _ =>
    simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at hsel
    obtain ⟨rfl, rfl⟩ := hsel
    exact ⟨_, hm, evSc, Or.inr ⟨(fun h0 => by cases h0), evB⟩⟩

private theorem eval_stepDownBigNat_word_poly {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {fsh : FunShapes} {vm : BVarMap} {offs : OffMap}
    {x : Var} {nx : String} {rx target : BigRep} {st st' : BState}
    {res : Lower.Expr} {off? : Option (String × Nat)}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F} {n : Nat}
    {fSD : BigCx → OffMap → Var → String → BigRep → BigRep → BLowerM (Lower.Expr × Option (String × Nat))}
    (hsd : fSD { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      offs x nx rx target st = .ok ((res, off?), st'))
    (hdef : ∀ cx0 o0 x0 nx0 rx0 t0 s, fSD cx0 o0 x0 nx0 rx0 t0 s =
      (match o0.lookup x0 with
       | some (baseNm, d) =>
         if d < 256 then do
           let e ← coerceBigE cx0 (.base (.nat rx0.fieldBound)) t0 (subE (vE baseNm) (litE (d + 1)))
           let off? := match t0 with | .base (.nat _) => some (baseNm, d + 1) | _ => none
           pure (e, off?)
         else do
           let e ← coerceBigE cx0 (.base (.nat rx0.fieldBound)) t0 (subE (vE nx0) (litE 1))
           let off? := match t0 with | .base (.nat _) => some (nx0, 1) | _ => none
           pure (e, off?)
       | none => do
         let e ← coerceBigE cx0 (.base (.nat rx0.fieldBound)) t0 (subE (vE nx0) (litE 1))
         let off? := match t0 with | .base (.nat _) => some (nx0, 1) | _ => none
         pure (e, off?)) s)
    (hlook : vm.lookup x = some (nx, rx))
    (hrxFn : rx.isFieldNat = true)
    (hrepX : ∀ rb, rx = .base rb → repOf P cert (scanFeatures P) (fsh.var x) = rb)
    (hEnvOk : Fir.Shape.EnvOk cert dummyEnc fsh ρ)
    (hu32 : target = .base .w32 → lp.tier = .u32 ∨ lp.tier = .u64)
    (hdem : DemandLe st'.base.demand lp.demand)
    (hfl : BFlagsLe st' ps.stFinal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hoffs : OffsRel ρ locals offs)
    (hρx : ρ.get? x = some (.lit (.nat n))) (hpos : 0 < n)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : BCoerceTargetOkWord P cert (scanFeatures P) target (.lit (.nat (n - 1)))) :
    n < natLimit ∧
    BTVR P cert plan (bigFast P cert) h' target (.lit (.nat (n - 1))) r ∧
    Heap.Extends h h' ∧
    (∀ baseNm d, off? = some (baseNm, d) →
      (baseNm = nx ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
      ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
        (n - 1) + d < natLimit ∧ w = .field (((n - 1) + d : Nat) : F)) := by
  let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  rw [hdef] at hsd
  have hu32Co : (BigRep.base (.nat rx.fieldBound) = .base .w32 ∨ target = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
    rintro (h1 | h2)
    · cases h1
    · exact hu32 h2
  have hvokX : Fir.Shape.ValOk cert dummyEnc (fsh.var x) (.lit (.nat n)) := hEnvOk x (.lit (.nat n)) hρx
  have hfbOfLim : n < natLimit → n < rx.fieldBound := by
    intro hnLim; cases rx with
    | bigNat => simp [BigRep.isFieldNat] at hrxFn
    | base rb =>
      have hrb := hrepX rb rfl
      cases rb with
      | nat b => exact valOk_nat_bound hrb hvokX hnLim
      | w8 => obtain ⟨m, hm, heq⟩ := valOk_w8_bound hrb hvokX; cases heq; exact hm
      | w16 => obtain ⟨m, hm, heq⟩ := valOk_w16_bound hrb hvokX; cases heq; exact hm
      | irr | w32 | w64 | «enum» _ | data _ | obj => simp [BigRep.isFieldNat, Rep.isFieldNat] at hrxFn
  have hnx : ∀ {e1 : Lower.Expr},
      coerceBigE cx (.base (.nat rx.fieldBound)) target (subE (vE nx) (litE 1)) st = .ok (e1, st') →
      EvalExprN world dDepth [] locals (qualifyExprF F e1) h r h' →
      n < natLimit ∧ BTVR P cert plan (bigFast P cert) h' target (.lit (.nat (n - 1))) r ∧ Heap.Extends h h' ∧
      (∀ w, locals.find? (·.1 == nx) = some (nx, w) → (n - 1) + 1 < natLimit ∧ w = .field (((n - 1) + 1 : Nat) : F)) := by
    intro e1 hco ev1
    obtain ⟨v', ⟨hv'Eq, hnLim⟩, hbtvr', ext'⟩ :=
      eval_coerceBigE_word fc ww ps hbw hwf hu32Co hco hdem hfl ev1
        (Q := fun v => v = .lit (.nat (n - 1)) ∧ n < natLimit)
        (fun w0 hm evSub => by
          simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
          obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evSub
          obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evL
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
          obtain ⟨v0, hρ0, hbtvr0⟩ := henv.rel x nx rx vl hlook hloc
          rw [hρx, Option.some.injEq] at hρ0; subst hρ0
          obtain ⟨n0, hfb0, hnLim0, hEq0, rfl⟩ := hbtvr0.fieldNat_inv hrxFn; cases hEq0
          simp only [evalBinOp, Except.ok.injEq] at hsub; rw [← hsub, ← Nat.cast_sub hpos]
          exact ⟨.lit (.nat (n - 1)), ⟨rfl, hnLim0⟩, .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), Heap.Extends.refl _⟩)
        (fun _ ⟨heq, _⟩ => heq ▸ hTarget)
    subst hv'Eq; refine ⟨hnLim, hbtvr', ext', fun w hloc => ?_⟩
    obtain ⟨v0, hρ0, hbtvr0⟩ := henv.rel x nx rx w hlook hloc
    rw [hρx, Option.some.injEq] at hρ0; subst hρ0
    obtain ⟨n0, _, _, hEq0, hwEq⟩ := hbtvr0.fieldNat_inv hrxFn; cases hEq0
    exact ⟨by omega, by rw [hwEq, Nat.sub_add_cancel hpos]⟩
  cases hl : offs.lookup x with
  | none =>
    simp only [hl] at hsd; obtain ⟨e1, s1, hco, hsd⟩ := bBind_inv hsd
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hsd)
    obtain ⟨hnLim, hbtvr', ext', hwNx⟩ := hnx hco ev
    refine ⟨hnLim, hbtvr', ext', fun baseNm d ho => ?_⟩
    cases target with
    | bigNat => simp at ho
    | base rb => cases rb <;> simp at ho; obtain ⟨rfl, rfl⟩ := ho; exact ⟨Or.inl rfl, hwNx⟩
  | some bd =>
    rcases bd with ⟨base0, d0⟩; simp only [hl] at hsd
    by_cases hlt : d0 < 256
    · simp only [hlt, ↓reduceIte] at hsd
      obtain ⟨e1, s1, hco, hsd⟩ := bBind_inv hsd
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hsd)
      obtain ⟨n', hρ', hnLim, hbase⟩ := hoffs x base0 d0 hl
      rw [hρx, Option.some.injEq] at hρ'; cases hρ'
      have hnFb : n < rx.fieldBound := hfbOfLim hnLim
      obtain ⟨v', hv'Eq, hbtvr', ext'⟩ :=
        eval_coerceBigE_word fc ww ps hbw hwf hu32Co hco hdem hfl ev
          (Q := fun v => v = .lit (.nat (n - 1)))
          (fun w0 hm evSub => by
            simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
            obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evSub
            obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evL
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
            obtain ⟨hndLt, rfl⟩ := hbase vl hloc
            simp only [evalBinOp, Except.ok.injEq] at hsub; rw [← hsub]
            have hle : d0 + 1 ≤ n + d0 := by omega
            rw [← Nat.cast_sub hle, show n + d0 - (d0 + 1) = n - 1 by omega]
            exact ⟨.lit (.nat (n - 1)), rfl, .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), Heap.Extends.refl _⟩)
          (fun _ heq => heq ▸ hTarget)
      subst hv'Eq; refine ⟨hnLim, hbtvr', ext', fun baseNm d ho => ?_⟩
      cases target with
      | bigNat => simp at ho
      | base rb =>
        cases rb <;> simp at ho; obtain ⟨rfl, rfl⟩ := ho
        refine ⟨Or.inr (List.mem_map.mpr ⟨(x, (base0, d0)), mem_of_lookup_eq_some_w hl, rfl⟩), fun w hloc => ?_⟩
        obtain ⟨hndLt, hwEq⟩ := hbase w hloc
        exact ⟨by omega, by rw [show n - 1 + (d0 + 1) = n + d0 by omega]; exact hwEq⟩
    · simp only [hlt, ↓reduceIte] at hsd
      obtain ⟨e1, s1, hco, hsd⟩ := bBind_inv hsd
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hsd)
      obtain ⟨hnLim, hbtvr', ext', hwNx⟩ := hnx hco ev
      refine ⟨hnLim, hbtvr', ext', fun baseNm d ho => ?_⟩
      cases target with
      | bigNat => simp at ho
      | base rb => cases rb <;> simp at ho; obtain ⟨rfl, rfl⟩ := ho; exact ⟨Or.inl rfl, hwNx⟩

private theorem evalExprN_load_ptr_data_w {world : World F} {dDepth : Nat}
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {h h' : Heap F} {x : Var} {nx : String} {d : Nat} {node : SourceValue F}
    (hlook : vm.lookup x = some (nx, .base (.data d)))
    (hptr : fast.isPtrData d = true)
    (henv : BEnvRel P cert plan fast h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F (Aiur.Generic.Expr.load (vE nx))) h node h') :
    h' = h ∧ ∃ v, ρ.get? x = some v ∧ BTVRDataNode P cert plan fast h d v node := by
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
  obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv ev
  obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evV
  obtain ⟨v, hρx, hbtvr⟩ := henv.rel x nx (.base (.data d)) vp hlook hloc
  obtain ⟨addr, nd0, rfl, hatA, hnd0⟩ := BTVR_data_ptr_inv hptr hbtvr
  have htyEq : nd0.type = .enum (dataQName d) := by
    rcases hnd0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    simp only [Value.type]
  simp [loadValue, hatA, htyEq] at hload; subst hload; exact ⟨rfl, v, hρx, hnd0⟩

omit [Field F] [DecidableEq F] in
private theorem tRhsBigE_proj_obj_inv_w {cx : BigCx} {vm : BVarMap} {nz : List Var} {offs : OffMap}
    {loaded : LoadedMap} {x : Var} {c : CtorKey} {i : Nat} {target : BigRep}
    {st st' : BState} {res : Lower.Expr} {xOff? : Option (String × Nat)} {nx : String}
    (hlook : vm.lookup x = some (nx, .base .obj))
    (hrhs : tRhsBigE cx vm nz offs loaded (.proj x c i) target st = .ok ((res, xOff?), st')) :
    (cx.base.P.known.natSucc = some c ∧ i = 0 ∧
      ∃ (s5 : BState) (qn qbn : String) (tr : Lower.Expr),
        s5.needKlimbsToObj = true ∧ TypedBackward.isTrapExpr tr ∧
        coerceBigE cx (.base .obj) target
          (matchE (vE nx)
            [(pN (.bind qn), matchE (vE qn) [(.literal 0, tr), (.wildcard, natE (subE (vE qn) (litE 1)))]),
             (pC "BN" [.bind qbn], matchE (callE "KernelPrim::klimbs_is_zero" [vE qbn])
               [(.literal 0, callE "klimbs_to_obj" [callE "KernelPrim::klimbs_dec" [vE qbn]]), (.wildcard, tr)]),
             (.wildcard, tr)]) s5 = .ok (res, st') ∧
        xOff? = none) ∨
    ((cx.base.P.known.natSucc == some c && i == 0) = false ∧
      ∃ (s1 : BState), coerceBigE cx (.base .obj) target (Lower.projE ⟨cx.base.P⟩ nx c i) s1 = .ok (res, st') ∧ xOff? = none) := by
  unfold tRhsBigE at hrhs; simp only [hlook] at hrhs
  obtain ⟨_, s1, _, hrhs⟩ := bBind_inv hrhs
  split at hrhs
  · rename_i hsc
    obtain ⟨_, s2, hm2, hrhs⟩ := bBind_inv hrhs
    obtain ⟨qn, s3, hqn, hrhs⟩ := bBind_inv hrhs
    obtain ⟨qbn, s4, hqbn, hrhs⟩ := bBind_inv hrhs
    obtain ⟨tr, s5, htr, hrhs⟩ := bBind_inv hrhs
    obtain ⟨e1, s6, hco, hrhs⟩ := bBind_inv hrhs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hrhs)
    obtain ⟨htrp, htrLe⟩ := bTrapE_poly_isTrap_w htr (fun _ _ _ => ⟨_, rfl, rfl⟩)
    have hs2 : s2.needKlimbsToObj = true := by
      have aux : ∀ (fM : BLowerM Unit), fM s1 = .ok ((), s2) →
          (∀ s, fM s = .ok ((), { s with needBigNat := true, needKlimbsToObj := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
          s2.needKlimbsToObj = true := fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
      exact aux _ hm2 (fun _ => rfl)
    have hnl3 : s3.needKlimbsToObj = true := by
      have aux : ∀ (fF : BLowerM String), fF s2 = .ok (qn, s3) →
          (∀ s, fF s = .ok (localName s.base.nextLocal, { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })) →
          s3.needKlimbsToObj = true := fun fF hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); exact hs2
      exact aux _ hqn (fun _ => rfl)
    have hnl4 : s4.needKlimbsToObj = true := by
      have aux : ∀ (fF : BLowerM String), fF s3 = .ok (qbn, s4) →
          (∀ s, fF s = .ok (localName s.base.nextLocal, { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })) →
          s4.needKlimbsToObj = true := fun fF hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); exact hnl3
      exact aux _ hqbn (fun _ => rfl)
    simp only [Bool.and_eq_true, beq_iff_eq] at hsc
    exact Or.inl ⟨hsc.1, hsc.2, s5, qn, qbn, tr, htrLe.flags.needKlimbsToObj hnl4, htrp, hco, rfl⟩
  · rename_i hsc
    obtain ⟨e1, s2, hco, hrhs⟩ := bBind_inv hrhs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hrhs)
    exact Or.inr ⟨Bool.eq_false_iff.mpr hsc, s1, hco, rfl⟩

/-- **Word-Capable Backward Simulation of `BigNatLower.tRhsBigE` for Non-Call Right-Hand Sides**
(`.arg`, `.ctor`, `.proj`, `.prim`), supporting ALL 10 `BigRep`s (including `.w32` and `.w64`)
and ALL 62 word ops (ZERO `isBigCoreRep` restriction). -/
theorem eval_tRhsBigE_word_noncall {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {fid : FunId} {xBind : Var}
    {vm : BVarMap} {nz : List Var} {offs : OffMap} {loaded : LoadedMap} {rhs : Rhs}
    {st st' : BState} {res : Lower.Expr} {xOff? : Option (String × Nat)}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hallow : bigWordAllowedRhs P (bigFast P cert) (cert.fn fid) rhs = true)
    (hRhsOk : Fir.Shape.RhsOk P cert (cert.fn fid) rhs ((cert.fn fid).var xBind))
    (hEnvOk : Fir.Shape.EnvOk cert dummyEnc (cert.fn fid) ρ)
    (hvmRep : ∀ y ny ry, vm.lookup y = some (ny, ry) →
      ry = varBigRep cert plan (bigFast P cert) fid y ∧
      (bigFast P cert).repOf ((cert.fn fid).var y) = repOf P cert (scanFeatures P) ((cert.fn fid).var y))
    (hlocVm : AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1))
    (hrepBind : (bigFast P cert).repOf ((cert.fn fid).var xBind) =
      repOf P cert (scanFeatures P) ((cert.fn fid).var xBind))
    (hw32Use : programUsesW32Any P cert = false →
      varBigRep cert plan (bigFast P cert) fid xBind ≠ .base .w32 ∧
      (∀ w wop as, rhs = .prim (.word w wop) as → w ≠ .w32 ∧ wop.resultWidth w ≠ .w32) ∧
      (∀ p ∈ vm, p.2.2 ≠ .base .w32))
    (hrhs : tRhsBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm nz offs loaded rhs (varBigRep cert plan (bigFast P cert) fid xBind) st = .ok ((res, xOff?), st'))
    (hdem : DemandLe st'.base.demand lp.demand)
    (hfl : BFlagsLe st' ps.stFinal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hnz : NzRel ρ nz)
    (hoffs : OffsRel ρ locals offs)
    (hloaded : BLoadedRel P cert plan (bigFast P cert) h ρ vm locals loaded)
    (hnotCall : ∀ f as, rhs ≠ .call f as)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ v, Fir.evalRhs P ρ rhs = .ok v ∧
      Fir.Shape.ValOk cert dummyEnc ((cert.fn fid).var xBind) v ∧
      BTVR P cert plan (bigFast P cert) h' (varBigRep cert plan (bigFast P cert) fid xBind) v r ∧
      Heap.Extends h h' ∧
      (∀ baseNm d, xOff? = some (baseNm, d) →
        (baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
        ∃ n, v = .lit (.nat n) ∧ n < natLimit ∧
          ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
            n + d < natLimit ∧ w = .field ((n + d : Nat) : F)) := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  let target := varBigRep cert plan fast fid xBind
  have hfok := bigWordCoreProgram_fastOk hbw
  have hdn := fastRepEnvWordOk_dataCtorsNodup hfok
  have hnd := ps.namesNd
  have kp : KernelPrimContracts world := ww.lw.kprim ps.planNe
  have hTierOfUses : programUsesW32Any P cert = true → lp.tier = .u32 ∨ lp.tier = .u64 :=
    tier_u32_or_u64_of_w32TierOk_big ps (bigWordCoreProgram_w32TierOk hbw)
  have hu32Target : target = .base .w32 → lp.tier = .u32 ∨ lp.tier = .u64 := fun ht => by
    cases hU : programUsesW32Any P cert with
    | true => exact hTierOfUses hU
    | false => exact False.elim ((hw32Use hU).1 ht)
  have hu32Vm : ∀ {y ny}, vm.lookup y = some (ny, .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := fun hlu => by
    cases hU : programUsesW32Any P cert with
    | true => exact hTierOfUses hU
    | false => exact False.elim ((hw32Use hU).2.2 _ (mem_of_lookup_eq_some_w hlu) rfl)
  have hTargetOfRhs : ∀ v, Fir.evalRhs P ρ rhs = .ok v → BCoerceTargetOkWord P cert feat target v :=
    fun v hv => BCoerceTargetOkWord.of_valOk_var (Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hv) hrepBind
  change tRhsBigE cx vm nz offs loaded rhs target st = .ok ((res, xOff?), st') at hrhs
  cases rhs with
  | call f as => exact False.elim (hnotCall f as rfl)
  | arg a =>
    unfold tRhsBigE at hrhs
    obtain ⟨e1, s1, ha, hrhs⟩ := bBind_inv hrhs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hrhs)
    have hu32Arg : ((∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ target = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
      rintro (⟨_, _, _, hlu⟩ | ht)
      · exact hu32Vm hlu
      · exact hu32Target ht
    obtain ⟨v, haEv, hbtvr, ext⟩ :=
      eval_tArgBigE_word fc ww ps hbw hwf hu32Arg ha hdem hfl henv ev
        (fun v hv => hTargetOfRhs v (by simp [Fir.evalRhs, hv, Sem.Result.ofOption]))
    have hEval : Fir.evalRhs P ρ (.arg a) = .ok v := by simp [Fir.evalRhs, haEv, Sem.Result.ofOption]
    refine ⟨v, hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval, hbtvr, ext, fun baseNm d ho => ?_⟩
    cases a with
    | lit _ | erased => simp at ho
    | var x =>
      cases htg : target with
      | bigNat => simp [htg] at ho
      | base rb =>
        cases rb with
        | nat b =>
          simp only [htg] at ho
          obtain ⟨n, hρx, hn, hbase⟩ := hoffs x baseNm d ho
          simp only [Arg.eval] at haEv; rw [hρx, Option.some.injEq] at haEv; subst haEv
          exact ⟨Or.inr (List.mem_map.mpr ⟨(x, (baseNm, d)), mem_of_lookup_eq_some_w ho, rfl⟩), n, rfl, hn, hbase⟩
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => simp [htg] at ho
  | ctor c as =>
    have hceEq : fast.ctorEntry? P c.key = ctorEntry? P c.key := by
      simpa [bigWordAllowedRhs, beq_iff_eq] using hallow
    unfold tRhsBigE at hrhs
    cases hce : cx.fast.ctorEntry? cx.base.P c.key with
    | none => simp only [hce] at hrhs; exact False.elim (bLift_throw_false (st := st) hrhs (fun _ _ => rfl))
    | some ie =>
      rcases ie with ⟨idx, entry⟩; simp only [hce] at hrhs
      by_cases har : (as.length == entry.arity && c.arity == entry.arity) = true
      · simp only [har, ↓reduceIte] at hrhs
        simp only [Bool.and_eq_true, beq_iff_eq] at har; obtain ⟨hasLen, hcAr⟩ := har
        have hceStd : ctorEntry? P c.key = some (idx, entry) := hceEq.symm.trans hce
        obtain ⟨hget, hkey⟩ := ctorEntry?_sound hceStd
        have hAuxLen : ∀ (as0 : List Arg) (vs0 : List Fir.Val), Fir.evalArgs ρ as0 = some vs0 → vs0.length = as0.length := by
          intro as0; induction as0 with
          | nil => intro vs0 h0; cases h0; rfl
          | cons a0 at0 iha0 =>
            intro vs0 h0; simp only [Fir.evalArgs] at h0
            cases ha0 : a0.eval ρ <;> cases htl : Fir.evalArgs ρ at0 <;> simp [ha0, htl] at h0
            subst h0; simp [iha0 _ htl]
        have hObjCtor : ∀ {tg : BigRep} {sM sA : BState} {argEs : List Lower.Expr}, target = tg →
            (as.mapM (m := BLowerM) fun a => do pure (Aiur.Generic.Expr.store (← tArgBigE cx vm a (.base .obj)))) sM = .ok (argEs, sA) →
            coerceBigE cx (.base .obj) tg (mk (ctorNameOf idx entry.key) argEs) sA = .ok (res, st') →
            ∃ v, Fir.evalRhs P ρ (.ctor c as) = .ok v ∧
              Fir.Shape.ValOk cert dummyEnc ((cert.fn fid).var xBind) v ∧
              BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
          intro tg sM sA argEs htg hmap hco
          have hleCo := (coerceBigE_spec hco).1
          have hObjEv : ∀ (as' : List Arg) (s0 s1 : BState) (es' : List Lower.Expr) (hA hB : Heap F) (ps0 : List (SourceValue F)),
              (as'.mapM (m := BLowerM) fun a0 => do pure (Aiur.Generic.Expr.store (← tArgBigE cx vm a0 (.base .obj)))) s0 = .ok (es', s1) →
              DemandLe s1.base.demand lp.demand → BFlagsLe s1 ps.stFinal →
              BEnvRel P cert plan fast hA vm ρ locals →
              EvalArgsN world dDepth [] locals (es'.map (qualifyExprF F)) hA ps0 hB →
              ∃ vs', Fir.evalArgs ρ as' = some vs' ∧ BVRs P objQName bytesQName hB vs' ps0 ∧ Heap.Extends hA hB := by
            intro as'; induction as' with
            | nil =>
              intro s0 s1 es' hA hB ps0 hm0 _ _ _ evA
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
              obtain ⟨rfl, rfl⟩ := hm0; cases evA; exact ⟨[], rfl, .nil, Heap.Extends.refl _⟩
            | cons a0 at_ iha =>
              intro s0 s1 es' hA hB ps0 hm0 hdem1 hfl1 henvA evA
              rw [List.mapM_cons] at hm0
              obtain ⟨e1, sMid, h1, hm0⟩ := bBind_inv hm0
              obtain ⟨et, sEnd, h2, hm0⟩ := bBind_inv hm0
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm0)
              obtain ⟨ae, sMid', hae, h1⟩ := bBind_inv h1
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
              have hleRest : BStateLe sMid' sEnd := by
                have aux : ∀ (l0 : List Arg) (x0 x1 : BState) (es0 : List Lower.Expr),
                    (l0.mapM (m := BLowerM) fun a1 => do pure (Aiur.Generic.Expr.store (← tArgBigE cx vm a1 (.base .obj)))) x0 = .ok (es0, x1) →
                    BStateLe x0 x1 := by
                  intro l0; induction l0 with
                  | nil => intro x0 x1 es0 hm'; simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'; obtain ⟨_, rfl⟩ := hm'; exact BStateLe.refl _
                  | cons a1 at1 ih1 =>
                    intro x0 x1 es0 hm'; rw [List.mapM_cons] at hm'
                    obtain ⟨_, xa, hxa, hm'⟩ := bBind_inv hm'; obtain ⟨_, xb, hxb, hm'⟩ := bBind_inv hm'
                    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm')
                    obtain ⟨_, xa', hae', hxa⟩ := bBind_inv hxa; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hxa)
                    exact (tArgBigE_spec hae').1.trans (ih1 xa' xb _ hxb)
                exact aux at_ sMid' sEnd et h2
              simp only [List.map_cons] at evA; cases evA with | cons evSt evRest =>
              rename_i p1 hMid psRest
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSt
              obtain ⟨wObj, hPre, evObj, rfl, rfl⟩ := evalExprN_store_inv evSt
              have hu32A : ((∃ x nx, a0 = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ BigRep.base .obj = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
                rintro (⟨_, _, _, hlu⟩ | hne)
                · exact hu32Vm hlu
                · cases hne
              obtain ⟨v1, hv1Ev, hbtvr1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf hu32A hae
                (hleRest.base.demand.trans hdem1) (hleRest.flags.trans hfl1) henvA evObj
                (fun _ _ => Or.inl rfl)
              have hvr1 := BTVR_obj_inv hbtvr1
              have extSt : Heap.Extends hA (hPre ++ [wObj]) := ext1.trans (Heap.Extends.append_right hPre [wObj])
              obtain ⟨vsRest, hvsRest, hvrsRest, extRest⟩ := iha sMid' sEnd et (hPre ++ [wObj]) hB psRest h2 hdem1 hfl1 (henvA.extend extSt) evRest
              have htype : wObj.type = .enum objQName := hvr1.type_eq
              have hatAddr : hB[hPre.length]? = some wObj := extRest.getElem?_eq (by simp)
              refine ⟨v1 :: vsRest, ?_, ?_, extSt.trans extRest⟩
              · rw [Fir.evalArgs_cons, hv1Ev, hvsRest]; rfl
              · rw [htype]; exact .cons hatAddr (hvr1.extend ((Heap.Extends.append_right hPre [wObj]).trans extRest)) hvrsRest
          have hu32Co : (BigRep.base .obj = .base .w32 ∨ tg = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
            rintro (h1 | h2)
            · cases h1
            · exact hu32Target (htg.trans h2)
          obtain ⟨v, hvEval, hbtvr, ext⟩ := eval_coerceBigE_word fc ww ps hbw hwf hu32Co hco hdem hfl ev
            (Q := fun v => Fir.evalRhs P ρ (.ctor c as) = .ok v)
            (fun w0 hm evMk => by
              simp only [mk, qualifyExprF, qualifyExpr, Lower.qualifyName_obj, Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evMk
              obtain ⟨ps0, hargsEv, rfl⟩ := evalExprN_construct_inv evMk
              obtain ⟨vs, hvsEv, hvrs, ext1⟩ := hObjEv as sM sA argEs h hm ps0 hmap (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv hargsEv
              have hvsLen := hAuxLen as vs hvsEv
              have hEval : Fir.evalRhs P ρ (.ctor c as) = .ok (.ctor c vs) := by simp [Fir.evalRhs, hvsEv, hvsLen, hasLen, hcAr]
              rw [hkey]; exact ⟨.ctor c vs, hEval, .obj (.ctor hget hkey (by rw [hvsLen, hasLen]) hvrs), ext1⟩)
            (fun v hv => htg ▸ hTargetOfRhs v hv)
          exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval,
            (by rw [htg]; exact hbtvr), ext⟩
        cases htg : target with
        | bigNat =>
          simp only [htg] at hrhs
          obtain ⟨_, sM, _, hrhs⟩ := bBind_inv hrhs
          obtain ⟨argEs, sA, hmap, hrhs⟩ := bBind_inv hrhs
          obtain ⟨e0, sE, hco, hrhs⟩ := bBind_inv hrhs
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hrhs)
          obtain ⟨v, hE, hV, hB, ext⟩ := hObjCtor htg hmap hco
          exact ⟨v, hE, hV, hB, ext, fun _ _ ho => by cases ho⟩
        | base rb =>
          cases rb with
          | «enum» ind =>
            simp only [htg] at hrhs
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hrhs)
            have hrepEnum : repOf P cert feat ((cert.fn fid).var xBind) = .enum ind :=
              hrepBind.symm.trans (varBigRep_eq_base_inv_w htg)
            have ⟨hσEq, _⟩ := repOf_eq_enum_inv_w hrepEnum
            rw [hσEq] at hRhsOk
            obtain ⟨ks, rfl, hE, hcMem⟩ := rhsOk_ctor_enum_inv_w hRhsOk
            simp only [qualifyExprF, qualifyExpr, qualifyName_enumName, Option.map_some, Aiur.Generic.Expr.map, List.map_nil] at ev
            obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev; cases hargs
            have har0 : entry.arity = 0 := by simpa using hasLen.symm
            have hEval : Fir.evalRhs P ρ (.ctor c []) = .ok (.ctor c []) := by simp [Fir.evalRhs, Fir.evalArgs, hcAr, har0]
            refine ⟨.ctor c [], hEval, hσEq ▸ Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval, ?_, Heap.Extends.refl _, fun _ _ ho => by cases ho⟩
            change BTVR P cert plan fast h target (.ctor c []) (.construct (enumQName ind) (ctorNameOf idx entry.key) [])
            rw [htg, hkey]; exact .enumVal hE hcMem hget hkey har0
          | data d =>
            simp only [htg] at hrhs
            cases hD : cx.fast.datasArr[d]? with
            | none => simp only [hD] at hrhs; exact False.elim (bLift_throw_false (st := st) hrhs (fun _ _ => rfl))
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
                  ∃ ci fl fes, dataCtorIdxPub D c.key = some (ci, fl) ∧
                    ((as.zip fl).zipIdx.mapM (m := BLowerM) fun ((a, sh), fi) => do
                      let fr := cx.dataFieldRep d ci fi sh
                      let ae ← tArgBigE cx vm a fr
                      pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae else ae)) st = .ok (fes, st') ∧
                    res = (if cx.isPtrData d then Aiur.Generic.Expr.store (.construct (dataName d) (some []) (ctorNameOf idx entry.key) fes)
                           else .construct (dataName d) (some []) (ctorNameOf idx entry.key) fes) ∧ xOff? = none := by
                intro fD errM mkRes h0 hfD ⟨msg, herr⟩ hmk; rw [hfD] at h0
                cases hci : dataCtorIdxPub D c.key with
                | none => simp only [hci] at h0; rw [herr] at h0; cases h0
                | some cifl =>
                  rcases cifl with ⟨ci, fl⟩; simp only [hci] at h0
                  obtain ⟨fes, sF, hmap, h0⟩ := bBind_inv h0; rw [hmk] at h0
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
                  exact ⟨ci, fl, fes, rfl, hmap, rfl, rfl⟩
              obtain ⟨ci, fl, fes, hci, hmap, rfl, rfl⟩ := hStepData hrhs
                (dataCtorIdx_poly _ fun _ _ => ⟨_, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩) ⟨_, rfl⟩ (fun _ _ => rfl)
              obtain ⟨D2, hD2, hctEq⟩ := fastRepEnvWordOk_datasArr_some_inv hfok hD
              have hciGet : D2.ctors[ci]? = some (c.key, fl) := hctEq ▸ dataCtorIdxPub_sound hci
              have hflMem : (c.key, fl) ∈ D2.ctors := List.mem_of_getElem? hciGet
              have hrepData : repOf P cert feat ((cert.fn fid).var xBind) = .data d :=
                hrepBind.symm.trans (varBigRep_eq_base_inv_w htg)
              have ⟨hσEq, hvdD⟩ := repOf_eq_data_inv_w hrepData
              rw [hσEq] at hRhsOk
              obtain ⟨D', fl', hD', hcMem', hargsOk⟩ := rhsOk_ctor_data_inv_w hRhsOk
              rw [hD2, Option.some.injEq] at hD'; subst hD'
              have hflEq : fl' = fl := hwf d D2 hD2 c.key fl' fl hcMem' hflMem; subst fl'
              have ⟨hPre, ws, hargsEv, hwrap⟩ : ∃ hPre ws,
                  EvalArgsN world dDepth [] locals (fes.map (qualifyExprF F)) h ws hPre ∧
                  ((fast.isPtrData d = false ∧ h' = hPre ∧ r = .construct (dataQName d) (ctorNameOf idx entry.key) ws) ∨
                   (fast.isPtrData d = true ∧ h' = hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) ws] ∧
                      r = .ptr (.enum (dataQName d)) hPre.length)) := by
                cases hptr : fast.isPtrData d with
                | false =>
                  simp only [cx, BigCx.isPtrData, hptr, Bool.false_eq_true, ↓reduceIte, qualifyExprF,
                    qualifyExpr, qualifyName_dataName, Option.map_some, Aiur.Generic.Expr.map, List.map_map] at ev
                  obtain ⟨ws, hargsEv, rfl⟩ := evalExprN_construct_inv ev; exact ⟨h', ws, hargsEv, Or.inl ⟨rfl, rfl, rfl⟩⟩
                | true =>
                  simp only [cx, BigCx.isPtrData, hptr, ↓reduceIte, qualifyExprF, qualifyExpr,
                    qualifyName_dataName, Option.map_some, Aiur.Generic.Expr.map, List.map_map] at ev
                  obtain ⟨wNode, hPre, evNode, rfl, rfl⟩ := evalExprN_store_inv ev
                  obtain ⟨ws, hargsEv, rfl⟩ := evalExprN_construct_inv evNode
                  exact ⟨hPre, ws, hargsEv, Or.inr ⟨rfl, rfl, by simp only [Value.type]⟩⟩
              have hfieldEv : ∀ (as' : List Arg) (fl0 : List Shape) (start : Nat) (sA sB : BState)
                  (es' : List Lower.Expr) (hA hB : Heap F) (ws' : List (SourceValue F)),
                  (∀ sh ∈ fl0, sh ∈ fl) → Fir.Shape.ArgsOk (cert.fn fid) as' fl0 →
                  (((as'.zip fl0).zipIdx start).mapM (m := BLowerM) fun ((a0, sh), fi) => do
                    let fr := cx.dataFieldRep d ci fi sh
                    let ae ← tArgBigE cx vm a0 fr
                    pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae else ae)) sA = .ok (es', sB) →
                  DemandLe sB.base.demand lp.demand → BFlagsLe sB ps.stFinal →
                  BEnvRel P cert plan fast hA vm ρ locals →
                  EvalArgsN world dDepth [] locals (es'.map (qualifyExprF F)) hA ws' hB →
                  ∃ vs', Fir.evalArgs ρ as' = some vs' ∧ BTVRDataFields P cert plan fast hB d ci start fl0 vs' ws' ∧ Heap.Extends hA hB := by
                intro as'; induction as' with
                | nil =>
                  intro fl0 start sA sB es' hA hB ws' _ haOk hm0 _ _ _ evA; cases haOk
                  simp only [List.zip_nil_left, List.zipIdx_nil, List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
                  obtain ⟨rfl, rfl⟩ := hm0; cases evA; exact ⟨[], rfl, .nil, Heap.Extends.refl _⟩
                | cons a0 at_ iha =>
                  intro fl0 start sA sB es' hA hB ws' hsub haOk hm0 hdemB hflB henvA evA
                  cases haOk with | @cons _ sh _ sht ha1 haRest =>
                  simp only [List.zip_cons_cons, List.zipIdx_cons, List.mapM_cons] at hm0
                  obtain ⟨fe1, sMid, hfe1, hm0⟩ := bBind_inv hm0
                  obtain ⟨fet, sEnd, hfet, hm0⟩ := bBind_inv hm0
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm0)
                  obtain ⟨ae, sMid', hae, hfe1⟩ := bBind_inv hfe1
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hfe1)
                  have hleRest : BStateLe sMid' sEnd := by
                    have aux : ∀ (prs : List ((Arg × Shape) × Nat)) (x0 x1 : BState) (es0 : List Lower.Expr),
                        (prs.mapM (m := BLowerM) fun ((a1, sh1), fi1) => do
                          let fr := cx.dataFieldRep d ci fi1 sh1; let ae1 ← tArgBigE cx vm a1 fr
                          pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae1 else ae1)) x0 = .ok (es0, x1) → BStateLe x0 x1 := by
                      intro prs; induction prs with
                      | nil => intro x0 x1 es0 hm'; simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'; obtain ⟨_, rfl⟩ := hm'; exact BStateLe.refl _
                      | cons p0 pt0 ihp0 =>
                        intro x0 x1 es0 hm'; rw [List.mapM_cons] at hm'
                        obtain ⟨_, xa, hxa, hm'⟩ := bBind_inv hm'; obtain ⟨_, xb, hxb, hm'⟩ := bBind_inv hm'
                        obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm')
                        obtain ⟨_, xa', hae', hxa⟩ := bBind_inv hxa; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hxa)
                        exact (tArgBigE_spec hae').1.trans (ihp0 xa' xb _ hxb)
                    exact aux _ sMid' sEnd fet hfet
                  simp only [List.map_cons] at evA; cases evA with | cons ev1 evRest =>
                  rename_i w1 hMid wsRest
                  have hrepSh := (fastRepEnvWordOk_dataField hfok hD2 hflMem).2 sh (hsub sh List.mem_cons_self)
                  have hfrEq : cx.dataFieldRep d ci start sh = bigDataFieldRep plan fast d ci start sh := rfl
                  have hu32F : ((∃ x nx, a0 = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨
                      cx.dataFieldRep d ci start sh = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
                    rintro (⟨_, _, _, hlu⟩ | hfw32)
                    · exact hu32Vm hlu
                    · have hshW32 : repOf P cert feat sh = .w32 := by
                        rw [hfrEq] at hfw32; unfold bigDataFieldRep at hfw32; rw [hrepSh] at hfw32
                        cases hr0 : repOf P cert feat sh with
                        | nat _ => rw [hr0] at hfw32; split at hfw32 <;> cases hfw32
                        | w32 => rfl
                        | _ => rw [hr0] at hfw32; cases hfw32
                      exact hTierOfUses (programUsesW32Any_of_validData_field hD2 hvdD hflMem (hsub sh List.mem_cons_self) hshW32)
                  have hptrEq : cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci start sh) =
                      bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci start sh) := by
                    rw [hfrEq]; unfold BigCx.dataFieldNeedsPtr bigDataFieldNeedsPtr
                    cases bigDataFieldRep plan fast d ci start sh <;> rfl
                  cases hp : bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci start sh) with
                  | false =>
                    rw [hptrEq, hp] at ev1; simp only [Bool.false_eq_true, ↓reduceIte] at ev1
                    obtain ⟨v1, hv1Ev, hbtvr1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf hu32F hae
                      (hleRest.base.demand.trans hdemB) (hleRest.flags.trans hflB) henvA ev1
                      (fun v hv => BCoerceTargetOkWord.of_valOk_field (Fir.Proof.Shape.argSound hEnvOk ha1 hv) hrepSh)
                    obtain ⟨vsRest, hvsRest, hdfRest, extRest⟩ := iha sht (start + 1) sMid' sEnd fet hMid hB wsRest
                      (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs')) haRest hfet hdemB hflB (henvA.extend ext1) evRest
                    exact ⟨v1 :: vsRest, by rw [Fir.evalArgs_cons, hv1Ev, hvsRest]; rfl, .consInline hp (hbtvr1.extend extRest) hdfRest, ext1.trans extRest⟩
                  | true =>
                    rw [hptrEq, hp] at ev1; simp only [↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev1
                    obtain ⟨wTyped, hPre1, evTy, rfl, rfl⟩ := evalExprN_store_inv ev1
                    obtain ⟨v1, hv1Ev, hbtvr1, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf hu32F hae
                      (hleRest.base.demand.trans hdemB) (hleRest.flags.trans hflB) henvA evTy
                      (fun v hv => BCoerceTargetOkWord.of_valOk_field (Fir.Proof.Shape.argSound hEnvOk ha1 hv) hrepSh)
                    have extSt : Heap.Extends hA (hPre1 ++ [wTyped]) := ext1.trans (Heap.Extends.append_right hPre1 [wTyped])
                    obtain ⟨vsRest, hvsRest, hdfRest, extRest⟩ := iha sht (start + 1) sMid' sEnd fet (hPre1 ++ [wTyped]) hB wsRest
                      (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs')) haRest hfet hdemB hflB (henvA.extend extSt) evRest
                    have hatAddr : hB[hPre1.length]? = some wTyped := extRest.getElem?_eq (by simp)
                    exact ⟨v1 :: vsRest, by rw [Fir.evalArgs_cons, hv1Ev, hvsRest]; rfl,
                      .consPtr hp hatAddr (hbtvr1.extend ((Heap.Extends.append_right hPre1 [wTyped]).trans extRest)) hdfRest, extSt.trans extRest⟩
              obtain ⟨vs, hvsEv, hdf, ext⟩ := hfieldEv as fl 0 st st' fes h hPre ws (fun _ hx => hx) hargsOk hmap hdem hfl henv hargsEv
              have ⟨hvsFl, _⟩ := hdf.length_eq; have hvsLen := hAuxLen as vs hvsEv
              have hEval : Fir.evalRhs P ρ (.ctor c as) = .ok (.ctor c vs) := by simp [Fir.evalRhs, hvsEv, hvsLen, hasLen, hcAr]
              rcases hwrap with ⟨hnp, rfl, rfl⟩ | ⟨hp, rfl, rfl⟩
              · refine ⟨.ctor c vs, hEval, hσEq ▸ Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval, ?_, ext, fun _ _ ho => by cases ho⟩
                change BTVR P cert plan fast _ target _ _; rw [htg, hkey]
                exact .dataVal hnp hD2 hciGet hget hkey (by omega) (by omega) hdf
              · have extSt : Heap.Extends hPre (hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) ws]) := Heap.Extends.append_right hPre _
                have hat : (hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) ws])[hPre.length]? =
                    some (.construct (dataQName d) (ctorNameOf idx entry.key) ws) := by simp
                refine ⟨.ctor c vs, hEval, hσEq ▸ Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval, ?_, ext.trans extSt, fun _ _ ho => by cases ho⟩
                change BTVR P cert plan fast _ target _ _; rw [htg]
                exact .dataPtrVal hp (by rw [← hkey]; exact hat) hD2 hciGet hget hkey (by omega) (by omega) (hdf.extend extSt)
          | irr | nat _ | w8 | w16 | w32 | w64 | obj =>
            simp only [htg] at hrhs
            obtain ⟨_, sM, _, hrhs⟩ := bBind_inv hrhs
            obtain ⟨argEs, sA, hmap, hrhs⟩ := bBind_inv hrhs
            obtain ⟨e0, sE, hco, hrhs⟩ := bBind_inv hrhs
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hrhs)
            obtain ⟨v, hE, hV, hB, ext⟩ := hObjCtor htg hmap hco
            exact ⟨v, hE, hV, hB, ext, fun _ _ ho => by cases ho⟩
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at hrhs
        obtain ⟨_, _, h1, _⟩ := bBind_inv hrhs
        exact False.elim (bLift_throw_false (st := st) h1 (fun _ _ => rfl))
  | proj x c i =>
    have hceEq : fast.ctorEntry? P c = ctorEntry? P c := by simpa [bigWordAllowedRhs, beq_iff_eq] using hallow
    have hrhs0 := hrhs
    unfold tRhsBigE at hrhs
    cases hlook : vm.lookup x with
    | none => simp only [hlook] at hrhs; exact False.elim (bLift_throw_false (st := st) hrhs (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩; simp only [hlook] at hrhs
      have ⟨hrxVar, hrepXFast⟩ := hvmRep x nx rx hlook
      cases rx with
      | bigNat =>
        by_cases hsc : (cx.base.P.known.natSucc == some c && i == 0) = true
        · simp only [hsc, ↓reduceIte] at hrhs; simp only [Bool.and_eq_true, beq_iff_eq] at hsc; obtain ⟨hns, rfl⟩ := hsc
          dsimp only [cx] at hns
          obtain ⟨_, s1, _, hrhs⟩ := bBind_inv hrhs
          have hu32Co : (BigRep.bigNat = .base .w32 ∨ target = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
            rintro (h1 | h2)
            · cases h1
            · exact hu32Target h2
          by_cases hnzx : nz.contains x = true
          · simp only [hnzx, ↓reduceIte] at hrhs
            obtain ⟨e1, s2, hco, hrhs⟩ := bBind_inv hrhs
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hrhs)
            obtain ⟨n, hρx, hpos⟩ := hnz x (List.contains_iff_mem.mp hnzx)
            have hEval : Fir.evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat (n - 1))) := by
              cases n with | zero => omega | succ m => simp [Fir.evalRhs, hρx, Fir.Val.asCtor, hns, Sem.Result.ofOption]
            obtain ⟨v, hvEval, hbtvr, ext⟩ := eval_coerceBigE_word fc ww ps hbw hwf hu32Co hco hdem hfl ev
              (Q := fun v => Fir.evalRhs P ρ (.proj x c 0) = .ok v)
              (fun w0 hm evDec => by
                simp only [callE, vE, qualifyExprF, qualifyExpr, show qualifyName "KernelPrim::klimbs_dec" = "KernelPrim::klimbs_dec" from rfl,
                  Option.map_some, Aiur.Generic.Expr.map, List.map] at evDec
                obtain ⟨_, vp, hm1, _, evV, hcal⟩ := evalExprN_call1_inv evDec
                obtain ⟨hloc, _⟩ := evalExprN_var_inv evV; subst hm1
                obtain ⟨v0, hρ0, hb0⟩ := henv.rel x nx .bigNat vp hlook hloc
                rw [hρx, Option.some.injEq] at hρ0; subst hρ0
                obtain ⟨n', hEq, hp⟩ := BTVR_bigNat_inv hb0; cases hEq
                obtain ⟨ext1, hr'⟩ := kp.nat_pred n vp h w0 hm hp hcal.toEvalFn
                exact ⟨.lit (.nat (n - 1)), hEval, .bigNat hr'.toRepLimbs, ext1⟩) hTargetOfRhs
            exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, hbtvr, ext, fun _ _ ho => by cases ho⟩
          · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs
            obtain ⟨tr, s2, htr, hrhs⟩ := bBind_inv hrhs
            obtain ⟨e1, s3, hco, hrhs⟩ := bBind_inv hrhs
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hrhs)
            have htrp := (bTrapE_poly_isTrap_w htr (fun _ _ _ => ⟨_, rfl, rfl⟩)).1
            obtain ⟨v, hvEval, hbtvr, ext⟩ := eval_coerceBigE_word fc ww ps hbw hwf hu32Co hco hdem hfl ev
              (Q := fun v => Fir.evalRhs P ρ (.proj x c 0) = .ok v)
              (fun w0 hm evMatch => by
                obtain ⟨vz, hm1, evZ, hbr⟩ := evalExprN_match_lit_wild_inv evMatch
                simp only [callE, vE, qualifyExprF, qualifyExpr, show qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" from rfl,
                  Option.map_some, Aiur.Generic.Expr.map, List.map] at evZ
                obtain ⟨_, vp, hmX, _, evV, hcalZ⟩ := evalExprN_call1_inv evZ
                obtain ⟨hloc, _⟩ := evalExprN_var_inv evV; subst hmX
                obtain ⟨v0, hρ0, hb0⟩ := henv.rel x nx .bigNat vp hlook hloc
                obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hb0
                obtain ⟨rfl, _⟩ := kp.nat_is_zero n vp h _ _ hp hcalZ.toEvalFn; subst hm1
                rcases hbr with ⟨hz0, evDec⟩ | ⟨_, evTr⟩
                · cases n with
                  | zero => simp at hz0
                  | succ m =>
                    simp only [callE, vE, qualifyExprF, qualifyExpr, show qualifyName "KernelPrim::klimbs_dec" = "KernelPrim::klimbs_dec" from rfl,
                      Option.map_some, Aiur.Generic.Expr.map, List.map] at evDec
                    obtain ⟨_, vp2, hm2, _, evV2, hcalD⟩ := evalExprN_call1_inv evDec
                    obtain ⟨hloc2, _⟩ := evalExprN_var_inv evV2; subst hm2
                    rw [hloc, Option.some.injEq, Prod.mk.injEq] at hloc2; obtain ⟨_, rfl⟩ := hloc2
                    obtain ⟨ext1, hr'⟩ := kp.nat_pred (m + 1) vp h w0 hm hp hcalD.toEvalFn
                    have hEval : Fir.evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat m)) := by
                      simp [Fir.evalRhs, hρ0, Fir.Val.asCtor, hns, Sem.Result.ofOption]
                    exact ⟨.lit (.nat m), hEval, .bigNat (by simpa using hr'.toRepLimbs), ext1⟩
                · exact False.elim (evalExprN_of_isTrapExpr htrp evTr)) hTargetOfRhs
            exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, hbtvr, ext, fun _ _ ho => by cases ho⟩
        · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hrhs
          obtain ⟨tr, s1, htr, hrhs⟩ := bBind_inv hrhs
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hrhs)
          exact False.elim (evalExprN_of_isTrapExpr (bTrapE_poly_isTrap_w htr (fun _ _ _ => ⟨_, rfl, rfl⟩)).1 ev)
      | base rb =>
        cases rb with
        | irr | «enum» _ | w32 | w64 =>
          obtain ⟨tr, s1, htr, hrhs⟩ := bBind_inv hrhs
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hrhs)
          exact False.elim (evalExprN_of_isTrapExpr (bTrapE_poly_isTrap_w htr (fun _ _ _ => ⟨_, rfl, rfl⟩)).1 ev)
        | nat b | w8 | w16 =>
          by_cases hsc : (cx.base.P.known.natSucc == some c && i == 0) = true
          · simp only [hsc, ↓reduceIte] at hrhs; simp only [Bool.and_eq_true, beq_iff_eq] at hsc; obtain ⟨hns, rfl⟩ := hsc
            dsimp only [cx] at hns
            by_cases hnzx : nz.contains x = true
            · simp only [hnzx, ↓reduceIte] at hrhs
              obtain ⟨n, hρx, hpos⟩ := hnz x (List.contains_iff_mem.mp hnzx)
              have hEval : Fir.evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat (n - 1))) := by
                cases n with | zero => omega | succ m => simp [Fir.evalRhs, hρx, Fir.Val.asCtor, hns, Sem.Result.ofOption]
              obtain ⟨hnLim, hbtvr, ext, hoffW⟩ := eval_stepDownBigNat_word_poly fc ww ps hbw hwf hrhs
                (fun _ _ _ _ _ _ _ => rfl) hlook rfl
                (fun rb0 hrb0 => by cases hrb0; exact hrepXFast.symm.trans (varBigRep_eq_base_inv_w hrxVar.symm))
                hEnvOk hu32Target hdem hfl henv hoffs hρx hpos ev (hTargetOfRhs _ hEval)
              refine ⟨.lit (.nat (n - 1)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval, hbtvr, ext, fun baseNm d ho => ?_⟩
              obtain ⟨hmemBase, hbase⟩ := hoffW baseNm d ho
              refine ⟨?_, n - 1, rfl, by omega, hbase⟩
              rcases hmemBase with rfl | hmemO
              · exact Or.inl (List.mem_map.mpr ⟨(x, baseNm, _), mem_of_lookup_eq_some_w hlook, rfl⟩)
              · exact Or.inr hmemO
            · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs
              obtain ⟨tr, s1, htr, hrhs⟩ := bBind_inv hrhs
              obtain ⟨e1, s2, hco, hrhs⟩ := bBind_inv hrhs
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hrhs)
              have htrp := (bTrapE_poly_isTrap_w htr (fun _ _ _ => ⟨_, rfl, rfl⟩)).1
              obtain ⟨v, hvEval, hbtvr, ext⟩ := eval_coerceBigE_word fc ww ps hbw hwf
                (fun h => h.elim (fun h1 => by cases h1) hu32Target) hco hdem hfl ev
                (Q := fun v => Fir.evalRhs P ρ (.proj x c 0) = .ok v)
                (fun w0 hm evMatch => by
                  obtain ⟨vx, hm1, evV, hbr⟩ := evalExprN_match_lit_wild_inv evMatch
                  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evV
                  obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evV
                  obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx _ vx hlook hloc
                  obtain ⟨n, hfb, hnLim, rfl, rfl⟩ := hbtvrX.fieldNat_inv rfl
                  rcases hbr with ⟨_, evTr⟩ | ⟨hne0, evSub⟩
                  · exact False.elim (evalExprN_of_isTrapExpr htrp evTr)
                  · have hpos : 0 < n := Nat.pos_of_ne_zero (fun hn0 => hne0 (by simp [hn0]))
                    simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
                    obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evSub
                    obtain ⟨hll, rfl⟩ := evalExprN_var_inv evL
                    rw [hloc, Option.some.injEq, Prod.mk.injEq] at hll; obtain ⟨_, rfl⟩ := hll
                    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
                    simp only [evalBinOp, Except.ok.injEq] at hsub; rw [← hsub, ← Nat.cast_sub hpos]
                    have hEval : Fir.evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat (n - 1))) := by
                      cases n with | zero => omega | succ m => simp [Fir.evalRhs, hρx, Fir.Val.asCtor, hns, Sem.Result.ofOption]
                    exact ⟨.lit (.nat (n - 1)), hEval, .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), Heap.Extends.refl _⟩) hTargetOfRhs
              exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, hbtvr, ext, fun _ _ ho => by cases ho⟩
          · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hrhs
            obtain ⟨tr, s1, htr, hrhs⟩ := bBind_inv hrhs
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hrhs)
            exact False.elim (evalExprN_of_isTrapExpr (bTrapE_poly_isTrap_w htr (fun _ _ _ => ⟨_, rfl, rfl⟩)).1 ev)
        | data d =>
          cases hD : cx.fast.datasArr[d]? with
          | none => simp only [hD] at hrhs; exact False.elim (bLift_throw_false (st := st) hrhs (fun _ _ => rfl))
          | some D =>
            simp only [hD] at hrhs
            have hStepProj : ∀ {fD : DataDecl CtorKey → CtorKey → Option (Nat × List Shape)}
                {fF : BLowerM String} {fT : BigCx → BigRep → String → BLowerM Lower.Expr},
                (match fD D c with
                 | some (ci, fl) =>
                   match cx.fast.ctorEntry? cx.base.P c, fl[i]? with
                   | some (idx, entry), some sh => do
                     let nm := ctorNameOf idx entry.key
                     let fr := cx.dataFieldRep d ci i sh
                     let q ← fF
                     let body0 := if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.load (vE q) else vE q
                     let body ← coerceBigE cx fr target body0
                     let scrut : Lower.Expr :=
                       if cx.isPtrData d then match lookupLoaded loaded x d with | some vx => vE vx | none => .load (vE nx) else vE nx
                     let pats := (List.range entry.arity).map fun j => if j = i then Aiur.Generic.Pattern.bind q else .wildcard
                     pure (matchE scrut [(.construct (.named (dataName d) []) nm pats, body)], (none : Option (String × Nat)))
                   | _, _ => do pure (← fT cx target "projection of missing data field", none)
                 | none => do pure (← fT cx target "projection of missing data ctor", none)) st = .ok ((res, xOff?), st') →
                (∀ D0 k0, fD D0 k0 = dataCtorIdxPub D0 k0) →
                (∀ s, fF s = .ok (localName s.base.nextLocal, { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })) →
                (∀ r' m' s0 e0 s1, fT cx r' m' s0 = .ok (e0, s1) → TypedBackward.isTrapExpr e0) →
                ∃ ci fl idx entry sh q sQ body, dataCtorIdxPub D c = some (ci, fl) ∧
                  cx.fast.ctorEntry? cx.base.P c = some (idx, entry) ∧ fl[i]? = some sh ∧
                  coerceBigE cx (cx.dataFieldRep d ci i sh) target
                    (if cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci i sh) then .load (vE q) else vE q) sQ = .ok (body, st') ∧
                  res = matchE (if cx.isPtrData d then match lookupLoaded loaded x d with | some vx => vE vx | none => .load (vE nx) else vE nx)
                    [(.construct (.named (dataName d) []) (ctorNameOf idx entry.key)
                      ((List.range entry.arity).map fun j => if j = i then .bind q else .wildcard), body)] ∧ xOff? = none := by
              intro fD fF fT h0 hfD hfF hfT; rw [hfD] at h0
              cases hci : dataCtorIdxPub D c with
              | none =>
                simp only [hci] at h0; obtain ⟨tr, _, htr, h0⟩ := bBind_inv h0
                obtain ⟨⟨rfl, _⟩, _⟩ := Prod.mk.inj (Except.ok.inj h0); exact False.elim (evalExprN_of_isTrapExpr (hfT _ _ _ _ _ htr) ev)
              | some cifl =>
                rcases cifl with ⟨ci, fl⟩; simp only [hci] at h0
                cases hce : cx.fast.ctorEntry? cx.base.P c with
                | none =>
                  simp only [hce] at h0; obtain ⟨tr, _, htr, h0⟩ := bBind_inv h0
                  obtain ⟨⟨rfl, _⟩, _⟩ := Prod.mk.inj (Except.ok.inj h0); exact False.elim (evalExprN_of_isTrapExpr (hfT _ _ _ _ _ htr) ev)
                | some ie =>
                  rcases ie with ⟨idx, entry⟩
                  cases hfli : fl[i]? with
                  | none =>
                    simp only [hce, hfli] at h0; obtain ⟨tr, _, htr, h0⟩ := bBind_inv h0
                    obtain ⟨⟨rfl, _⟩, _⟩ := Prod.mk.inj (Except.ok.inj h0); exact False.elim (evalExprN_of_isTrapExpr (hfT _ _ _ _ _ htr) ev)
                  | some sh =>
                    simp only [hce, hfli] at h0
                    obtain ⟨q, sQ, hq, h0⟩ := bBind_inv h0; obtain ⟨body, sB, hco, h0⟩ := bBind_inv h0
                    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
                    exact ⟨ci, fl, idx, entry, sh, q, sQ, body, rfl, rfl, hfli, hco, rfl, rfl⟩
            obtain ⟨ci, fl, idx, entry, sh, q, sQ, body, hci, hce, hfli, hco, rfl, rfl⟩ :=
              hStepProj hrhs (dataCtorIdx_poly _ fun _ _ => ⟨_, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩) (fun _ => rfl)
                (fun _ _ _ _ _ htr => (bTrapE_poly_isTrap_w htr (fun _ _ _ => ⟨_, rfl, rfl⟩)).1)
            obtain ⟨D2, hD2, hctEq⟩ := fastRepEnvWordOk_datasArr_some_inv hfok hD
            have hciGet : D2.ctors[ci]? = some (c, fl) := hctEq ▸ dataCtorIdxPub_sound hci
            have hflMem : (c, fl) ∈ D2.ctors := List.mem_of_getElem? hciGet
            have hrepXData : repOf P cert feat ((cert.fn fid).var x) = .data d :=
              hrepXFast.symm.trans (varBigRep_eq_base_inv_w hrxVar.symm)
            have hvdD : validData P cert d = true := (repOf_eq_data_inv_w hrepXData).2
            simp only [matchE, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, qualifyName_dataName,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨wx, hm, bs, armB, evX, hsel, evB⟩ := evalExprN_match_inv ev
            have ⟨hmEq, vxFir, hρx, hnode⟩ : hm = h ∧ ∃ vxFir, ρ.get? x = some vxFir ∧ BTVRDataNode P cert plan fast h d vxFir wx := by
              cases hptr : fast.isPtrData d with
              | false =>
                simp only [cx, BigCx.isPtrData, hptr, Bool.false_eq_true, ↓reduceIte, vE, qualifyExpr, Aiur.Generic.Expr.map] at evX
                obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evX
                obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx (.base (.data d)) wx hlook hloc
                exact ⟨rfl, vxFir, hρx, BTVR_data_noPtr_inv hptr hbtvrX⟩
              | true =>
                simp only [cx, BigCx.isPtrData, hptr, ↓reduceIte] at evX
                cases hll : lookupLoaded loaded x d with
                | some vx =>
                  simp only [hll, vE, qualifyExpr, Aiur.Generic.Expr.map] at evX
                  obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evX
                  obtain ⟨_, vxFir, nd0, _, _, hρx, hloc0, hnd0⟩ := hloaded x vx d (lookupLoaded_eq_some hll)
                  rw [hloc0, Option.some.injEq, Prod.mk.injEq] at hloc; obtain ⟨_, rfl⟩ := hloc
                  exact ⟨rfl, vxFir, hρx, hnd0⟩
                | none => simp only [hll] at evX; exact evalExprN_load_ptr_data_w hlook hptr henv evX
            subst hm
            obtain ⟨ci', D', c', fl', idx', entry', fs, ws, hD', hci'Get, hget', hkey', hflen, hfllen, hfields, rfl, rfl⟩ := hnode
            rw [hD2, Option.some.injEq] at hD'; subst hD'
            have hpatMap :
                List.map (Aiur.Generic.Pattern.map Nat.cast) (List.map qualifyPat (List.map (fun j => if j = i then (Aiur.Generic.Pattern.bind q : Lower.Pat) else .wildcard) (List.range entry.arity))) =
                (List.range entry.arity).map fun j => if 0 + j = i then (Aiur.Generic.Pattern.bind q : Aiur.Generic.Pattern F) else .wildcard := by
              rw [List.map_map, List.map_map]; apply List.map_congr_left
              intro j _; simp only [Function.comp_def, Nat.zero_add]; split <;> simp [qualifyPat, Aiur.Generic.Pattern.map]
            simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
              Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, hpatMap, List.length_map, List.length_range,
              bne_self_eq_false, Bool.false_or, bind, Except.bind, pure, Except.pure] at hsel
            by_cases hcond : (ctorNameOf idx' c'.key != ctorNameOf idx entry.key || entry.arity != ws.length) = true
            · simp [hcond] at hsel
            · have hcf0 : (ctorNameOf idx' c'.key != ctorNameOf idx entry.key || entry.arity != ws.length) = false := Bool.eq_false_iff.mpr hcond
              rw [hcf0] at hsel; simp only [Bool.false_eq_true, ↓reduceIte, matchListWith_attach_eq_w] at hsel
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0; obtain ⟨hnmEq, harEq⟩ := hcf0
              have hceStd : ctorEntry? P c = some (idx, entry) := hceEq.symm.trans hce
              obtain ⟨hget, hkey⟩ := ctorEntry?_sound hceStd
              obtain ⟨rfl, hc'KeyEq⟩ := objCtorNames_idx_inj_w hnd hget' hget hkey' rfl hnmEq
              have hc'c : c'.key = c := hc'KeyEq.trans hkey
              rw [hget', Option.some.injEq] at hget; subst hget
              obtain ⟨rfl, rfl⟩ := dataCtorsNodup_idx_eq hdn hD2 (hc'c ▸ hci'Get) hciGet
              have hiLt : i < entry'.arity := by have := (List.getElem?_eq_some_iff.mp hfli).1; omega
              cases hml : matchListWith (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
                  ((List.range entry'.arity).map fun j => if 0 + j = i then (Aiur.Generic.Pattern.bind q : Aiur.Generic.Pattern F) else .wildcard) ws with
              | error _ => rw [hml] at hsel; cases hsel
              | ok o => cases o with
                | none => rw [hml] at hsel; cases hsel
                | some bs0 =>
                  simp only [hml, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel; obtain ⟨rfl, rfl⟩ := hsel
                  obtain ⟨wRaw, hwsi, rfl⟩ := (matchListWith_proj_w q entry'.arity 0 i ws bs0 harEq.symm hml).2 (Nat.zero_le i) (by omega)
                  simp only [Nat.sub_zero] at hwsi
                  obtain ⟨fi, hfsi, hfieldRel⟩ := hfields.getElem?_some hfli hwsi; simp only [Nat.zero_add] at hfieldRel
                  have hEval : Fir.evalRhs P ρ (.proj x c i) = .ok fi := by
                    simp [Fir.evalRhs, hρx, Fir.Val.asCtor, hc'c, hfsi, Sem.Result.ofOption]
                  have hrepSh := (fastRepEnvWordOk_dataField hfok hD2 hflMem).2 sh (List.mem_of_getElem? hfli)
                  have hu32Co : (cx.dataFieldRep d ci' i sh = .base .w32 ∨ target = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
                    rintro (hfw32 | ht)
                    · have hshW32 : repOf P cert feat sh = .w32 := by
                        change bigDataFieldRep plan fast d ci' i sh = .base .w32 at hfw32
                        unfold bigDataFieldRep at hfw32; rw [hrepSh] at hfw32
                        cases hr0 : repOf P cert feat sh with
                        | nat _ => rw [hr0] at hfw32; split at hfw32 <;> cases hfw32
                        | w32 => rfl
                        | _ => rw [hr0] at hfw32; cases hfw32
                      exact hTierOfUses (programUsesW32Any_of_validData_field hD2 hvdD hflMem (List.mem_of_getElem? hfli) hshW32)
                    · exact hu32Target ht
                  have hptrEq : cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci' i sh) =
                      bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci' i sh) := by
                    change BigCx.dataFieldNeedsPtr cx d (bigDataFieldRep plan fast d ci' i sh) = _
                    unfold BigCx.dataFieldNeedsPtr bigDataFieldNeedsPtr
                    cases bigDataFieldRep plan fast d ci' i sh <;> rfl
                  obtain ⟨vOut, hvOutEq, hbtvrOut, extOut⟩ := eval_coerceBigE_word fc ww ps hbw hwf hu32Co hco hdem hfl evB
                    (Q := fun v => v = fi)
                    (fun w0 hm0 evRaw => by
                      rw [hptrEq] at evRaw
                      rcases hfieldRel with ⟨hnp, hbtvrF⟩ | ⟨hp, addr, wDeref, rfl, hatA, hbtvrF⟩
                      · simp only [hnp, Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRaw
                        obtain ⟨hlq, rfl⟩ := evalExprN_var_inv evRaw
                        simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlq
                        obtain ⟨_, rfl⟩ := hlq; exact ⟨fi, rfl, hbtvrF, Heap.Extends.refl _⟩
                      · simp only [hp, ↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRaw
                        obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv evRaw; obtain ⟨hlq, rfl⟩ := evalExprN_var_inv evV
                        simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlq
                        obtain ⟨_, rfl⟩ := hlq; simp [loadValue, hatA] at hload; subst hload; exact ⟨fi, rfl, hbtvrF, Heap.Extends.refl _⟩)
                    (fun _ heq => heq ▸ hTargetOfRhs fi hEval)
                  subst hvOutEq
                  exact ⟨vOut, hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval, hbtvrOut, extOut, fun _ _ ho => by cases ho⟩
        | obj =>
          have hu32Co : (BigRep.base .obj = .base .w32 ∨ target = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
            rintro (h1 | h2)
            · cases h1
            · exact hu32Target h2
          rcases tRhsBigE_proj_obj_inv_w hlook hrhs0 with
            ⟨hns, rfl, s5, qn, qbn, tr, hs5, htrp, hco, rfl⟩ | ⟨hnotSucc, s1, hco, rfl⟩
          · dsimp only [cx] at hns
            have hleCo := (coerceBigE_spec hco).1
            have hneedK2O : ps.stFinal.needKlimbsToObj = true := hfl.needKlimbsToObj (hleCo.flags.needKlimbsToObj hs5)
            obtain ⟨v, hvEval, hbtvr, ext⟩ := eval_coerceBigE_word fc ww ps hbw hwf hu32Co hco hdem hfl ev
              (Q := fun v => Fir.evalRhs P ρ (.proj x c 0) = .ok v)
              (fun w0 hm evMatch => by
                simp only [matchE, pN, pC, vE, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
                  Lower.qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evMatch
                obtain ⟨wx, hm1, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv evMatch
                obtain ⟨hloc, _⟩ := evalExprN_var_inv evX; subst hm1
                obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx (.base .obj) wx hlook hloc
                have hvr := BTVR_obj_inv hbtvrX
                cases hvr with
                | @nat n hn =>
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
                    Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil,
                    bne_self_eq_false, Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure] at hsel
                  simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  have evB' : EvalExprN world dDepth [] ([(qn, .field (n : F))] ++ locals)
                      (qualifyExprF F (matchE (vE qn) [(.literal 0, tr), (.wildcard, natE (subE (vE qn) (litE 1)))])) h w0 hm := by
                    simpa only [matchE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] using evB
                  obtain ⟨vq, hm2, evQ, hbr⟩ := evalExprN_match_lit_wild_inv evB'
                  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evQ
                  obtain ⟨hlq, rfl⟩ := evalExprN_var_inv evQ
                  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlq; obtain ⟨_, rfl⟩ := hlq
                  rcases hbr with ⟨_, evTr⟩ | ⟨hne0, evSubN⟩
                  · exact False.elim (evalExprN_of_isTrapExpr htrp evTr)
                  · have hpos : 0 < n := by by_contra hle; exact hne0 (by simp [show n = 0 by omega])
                    simp only [natE, mk, subE, vE, litE, qualifyExprF, qualifyExpr, Lower.qualifyName_obj, Option.map_some, Aiur.Generic.Expr.map, List.map] at evSubN
                    obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evSubN
                    cases hargs with
                    | cons evS htl =>
                      cases htl
                      obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evS
                      obtain ⟨hll, rfl⟩ := evalExprN_var_inv evL
                      simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hll; obtain ⟨_, rfl⟩ := hll
                      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
                      simp only [evalBinOp, Except.ok.injEq] at hsub; rw [← hsub, ← Nat.cast_sub hpos]
                      have hEval : Fir.evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat (n - 1))) := by
                        cases n with | zero => omega | succ m => simp [Fir.evalRhs, hρx, Fir.Val.asCtor, hns, Sem.Result.ofOption]
                      exact ⟨.lit (.nat (n - 1)), hEval, .obj (.nat (by omega)), Heap.Extends.refl _⟩
                | @natBig n vp hp =>
                  have hBNN : ("BN" != "N") = true := by decide
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
                    Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, hBNN,
                    bne_self_eq_false, Bool.false_or, Bool.true_or, Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure] at hsel
                  simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  have evB' : EvalExprN world dDepth [] ([(qbn, vp)] ++ locals)
                      (qualifyExprF F (matchE (callE "KernelPrim::klimbs_is_zero" [vE qbn])
                        [(.literal 0, callE "klimbs_to_obj" [callE "KernelPrim::klimbs_dec" [vE qbn]]), (.wildcard, tr)])) h w0 hm := by
                    simpa only [matchE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] using evB
                  obtain ⟨vz, hm2, evZ, hbr⟩ := evalExprN_match_lit_wild_inv evB'
                  simp only [callE, vE, qualifyExprF, qualifyExpr, show qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" from rfl,
                    Option.map_some, Aiur.Generic.Expr.map, List.map] at evZ
                  obtain ⟨_, vp1, hmQ, _, evQ, hcalZ⟩ := evalExprN_call1_inv evZ
                  obtain ⟨hlq, _⟩ := evalExprN_var_inv evQ; subst hmQ
                  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlq; obtain ⟨_, rfl⟩ := hlq
                  obtain ⟨rfl, _⟩ := kp.nat_is_zero n vp h _ _ hp hcalZ.toEvalFn; subst hm2
                  rcases hbr with ⟨hz0, evK⟩ | ⟨_, evTr⟩
                  · cases n with
                    | zero => simp at hz0
                    | succ m =>
                      simp only [callE, vE, qualifyExprF, qualifyExpr, show qualifyName "klimbs_to_obj" = qualified "klimbs_to_obj" from rfl,
                        show qualifyName "KernelPrim::klimbs_dec" = "KernelPrim::klimbs_dec" from rfl, Option.map_some, Aiur.Generic.Expr.map, List.map] at evK
                      obtain ⟨_, vd, hmd, _, evDec, hcalO⟩ := evalExprN_call1_inv evK
                      obtain ⟨_, vp2, hm2, _, evQ2, hcalD⟩ := evalExprN_call1_inv evDec
                      obtain ⟨hlq2, _⟩ := evalExprN_var_inv evQ2; subst hm2
                      simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlq2; obtain ⟨_, rfl⟩ := hlq2
                      obtain ⟨ext1, hr'⟩ := kp.nat_pred (m + 1) vp h vd hmd hp hcalD.toEvalFn
                      obtain ⟨ext2, hbvr⟩ := eval_klimbsToObj kp (ps.hasKlimbsSingleToObj ww.lw (Or.inl hneedK2O))
                        (ps.hasKlimbsToObj ww.lw (Or.inl hneedK2O)) (by simpa using hr'.toRepLimbs) hcalO.toEvalFn
                      subst ext2
                      have hEval : Fir.evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat m)) := by
                        simp [Fir.evalRhs, hρx, Fir.Val.asCtor, hns, Sem.Result.ofOption]
                      exact ⟨.lit (.nat m), hEval, .obj hbvr, ext1⟩
                  · exact False.elim (evalExprN_of_isTrapExpr htrp evTr)
                | erased =>
                  have hEN : ("E" != "N") = true := by decide
                  have hEBN : ("E" != "BN") = true := by decide
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
                    Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, hEN, hEBN,
                    bne_self_eq_false, Bool.false_or, Bool.true_or, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (evalExprN_of_isTrapExpr htrp evB)
                | str _ =>
                  have hSN : ("S" != "N") = true := by decide
                  have hSBN : ("S" != "BN") = true := by decide
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
                    Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, hSN, hSBN,
                    bne_self_eq_false, Bool.false_or, Bool.true_or, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (evalExprN_of_isTrapExpr htrp evB)
                | @ctor ci idx0 entry0 fs0 ps0 _ _ _ _ =>
                  have hCN := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx0 ci.key)
                  have hCBN := bne_iff_ne.mpr (ctorNameOf_ne_BN idx0 ci.key)
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
                    Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, hCN, hCBN,
                    bne_self_eq_false, Bool.false_or, Bool.true_or, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (evalExprN_of_isTrapExpr htrp evB)) hTargetOfRhs
            exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, hbtvr, ext, fun _ _ ho => by cases ho⟩
          · obtain ⟨v, hvEval, hbtvr, ext⟩ := eval_coerceBigE_word fc ww ps hbw hwf hu32Co hco hdem hfl ev
              (Q := fun v => Fir.evalRhs P ρ (.proj x c i) = .ok v)
              (fun w0 hm evP => by
                have hlocEx : ∃ wx, locals.find? (·.1 == nx) = some (nx, wx) := by
                  have hnsP : (P.known.natSucc == some c && i == 0) = false := hnotSucc
                  change EvalExprN world dDepth [] locals (qualifyExprF F (Lower.projE ⟨P⟩ nx c i)) h w0 hm at evP
                  unfold Lower.projE at evP; dsimp only [Lower.Cx.ctorEntry?] at evP
                  simp only [hnsP, Bool.false_eq_true, ↓reduceIte, List.append_nil] at evP
                  cases hce0 : Lower.ctorEntry? P c with
                  | none => simp only [hce0, List.isEmpty_nil, ↓reduceIte] at evP; exact False.elim (evalExprN_assert01_elim evP)
                  | some ie =>
                    rcases ie with ⟨idx, entry⟩; simp only [hce0] at evP
                    by_cases hi : i < entry.arity
                    · simp only [hi, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evP
                      obtain ⟨wx, _, _, _, evV, _, _⟩ := evalExprN_match_inv evP
                      obtain ⟨hloc, _⟩ := evalExprN_var_inv evV; exact ⟨wx, hloc⟩
                    · simp only [hi, ↓reduceIte, List.isEmpty_nil] at evP; exact False.elim (evalExprN_assert01_elim evP)
                obtain ⟨wx, hloc⟩ := hlocEx
                obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx (.base .obj) wx hlook hloc
                obtain ⟨c', fs, vi, hasCtor, rfl, hfsi, hbvrI, rfl⟩ := eval_projE_w hnd hnotSucc hloc (BTVR_obj_inv hbtvrX) evP
                have hEval : Fir.evalRhs P ρ (.proj x c' i) = .ok vi := by
                  simp [Fir.evalRhs, hρx, hasCtor, hfsi, Sem.Result.ofOption]
                exact ⟨vi, hEval, .obj hbvrI, Heap.Extends.refl _⟩) hTargetOfRhs
            exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, hbtvr, ext, fun _ _ ho => by cases ho⟩
  | prim op as =>
    unfold tRhsBigE at hrhs
    have hfallbackStep : ∀ {tg : BigRep}, target = tg →
        (tPrimBigE cx vm op as tg >>= fun e => pure (e, (none : Option (String × Nat)))) st = .ok ((res, xOff?), st') →
        ∃ v, Fir.evalRhs P ρ (.prim op as) = .ok v ∧
          Fir.Shape.ValOk cert dummyEnc ((cert.fn fid).var xBind) v ∧
          BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' ∧
          (∀ baseNm d, xOff? = some (baseNm, d) →
            (baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
            ∃ n, v = .lit (.nat n) ∧ n < natLimit ∧
              ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) → n + d < natLimit ∧ w = .field ((n + d : Nat) : F)) := by
      intro tg htg h0
      obtain ⟨e1, s1, hprim, h0⟩ := bBind_inv h0
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
      have hu32Prim : ((∃ a ∈ as, ∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨
          tg = .base .w32 ∨ ∃ w wop, op = .word w wop ∧ (w = .w32 ∨ wop.resultWidth w = .w32)) →
          lp.tier = .u32 ∨ lp.tier = .u64 := by
        rintro (⟨_, _, _, _, _, hlu⟩ | ht | ⟨w, wop, rfl, hw⟩)
        · exact hu32Vm hlu
        · exact hu32Target (htg.trans ht)
        · cases hU : programUsesW32Any P cert with
          | true => exact hTierOfUses hU
          | false =>
            have hne := (hw32Use hU).2.1 w wop as rfl
            rcases hw with h1 | h2
            · exact False.elim (hne.1 h1)
            · exact False.elim (hne.2 h2)
      have hWordArgsOk : ∀ w wop, op = .word w wop → WordArgsOk w wop ρ as := by
        intro w wop hop; subst hop
        simp only [bigWordAllowedRhs, wordRhsOk, Bool.and_eq_true] at hallow
        exact wordArgsOk_of_wordArgBoundOk hEnvOk hallow.2
      obtain ⟨v, hEval, hbtvr, ext⟩ := eval_tPrimBigE_word fc ww ps hbw hwf hu32Prim hlocVm hWordArgsOk
        hprim hdem hfl henv ev (fun v hv => htg ▸ hTargetOfRhs v hv)
      exact ⟨v, hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
        (by rw [htg]; exact hbtvr), ext, fun _ _ ho => by cases ho⟩
    have haddFast : ∀ (x : Var) (k b : Nat) (htg : target = .base (.nat b)),
        (∀ v, Fir.evalRhs P ρ (.prim .natAdd [.var x, .lit (.nat k)]) = .ok v → Fir.evalRhs P ρ (.prim op as) = .ok v) →
        (match offs.lookup x with
         | some (baseNm, d) =>
           if k ≤ d then
             if k == d then pure (vE baseNm, some (baseNm, 0))
             else pure (subE (vE baseNm) (litE (d - k)), some (baseNm, d - k))
           else do pure (← tPrimBigE cx vm op as (.base (.nat b)), none)
         | none => do pure (← tPrimBigE cx vm op as (.base (.nat b)), none)) st = .ok ((res, xOff?), st') →
        ∃ v, Fir.evalRhs P ρ (.prim op as) = .ok v ∧
          Fir.Shape.ValOk cert dummyEnc ((cert.fn fid).var xBind) v ∧
          BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' ∧
          (∀ baseNm d, xOff? = some (baseNm, d) →
            (baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
            ∃ n, v = .lit (.nat n) ∧ n < natLimit ∧
              ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) → n + d < natLimit ∧ w = .field ((n + d : Nat) : F)) := by
      intro x k b htg hEvalMap hmatch
      cases hl : offs.lookup x with
      | none => simp only [hl] at hmatch; exact hfallbackStep htg hmatch
      | some bd =>
        rcases bd with ⟨baseNm, d⟩; simp only [hl] at hmatch
        by_cases hkd : k ≤ d
        · simp only [hkd, ↓reduceIte] at hmatch
          obtain ⟨n, hρx, hnLim, hbase⟩ := hoffs x baseNm d hl
          have hmemBase : baseNm ∈ offs.map (fun p => p.2.1) :=
            List.mem_map.mpr ⟨(x, (baseNm, d)), mem_of_lookup_eq_some_w hl, rfl⟩
          have hEvalAdd : Fir.evalRhs P ρ (.prim .natAdd [.var x, .lit (.nat k)]) = .ok (.lit (.nat (n + k))) := by
            simp [Fir.evalRhs, Fir.evalArgs, Arg.eval, hρx, Fir.primResult, Fir.natArgs]
          have hEval := hEvalMap _ hEvalAdd
          by_cases hkdEq : (k == d) = true
          · simp only [hkdEq, ↓reduceIte] at hmatch
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hmatch)
            have hkeq : k = d := beq_iff_eq.mp hkdEq; subst hkeq
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
            obtain ⟨hloc, rfl⟩ := evalExprN_var_inv ev
            obtain ⟨hnkLt, rfl⟩ := hbase r hloc
            have hbound : n + k < min b natLimit := (htg ▸ hTargetOfRhs _ hEval).nat_bound hnkLt
            refine ⟨.lit (.nat (n + k)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
              htg.symm ▸ .nat hbound, Heap.Extends.refl _, fun bm d' ho' => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at ho'; obtain ⟨rfl, rfl⟩ := ho'
            exact ⟨Or.inr hmemBase, n + k, rfl, hnkLt, fun w hw => by obtain ⟨hlt, hwEq⟩ := hbase w hw; exact ⟨by omega, by simpa using hwEq⟩⟩
          · simp only [hkdEq, Bool.false_eq_true, ↓reduceIte] at hmatch
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hmatch)
            simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
            obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv ev
            obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evL; obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
            obtain ⟨hndLt, rfl⟩ := hbase vl hloc
            simp only [evalBinOp, Except.ok.injEq] at hsub
            have hleSub : d - k ≤ n + d := by omega
            have hrEq : r = .field ((n + k : Nat) : F) := by rw [← hsub, ← Nat.cast_sub hleSub, show n + d - (d - k) = n + k by omega]
            subst hrEq
            have hnkLt : n + k < natLimit := by omega
            have hbound : n + k < min b natLimit := (htg ▸ hTargetOfRhs _ hEval).nat_bound hnkLt
            refine ⟨.lit (.nat (n + k)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
              htg.symm ▸ .nat hbound, Heap.Extends.refl _, fun bm d' ho' => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at ho'; obtain ⟨rfl, rfl⟩ := ho'
            exact ⟨Or.inr hmemBase, n + k, rfl, hnkLt, fun w hw => by
              obtain ⟨hlt, hwEq⟩ := hbase w hw; exact ⟨by omega, by rw [show n + k + (d - k) = n + d by omega]; exact hwEq⟩⟩
        · simp only [hkd, ↓reduceIte] at hmatch; exact hfallbackStep htg hmatch
    cases op with
    | natPred =>
      cases htg : target with
      | bigNat => exact hfallbackStep htg (by simpa [htg] using hrhs)
      | base rb =>
        cases rb with
        | nat b =>
          rcases as with _ | ⟨a0, _ | _⟩
          · exact hfallbackStep htg (by simpa [htg] using hrhs)
          · cases a0 with
            | var x =>
              simp only [htg] at hrhs
              by_cases hnzx : nz.contains x = true
              · simp only [hnzx, ↓reduceIte] at hrhs
                cases hlook : vm.lookup x with
                | none => simp only [hlook] at hrhs; exact hfallbackStep htg hrhs
                | some nr =>
                  rcases nr with ⟨nx, rx⟩; simp only [hlook] at hrhs
                  by_cases hfn : rx.isFieldNat = true
                  · simp only [hfn, ↓reduceIte] at hrhs
                    obtain ⟨n, hρx, hpos⟩ := hnz x (List.contains_iff_mem.mp hnzx)
                    have ⟨hrxVar, hrepXFast⟩ := hvmRep x nx rx hlook
                    have hEval : Fir.evalRhs P ρ (.prim .natPred [.var x]) = .ok (.lit (.nat (n - 1))) := by
                      simp [Fir.evalRhs, Fir.evalArgs, Arg.eval, hρx, Fir.primResult, Fir.natArgs]
                    obtain ⟨hnLim, hbtvr, ext, hoffW⟩ := eval_stepDownBigNat_word_poly fc ww ps hbw hwf hrhs
                      (fun _ _ _ _ _ _ _ => rfl) hlook hfn
                      (fun rb0 hrb0 => by subst hrb0; exact hrepXFast.symm.trans (varBigRep_eq_base_inv_w hrxVar.symm))
                      hEnvOk (fun h => by cases h) hdem hfl henv hoffs hρx hpos ev (htg ▸ hTargetOfRhs _ hEval)
                    refine ⟨.lit (.nat (n - 1)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
                      (by change BTVR P cert plan fast _ target _ _; rw [htg]; exact hbtvr), ext, fun baseNm d ho => ?_⟩
                    obtain ⟨hmemBase, hbase⟩ := hoffW baseNm d ho
                    refine ⟨?_, n - 1, rfl, by omega, hbase⟩
                    rcases hmemBase with rfl | hmemO
                    · exact Or.inl (List.mem_map.mpr ⟨(x, baseNm, rx), mem_of_lookup_eq_some_w hlook, rfl⟩)
                    · exact Or.inr hmemO
                  · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hrhs; exact hfallbackStep htg hrhs
              · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs; exact hfallbackStep htg hrhs
            | lit _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
          · exact hfallbackStep htg (by simpa [htg] using hrhs)
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact hfallbackStep htg (by simpa [htg] using hrhs)
    | natSub =>
      cases htg : target with
      | bigNat => exact hfallbackStep htg (by simpa [htg] using hrhs)
      | base rb =>
        cases rb with
        | nat b =>
          rcases as with _ | ⟨a0, _ | ⟨b0, _ | _⟩⟩
          · exact hfallbackStep htg (by simpa [htg] using hrhs)
          · exact hfallbackStep htg (by simpa [htg] using hrhs)
          · cases a0 with
            | var x =>
              cases b0 with
              | lit l =>
                cases l with
                | nat k =>
                  rcases k with _ | ⟨_ | _⟩
                  · exact hfallbackStep htg (by simpa [htg] using hrhs)
                  · simp only [htg] at hrhs
                    by_cases hnzx : nz.contains x = true
                    · simp only [hnzx, ↓reduceIte] at hrhs
                      cases hlook : vm.lookup x with
                      | none => simp only [hlook] at hrhs; exact hfallbackStep htg hrhs
                      | some nr =>
                        rcases nr with ⟨nx, rx⟩; simp only [hlook] at hrhs
                        by_cases hfn : rx.isFieldNat = true
                        · simp only [hfn, ↓reduceIte] at hrhs
                          obtain ⟨n, hρx, hpos⟩ := hnz x (List.contains_iff_mem.mp hnzx)
                          have ⟨hrxVar, hrepXFast⟩ := hvmRep x nx rx hlook
                          have hEval : Fir.evalRhs P ρ (.prim .natSub [.var x, .lit (.nat 1)]) = .ok (.lit (.nat (n - 1))) := by
                            simp [Fir.evalRhs, Fir.evalArgs, Arg.eval, hρx, Fir.primResult, Fir.natArgs]
                          obtain ⟨hnLim, hbtvr, ext, hoffW⟩ := eval_stepDownBigNat_word_poly fc ww ps hbw hwf hrhs
                            (fun _ _ _ _ _ _ _ => rfl) hlook hfn
                            (fun rb0 hrb0 => by subst hrb0; exact hrepXFast.symm.trans (varBigRep_eq_base_inv_w hrxVar.symm))
                            hEnvOk (fun h => by cases h) hdem hfl henv hoffs hρx hpos ev (htg ▸ hTargetOfRhs _ hEval)
                          refine ⟨.lit (.nat (n - 1)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
                            (by change BTVR P cert plan fast _ target _ _; rw [htg]; exact hbtvr), ext, fun baseNm d ho => ?_⟩
                          obtain ⟨hmemBase, hbase⟩ := hoffW baseNm d ho
                          refine ⟨?_, n - 1, rfl, by omega, hbase⟩
                          rcases hmemBase with rfl | hmemO
                          · exact Or.inl (List.mem_map.mpr ⟨(x, baseNm, rx), mem_of_lookup_eq_some_w hlook, rfl⟩)
                          · exact Or.inr hmemO
                        · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hrhs; exact hfallbackStep htg hrhs
                    · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs; exact hfallbackStep htg hrhs
                  · exact hfallbackStep htg (by simpa [htg] using hrhs)
                | str _ => exact hfallbackStep htg (by simpa [htg] using hrhs)
              | var _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
            | lit _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
          · exact hfallbackStep htg (by simpa [htg] using hrhs)
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact hfallbackStep htg (by simpa [htg] using hrhs)
    | natAdd =>
      cases htg : target with
      | bigNat => exact hfallbackStep htg (by simpa [htg] using hrhs)
      | base rb =>
        cases rb with
        | nat b =>
          rcases as with _ | ⟨a0, _ | ⟨b0, _ | _⟩⟩
          · exact hfallbackStep htg (by simpa [htg] using hrhs)
          · exact hfallbackStep htg (by simpa [htg] using hrhs)
          · cases a0 with
            | var x =>
              cases b0 with
              | lit l =>
                cases l with
                | nat k => simp only [htg] at hrhs; exact haddFast x k b htg (fun _ hv => hv) hrhs
                | str _ => exact hfallbackStep htg (by simpa [htg] using hrhs)
              | var _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
            | lit l =>
              cases l with
              | nat k =>
                cases b0 with
                | var x =>
                  simp only [htg] at hrhs
                  refine haddFast x k b htg (fun v hv => ?_) hrhs
                  cases hx : ρ.get? x with
                  | none => simp [Fir.evalRhs, Fir.evalArgs, Arg.eval, hx] at hv
                  | some vx =>
                    cases vx with
                    | lit lv =>
                      cases lv with
                      | nat nx =>
                        simp only [Fir.evalRhs, Fir.evalArgs, Arg.eval, hx, Fir.primResult, Fir.natArgs,
                          Option.map_some, Lam.Prim.sem, Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2] at hv ⊢
                        rw [Nat.add_comm]; exact hv
                      | str _ => simp [Fir.evalRhs, Fir.evalArgs, Arg.eval, hx, Fir.primResult, Fir.natArgs, Fir.arrResult] at hv
                    | ctor _ _ | erased => simp [Fir.evalRhs, Fir.evalArgs, Arg.eval, hx, Fir.primResult, Fir.natArgs, Fir.arrResult] at hv
                | lit _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
              | str _ => exact hfallbackStep htg (by simpa [htg] using hrhs)
            | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
          · exact hfallbackStep htg (by simpa [htg] using hrhs)
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact hfallbackStep htg (by simpa [htg] using hrhs)
    | natMul | natDiv | natMod | natPow | natGcd | natShl | natShr
    | natBeq | natBle | natBlt | natLand | natLor | natXor | word _ _ | arr _ =>
      exact hfallbackStep rfl hrhs

/-- **Word-Capable Backward Simulation of `BigNatLower.tCaseBigE` over `EvalExprSplit`**
across ALL 10 `BigRep`s: `.bigNat`, `.nat`/`.w8`/`.w16`, `.w32` (`UInt32::compact_field`),
`.w64` (`UInt64::is_zero`), `.enum`, `.data`, `.obj` (both `skipObjNatArm` paths), and `.irr`. -/
theorem eval_tCaseBigE_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true)
    {u : Nat} {nx : String} {rx retR : BigRep}
    {altEs : List (CtorKey × Lower.Expr)} {dE : Option Lower.Expr}
    {st st' : BState} {res : Lower.Expr}
    {v : Fir.Val} {w : SourceValue F} {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F}
    (hu32 : rx = .base .w32 → lp.tier = .u32 ∨ lp.tier = .u64)
    (hcase : tCaseBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      nx rx retR altEs dE st = .ok (res, st'))
    (hdem : DemandLe st'.base.demand lp.demand)
    (hloc : locals.find? (·.1 == nx) = some (nx, w))
    (hbtvr : BTVRScrut P cert plan (bigFast P cert) h rx v w)
    (ev : EvalExprSplit world isUserOrJpName u locals (qualifyExprF F res) h r h') :
    ∃ k fs be loc',
      v.asCtor P.known = some (k, fs) ∧
      ((altEs.find? (·.1 == k) = some (k, be)) ∨ (altEs.find? (·.1 == k) = none ∧ dE = some be)) ∧
      EvalExprSplit world isUserOrJpName u loc' (qualifyExprF F be) h r h' ∧
      (loc' = locals ∨ (rx = .base .obj ∧ ∃ kq wq, st.base.nextLocal ≤ kq ∧ loc' = (localName kq, wq) :: locals)) := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  have hfok := bigWordCoreProgram_fastOk hbw
  have hkeys := ps.keysNd
  have hnd := ps.namesNd
  have kp : KernelPrimContracts world := ww.lw.kprim ps.planNe
  set firsts := Lower.firstPerKey [] altEs
  change tCaseBigE cx nx rx retR altEs dE st = .ok (res, st') at hcase
  unfold tCaseBigE at hcase
  have hExtract : ∀ {α : Type} {g : BLowerM Lower.Expr} {f : Lower.Expr → BLowerM α} {r0 : α} {s' : BState},
      (match dE with | some e => (pure e : BLowerM Lower.Expr) >>= f | none => g >>= f) st = .ok (r0, s') →
      ∃ fb sFb, ((∃ e, dE = some e ∧ fb = e ∧ sFb = st) ∨ (dE = none ∧ g st = .ok (fb, sFb))) ∧ f fb sFb = .ok (r0, s') := by
    intro α g f r0 s' h0
    cases dE with
    | some e =>
      obtain ⟨fb, sFb, h1, h2⟩ := bBind_inv h0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
      exact ⟨e, st, Or.inl ⟨e, rfl, rfl, rfl⟩, h2⟩
    | none => obtain ⟨fb, sFb, h1, h2⟩ := bBind_inv h0; exact ⟨fb, sFb, Or.inr ⟨rfl, h1⟩, h2⟩
  obtain ⟨fb, sFb, hfbRaw, hcase⟩ := hExtract hcase
  dsimp +zetaHave only at hcase
  have hfbSpec : BStateLe st sFb ∧ ((∃ e, dE = some e ∧ fb = e) ∨ (dE = none ∧ TypedBackward.isTrapExpr fb)) := by
    rcases hfbRaw with ⟨e, hdEq, hfe, hse⟩ | ⟨hdEq, hfb⟩
    · subst hfe; subst hse; exact ⟨BStateLe.refl _, Or.inl ⟨fb, hdEq, rfl⟩⟩
    · obtain ⟨htrp, hle⟩ := bTrapE_poly_isTrap_w hfb (fun _ _ _ => ⟨_, rfl, rfl⟩)
      exact ⟨hle, Or.inr ⟨hdEq, htrp⟩⟩
  have hpickSome : ∀ (k : CtorKey) {loc' : Environment F Nat},
      EvalExprSplit world isUserOrJpName u loc' (qualifyExprF F (((firsts.find? (·.1 == k)).map (·.2)).getD fb)) h r h' →
      (altEs.find? (·.1 == k) = some (k, ((firsts.find? (·.1 == k)).map (·.2)).getD fb)) ∨
      (altEs.find? (·.1 == k) = none ∧ dE = some (((firsts.find? (·.1 == k)).map (·.2)).getD fb)) := by
    intro k loc' evB
    cases hf : altEs.find? (·.1 == k) with
    | some kb =>
      rcases kb with ⟨k', b'⟩; have hk'Eq : k' = k := beq_iff_eq.mp (by simpa using List.find?_some hf); subst hk'Eq
      have hff : firsts.find? (·.1 == k') = some (k', b') := by dsimp only [firsts]; rw [firstPerKey_nil_find?]; exact hf
      rw [hff]; simp
    | none =>
      have hff : firsts.find? (·.1 == k) = none := by dsimp only [firsts]; rw [firstPerKey_nil_find?]; exact hf
      simp only [hff, Option.map_none, Option.getD_none] at evB ⊢
      rcases hfbSpec.2 with ⟨e, rfl, rfl⟩ | ⟨rfl, htrp⟩
      · exact Or.inr ⟨trivial, rfl⟩
      · exact False.elim (evalExprSplit_of_isTrapExpr htrp evB)
  have hPickLe : ∀ {ok : Option CtorKey} {body : Lower.Expr} {s0 s1 : BState},
      (match ok with
       | some k => pure (((firsts.find? (fun p : CtorKey × Lower.Expr => p.1 == k)).map (fun p : CtorKey × Lower.Expr => p.2)).getD fb)
       | none => BigNatLower.tCaseBigE cx "__t" (.base .irr) retR [] (some (litE 0))) s0 = .ok (body, s1) →
      BStateLe s0 s1 := by
    intro ok body s0 s1 hp; cases ok with
    | some _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hp); exact BStateLe.refl _
    | none => exact (tCaseBigE_spec hp).1
  have hNatSplit : ∀ {n : Nat} {zBody sBody : Lower.Expr} {s0 sZ sS : BState} {loc' : Environment F Nat},
      (match P.known.natZero with
       | some k => pure (((firsts.find? (fun p : CtorKey × Lower.Expr => p.1 == k)).map (fun p : CtorKey × Lower.Expr => p.2)).getD fb)
       | none => BigNatLower.tCaseBigE cx "__t" (.base .irr) retR [] (some (litE 0))) s0 = .ok (zBody, sZ) →
      (match P.known.natSucc with
       | some k => pure (((firsts.find? (fun p : CtorKey × Lower.Expr => p.1 == k)).map (fun p : CtorKey × Lower.Expr => p.2)).getD fb)
       | none => BigNatLower.tCaseBigE cx "__t" (.base .irr) retR [] (some (litE 0))) sZ = .ok (sBody, sS) →
      v = .lit (.nat n) →
      (loc' = locals ∨ (rx = .base .obj ∧ ∃ kq wq, st.base.nextLocal ≤ kq ∧ loc' = (localName kq, wq) :: locals)) →
      ((n = 0 ∧ EvalExprSplit world isUserOrJpName u loc' (qualifyExprF F zBody) h r h') ∨
       (0 < n ∧ EvalExprSplit world isUserOrJpName u loc' (qualifyExprF F sBody) h r h')) →
      ∃ k fs be loc'', v.asCtor P.known = some (k, fs) ∧
        ((altEs.find? (·.1 == k) = some (k, be)) ∨ (altEs.find? (·.1 == k) = none ∧ dE = some be)) ∧
        EvalExprSplit world isUserOrJpName u loc'' (qualifyExprF F be) h r h' ∧
        (loc'' = locals ∨ (rx = .base .obj ∧ ∃ kq wq, st.base.nextLocal ≤ kq ∧ loc'' = (localName kq, wq) :: locals)) := by
    intro n zBody sBody s0 sZ sS loc' hz hs hvEq hloc' hbr
    subst hvEq
    rcases hbr with ⟨rfl, evZ⟩ | ⟨hpos, evS⟩
    · cases hkz : P.known.natZero with
      | none =>
        rw [hkz] at hz; unfold tCaseBigE at hz; obtain ⟨_, _, h1, hz⟩ := bBind_inv hz
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1); dsimp +zetaHave only at hz
        exact False.elim (evalExprSplit_of_isTrapExpr (bTrapE_poly_isTrap_w hz (fun _ _ _ => ⟨_, rfl, rfl⟩)).1 evZ)
      | some kz =>
        rw [hkz] at hz; obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hz)
        exact ⟨kz, [], _, loc', by simp [Fir.Val.asCtor, hkz], hpickSome kz evZ, evZ, hloc'⟩
    · cases n with
      | zero => omega
      | succ m =>
        cases hks : P.known.natSucc with
        | none =>
          rw [hks] at hs; unfold tCaseBigE at hs; obtain ⟨_, _, h1, hs⟩ := bBind_inv hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1); dsimp +zetaHave only at hs
          exact False.elim (evalExprSplit_of_isTrapExpr (bTrapE_poly_isTrap_w hs (fun _ _ _ => ⟨_, rfl, rfl⟩)).1 evS)
        | some ks =>
          rw [hks] at hs; obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hs)
          exact ⟨ks, [.lit (.nat m)], _, loc', by simp [Fir.Val.asCtor, hks], hpickSome ks evS, evS, hloc'⟩
  have hPickEq : ∀ {fT : BigCx → BigRep → String → BLowerM Lower.Expr}
      {ok : Option CtorKey} {body : Lower.Expr} {s0 s1 : BState},
      (match ok with
       | some k => pure (((firsts.find? (fun p : CtorKey × Lower.Expr => p.1 == k)).map (fun p : CtorKey × Lower.Expr => p.2)).getD fb)
       | none => fT cx retR "unpinned Nat literal under case") s0 = .ok (body, s1) →
      (∀ r' m' s', ∃ fD : BigRep → BLowerM Lower.Expr,
        fT cx r' m' s' = (do let dv ← fD r'; return seqE (.builtin (.assertEq (assertion m')) [litE 0, litE 1]) dv) s' ∧
        BigNatLower.tCaseBigE cx "__t" (.base .irr) r' [] (some (litE 0)) s' =
          (do let dv ← fD r'; return seqE (.builtin (.assertEq (assertion "case on erased value")) [litE 0, litE 1]) dv) s') →
      ∃ body', (match ok with
        | some k => pure (((firsts.find? (fun p : CtorKey × Lower.Expr => p.1 == k)).map (fun p : CtorKey × Lower.Expr => p.2)).getD fb)
        | none => BigNatLower.tCaseBigE cx "__t" (.base .irr) retR [] (some (litE 0))) s0 = .ok (body', s1) ∧
        (body' = body ∨ (TypedBackward.isTrapExpr body ∧ TypedBackward.isTrapExpr body')) := by
    intro fT ok body s0 s1 hp hD
    cases ok with
    | some k => exact ⟨body, hp, Or.inl rfl⟩
    | none =>
      dsimp only at hp ⊢
      obtain ⟨fD, h1, h2⟩ := hD retR "unpinned Nat literal under case" s0
      rw [h1] at hp; obtain ⟨dv, sD, hdv, hret⟩ := bBind_inv hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
      refine ⟨seqE (.builtin (.assertEq (assertion "case on erased value")) [litE 0, litE 1]) dv, ?_, Or.inr ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩⟩
      rw [h2]; simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hdv]
  have hNatSplitP : ∀ {fT : BigCx → BigRep → String → BLowerM Lower.Expr}
      {n : Nat} {zBody sBody : Lower.Expr} {s0 sZ sS : BState} {loc' : Environment F Nat},
      (match cx.base.P.known.natZero with
       | some k => pure (((firsts.find? (fun p : CtorKey × Lower.Expr => p.1 == k)).map (fun p : CtorKey × Lower.Expr => p.2)).getD fb)
       | none => fT cx retR "unpinned Nat literal under case") s0 = .ok (zBody, sZ) →
      (match cx.base.P.known.natSucc with
       | some k => pure (((firsts.find? (fun p : CtorKey × Lower.Expr => p.1 == k)).map (fun p : CtorKey × Lower.Expr => p.2)).getD fb)
       | none => fT cx retR "unpinned Nat literal under case") sZ = .ok (sBody, sS) →
      (∀ r' m' s', ∃ fD : BigRep → BLowerM Lower.Expr,
        fT cx r' m' s' = (do let dv ← fD r'; return seqE (.builtin (.assertEq (assertion m')) [litE 0, litE 1]) dv) s' ∧
        BigNatLower.tCaseBigE cx "__t" (.base .irr) r' [] (some (litE 0)) s' =
          (do let dv ← fD r'; return seqE (.builtin (.assertEq (assertion "case on erased value")) [litE 0, litE 1]) dv) s') →
      v = .lit (.nat n) →
      (loc' = locals ∨ (rx = .base .obj ∧ ∃ kq wq, st.base.nextLocal ≤ kq ∧ loc' = (localName kq, wq) :: locals)) →
      ((n = 0 ∧ EvalExprSplit world isUserOrJpName u loc' (qualifyExprF F zBody) h r h') ∨
       (0 < n ∧ EvalExprSplit world isUserOrJpName u loc' (qualifyExprF F sBody) h r h')) →
      ∃ k fs be loc'', v.asCtor P.known = some (k, fs) ∧
        ((altEs.find? (·.1 == k) = some (k, be)) ∨ (altEs.find? (·.1 == k) = none ∧ dE = some be)) ∧
        EvalExprSplit world isUserOrJpName u loc'' (qualifyExprF F be) h r h' ∧
        (loc'' = locals ∨ (rx = .base .obj ∧ ∃ kq wq, st.base.nextLocal ≤ kq ∧ loc'' = (localName kq, wq) :: locals)) := by
    intro fT n zBody sBody s0 sZ sS loc' hz hs hD hvEq hloc' hbr
    obtain ⟨zBody', hz', hzeq⟩ := hPickEq hz hD
    obtain ⟨sBody', hs', hseq⟩ := hPickEq hs hD
    refine hNatSplit hz' hs' hvEq hloc' ?_
    rcases hbr with ⟨hn0, evZ⟩ | ⟨hpos, evS⟩
    · rcases hzeq with rfl | ⟨htrp, _⟩
      · exact Or.inl ⟨hn0, evZ⟩
      · exact False.elim (evalExprSplit_of_isTrapExpr htrp evZ)
    · rcases hseq with rfl | ⟨htrp, _⟩
      · exact Or.inr ⟨hpos, evS⟩
      · exact False.elim (evalExprSplit_of_isTrapExpr htrp evS)
  cases rx with
  | bigNat =>
    obtain ⟨_, sB, _, hcase⟩ := bBind_inv hcase
    obtain ⟨zBody, sZ, hz, hcase⟩ := bBind_inv hcase
    obtain ⟨sBody, sS, hs, hcase⟩ := bBind_inv hcase
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
    obtain ⟨n, hvEq, hp⟩ := BTVR_bigNat_inv hbtvr
    obtain ⟨vz, hm, evZ, hbr⟩ := evalExprSplit_match_lit_wild_inv_w ev
    simp only [callE, vE, qualifyExprF, qualifyExpr,
      show qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" from rfl,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at evZ
    obtain ⟨vp, hmX, evX, hcalZ⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evZ
    obtain ⟨hlx, rfl⟩ := evalExprSplit_var_inv evX
    rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx; obtain ⟨_, rfl⟩ := hlx
    obtain ⟨rfl, hhm⟩ := kp.nat_is_zero n w _ _ _ hp hcalZ; subst hhm
    refine hNatSplitP hz hs (fun _ _ _ => ⟨_, rfl, rfl⟩) hvEq (Or.inl rfl) ?_
    rcases hbr with ⟨hz0, evS⟩ | ⟨hzNe, evZ'⟩
    · cases n with | zero => simp at hz0 | succ m => exact Or.inr ⟨Nat.succ_pos m, evS⟩
    · cases n with | zero => exact Or.inl ⟨rfl, evZ'⟩ | succ _ => exact False.elim (hzNe (by simp))
  | base rb =>
    cases rb with
    | irr =>
      exact False.elim (evalExprSplit_of_isTrapExpr (tCaseBigE_irr_isTrap_w hcase) ev)
    | nat b | w8 | w16 =>
      obtain ⟨zBody, sZ, hz, hcase⟩ := bBind_inv hcase
      obtain ⟨sBody, sS, hs, hcase⟩ := bBind_inv hcase
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
      obtain ⟨n, _, hnLim, hvEq, rfl⟩ := BTVR.fieldNat_inv rfl hbtvr
      obtain ⟨vx, hm, evX, hbr⟩ := evalExprSplit_match_lit_wild_inv_w ev
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evX
      obtain ⟨hlx, rfl⟩ := evalExprSplit_var_inv evX
      rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx; obtain ⟨_, rfl⟩ := hlx
      refine hNatSplitP hz hs (fun _ _ _ => ⟨_, rfl, rfl⟩) hvEq (Or.inl rfl) ?_
      rcases hbr with ⟨hn0F, evZ⟩ | ⟨hnNeF, evS⟩
      · exact Or.inl ⟨fc.natCast_inj56 hnLim (by unfold natLimit; omega) (by simpa using Value.field.inj hn0F), evZ⟩
      · cases n with | zero => exact False.elim (hnNeF (by simp)) | succ m => exact Or.inr ⟨Nat.succ_pos m, evS⟩
    | w32 =>
      obtain ⟨zBody, sZ, hz, hcase⟩ := bBind_inv hcase
      obtain ⟨sBody, sS, hs, hcase⟩ := bBind_inv hcase
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
      obtain ⟨vf, hm, evSc, hbr⟩ := evalExprSplit_match_lit_wild_inv_w ev
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
        show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evSc
      obtain ⟨vc, h1, evC, calCf⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evSc
      obtain ⟨wx, hm0, evV, calC⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evC
      obtain ⟨hlv, rfl⟩ := evalExprSplit_var_inv evV
      rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlv; obtain ⟨_, rfl⟩ := hlv
      obtain ⟨n, hu32w, hvEq⟩ := BTVR_w32_inv hbtvr
      have lib := ww.u32Lib (hu32 rfl)
      obtain ⟨rfl, rfl⟩ := lib.compact n w _ vc h1 hu32w calC
      obtain ⟨rfl, rfl⟩ := lib.compact_field (.field (n : F)) _ vf hm calCf
      have hnLim : n < natLimit := lt_trans (TypedBackward.WordSupport.isU32Word_lt hu32w) (show U32.base < natLimit by decide)
      refine hNatSplitP hz hs (fun _ _ _ => ⟨_, rfl, rfl⟩) hvEq (Or.inl rfl) ?_
      rcases hbr with ⟨h0, evZ⟩ | ⟨hne0, evS⟩
      · exact Or.inl ⟨fc.natCast_inj56 hnLim (by unfold natLimit; omega) (by simpa using Value.field.inj h0), evZ⟩
      · exact Or.inr ⟨Nat.pos_of_ne_zero (fun hn0 => hne0 (by simp [hn0])), evS⟩
    | w64 =>
      obtain ⟨_, sM, hmM, hcase⟩ := bBind_inv hcase
      obtain ⟨zBody, sZ, hz, hcase⟩ := bBind_inv hcase
      obtain ⟨sBody, sS, hs, hcase⟩ := bBind_inv hcase
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
      have hsM : sM.base.demand.needU64Bitwise = true := by
        have aux : ∀ (fM : (Demand → Demand) → BLowerM Unit) (u0 : Demand → Demand),
            fM u0 sFb = .ok ((), sM) → (∀ u1 s, fM u1 s = bMarkPub u1 s) → sM.base.demand = u0 sFb.base.demand := by
          intro fM u0 hm hdef; rw [hdef] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); rfl
        rw [aux _ _ hmM (fun _ _ => rfl)]
      obtain ⟨_, hz', _⟩ := hPickEq hz (fun _ _ _ => ⟨_, rfl, rfl⟩)
      obtain ⟨_, hs', _⟩ := hPickEq hs (fun _ _ _ => ⟨_, rfl, rfl⟩)
      have hneedU64 : lp.demand.needU64Bitwise = true :=
        (((hPickLe hz').trans (hPickLe hs')).base.demand.trans hdem).needU64Bitwise hsM
      have hu64 := ww.lw.u64 (tier_eq_u64_of_needU64Bitwise_big ps hneedU64)
      obtain ⟨vf, hm, evSc, hbr⟩ := evalExprSplit_match_lit_wild_inv_w ev
      simp only [callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::is_zero" = "UInt64::is_zero" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evSc
      obtain ⟨wx, hm0, evV, calIz⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evSc
      obtain ⟨hlv, rfl⟩ := evalExprSplit_var_inv evV
      rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlv; obtain ⟨_, rfl⟩ := hlv
      obtain ⟨n, hu64v, hvEq⟩ := BTVR_w64_inv hbtvr
      obtain ⟨rfl, rfl⟩ := hu64.is_zero n w _ vf hm hu64v calIz
      refine hNatSplitP hz hs (fun _ _ _ => ⟨_, rfl, rfl⟩) hvEq (Or.inl rfl) ?_
      rcases hbr with ⟨h1, evZ⟩ | ⟨hne1, evS⟩
      · by_cases hn0 : n = 0
        · exact Or.inl ⟨hn0, evZ⟩
        · simp only [hn0, ↓reduceIte, Nat.cast_one, Value.field.injEq] at h1; exact absurd h1 zero_ne_one
      · by_cases hn0 : n = 0
        · simp only [hn0, ↓reduceIte, Nat.cast_one] at hne1; exact absurd rfl hne1
        · exact Or.inr ⟨by omega, evS⟩
    | «enum» ind =>
      cases hE : cx.base.cert.enum? ind with
      | none => simp only [hE] at hcase; exact False.elim (bLift_throw_false (st := sFb) hcase (fun _ _ => rfl))
      | some ks =>
        simp only [hE] at hcase; obtain ⟨arms, sA, hmap, hcase⟩ := bBind_inv hcase
        let dfltArm : List (Lower.Pat × Lower.Expr) := match (generalizing := false) dE with | some e => [(.wildcard, e)] | none => []
        change ((if (arms ++ dfltArm).isEmpty = true then _ else pure (matchE (vE nx) (arms ++ dfltArm))) : BLowerM Lower.Expr) sA = .ok (res, st') at hcase
        by_cases hemp : (arms ++ dfltArm).isEmpty = true
        · simp only [hemp, ↓reduceIte] at hcase
          exact False.elim (evalExprSplit_of_isTrapExpr (bTrapE_poly_isTrap_w hcase (fun _ _ _ => ⟨_, rfl, rfl⟩)).1 ev)
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hcase
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
          obtain ⟨ks', c, idx, entry, hE', hcMem, hget, hkey, har, rfl, rfl⟩ := BTVR_enum_inv hbtvr
          rw [hE, Option.some.injEq] at hE'; subst hE'
          simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨wx, hm, bs, body, evX, hsel, evB⟩ := evalExprSplit_match_inv ev
          obtain ⟨hlx, rfl⟩ := evalExprSplit_var_inv evX
          rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx; obtain ⟨_, rfl⟩ := hlx
          have hmapApp : List.map (fun arm => (Aiur.Generic.Pattern.map Nat.cast arm.1, Aiur.Generic.Expr.map Nat.cast arm.2))
                (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2)) (arms ++ match dE with | some e => [(.wildcard, e)] | none => [])) =
              (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++ (match dE with | some e => [(.wildcard, qualifyExprF F e)] | none => []) := by
            rw [List.map_append, List.map_append]; congr 1
            · rw [List.map_map]; rfl
            · cases dE <;> simp [qualifyPat, Aiur.Generic.Pattern.map, qualifyExprF]
          have hsel := hmapApp ▸ hsel
          obtain ⟨hHit, hMiss⟩ := selectArm_enumCase_w (world := world) (h := hm) hkeys hnd hfok hE hcMem hget hkey firsts sFb sA arms hmap
          rcases selectArm_append_inv_w hsel with h1 | ⟨h1, h2⟩
          · obtain ⟨be, hff, rfl, rfl⟩ := hHit bs body h1
            rw [firstPerKey_nil_find?] at hff; exact ⟨c.key, [], be, locals, rfl, Or.inl hff, evB, Or.inl rfl⟩
          · have hffNone := hMiss h1; rw [firstPerKey_nil_find?] at hffNone
            cases hd : dE with
            | none => rw [hd] at h2; cases h2
            | some de =>
              rw [hd] at h2; simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h2
              obtain ⟨rfl, rfl⟩ := h2; exact ⟨c.key, [], de, locals, rfl, Or.inr ⟨hffNone, rfl⟩, evB, Or.inl rfl⟩
    | data did =>
      cases hD : cx.fast.datasArr[did]? with
      | none => simp only [hD] at hcase; exact False.elim (bLift_throw_false (st := sFb) hcase (fun _ _ => rfl))
      | some D =>
        simp only [hD] at hcase; obtain ⟨arms, sA, hmap, hcase⟩ := bBind_inv hcase
        let dfltArm : List (Lower.Pat × Lower.Expr) := match (generalizing := false) dE with | some e => [(.wildcard, e)] | none => []
        change ((if (arms ++ dfltArm).isEmpty = true then _ else pure (matchE (vE nx) (arms ++ dfltArm))) : BLowerM Lower.Expr) sA = .ok (res, st') at hcase
        by_cases hemp : (arms ++ dfltArm).isEmpty = true
        · simp only [hemp, ↓reduceIte] at hcase
          exact False.elim (evalExprSplit_of_isTrapExpr (bTrapE_poly_isTrap_w hcase (fun _ _ _ => ⟨_, rfl, rfl⟩)).1 ev)
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hcase
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
          obtain ⟨D2, hD2, hctEq⟩ := fastRepEnvWordOk_datasArr_some_inv hfok hD
          obtain ⟨ci, D', c, fl, idx, entry, fs, ws, hD', hciGet, hget, hkey, hflen, hfllen, hfields, rfl, rfl⟩ := hbtvr
          rw [hD2, Option.some.injEq] at hD'; subst hD'
          have hwsLen : ws.length = entry.arity := by have ⟨_, h2⟩ := hfields.length_eq; omega
          simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨wx, hm, bs, body, evX, hsel, evB⟩ := evalExprSplit_match_inv ev
          obtain ⟨hlx, rfl⟩ := evalExprSplit_var_inv evX
          rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx; obtain ⟨_, rfl⟩ := hlx
          have hmapApp : List.map (fun arm => (Aiur.Generic.Pattern.map Nat.cast arm.1, Aiur.Generic.Expr.map Nat.cast arm.2))
                (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2)) (arms ++ match dE with | some e => [(.wildcard, e)] | none => [])) =
              (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++ (match dE with | some e => [(.wildcard, qualifyExprF F e)] | none => []) := by
            rw [List.map_append, List.map_append]; congr 1
            · rw [List.map_map]; rfl
            · cases dE <;> simp [qualifyPat, Aiur.Generic.Pattern.map, qualifyExprF]
          have hsel := hmapApp ▸ hsel
          obtain ⟨hHit, hMiss⟩ := selectArm_dataCase_w (world := world) (h := hm) hkeys hnd hfok hD2 hctEq
            (List.mem_of_getElem? hciGet) hget hkey hwsLen firsts sFb sA arms hmap
          rcases selectArm_append_inv_w hsel with h1 | ⟨h1, h2⟩
          · obtain ⟨be, hff, rfl, rfl⟩ := hHit bs body h1
            rw [firstPerKey_nil_find?] at hff; exact ⟨c.key, fs, be, locals, rfl, Or.inl hff, evB, Or.inl rfl⟩
          · have hffNone := hMiss h1; rw [firstPerKey_nil_find?] at hffNone
            cases hd : dE with
            | none => rw [hd] at h2; cases h2
            | some de =>
              rw [hd] at h2; simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h2
              obtain ⟨rfl, rfl⟩ := h2; exact ⟨c.key, fs, de, locals, rfl, Or.inr ⟨hffNone, rfl⟩, evB, Or.inl rfl⟩
    | obj =>
      obtain ⟨_, sM, hmM, hcase⟩ := bBind_inv hcase
      have hleM : BStateLe sFb sM := (bMark_stateLe hmM (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))).2
      obtain ⟨erTr, sE, herTr, hcase⟩ := bBind_inv hcase
      obtain ⟨stTr, sSt, hstTr, hcase⟩ := bBind_inv hcase
      obtain ⟨herTrap, hleE⟩ := bTrapE_poly_isTrap_w herTr (fun _ _ _ => ⟨_, rfl, rfl⟩)
      obtain ⟨hstTrap, hleSt⟩ := bTrapE_poly_isTrap_w hstTr (fun _ _ _ => ⟨_, rfl, rfl⟩)
      have hvr := BTVR_obj_inv hbtvr
      set arms := Lower.ctorArms ⟨P⟩ firsts
      set erasedArm : Lower.Pat × Lower.Expr := (pC "E" [], erTr)
      set strArm : Lower.Pat × Lower.Expr := (pC "S" [.wildcard], stTr)
      cases hskip : skipObjNatArm cx.base.P (Lower.firstPerKey [] altEs) with
      | true =>
        simp only [hskip, ↓reduceIte] at hcase; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨wx, hm, bs, body, evX, hsel, evB⟩ := evalExprSplit_match_inv ev
        obtain ⟨hlx, rfl⟩ := evalExprSplit_var_inv evX
        rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx; obtain ⟨_, rfl⟩ := hlx
        have hmapApp : List.map (fun arm => (Aiur.Generic.Pattern.map Nat.cast arm.1, Aiur.Generic.Expr.map Nat.cast arm.2))
              (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2)) (arms ++ [erasedArm, strArm] ++ match dE with | some e => [(.wildcard, e)] | none => [])) =
            (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++ ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
              (match dE with | some e => [(.wildcard, qualifyExprF F e)] | none => []) := by
          rw [List.map_append, List.map_append, List.map_append, List.map_append]; congr 1
          · congr 1; rw [List.map_map]; rfl
          · cases dE <;> simp [qualifyPat, Aiur.Generic.Pattern.map, qualifyExprF]
        have hsel := hmapApp ▸ hsel
        cases hvr with
        | @nat n _ =>
          dsimp only [cx, skipObjNatArm] at hskip
          cases hkz : P.known.natZero with
          | none => simp [hkz] at hskip
          | some kz =>
            cases hks : P.known.natSucc with
            | none => simp [hkz, hks] at hskip
            | some ks =>
              simp only [hkz, hks, Bool.and_eq_true, Option.isNone_iff_eq_none] at hskip
              obtain ⟨hfindZ, hfindS⟩ := hskip; rw [firstPerKey_nil_find?] at hfindZ hfindS
              have hmissArms := selectArm_ctorArms_miss_w (P := P) (world := world) (h := hm) (ps := [.field (n : F)]) Lower.ctorNameOf_ne_N firsts
              have hmissMid : SourceSemantics.selectArm world [] hm (.construct objQName "N" [.field (n : F)])
                  ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none := by
                have hNE : ("N" != "E") = true := by decide
                have hNS : ("N" != "S") = true := by decide
                simp only [erasedArm, strArm, List.map_cons, List.map_nil, SourceSemantics.selectArm, pC,
                  qualifyPatF, qualifyPat, qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map,
                  World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                  List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_or, hNE, hNS, Bool.true_or, bind, Except.bind, pure, Except.pure]
              rcases selectArm_append_inv_w hsel with h12 | ⟨_, h3⟩
              · rcases selectArm_append_inv_w h12 with h1 | ⟨_, h2⟩
                · rw [hmissArms] at h1; cases h1
                · rw [hmissMid] at h2; cases h2
              · cases hd : dE with
                | none => rw [hd] at h3; cases h3
                | some de =>
                  rw [hd] at h3; simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h3; obtain ⟨rfl, rfl⟩ := h3
                  cases n with
                  | zero => exact ⟨kz, [], de, locals, by simp [Fir.Val.asCtor, hkz], Or.inr ⟨hfindZ, rfl⟩, evB, Or.inl rfl⟩
                  | succ m => exact ⟨ks, [.lit (.nat m)], de, locals, by simp [Fir.Val.asCtor, hks], Or.inr ⟨hfindS, rfl⟩, evB, Or.inl rfl⟩
        | @natBig n p _ =>
          dsimp only [cx, skipObjNatArm] at hskip
          cases hkz : P.known.natZero with
          | none => simp [hkz] at hskip
          | some kz =>
            cases hks : P.known.natSucc with
            | none => simp [hkz, hks] at hskip
            | some ks =>
              simp only [hkz, hks, Bool.and_eq_true, Option.isNone_iff_eq_none] at hskip
              obtain ⟨hfindZ, hfindS⟩ := hskip; rw [firstPerKey_nil_find?] at hfindZ hfindS
              have hmissArms := selectArm_ctorArms_miss_w (P := P) (world := world) (h := hm) (ps := [p]) ctorNameOf_ne_BN firsts
              have hmissMid : SourceSemantics.selectArm world [] hm (.construct objQName "BN" [p])
                  ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none := by
                have hBNE : ("BN" != "E") = true := by decide
                have hBNS : ("BN" != "S") = true := by decide
                simp only [erasedArm, strArm, List.map_cons, List.map_nil, SourceSemantics.selectArm, pC,
                  qualifyPatF, qualifyPat, qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map,
                  World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                  List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_or, hBNE, hBNS, Bool.true_or, bind, Except.bind, pure, Except.pure]
              rcases selectArm_append_inv_w hsel with h12 | ⟨_, h3⟩
              · rcases selectArm_append_inv_w h12 with h1 | ⟨_, h2⟩
                · rw [hmissArms] at h1; cases h1
                · rw [hmissMid] at h2; cases h2
              · cases hd : dE with
                | none => rw [hd] at h3; cases h3
                | some de =>
                  rw [hd] at h3; simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h3; obtain ⟨rfl, rfl⟩ := h3
                  cases n with
                  | zero => exact ⟨kz, [], de, locals, by simp [Fir.Val.asCtor, hkz], Or.inr ⟨hfindZ, rfl⟩, evB, Or.inl rfl⟩
                  | succ m => exact ⟨ks, [.lit (.nat m)], de, locals, by simp [Fir.Val.asCtor, hks], Or.inr ⟨hfindS, rfl⟩, evB, Or.inl rfl⟩
        | erased =>
          have hmissArms := selectArm_ctorArms_miss_w (P := P) (world := world) (h := hm) (ps := []) Lower.ctorNameOf_ne_E firsts
          have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "E" [])
              ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some ([], qualifyExprF F erTr)) := by
            simp only [erasedArm, List.map_cons, SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
              Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
              Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
            simp [matchListWith, pure, Except.pure]
          have hsel12 := selectArm_append_of_none_w hmissArms hselMid
          rcases selectArm_append_inv_w hsel with h12 | ⟨h12, _⟩
          · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12; obtain ⟨rfl, rfl⟩ := h12
            exact False.elim (evalExprSplit_of_isTrapExpr herTrap evB)
          · rw [hsel12] at h12; cases h12
        | @str s bw _ =>
          have hmissArms := selectArm_ctorArms_miss_w (P := P) (world := world) (h := hm) (ps := [bw]) Lower.ctorNameOf_ne_S firsts
          have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw])
              ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some ([], qualifyExprF F stTr)) := by
            have hSE : ("S" != "E") = true := by decide
            simp only [erasedArm, strArm, List.map_cons, SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
              Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
              Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, bne_self_eq_false,
              Bool.false_or, Bool.or_self, Bool.false_eq_true, hSE, Bool.true_or, bind, Except.bind, pure, Except.pure]
            simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure]
          have hsel12 := selectArm_append_of_none_w hmissArms hselMid
          rcases selectArm_append_inv_w hsel with h12 | ⟨h12, _⟩
          · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12; obtain ⟨rfl, rfl⟩ := h12
            exact False.elim (evalExprSplit_of_isTrapExpr hstTrap evB)
          · rw [hsel12] at h12; cases h12
        | @ctor ci idx entry fs ps hget hkey hflen hvrs =>
          have hpsLen : ps.length = entry.arity := by have := hvrs.length_eq; omega
          have hctorSel := selectArm_ctorArms_ctor_w (world := world) (h := hm) hnd hkeys hget hpsLen firsts
          rw [firstPerKey_nil_find?, hkey] at hctorSel
          have hmissMid : SourceSemantics.selectArm world [] hm (.construct objQName (ctorNameOf idx ci.key) ps)
              ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none := by
            have hE := bne_iff_ne.mpr (Lower.ctorNameOf_ne_E idx ci.key)
            have hS := bne_iff_ne.mpr (Lower.ctorNameOf_ne_S idx ci.key)
            simp only [erasedArm, strArm, List.map_cons, List.map_nil, SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
              Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
              Instance.symbol, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_or, hE, hS, Bool.true_or, bind, Except.bind, pure, Except.pure]
          cases hf : altEs.find? (·.1 == ci.key) with
          | some kb =>
            rcases kb with ⟨k', be⟩; have hk'Eq : k' = ci.key := beq_iff_eq.mp (by simpa using List.find?_some hf); subst hk'Eq
            rw [hf, Option.map_some] at hctorSel
            rcases selectArm_append_inv_w hsel with h12 | ⟨h12, _⟩
            · rcases selectArm_append_inv_w h12 with h1 | ⟨h1, _⟩
              · rw [hctorSel, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
                exact ⟨ci.key, fs, be, locals, rfl, Or.inl hf, evB, Or.inl rfl⟩
              · rw [hctorSel] at h1; cases h1
            · have := (selectArm_append_none_inv_w h12).1; rw [hctorSel] at this; cases this
          | none =>
            rw [hf, Option.map_none] at hctorSel
            rcases selectArm_append_inv_w hsel with h12 | ⟨_, h3⟩
            · rcases selectArm_append_inv_w h12 with h1 | ⟨_, h2⟩
              · rw [hctorSel] at h1; cases h1
              · rw [hmissMid] at h2; cases h2
            · cases hd : dE with
              | none => rw [hd] at h3; cases h3
              | some de =>
                rw [hd] at h3; simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h3; obtain ⟨rfl, rfl⟩ := h3
                exact ⟨ci.key, fs, de, locals, rfl, Or.inr ⟨hf, rfl⟩, evB, Or.inl rfl⟩
      | false =>
        simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hcase
        obtain ⟨_, sB, hmB, hcase⟩ := bBind_inv hcase
        have hnlB : sB.base.nextLocal = sSt.base.nextLocal := by
          have aux : ∀ (fM : BLowerM Unit), fM sSt = .ok ((), sB) →
              (∀ s, fM s = .ok ((), { s with needBigNat := true, base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
              sB.base.nextLocal = sSt.base.nextLocal := fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
          exact aux _ hmB (fun _ => rfl)
        obtain ⟨q, sQ, hq, hcase⟩ := bBind_inv hcase
        obtain ⟨qbn, sQbn, hqbn, hcase⟩ := bBind_inv hcase
        have hqEq : q = localName sB.base.nextLocal ∧ sQ.base.nextLocal = sB.base.nextLocal + 1 := by
          have aux : ∀ (fF : BLowerM String), fF sB = .ok (q, sQ) →
              (∀ s, fF s = .ok (localName s.base.nextLocal, { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })) →
              q = localName sB.base.nextLocal ∧ sQ.base.nextLocal = sB.base.nextLocal + 1 := fun fF hf hd => by
            rw [hd] at hf; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); exact ⟨rfl, rfl⟩
          exact aux _ hq (fun _ => rfl)
        have hqbnEq : qbn = localName (sB.base.nextLocal + 1) := by
          have aux : ∀ (fF : BLowerM String), fF sQ = .ok (qbn, sQbn) →
              (∀ s, fF s = .ok (localName s.base.nextLocal, { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })) →
              qbn = localName sQ.base.nextLocal := fun fF hf hd => by
            rw [hd] at hf; obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
          rw [aux _ hqbn (fun _ => rfl), hqEq.2]
        obtain ⟨zBody, sZ, hz, hcase⟩ := bBind_inv hcase
        obtain ⟨sBody, sS, hs, hcase⟩ := bBind_inv hcase
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨wx, hm, bs, body, evX, hsel, evB⟩ := evalExprSplit_match_inv ev
        obtain ⟨hlx, rfl⟩ := evalExprSplit_var_inv evX
        rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx; obtain ⟨_, rfl⟩ := hlx
        set natArm : Lower.Pat × Lower.Expr := (pN (.bind q), matchE (vE q) [(.literal 0, zBody), (.wildcard, sBody)])
        set bigNatArm : Lower.Pat × Lower.Expr :=
          (pC "BN" [.bind qbn], matchE (callE "KernelPrim::klimbs_is_zero" [vE qbn]) [(.literal 0, sBody), (.wildcard, zBody)])
        have hmapApp : List.map (fun arm => (Aiur.Generic.Pattern.map Nat.cast arm.1, Aiur.Generic.Expr.map Nat.cast arm.2))
              (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2)) (arms ++ [natArm, bigNatArm, erasedArm, strArm] ++ match dE with | some e => [(.wildcard, e)] | none => [])) =
            (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
              ([natArm, bigNatArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
              (match dE with | some e => [(.wildcard, qualifyExprF F e)] | none => []) := by
          rw [List.map_append, List.map_append, List.map_append, List.map_append]; congr 1
          · congr 1; rw [List.map_map]; rfl
          · cases dE <;> simp [qualifyPat, Aiur.Generic.Pattern.map, qualifyExprF]
        have hsel := hmapApp ▸ hsel
        have hleStM : st.base.nextLocal ≤ sB.base.nextLocal := by
          rw [hnlB]; exact (((hfbSpec.1.trans hleM).trans hleE).trans hleSt).base.nextLocal
        cases hvr with
        | @nat n hn =>
          have hmissArms := selectArm_ctorArms_miss_w (P := P) (world := world) (h := hm) (ps := [.field (n : F)]) Lower.ctorNameOf_ne_N firsts
          have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "N" [.field (n : F)])
              ([natArm, bigNatArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
              .ok (some ([(q, .field (n : F))], qualifyExprF F (matchE (vE q) [(.literal 0, zBody), (.wildcard, sBody)]))) := by
            simp only [natArm, List.map_cons, SourceSemantics.selectArm, pN, qualifyPatF, qualifyPat, qualifyTy, objTy,
              Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
              Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, bne_self_eq_false,
              Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
            simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure]
          have hsel12 := selectArm_append_of_none_w hmissArms hselMid
          rcases selectArm_append_inv_w hsel with h12 | ⟨h12, _⟩
          · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12; obtain ⟨rfl, rfl⟩ := h12
            obtain ⟨vq, hm1, evQ, hbr⟩ := evalExprSplit_match_lit_wild_inv_w evB
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evQ
            obtain ⟨hlq, rfl⟩ := evalExprSplit_var_inv evQ
            simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlq
            obtain ⟨_, rfl⟩ := hlq
            refine hNatSplitP (loc' := (q, .field (n : F)) :: locals) hz hs (fun _ _ _ => ⟨_, rfl, rfl⟩) rfl
              (Or.inr ⟨rfl, sB.base.nextLocal, .field (n : F), hleStM, by rw [hqEq.1]⟩) ?_
            rcases hbr with ⟨hn0F, evZ⟩ | ⟨hnNeF, evS⟩
            · exact Or.inl ⟨fc.natCast_inj56 hn (by unfold natLimit; omega) (by simpa using Value.field.inj hn0F), by simpa using evZ⟩
            · cases n with | zero => exact False.elim (hnNeF (by simp)) | succ m => exact Or.inr ⟨Nat.succ_pos m, by simpa using evS⟩
          · rw [hsel12] at h12; cases h12
        | @natBig n p hp =>
          have hmissArms := selectArm_ctorArms_miss_w (P := P) (world := world) (h := hm) (ps := [p]) ctorNameOf_ne_BN firsts
          have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "BN" [p])
              ([natArm, bigNatArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
              .ok (some ([(qbn, p)], qualifyExprF F (matchE (callE "KernelPrim::klimbs_is_zero" [vE qbn]) [(.literal 0, sBody), (.wildcard, zBody)]))) := by
            have hBNN : ("BN" != "N") = true := by decide
            simp only [natArm, bigNatArm, List.map_cons, SourceSemantics.selectArm, pN, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
              Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
              Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, hBNN, bne_self_eq_false,
              Bool.false_or, Bool.true_or, Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
            simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure]
          have hsel12 := selectArm_append_of_none_w hmissArms hselMid
          rcases selectArm_append_inv_w hsel with h12 | ⟨h12, _⟩
          · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12; obtain ⟨rfl, rfl⟩ := h12
            obtain ⟨vz, hm1, evZ, hbr⟩ := evalExprSplit_match_lit_wild_inv_w evB
            simp only [callE, vE, qualifyExprF, qualifyExpr,
              show qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at evZ
            obtain ⟨vp, hmQ, evQ, hcalZ⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evZ
            obtain ⟨hlq, rfl⟩ := evalExprSplit_var_inv evQ
            simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlq
            obtain ⟨_, rfl⟩ := hlq
            obtain ⟨rfl, hhm⟩ := kp.nat_is_zero n p _ _ _ hp hcalZ; subst hhm
            refine hNatSplitP (loc' := (qbn, p) :: locals) hz hs (fun _ _ _ => ⟨_, rfl, rfl⟩) rfl
              (Or.inr ⟨rfl, sB.base.nextLocal + 1, p, Nat.le_trans hleStM (Nat.le_succ _), by rw [hqbnEq]⟩) ?_
            rcases hbr with ⟨hz0, evS⟩ | ⟨hzNe, evZ'⟩
            · cases n with | zero => simp at hz0 | succ m => exact Or.inr ⟨Nat.succ_pos m, by simpa using evS⟩
            · cases n with | zero => exact Or.inl ⟨rfl, by simpa using evZ'⟩ | succ _ => exact False.elim (hzNe (by simp))
          · rw [hsel12] at h12; cases h12
        | erased =>
          have hmissArms := selectArm_ctorArms_miss_w (P := P) (world := world) (h := hm) (ps := []) Lower.ctorNameOf_ne_E firsts
          have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "E" [])
              ([natArm, bigNatArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some ([], qualifyExprF F erTr)) := by
            have hEN : ("E" != "N") = true := by decide
            have hEBN : ("E" != "BN") = true := by decide
            simp only [natArm, bigNatArm, erasedArm, List.map_cons, SourceSemantics.selectArm, pN, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
              Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
              Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, bne_self_eq_false,
              Bool.false_or, Bool.or_self, Bool.false_eq_true, hEN, hEBN, Bool.true_or, bind, Except.bind, pure, Except.pure]
            simp [matchListWith, pure, Except.pure]
          have hsel12 := selectArm_append_of_none_w hmissArms hselMid
          rcases selectArm_append_inv_w hsel with h12 | ⟨h12, _⟩
          · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12; obtain ⟨rfl, rfl⟩ := h12
            exact False.elim (evalExprSplit_of_isTrapExpr herTrap evB)
          · rw [hsel12] at h12; cases h12
        | @str s bw _ =>
          have hmissArms := selectArm_ctorArms_miss_w (P := P) (world := world) (h := hm) (ps := [bw]) Lower.ctorNameOf_ne_S firsts
          have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw])
              ([natArm, bigNatArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some ([], qualifyExprF F stTr)) := by
            have hSN : ("S" != "N") = true := by decide
            have hSBN : ("S" != "BN") = true := by decide
            have hSE : ("S" != "E") = true := by decide
            simp only [natArm, bigNatArm, erasedArm, strArm, List.map_cons, SourceSemantics.selectArm, pN, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
              Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
              Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, bne_self_eq_false,
              Bool.false_or, Bool.or_self, Bool.false_eq_true, hSN, hSBN, hSE, Bool.true_or, bind, Except.bind, pure, Except.pure]
            simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure]
          have hsel12 := selectArm_append_of_none_w hmissArms hselMid
          rcases selectArm_append_inv_w hsel with h12 | ⟨h12, _⟩
          · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12; obtain ⟨rfl, rfl⟩ := h12
            exact False.elim (evalExprSplit_of_isTrapExpr hstTrap evB)
          · rw [hsel12] at h12; cases h12
        | @ctor ci idx entry fs ps hget hkey hflen hvrs =>
          have hpsLen : ps.length = entry.arity := by have := hvrs.length_eq; omega
          have hctorSel := selectArm_ctorArms_ctor_w (world := world) (h := hm) hnd hkeys hget hpsLen firsts
          rw [firstPerKey_nil_find?, hkey] at hctorSel
          have hmissMid : SourceSemantics.selectArm world [] hm (.construct objQName (ctorNameOf idx ci.key) ps)
              ([natArm, bigNatArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none := by
            have hN := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx ci.key)
            have hBN := bne_iff_ne.mpr (ctorNameOf_ne_BN idx ci.key)
            have hE := bne_iff_ne.mpr (Lower.ctorNameOf_ne_E idx ci.key)
            have hS := bne_iff_ne.mpr (Lower.ctorNameOf_ne_S idx ci.key)
            simp only [natArm, bigNatArm, erasedArm, strArm, List.map_cons, List.map_nil, SourceSemantics.selectArm, pN, pC,
              qualifyPatF, qualifyPat, qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.isEmpty_nil, ↓reduceIte,
              List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_or, hN, hBN, hE, hS, Bool.true_or, bind, Except.bind, pure, Except.pure]
          cases hf : altEs.find? (·.1 == ci.key) with
          | some kb =>
            rcases kb with ⟨k', be⟩; have hk'Eq : k' = ci.key := beq_iff_eq.mp (by simpa using List.find?_some hf); subst hk'Eq
            rw [hf, Option.map_some] at hctorSel
            rcases selectArm_append_inv_w hsel with h12 | ⟨h12, _⟩
            · rcases selectArm_append_inv_w h12 with h1 | ⟨h1, _⟩
              · rw [hctorSel, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
                exact ⟨ci.key, fs, be, locals, rfl, Or.inl hf, evB, Or.inl rfl⟩
              · rw [hctorSel] at h1; cases h1
            · have := (selectArm_append_none_inv_w h12).1; rw [hctorSel] at this; cases this
          | none =>
            rw [hf, Option.map_none] at hctorSel
            rcases selectArm_append_inv_w hsel with h12 | ⟨_, h3⟩
            · rcases selectArm_append_inv_w h12 with h1 | ⟨_, h2⟩
              · rw [hctorSel] at h1; cases h1
              · rw [hmissMid] at h2; cases h2
            · cases hd : dE with
              | none => rw [hd] at h3; cases h3
              | some de =>
                rw [hd] at h3; simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h3; obtain ⟨rfl, rfl⟩ := h3
                exact ⟨ci.key, fs, de, locals, rfl, Or.inr ⟨hf, rfl⟩, evB, Or.inl rfl⟩

end BigPrimRhsCaseWord


end IxCC.AiurBackend.BigNatWordBackward
