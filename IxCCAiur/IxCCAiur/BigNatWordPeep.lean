import IxCCAiur.BigNatWordCore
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

open private bLiftPub liftBasePub bMarkPub bMarkBigNatPub bMarkStatePub bBind_inv bFreshLocal_stateLe bMark_stateLe bMarkState_stateLe bLift_throw_false markBigRep_stateLe forIn_markBigRep_stateLe withUnboxedWordArgs_poly dataCtorIdx_poly tPrimBigE_stateLe tRhsBigE_stateLe tCodeBigE_stateLe tAltsBigE_stateLe tOptBigE_stateLe tFunBigE_stateLe wordRepOfW mem_of_lookup_eq_some_w liftBase_inv_w wordOutRepPubW varBigRep_eq_base_inv_w filterMapM_pure_stateT_w repOf_eq_data_inv_w from IxCCAiur.BigNatWordCore

/-! ## Section 7: Active-Peephole `PeepInv`, `BigProgramState.hasFun_word`, & `BU32CodeSafeAt` -/

section BigPeepAndSafe

/-! ### Section 7A: `PeepLeaf` / `PeepInv` Combinators & `TypedLower` / `BigNatLower` Proofs -/

private theorem PeepLeaf_toPeepInv_w {noW32 : Bool} {lo hi : Nat} {e : Lower.Expr}
    (h : PeepLeaf noW32 lo hi e) : PeepInv noW32 lo hi e where
  simple := h.simple
  lits := h.lits
  noShadow := h.noShadow
  noPoly := h.noPoly
  argsClean := peepholeArgsClean_of_noTakesU32Args isUserOrJpName h.noTakes
  clean := h.clean

private theorem PeepLeaf_mono_w {noW32 : Bool} {lo hi lo' hi' : Nat} {e : Lower.Expr}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (h : PeepLeaf noW32 lo hi e) :
    PeepLeaf noW32 lo' hi' e where
  simple := h.simple
  lits := h.lits
  lits56 := h.lits56
  noShadow := fun b hb => h.noShadow b (fun k hk1 hk2 => hb k (by omega) (by omega))
  noPoly := h.noPoly
  noUser := h.noUser
  noTakes := h.noTakes
  clean := h.clean

private theorem PeepInv_mono_w {noW32 : Bool} {lo hi lo' hi' : Nat} {e : Lower.Expr}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (h : PeepInv noW32 lo hi e) :
    PeepInv noW32 lo' hi' e where
  simple := h.simple
  lits := h.lits
  noShadow := fun b hb => h.noShadow b (fun k hk1 hk2 => hb k (by omega) (by omega))
  noPoly := h.noPoly
  argsClean := h.argsClean
  clean := h.clean

private theorem PeepInv_toFnPeepInv_w {noW32 : Bool} {lo hi : Nat} {pns : List String} {body : Lower.Expr}
    (hlt : AllLocalLt lo pns) (h : PeepInv noW32 lo hi body) :
    FnPeepInv noW32 pns body where
  simple := h.simple
  lits := h.lits
  noShadow := h.noShadow pns (fun _ hk _ => hlt.not_mem hk)
  noPoly := h.noPoly
  argsClean := h.argsClean
  clean := h.clean

private theorem noLetShadowList_iff_w {bound : List String} {xs : List Lower.Expr} :
    Peephole.noLetShadowList bound xs = true ↔ ∀ x ∈ xs, Peephole.noLetShadow bound x = true := by
  induction xs with
  | nil => simp [Peephole.noLetShadowList]
  | cons hd tl ih => simp [Peephole.noLetShadowList, ih]

private theorem allLitsLtList_iff_w {bound : Nat} {xs : List Lower.Expr} :
    Peephole.allLitsLtList bound xs = true ↔ ∀ x ∈ xs, Peephole.allLitsLt bound x = true := by
  induction xs with
  | nil => simp [Peephole.allLitsLtList]
  | cons hd tl ih => simp [Peephole.allLitsLtList, ih]

private theorem allLitsLtArms_iff_w {bound : Nat} {arms : List (Lower.Pat × Lower.Expr)} :
    Peephole.allLitsLtArms bound arms = true ↔ ∀ a ∈ arms, Peephole.allLitsLt bound a.2 = true := by
  induction arms with
  | nil => simp [Peephole.allLitsLtArms]
  | cons hd tl ih => rcases hd with ⟨p, b⟩; simp [Peephole.allLitsLtArms, ih]

private theorem noLetShadowArms_iff_w {bound : List String} {arms : List (Lower.Pat × Lower.Expr)} :
    Peephole.noLetShadowArms bound arms = true ↔
      ∀ a ∈ arms, Peephole.noLetShadow (Peephole.patBoundNames a.1 ++ bound) a.2 = true := by
  induction arms with
  | nil => simp [Peephole.noLetShadowArms]
  | cons hd tl ih => rcases hd with ⟨p, b⟩; simp [Peephole.noLetShadowArms, ih]

private theorem PeepLeaf_lit_w {noW32 : Bool} {lo hi n : Nat} (hn : n < natLimit) :
    PeepLeaf noW32 lo hi (litE n) where
  simple := rfl
  lits := rfl
  lits56 := by simp [litE, Peephole.allLitsLt, hn]
  noShadow := fun _ _ => rfl
  noPoly := rfl
  noUser := rfl
  noTakes := rfl
  clean := fun _ => rfl

private theorem PeepLeaf_var_w {noW32 : Bool} {lo hi : Nat} (nm : String) :
    PeepLeaf noW32 lo hi (vE nm) where
  simple := rfl; lits := rfl; lits56 := rfl; noShadow := fun _ _ => rfl
  noPoly := rfl; noUser := rfl; noTakes := rfl; clean := fun _ => rfl

private theorem PeepLeaf_tuple_w {noW32 : Bool} {lo hi : Nat} {xs : List Lower.Expr}
    (hxs : ∀ x ∈ xs, PeepLeaf noW32 lo hi x) : PeepLeaf noW32 lo hi (.tuple xs) where
  simple := Peephole.isSimpleExprList_iff.mpr fun x hx => (hxs x hx).simple
  lits := Peephole.literalsBoundedList_iff.mpr fun x hx => (hxs x hx).lits
  lits56 := allLitsLtList_iff_w.mpr fun x hx => (hxs x hx).lits56
  noShadow := fun b hb => noLetShadowList_iff_w.mpr fun x hx => (hxs x hx).noShadow b hb
  noPoly := noPolyCallsList_iff.mpr fun x hx => (hxs x hx).noPoly
  noUser := noUserCallsList_iff.mpr fun x hx => (hxs x hx).noUser
  noTakes := noTakesU32ArgsList_iff.mpr fun x hx => (hxs x hx).noTakes
  clean := fun h => isCleanNoU32List_iff.mpr fun x hx => (hxs x hx).clean h

private theorem PeepLeaf_array_w {noW32 : Bool} {lo hi : Nat} {xs : List Lower.Expr}
    (hxs : ∀ x ∈ xs, PeepLeaf noW32 lo hi x) : PeepLeaf noW32 lo hi (.array xs) where
  simple := Peephole.isSimpleExprList_iff.mpr fun x hx => (hxs x hx).simple
  lits := Peephole.literalsBoundedList_iff.mpr fun x hx => (hxs x hx).lits
  lits56 := allLitsLtList_iff_w.mpr fun x hx => (hxs x hx).lits56
  noShadow := fun b hb => noLetShadowList_iff_w.mpr fun x hx => (hxs x hx).noShadow b hb
  noPoly := noPolyCallsList_iff.mpr fun x hx => (hxs x hx).noPoly
  noUser := noUserCallsList_iff.mpr fun x hx => (hxs x hx).noUser
  noTakes := noTakesU32ArgsList_iff.mpr fun x hx => (hxs x hx).noTakes
  clean := fun h => isCleanNoU32List_iff.mpr fun x hx => (hxs x hx).clean h

private theorem PeepLeaf_construct_w {noW32 : Bool} {lo hi : Nat}
    {en cn : String} {ts : Option (List Lower.Ty)} {xs : List Lower.Expr}
    (hxs : ∀ x ∈ xs, PeepLeaf noW32 lo hi x) : PeepLeaf noW32 lo hi (.construct en ts cn xs) where
  simple := Peephole.isSimpleExprList_iff.mpr fun x hx => (hxs x hx).simple
  lits := Peephole.literalsBoundedList_iff.mpr fun x hx => (hxs x hx).lits
  lits56 := allLitsLtList_iff_w.mpr fun x hx => (hxs x hx).lits56
  noShadow := fun b hb => noLetShadowList_iff_w.mpr fun x hx => (hxs x hx).noShadow b hb
  noPoly := noPolyCallsList_iff.mpr fun x hx => (hxs x hx).noPoly
  noUser := noUserCallsList_iff.mpr fun x hx => (hxs x hx).noUser
  noTakes := noTakesU32ArgsList_iff.mpr fun x hx => (hxs x hx).noTakes
  clean := fun h => isCleanNoU32List_iff.mpr fun x hx => (hxs x hx).clean h

private theorem PeepLeaf_builtin_w {noW32 : Bool} {lo hi : Nat}
    {bi : Aiur.Generic.Builtin} {xs : List Lower.Expr}
    (hxs : ∀ x ∈ xs, PeepLeaf noW32 lo hi x) : PeepLeaf noW32 lo hi (.builtin bi xs) where
  simple := Peephole.isSimpleExprList_iff.mpr fun x hx => (hxs x hx).simple
  lits := Peephole.literalsBoundedList_iff.mpr fun x hx => (hxs x hx).lits
  lits56 := allLitsLtList_iff_w.mpr fun x hx => (hxs x hx).lits56
  noShadow := fun b hb => noLetShadowList_iff_w.mpr fun x hx => (hxs x hx).noShadow b hb
  noPoly := noPolyCallsList_iff.mpr fun x hx => (hxs x hx).noPoly
  noUser := noUserCallsList_iff.mpr fun x hx => (hxs x hx).noUser
  noTakes := noTakesU32ArgsList_iff.mpr fun x hx => (hxs x hx).noTakes
  clean := fun h => isCleanNoU32List_iff.mpr fun x hx => (hxs x hx).clean h

private theorem PeepLeaf_index_w {noW32 : Bool} {lo hi : Nat} {x : Lower.Expr} (i : Nat)
    (hx : PeepLeaf noW32 lo hi x) : PeepLeaf noW32 lo hi (.index x i) :=
  ⟨hx.simple, hx.lits, hx.lits56, hx.noShadow, hx.noPoly, hx.noUser, hx.noTakes, hx.clean⟩

private theorem PeepLeaf_project_w {noW32 : Bool} {lo hi : Nat} {x : Lower.Expr} (i : Nat)
    (hx : PeepLeaf noW32 lo hi x) : PeepLeaf noW32 lo hi (.project x i) :=
  ⟨hx.simple, hx.lits, hx.lits56, hx.noShadow, hx.noPoly, hx.noUser, hx.noTakes, hx.clean⟩

private theorem PeepLeaf_store_w {noW32 : Bool} {lo hi : Nat} {x : Lower.Expr}
    (hx : PeepLeaf noW32 lo hi x) : PeepLeaf noW32 lo hi (.store x) :=
  ⟨hx.simple, hx.lits, hx.lits56, hx.noShadow, hx.noPoly, hx.noUser, hx.noTakes, hx.clean⟩

private theorem PeepLeaf_load_w {noW32 : Bool} {lo hi : Nat} {x : Lower.Expr}
    (hx : PeepLeaf noW32 lo hi x) : PeepLeaf noW32 lo hi (.load x) :=
  ⟨hx.simple, hx.lits, hx.lits56, hx.noShadow, hx.noPoly, hx.noUser, hx.noTakes, hx.clean⟩

private theorem PeepLeaf_binary_w {noW32 : Bool} {lo hi : Nat} (op : Aiur.BinOp) {l r : Lower.Expr}
    (hl : PeepLeaf noW32 lo hi l) (hr : PeepLeaf noW32 lo hi r) :
    PeepLeaf noW32 lo hi (.binary op l r) where
  simple := by simp [Peephole.isSimpleExpr, hl.simple, hr.simple]
  lits := by simp [Peephole.literalsBounded, hl.lits, hr.lits]
  lits56 := by simp [Peephole.allLitsLt, hl.lits56, hr.lits56]
  noShadow := fun b hb => by simp [Peephole.noLetShadow, hl.noShadow b hb, hr.noShadow b hb]
  noPoly := by simp [noPolyCalls, hl.noPoly, hr.noPoly]
  noUser := by simp [noUserCalls, hl.noUser, hr.noUser]
  noTakes := by simp [noTakesU32Args, hl.noTakes, hr.noTakes]
  clean := fun h => by simp [isCleanNoU32, hl.clean h, hr.clean h]

private theorem PeepLeaf_seq_w {noW32 : Bool} {lo hi : Nat} {a b : Lower.Expr}
    (ha : PeepLeaf noW32 lo hi a) (hb : PeepLeaf noW32 lo hi b) :
    PeepLeaf noW32 lo hi (seqE a b) where
  simple := by simp [seqE, Peephole.isSimpleExpr, Peephole.isSimplePat, ha.simple, hb.simple]
  lits := by simp [seqE, Peephole.literalsBounded, ha.lits, hb.lits]
  lits56 := by simp [seqE, Peephole.allLitsLt, ha.lits56, hb.lits56]
  noShadow := fun bd hbd => by
    simp [seqE, Peephole.noLetShadow, Peephole.patBoundNames, ha.noShadow bd hbd, hb.noShadow bd hbd]
  noPoly := by simp [seqE, noPolyCalls, ha.noPoly, hb.noPoly]
  noUser := by simp [seqE, noUserCalls, ha.noUser, hb.noUser]
  noTakes := by simp [seqE, noTakesU32Args, ha.noTakes, hb.noTakes]
  clean := fun h => by simp [seqE, isCleanNoU32, isSimplePat, ha.clean h, hb.clean h]

private theorem PeepLeaf_letLocal_w {noW32 : Bool} {lo k hi : Nat} {v b : Lower.Expr}
    (hk1 : lo ≤ k) (hk2 : k < hi)
    (hv : PeepLeaf noW32 lo hi v) (hb : PeepLeaf noW32 (k + 1) hi b) :
    PeepLeaf noW32 lo hi (letE (localName k) v b) where
  simple := by simp [letE, Peephole.isSimpleExpr, Peephole.isSimplePat, hv.simple, hb.simple]
  lits := by simp [letE, Peephole.literalsBounded, hv.lits, hb.lits]
  lits56 := by simp [letE, Peephole.allLitsLt, hv.lits56, hb.lits56]
  noShadow := fun bd hbd => by
    have hnot : localName k ∉ bd := hbd k hk1 hk2
    have hb' := hb.noShadow (localName k :: bd) fun j hj1 hj2 hmem => by
      rcases List.mem_cons.mp hmem with heq | hmem'
      · have := localName_inj heq; omega
      · exact hbd j (by omega) hj2 hmem'
    simp [letE, Peephole.noLetShadow, Peephole.patBoundNames, hnot, hv.noShadow bd hbd, hb']
  noPoly := by simp [letE, noPolyCalls, hv.noPoly, hb.noPoly]
  noUser := by simp [letE, noUserCalls, hv.noUser, hb.noUser]
  noTakes := by simp [letE, noTakesU32Args, hv.noTakes, hb.noTakes]
  clean := fun h => by simp [letE, isCleanNoU32, isSimplePat, hv.clean h, hb.clean h]

private theorem PeepLeaf_letLocal2_w {noW32 : Bool} {lo k1 k2 hi : Nat} {v1 v2 b : Lower.Expr}
    (h1 : lo ≤ k1) (h12 : k1 < k2) (h2 : k2 < hi)
    (hv1 : PeepLeaf noW32 lo k1 v1) (hv2 : PeepLeaf noW32 lo k1 v2)
    (hb : PeepLeaf noW32 (k2 + 1) hi b) :
    PeepLeaf noW32 lo hi (letE (localName k1) v1 (letE (localName k2) v2 b)) where
  simple := by simp [letE, Peephole.isSimpleExpr, Peephole.isSimplePat, hv1.simple, hv2.simple, hb.simple]
  lits := by simp [letE, Peephole.literalsBounded, hv1.lits, hv2.lits, hb.lits]
  lits56 := by simp [letE, Peephole.allLitsLt, hv1.lits56, hv2.lits56, hb.lits56]
  noShadow := fun bd hbd => by
    have hnot1 : localName k1 ∉ bd := hbd k1 h1 (by omega)
    have hnot2 : localName k2 ∉ bd := hbd k2 (by omega) h2
    have hne : localName k2 ≠ localName k1 := fun heq => by have := localName_inj heq; omega
    have hv1' := hv1.noShadow bd (fun j hj1 hj2 => hbd j hj1 (by omega))
    have hv2' := hv2.noShadow (localName k1 :: bd) fun j hj1 hj2 hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · have := localName_inj heq; omega
      · exact hbd j hj1 (by omega) hm'
    have hb' := hb.noShadow (localName k2 :: localName k1 :: bd) fun j hj1 hj2 hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · have := localName_inj heq; omega
      · rcases List.mem_cons.mp hm' with heq | hm''
        · have := localName_inj heq; omega
        · exact hbd j (by omega) hj2 hm''
    simp [letE, Peephole.noLetShadow, Peephole.patBoundNames, hnot1, hnot2, hne, hv1', hv2', hb']
  noPoly := by simp [letE, noPolyCalls, hv1.noPoly, hv2.noPoly, hb.noPoly]
  noUser := by simp [letE, noUserCalls, hv1.noUser, hv2.noUser, hb.noUser]
  noTakes := by simp [letE, noTakesU32Args, hv1.noTakes, hv2.noTakes, hb.noTakes]
  clean := fun h => by simp [letE, isCleanNoU32, isSimplePat, hv1.clean h, hv2.clean h, hb.clean h]

private theorem PeepLeaf_letTupleWildLocal_w {noW32 : Bool} {lo k hi : Nat} {v b : Lower.Expr}
    (hk1 : lo ≤ k) (hk2 : k < hi)
    (hv : PeepLeaf noW32 lo hi v) (hb : PeepLeaf noW32 (k + 1) hi b) :
    PeepLeaf noW32 lo hi (.letValue (.tuple [.wildcard, .bind (localName k)]) v b) where
  simple := by simp [Peephole.isSimpleExpr, Peephole.isSimplePat, Peephole.isSimplePatList, hv.simple, hb.simple]
  lits := by simp [Peephole.literalsBounded, hv.lits, hb.lits]
  lits56 := by simp [Peephole.allLitsLt, hv.lits56, hb.lits56]
  noShadow := fun bd hbd => by
    have hnot : localName k ∉ bd := hbd k hk1 hk2
    have hb' := hb.noShadow (localName k :: bd) fun j hj1 hj2 hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · have := localName_inj heq; omega
      · exact hbd j (by omega) hj2 hm'
    simp [Peephole.noLetShadow, Peephole.patBoundNames, Peephole.patBoundNamesList, hnot, hv.noShadow bd hbd, hb']
  noPoly := by simp [noPolyCalls, hv.noPoly, hb.noPoly]
  noUser := by simp [noUserCalls, hv.noUser, hb.noUser]
  noTakes := by simp [noTakesU32Args, hv.noTakes, hb.noTakes]
  clean := fun h => by simp [isCleanNoU32, isSimplePat, isSimplePatList, hv.clean h, hb.clean h]

private theorem PeepLeaf_letTupleLocalWild_w {noW32 : Bool} {lo k hi : Nat} {v b : Lower.Expr}
    (hk1 : lo ≤ k) (hk2 : k < hi)
    (hv : PeepLeaf noW32 lo hi v) (hb : PeepLeaf noW32 (k + 1) hi b) :
    PeepLeaf noW32 lo hi (.letValue (.tuple [.bind (localName k), .wildcard]) v b) where
  simple := by simp [Peephole.isSimpleExpr, Peephole.isSimplePat, Peephole.isSimplePatList, hv.simple, hb.simple]
  lits := by simp [Peephole.literalsBounded, hv.lits, hb.lits]
  lits56 := by simp [Peephole.allLitsLt, hv.lits56, hb.lits56]
  noShadow := fun bd hbd => by
    have hnot : localName k ∉ bd := hbd k hk1 hk2
    have hb' := hb.noShadow (localName k :: bd) fun j hj1 hj2 hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · have := localName_inj heq; omega
      · exact hbd j (by omega) hj2 hm'
    simp [Peephole.noLetShadow, Peephole.patBoundNames, Peephole.patBoundNamesList, hnot, hv.noShadow bd hbd, hb']
  noPoly := by simp [noPolyCalls, hv.noPoly, hb.noPoly]
  noUser := by simp [noUserCalls, hv.noUser, hb.noUser]
  noTakes := by simp [noTakesU32Args, hv.noTakes, hb.noTakes]
  clean := fun h => by simp [isCleanNoU32, isSimplePat, isSimplePatList, hv.clean h, hb.clean h]

private theorem PeepLeaf_letTupleLocal2_pair_w {noW32 : Bool} {lo k1 k2 k3 k4 hi : Nat}
    {v1 v2 b : Lower.Expr}
    (h1 : lo ≤ k1) (h12 : k1 < k2) (h23 : k2 < k3) (h34 : k3 < k4) (h4 : k4 < hi)
    (hv1 : PeepLeaf noW32 lo k1 v1) (hv2 : PeepLeaf noW32 lo k1 v2)
    (hb : PeepLeaf noW32 (k4 + 1) hi b) :
    PeepLeaf noW32 lo hi
      (.letValue (.tuple [.bind (localName k1), .bind (localName k2)]) v1
        (.letValue (.tuple [.bind (localName k3), .bind (localName k4)]) v2 b)) where
  simple := by simp [Peephole.isSimpleExpr, Peephole.isSimplePat, Peephole.isSimplePatList, hv1.simple, hv2.simple, hb.simple]
  lits := by simp [Peephole.literalsBounded, hv1.lits, hv2.lits, hb.lits]
  lits56 := by simp [Peephole.allLitsLt, hv1.lits56, hv2.lits56, hb.lits56]
  noShadow := fun bd hbd => by
    have hnot1 : localName k1 ∉ bd := hbd k1 h1 (by omega)
    have hnot2 : localName k2 ∉ bd := hbd k2 (by omega) (by omega)
    have hnot3 : localName k3 ∉ bd := hbd k3 (by omega) (by omega)
    have hnot4 : localName k4 ∉ bd := hbd k4 (by omega) h4
    have hne : ∀ a b : Nat, a ≠ b → localName a ≠ localName b := fun a b hab heq => hab (localName_inj heq)
    have hv1' := hv1.noShadow bd (fun j hj1 hj2 => hbd j hj1 (by omega))
    have hv2' := hv2.noShadow (localName k1 :: localName k2 :: bd) fun j hj1 hj2 hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · have := localName_inj heq; omega
      · rcases List.mem_cons.mp hm' with heq | hm''
        · have := localName_inj heq; omega
        · exact hbd j hj1 (by omega) hm''
    have hb' := hb.noShadow (localName k3 :: localName k4 :: localName k1 :: localName k2 :: bd) fun j hj1 hj2 hm => by
      rcases List.mem_cons.mp hm with heq | hm1
      · have := localName_inj heq; omega
      · rcases List.mem_cons.mp hm1 with heq | hm2
        · have := localName_inj heq; omega
        · rcases List.mem_cons.mp hm2 with heq | hm3
          · have := localName_inj heq; omega
          · rcases List.mem_cons.mp hm3 with heq | hm4
            · have := localName_inj heq; omega
            · exact hbd j (by omega) hj2 hm4
    simp [Peephole.noLetShadow, Peephole.patBoundNames, Peephole.patBoundNamesList,
      hnot1, hnot2, hnot3, hnot4, hne k3 k1 (by omega), hne k3 k2 (by omega),
      hne k4 k1 (by omega), hne k4 k2 (by omega), hv1', hv2', hb']
  noPoly := by simp [noPolyCalls, hv1.noPoly, hv2.noPoly, hb.noPoly]
  noUser := by simp [noUserCalls, hv1.noUser, hv2.noUser, hb.noUser]
  noTakes := by simp [noTakesU32Args, hv1.noTakes, hv2.noTakes, hb.noTakes]
  clean := fun h => by simp [isCleanNoU32, isSimplePat, isSimplePatList, hv1.clean h, hv2.clean h, hb.clean h]

private theorem PeepLeaf_callPlain_w {noW32 : Bool} {lo hi : Nat} {nm : String} {xs : List Lower.Expr}
    (hnt : Peephole.takesU32Args nm = false)
    (hnu : isUserOrJpName (qualifyName nm) = false)
    (hnf : nm ≠ "UInt32::from_field")
    (hcl : noW32 = true → isPeepholeU32Name nm = false)
    (hxs : ∀ x ∈ xs, PeepLeaf noW32 lo hi x) :
    PeepLeaf noW32 lo hi (callE nm xs) where
  simple := Peephole.isSimpleExprList_iff.mpr fun x hx => (hxs x hx).simple
  lits := by
    cases xs with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil =>
        have ha := hxs a List.mem_cons_self
        have hnfB : (nm == "UInt32::from_field") = false := beq_false_of_ne hnf
        simp only [callE, Peephole.literalsBounded, hnfB, Bool.false_eq_true, ↓reduceIte]
        split <;> simp [ha.lits, ha.lits56]
      | cons b rest' =>
        simp only [callE, Peephole.literalsBounded]
        exact Peephole.literalsBoundedList_iff.mpr fun x hx => (hxs x hx).lits
  lits56 := allLitsLtList_iff_w.mpr fun x hx => (hxs x hx).lits56
  noShadow := fun b hb => noLetShadowList_iff_w.mpr fun x hx => (hxs x hx).noShadow b hb
  noPoly := by simp only [callE, noPolyCalls, Bool.true_and]; exact noPolyCallsList_iff.mpr fun x hx => (hxs x hx).noPoly
  noUser := by simp only [callE, noUserCalls, hnu, Bool.not_false, Bool.true_and]; exact noUserCallsList_iff.mpr fun x hx => (hxs x hx).noUser
  noTakes := by simp only [callE, noTakesU32Args, hnt, Bool.not_false, Bool.true_and]; exact noTakesU32ArgsList_iff.mpr fun x hx => (hxs x hx).noTakes
  clean := fun h => by
    simp only [callE, isCleanNoU32, hcl h, Bool.not_false, Bool.true_and]
    exact isCleanNoU32List_iff.mpr fun x hx => (hxs x hx).clean h

private theorem PeepLeaf_callU32FromField_w {noW32 : Bool} {lo hi n : Nat}
    (hnw : noW32 = false) (hn : n < U32.base) :
    PeepLeaf noW32 lo hi (callE "UInt32::from_field" [litE n]) where
  simple := rfl
  lits := by simp [callE, litE, Peephole.literalsBounded, Peephole.allLitsLt, hn]
  lits56 := by
    have hn56 : n < natLimit := lt_trans hn (by decide)
    simp [callE, litE, Peephole.allLitsLt, Peephole.allLitsLtList, hn56]
  noShadow := fun _ _ => rfl
  noPoly := rfl
  noUser := by simp [callE, litE, noUserCalls, noUserCallsList]; decide
  noTakes := by simp [callE, litE, noTakesU32Args, noTakesU32ArgsList]; decide
  clean := fun h => by rw [hnw] at h; cases h

private theorem PeepLeaf_u32LitExpr_w {noW32 : Bool} {lo hi : Nat} (n : Nat) (hnw : noW32 = false) :
    PeepLeaf noW32 lo hi (u32LitExpr n) := by
  unfold u32LitExpr; dsimp only
  refine PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun h => by rw [hnw] at h; cases h) fun x hx => ?_
  simp only [List.mem_singleton] at hx; subst hx
  refine PeepLeaf_array_w fun y hy => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl <;>
    exact PeepLeaf_lit_w (lt_trans (Nat.mod_lt _ (by decide)) (by decide))

private theorem PeepLeaf_u64LitExpr_w {noW32 : Bool} {lo hi : Nat} (n : Nat) :
    PeepLeaf noW32 lo hi (u64LitExpr n) := by
  unfold u64LitExpr
  refine PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => ?_
  simp only [List.mem_singleton] at hx; subst hx
  refine PeepLeaf_array_w fun y hy => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact PeepLeaf_lit_w (lt_trans (Nat.mod_lt _ (by decide)) (by decide))

private theorem PeepLeaf_limbsToKlimbsExpr_w {noW32 : Bool} {lo hi : Nat} :
    ∀ ls : List UInt64, PeepLeaf noW32 lo hi (BigNatLower.limbsToKlimbsExpr ls)
  | [] => PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) (fun _ h => by cases h)
  | w :: rest =>
    PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact PeepLeaf_u64LitExpr_w w.toNat
      · exact PeepLeaf_limbsToKlimbsExpr_w rest

private theorem PeepLeaf_natToKlimbsExpr_w {noW32 : Bool} {lo hi : Nat} (n : Nat) :
    PeepLeaf noW32 lo hi (BigNatLower.natToKlimbsExpr n) :=
  PeepLeaf_limbsToKlimbsExpr_w _

private theorem PeepLeaf_matchArms_w {noW32 : Bool} {lo hi : Nat}
    {s : Lower.Expr} {arms : List (Lower.Pat × Lower.Expr)}
    (hs : PeepLeaf noW32 lo hi s)
    (hArms : ∀ a ∈ arms,
      Peephole.isSimplePat a.1 = true ∧ isSimplePat a.1 = true ∧
      ∃ lo' hi', lo ≤ lo' ∧ hi' ≤ hi ∧
        (∀ k, lo' ≤ k → k < hi' → localName k ∉ Peephole.patBoundNames a.1) ∧
        PeepLeaf noW32 lo' hi' a.2) :
    PeepLeaf noW32 lo hi (matchE s arms) where
  simple := by
    simp only [matchE, Peephole.isSimpleExpr, hs.simple, Bool.true_and]
    exact Peephole.isSimpleExprArms_iff.mpr fun a hm => by
      obtain ⟨h1, _, _, _, _, _, _, hb⟩ := hArms a hm; exact ⟨h1, hb.simple⟩
  lits := by
    simp only [matchE, Peephole.literalsBounded, hs.lits, Bool.true_and]
    exact Peephole.literalsBoundedArms_iff.mpr fun a hm => by
      obtain ⟨_, _, _, _, _, _, _, hb⟩ := hArms a hm; exact hb.lits
  lits56 := by
    simp only [matchE, Peephole.allLitsLt, hs.lits56, Bool.true_and]
    exact allLitsLtArms_iff_w.mpr fun a hm => by
      obtain ⟨_, _, _, _, _, _, _, hb⟩ := hArms a hm; exact hb.lits56
  noShadow := fun bd hbd => by
    simp only [matchE, Peephole.noLetShadow, hs.noShadow bd hbd, Bool.true_and]
    refine noLetShadowArms_iff_w.mpr fun a hm => ?_
    obtain ⟨_, _, lo', hi', hlo, hhi, hdisj, hb⟩ := hArms a hm
    exact hb.noShadow (Peephole.patBoundNames a.1 ++ bd) fun k hk1 hk2 hmem => by
      rcases List.mem_append.mp hmem with hp | hbd'
      · exact hdisj k hk1 hk2 hp
      · exact hbd k (by omega) (by omega) hbd'
  noPoly := by
    simp only [matchE, noPolyCalls, hs.noPoly, Bool.true_and]
    exact noPolyCallsArms_iff.mpr fun a hm => by
      obtain ⟨_, _, _, _, _, _, _, hb⟩ := hArms a hm; exact hb.noPoly
  noUser := by
    simp only [matchE, noUserCalls, hs.noUser, Bool.true_and]
    exact noUserCallsArms_iff.mpr fun a hm => by
      obtain ⟨_, _, _, _, _, _, _, hb⟩ := hArms a hm; exact hb.noUser
  noTakes := by
    simp only [matchE, noTakesU32Args, hs.noTakes, Bool.true_and]
    exact noTakesU32ArgsArms_iff.mpr fun a hm => by
      obtain ⟨_, _, _, _, _, _, _, hb⟩ := hArms a hm; exact hb.noTakes
  clean := fun h => by
    simp only [matchE, isCleanNoU32, hs.clean h, Bool.true_and]
    exact isCleanNoU32Arms_iff.mpr fun a hm => by
      obtain ⟨_, h2, _, _, _, _, _, hb⟩ := hArms a hm; exact ⟨h2, hb.clean h⟩

private theorem PeepLeaf_bytesE_w {noW32 : Bool} {lo hi : Nat} :
    ∀ bs : List UInt8, PeepLeaf noW32 lo hi (Lower.bytesE bs)
  | [] => PeepLeaf_construct_w fun _ hm => by cases hm
  | b :: rest =>
    PeepLeaf_construct_w fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact PeepLeaf_lit_w (lt_trans b.toNat_lt (by decide))
      · exact PeepLeaf_store_w (PeepLeaf_bytesE_w rest)

private theorem PeepLeaf_strE_w {noW32 : Bool} {lo hi : Nat} (s : String) :
    PeepLeaf noW32 lo hi (strE s) :=
  PeepLeaf_construct_w fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx
    exact PeepLeaf_bytesE_w _

private theorem PeepLeaf_trapE_w {noW32 : Bool} {lo hi : Nat} (msg : String) :
    PeepLeaf noW32 lo hi (trapE msg) :=
  PeepLeaf_seq_w
    (PeepLeaf_builtin_w fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact PeepLeaf_lit_w (by decide))
    (PeepLeaf_construct_w fun _ hm => by cases hm)

private theorem isSimplePat_replicate_wild_w (n : Nat) :
    Peephole.isSimplePatList (List.replicate n .wildcard) = true ∧
    isSimplePatList (List.replicate n .wildcard) = true ∧
    Peephole.patBoundNamesList (List.replicate n .wildcard) = [] := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    simp [List.replicate_succ, Peephole.isSimplePatList, isSimplePatList,
      Peephole.isSimplePat, isSimplePat, Peephole.patBoundNamesList, Peephole.patBoundNames,
      ih.1, ih.2.1, ih.2.2]

private theorem localName_ne_q_w (k : Nat) : localName k ≠ "q" := by
  intro heq; have hL := congrArg String.toList heq; simp [localName, String.toList_append] at hL

private theorem PeepLeaf_ite_w {noW32 : Bool} {lo hi : Nat} {P : Prop} [Decidable P] {a b : Lower.Expr}
    (ha : P → PeepLeaf noW32 lo hi a) (hb : ¬ P → PeepLeaf noW32 lo hi b) :
    PeepLeaf noW32 lo hi (if P then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

private theorem PeepLeaf_projE_w {noW32 : Bool} {lo hi : Nat} (cx : Lower.Cx) (nx : String) (c : CtorKey) (i : Nat) :
    PeepLeaf noW32 lo hi (Lower.projE cx nx c i) := by
  unfold Lower.projE; dsimp only
  refine PeepLeaf_ite_w (fun _ => PeepLeaf_trapE_w _) (fun _ => PeepLeaf_matchArms_w (PeepLeaf_var_w nx) fun a ha => ?_)
  rw [List.mem_append] at ha
  rcases ha with hTab | hNat
  · cases hce : cx.ctorEntry? c with
    | none => simp only [hce] at hTab; cases hTab
    | some ie =>
      rcases ie with ⟨idx, entry⟩; simp only [hce] at hTab
      by_cases hlt : i < entry.arity
      · simp only [hlt, ↓reduceIte, List.mem_singleton] at hTab; subst hTab
        have hps : ∀ (ls : List Nat),
            let ps := ls.map fun j => if j = i then Aiur.Generic.Pattern.bind "q" else .wildcard
            Peephole.isSimplePatList ps = true ∧ isSimplePatList ps = true ∧
            ∀ k, localName k ∉ Peephole.patBoundNamesList ps := by
          intro ls; induction ls with
          | nil => exact ⟨rfl, rfl, fun _ h => by cases h⟩
          | cons j tl ih =>
            simp only [List.map_cons]
            by_cases hj : j = i
            · simp only [hj, ↓reduceIte, Peephole.isSimplePatList, Peephole.isSimplePat,
                isSimplePatList, isSimplePat, Peephole.patBoundNamesList, Peephole.patBoundNames,
                List.cons_append, List.nil_append, Bool.true_and, ih.1, ih.2.1, true_and]
              intro k hm; rcases List.mem_cons.mp hm with heq | htl
              · exact localName_ne_q_w k heq
              · exact ih.2.2 k htl
            · simp only [hj, ↓reduceIte, Peephole.isSimplePatList, Peephole.isSimplePat,
                isSimplePatList, isSimplePat, Peephole.patBoundNamesList, Peephole.patBoundNames,
                List.nil_append, Bool.true_and, ih.1, ih.2.1, true_and]
              exact ih.2.2
        have hp := hps (List.range entry.arity)
        exact ⟨by simp [pC, Peephole.isSimplePat, hp.1], by simp [pC, isSimplePat, hp.2.1],
          lo, hi, le_refl _, le_refl _,
          (fun k _ _ hm => hp.2.2 k (by simpa [pC, Peephole.patBoundNames] using hm)),
          PeepLeaf_load_w (PeepLeaf_var_w _)⟩
      · simp only [hlt, ↓reduceIte] at hTab; cases hTab
  · split at hNat
    · simp only [List.mem_singleton] at hNat; subst hNat
      refine ⟨rfl, rfl, lo, hi, le_refl _, le_refl _,
        (fun k _ _ hm => by
          simp only [pN, Peephole.patBoundNames, Peephole.patBoundNamesList, List.append_nil, List.mem_singleton] at hm
          exact localName_ne_q_w k hm),
        PeepLeaf_matchArms_w (PeepLeaf_var_w "q") fun b hb => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨rfl, rfl, lo, hi, le_refl _, le_refl _, (fun _ _ _ h => by cases h), PeepLeaf_trapE_w _⟩
      · exact ⟨rfl, rfl, lo, hi, le_refl _, le_refl _, (fun _ _ _ h => by cases h),
          PeepLeaf_construct_w fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx
            exact PeepLeaf_binary_w .sub (PeepLeaf_var_w "q") (PeepLeaf_lit_w (by decide))⟩
    · cases hNat

private theorem PeepLeaf_constSubMatch_w {noW32 : Bool} {lo hi : Nat} {x : Lower.Expr}
    (hx : PeepLeaf noW32 lo hi x) {k : Nat} (hk : k < natLimit) :
    PeepLeaf noW32 lo hi (matchE x (((List.range k).map fun i => (.literal i, litE 0)) ++ [(.wildcard, subE x (litE k))])) := by
  refine PeepLeaf_matchArms_w hx fun a ha => ?_
  rw [List.mem_append] at ha
  rcases ha with h1 | h2
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
    exact ⟨rfl, rfl, lo, hi, le_refl _, le_refl _, (fun _ _ _ h => by cases h), PeepLeaf_lit_w (by decide)⟩
  · simp only [List.mem_singleton] at h2; subst h2
    exact ⟨rfl, rfl, lo, hi, le_refl _, le_refl _, (fun _ _ _ h => by cases h),
      PeepLeaf_binary_w .sub hx (PeepLeaf_lit_w hk)⟩

private theorem PeepLeaf_constCmpExpr_w {noW32 : Bool} {lo hi : Nat} {e hitE missE : Lower.Expr}
    (he : PeepLeaf noW32 lo hi e) (hh : PeepLeaf noW32 lo hi hitE) (hm : PeepLeaf noW32 lo hi missE) (b : Nat) :
    PeepLeaf noW32 lo hi (TypedLower.constCmpExpr e b hitE missE) := by
  unfold TypedLower.constCmpExpr
  cases b with
  | zero => exact PeepLeaf_seq_w he hm
  | succ b' =>
    refine PeepLeaf_matchArms_w he fun a ha => ?_
    rw [List.mem_append] at ha
    rcases ha with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      exact ⟨rfl, rfl, lo, hi, le_refl _, le_refl _, (fun _ _ _ h => by cases h), hh⟩
    · simp only [List.mem_singleton] at h2; subst h2
      exact ⟨rfl, rfl, lo, hi, le_refl _, le_refl _, (fun _ _ _ h => by cases h), hm⟩

private theorem PeepInv_seq_w {noW32 : Bool} {lo hi : Nat} {a b : Lower.Expr}
    (ha : PeepInv noW32 lo hi a) (hb : PeepInv noW32 lo hi b) : PeepInv noW32 lo hi (seqE a b) where
  simple := by simp [seqE, Peephole.isSimpleExpr, Peephole.isSimplePat, ha.simple, hb.simple]
  lits := by simp [seqE, Peephole.literalsBounded, ha.lits, hb.lits]
  noShadow := fun bd hbd => by
    simp [seqE, Peephole.noLetShadow, Peephole.patBoundNames, ha.noShadow bd hbd, hb.noShadow bd hbd]
  noPoly := by simp [seqE, noPolyCalls, ha.noPoly, hb.noPoly]
  argsClean := by simp [seqE, peepholeArgsClean, ha.argsClean, hb.argsClean]
  clean := fun h => by simp [seqE, isCleanNoU32, isSimplePat, ha.clean h, hb.clean h]

private theorem PeepInv_letLocal_w {noW32 : Bool} {lo k hi : Nat} {v b : Lower.Expr}
    (hk1 : lo ≤ k) (hk2 : k < hi)
    (hv : PeepInv noW32 lo hi v) (hb : PeepInv noW32 (k + 1) hi b) :
    PeepInv noW32 lo hi (letE (localName k) v b) where
  simple := by simp [letE, Peephole.isSimpleExpr, Peephole.isSimplePat, hv.simple, hb.simple]
  lits := by simp [letE, Peephole.literalsBounded, hv.lits, hb.lits]
  noShadow := fun bd hbd => by
    have hnot : localName k ∉ bd := hbd k hk1 hk2
    have hb' := hb.noShadow (localName k :: bd) fun j hj1 hj2 hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · have := localName_inj heq; omega
      · exact hbd j (by omega) hj2 hm'
    simp [letE, Peephole.noLetShadow, Peephole.patBoundNames, hnot, hv.noShadow bd hbd, hb']
  noPoly := by simp [letE, noPolyCalls, hv.noPoly, hb.noPoly]
  argsClean := by simp [letE, peepholeArgsClean, hv.argsClean, hb.argsClean]
  clean := fun h => by simp [letE, isCleanNoU32, isSimplePat, hv.clean h, hb.clean h]

private theorem PeepInv_callTakesU32_w {noW32 : Bool} {lo hi : Nat} {nm : String} {xs : List Lower.Expr}
    (hnw : noW32 = false) (hnf : nm ≠ "UInt32::from_field") (hnu : nm ≠ "u32_of_field") (hnp : nm ≠ "Prog::u32_of_field")
    (hxs : ∀ x ∈ xs, PeepLeaf noW32 lo hi x) :
    PeepInv noW32 lo hi (callE nm xs) where
  simple := Peephole.isSimpleExprList_iff.mpr fun x hx => (hxs x hx).simple
  lits := by
    cases xs with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil =>
        have ha := hxs a List.mem_cons_self
        have h1 : (nm == "u32_of_field") = false := beq_false_of_ne hnu
        have h2 : (nm == "Prog::u32_of_field") = false := beq_false_of_ne hnp
        have h3 : (nm == "UInt32::from_field") = false := beq_false_of_ne hnf
        simp [callE, Peephole.literalsBounded, h1, h2, h3, ha.lits]
      | cons _ _ => exact Peephole.literalsBoundedList_iff.mpr fun x hx => (hxs x hx).lits
  noShadow := fun b hb => noLetShadowList_iff_w.mpr fun x hx => (hxs x hx).noShadow b hb
  noPoly := by simp only [callE, noPolyCalls, Bool.true_and]; exact noPolyCallsList_iff.mpr fun x hx => (hxs x hx).noPoly
  argsClean := by
    simp only [callE, peepholeArgsClean, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨Or.inr ⟨noUserCallsList_iff.mpr fun x hx => (hxs x hx).noUser,
        TypedBackward.noMatchTakesU32ArgsList_of_noTakesU32ArgsList (noTakesU32ArgsList_iff.mpr fun x hx => (hxs x hx).noTakes)⟩,
      peepholeArgsCleanList_iff.mpr fun x hx => (PeepLeaf_toPeepInv_w (hxs x hx)).argsClean⟩
  clean := fun h => by rw [hnw] at h; cases h

private theorem PeepInv_callNonTakes_w {noW32 : Bool} {lo hi : Nat} {nm : String} {xs : List Lower.Expr}
    (hnt : Peephole.takesU32Args nm = false)
    (hnf : nm ≠ "UInt32::from_field") (hnu : nm ≠ "u32_of_field") (hnp : nm ≠ "Prog::u32_of_field")
    (hcl : noW32 = true → isPeepholeU32Name nm = false)
    (hxs : ∀ x ∈ xs, PeepInv noW32 lo hi x) :
    PeepInv noW32 lo hi (callE nm xs) where
  simple := Peephole.isSimpleExprList_iff.mpr fun x hx => (hxs x hx).simple
  lits := by
    cases xs with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil =>
        have ha := hxs a List.mem_cons_self
        have h1 : (nm == "u32_of_field") = false := beq_false_of_ne hnu
        have h2 : (nm == "Prog::u32_of_field") = false := beq_false_of_ne hnp
        have h3 : (nm == "UInt32::from_field") = false := beq_false_of_ne hnf
        simp [callE, Peephole.literalsBounded, h1, h2, h3, ha.lits]
      | cons _ _ => exact Peephole.literalsBoundedList_iff.mpr fun x hx => (hxs x hx).lits
  noShadow := fun b hb => noLetShadowList_iff_w.mpr fun x hx => (hxs x hx).noShadow b hb
  noPoly := by simp only [callE, noPolyCalls, Bool.true_and]; exact noPolyCallsList_iff.mpr fun x hx => (hxs x hx).noPoly
  argsClean := by
    simp only [callE, peepholeArgsClean, hnt, Bool.not_false, Bool.true_or, Bool.true_and]
    exact peepholeArgsCleanList_iff.mpr fun x hx => (hxs x hx).argsClean
  clean := fun h => by
    simp only [callE, isCleanNoU32, hcl h, Bool.not_false, Bool.true_and]
    exact isCleanNoU32List_iff.mpr fun x hx => (hxs x hx).clean h

private theorem PeepInv_matchArms_w {noW32 : Bool} {lo hi : Nat}
    {s : Lower.Expr} {arms : List (Lower.Pat × Lower.Expr)}
    (hs : PeepInv noW32 lo hi s)
    (hArms : ∀ a ∈ arms,
      Peephole.isSimplePat a.1 = true ∧ isSimplePat a.1 = true ∧
      ∃ lo' hi', lo ≤ lo' ∧ hi' ≤ hi ∧
        (∀ k, lo' ≤ k → k < hi' → localName k ∉ Peephole.patBoundNames a.1) ∧
        PeepInv noW32 lo' hi' a.2) :
    PeepInv noW32 lo hi (matchE s arms) where
  simple := by
    simp only [matchE, Peephole.isSimpleExpr, hs.simple, Bool.true_and]
    exact Peephole.isSimpleExprArms_iff.mpr fun a hm => by
      obtain ⟨h1, _, _, _, _, _, _, hb⟩ := hArms a hm; exact ⟨h1, hb.simple⟩
  lits := by
    simp only [matchE, Peephole.literalsBounded, hs.lits, Bool.true_and]
    exact Peephole.literalsBoundedArms_iff.mpr fun a hm => by
      obtain ⟨_, _, _, _, _, _, _, hb⟩ := hArms a hm; exact hb.lits
  noShadow := fun bd hbd => by
    simp only [matchE, Peephole.noLetShadow, hs.noShadow bd hbd, Bool.true_and]
    refine noLetShadowArms_iff_w.mpr fun a hm => ?_
    obtain ⟨_, _, lo', hi', hlo, hhi, hdisj, hb⟩ := hArms a hm
    exact hb.noShadow (Peephole.patBoundNames a.1 ++ bd) fun k hk1 hk2 hmem => by
      rcases List.mem_append.mp hmem with hp | hbd'
      · exact hdisj k hk1 hk2 hp
      · exact hbd k (by omega) (by omega) hbd'
  noPoly := by
    simp only [matchE, noPolyCalls, hs.noPoly, Bool.true_and]
    exact noPolyCallsArms_iff.mpr fun a hm => by
      obtain ⟨_, _, _, _, _, _, _, hb⟩ := hArms a hm; exact hb.noPoly
  argsClean := by
    simp only [matchE, peepholeArgsClean, hs.argsClean, Bool.true_and]
    exact peepholeArgsCleanArms_iff.mpr fun a hm => by
      obtain ⟨_, _, _, _, _, _, _, hb⟩ := hArms a hm; exact hb.argsClean
  clean := fun h => by
    simp only [matchE, isCleanNoU32, hs.clean h, Bool.true_and]
    exact isCleanNoU32Arms_iff.mpr fun a hm => by
      obtain ⟨_, h2, _, _, _, _, _, hb⟩ := hArms a hm; exact ⟨h2, hb.clean h⟩

private theorem PeepInv_construct_w {noW32 : Bool} {lo hi : Nat}
    {en cn : String} {ts : Option (List Lower.Ty)} {xs : List Lower.Expr}
    (hxs : ∀ x ∈ xs, PeepInv noW32 lo hi x) : PeepInv noW32 lo hi (.construct en ts cn xs) where
  simple := Peephole.isSimpleExprList_iff.mpr fun x hx => (hxs x hx).simple
  lits := Peephole.literalsBoundedList_iff.mpr fun x hx => (hxs x hx).lits
  noShadow := fun b hb => noLetShadowList_iff_w.mpr fun x hx => (hxs x hx).noShadow b hb
  noPoly := noPolyCallsList_iff.mpr fun x hx => (hxs x hx).noPoly
  argsClean := peepholeArgsCleanList_iff.mpr fun x hx => (hxs x hx).argsClean
  clean := fun h => isCleanNoU32List_iff.mpr fun x hx => (hxs x hx).clean h

private theorem takesU32Args_of_head_w {nm : String} {c : Char}
    (h : nm.toList.head? = some c) (hcU : c ≠ 'U') (hcu : c ≠ 'u') (hcP : c ≠ 'P') :
    Peephole.takesU32Args nm = false ∧ isPeepholeU32Name nm = false ∧
    nm ≠ "UInt32::from_field" ∧ nm ≠ "u32_of_field" ∧ nm ≠ "Prog::u32_of_field" := by
  have hne : ∀ s : String, s.toList.head? = some 'U' ∨ s.toList.head? = some 'u' ∨ s.toList.head? = some 'P' → nm ≠ s := by
    intro s hs heq; subst heq; rw [h] at hs
    rcases hs with hs | hs | hs <;> simp only [Option.some.injEq] at hs
    · exact hcU hs
    · exact hcu hs
    · exact hcP hs
  have hneB : ∀ s : String, s.toList.head? = some 'U' ∨ s.toList.head? = some 'u' ∨ s.toList.head? = some 'P' → (nm == s) = false :=
    fun s hs => beq_false_of_ne (hne s hs)
  refine ⟨?_, ?_, hne _ (Or.inl rfl), hne _ (Or.inr (Or.inl rfl)), hne _ (Or.inr (Or.inr rfl))⟩
  · unfold Peephole.takesU32Args
    repeat (rw [hneB _ (by decide)]; simp only [Bool.false_or])
    exact hneB _ (by decide)
  · unfold isPeepholeU32Name
    repeat (rw [hneB _ (by decide)]; simp only [Bool.false_or])
    exact hneB _ (by decide)

private theorem funName_head_w (f : FunId) : (funName f).toList.head? = some 'f' := by
  simp [funName, String.toList_append]

private theorem jpFunName_head_w (fid uid : Nat) : (jpFunName fid uid).toList.head? = some 'j' := by
  simp [jpFunName, String.toList_append]

private theorem dataToObjFnName_head_w (d : Nat) : (dataToObjFnName d).toList.head? = some 'c' := by
  simp [dataToObjFnName, String.toList_append]

private theorem objToDataFnName_head_w (d : Nat) : (objToDataFnName d).toList.head? = some 'c' := by
  simp [objToDataFnName, String.toList_append]

private theorem subBorrowFnName_plain_w (ra rb : Rep) :
    Peephole.takesU32Args (TypedLower.subBorrowFnName ra rb) = false ∧
    isUserOrJpName (qualifyName (TypedLower.subBorrowFnName ra rb)) = false ∧
    TypedLower.subBorrowFnName ra rb ≠ "UInt32::from_field" ∧
    isPeepholeU32Name (TypedLower.subBorrowFnName ra rb) = false := by
  unfold TypedLower.subBorrowFnName
  split
  · decide
  · split
    · decide
    · split <;> decide

private theorem tBind_inv_w {α β : Type} {m : TLowerM α} {f : α → TLowerM β}
    {st st' : TState} {b : β} (h : (m >>= f) st = .ok (b, st')) :
    ∃ a sm, m st = .ok (a, sm) ∧ f a sm = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases hm : m st with
  | error _ => simp [hm] at h
  | ok r => rcases r with ⟨a, sm⟩; simp only [hm] at h; exact ⟨a, sm, rfl, h⟩

private theorem tLift_throw_false_w {α : Type} {fL : Except String α → TLowerM α}
    {msg : String} {st st' : TState} {a : α}
    (h : fL (throw msg) st = .ok (a, st'))
    (hfL : ∀ x s, fL x s = match x with | .ok v => .ok (v, s) | .error e => .error e) : False := by
  rw [hfL] at h; cases h

private theorem tMark_inv_w {fM : (Demand → Demand) → TLowerM Unit} {u : Demand → Demand}
    {st st' : TState} {x : Unit} (h : fM u st = .ok (x, st'))
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand }))
    (hu : ∀ d, DemandLe d (u d)) :
    st' = { st with demand := u st.demand } ∧ TStateLe st st' := by
  rw [hfM] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨rfl, ⟨le_refl _, le_refl _, rfl, hu _⟩⟩

private theorem tFreshLocal_inv_w {fF : TLowerM String} {st st' : TState} {nm : String}
    (h : fF st = .ok (nm, st'))
    (hfF : ∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) :
    nm = localName st.nextLocal ∧ st' = { st with nextLocal := st.nextLocal + 1 } ∧ TStateLe st st' := by
  rw [hfF] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨rfl, rfl, ⟨Nat.le_succ _, le_refl _, rfl, DemandLe.refl _⟩⟩

private theorem isUserOrJpName_qualify_of_head_c_w {nm : String} (hc : nm.toList.head? = some 'c') :
    isUserOrJpName (qualifyName nm) = false := by
  have hq : (qualifyName nm).toList.head? = some 'c' ∨
      (qualifyName nm).toList = 'P' :: 'r' :: 'o' :: 'g' :: ':' :: ':' :: nm.toList := by
    unfold qualifyName; split
    · exact Or.inl hc
    · right; simp [qualified, moduleName, String.toList_append]
  rcases hq with h1 | h2
  · cases hl : (qualifyName nm).toList with
    | nil => simp [hl] at h1
    | cons ch tl => rw [hl] at h1; simp only [List.head?_cons, Option.some.injEq] at h1; subst h1; simp [isUserOrJpName, hl]
  · cases hnl : nm.toList with
    | nil => simp [hnl] at hc
    | cons ch tl => rw [hnl] at hc h2; simp only [List.head?_cons, Option.some.injEq] at hc; subst hc; simp [isUserOrJpName, h2]

private theorem isUserOrJpName_qualify_dataToObj_w (d : Nat) :
    isUserOrJpName (qualifyName (dataToObjFnName d)) = false :=
  isUserOrJpName_qualify_of_head_c_w (dataToObjFnName_head_w d)

private theorem isUserOrJpName_qualify_objToData_w (d : Nat) :
    isUserOrJpName (qualifyName (objToDataFnName d)) = false :=
  isUserOrJpName_qualify_of_head_c_w (objToDataFnName_head_w d)

/-- Unified active-peephole invariant preservation for `TypedLower.coerceE`: preserves `PeepInv`,
`allLitsLt natLimit`, `noUserCalls`, and `noTakesU32Args` in one pass (so both `peepInv_coerceE_w`
and `peepLeaf_coerceE_w` are immediate corollaries!). -/
private theorem coerceE_peep_core_w {cx : TCx} {noW32 : Bool} {fromR toR : Rep}
    {lo : Nat} {e res : Lower.Expr} {st st' : TState}
    (hlo : lo ≤ st.nextLocal)
    (hnwFrom : noW32 = true → fromR ≠ .w32)
    (hnwTo : noW32 = true → toR ≠ .w32)
    (he : PeepInv noW32 lo st.nextLocal e)
    (hl56 : toR = .w32 → fromR.isFieldNat = true → Peephole.allLitsLt natLimit e = true)
    (hco : coerceE cx fromR toR e st = .ok (res, st')) :
    TStateLe st st' ∧ PeepInv noW32 lo st'.nextLocal res ∧
    (Peephole.allLitsLt natLimit e = true → Peephole.allLitsLt natLimit res = true) ∧
    (noUserCalls isUserOrJpName e = true → noUserCalls isUserOrJpName res = true) ∧
    (noTakesU32Args e = true → noTakesU32Args res = true) := by
  have hnwF_false : fromR = .w32 → noW32 = false := fun h => Bool.eq_false_iff.mpr fun ht => hnwFrom ht h
  have hnwT_false : toR = .w32 → noW32 = false := fun h => Bool.eq_false_iff.mpr fun ht => hnwTo ht h
  have hToF : fromR = .w32 → PeepInv noW32 lo st.nextLocal (callE "UInt32::compact_field" [callE "UInt32::compact" [e]]) ∧
      (Peephole.allLitsLt natLimit e = true → Peephole.allLitsLt natLimit (callE "UInt32::compact_field" [callE "UInt32::compact" [e]]) = true) ∧
      (noUserCalls isUserOrJpName e = true → noUserCalls isUserOrJpName (callE "UInt32::compact_field" [callE "UInt32::compact" [e]]) = true) ∧
      (noTakesU32Args e = true → noTakesU32Args (callE "UInt32::compact_field" [callE "UInt32::compact" [e]]) = true) := fun hf => by
    have hnf := hnwF_false hf
    refine ⟨PeepInv_callNonTakes_w (by decide) (by decide) (by decide) (by decide)
      (fun h => by rw [hnf] at h; cases h) (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact PeepInv_callNonTakes_w (by decide) (by decide) (by decide) (by decide)
          (fun h => by rw [hnf] at h; cases h) (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact he)),
      fun h => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
      fun h => by simp [callE, noUserCalls, noUserCallsList, h]; decide,
      fun h => by simp [callE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
  have hmapEnum : ∀ (ks : List CtorKey) (s0 s1 : TState)
      (arms : List (Lower.Pat × Lower.Expr)) (err : String) (mkArm : String → Lower.Pat × Lower.Expr)
      {fL : {α : Type} → Except String α → TLowerM α},
      (∀ {α : Type} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error e => .error e) →
      (∀ nm, Peephole.isSimplePat (mkArm nm).1 = true ∧ isSimplePat (mkArm nm).1 = true ∧
        Peephole.patBoundNames (mkArm nm).1 = [] ∧ PeepLeaf noW32 lo s0.nextLocal (mkArm nm).2) →
      (ks.mapM (m := TLowerM) fun k => do
        let some (idx, entry) := cx.ctorEntry? k | fL (throw err)
        let nm := ctorNameOf idx entry.key
        pure (mkArm nm)) s0 = .ok (arms, s1) →
      s1 = s0 ∧ ∀ a ∈ arms, Peephole.isSimplePat a.1 = true ∧ isSimplePat a.1 = true ∧
        Peephole.patBoundNames a.1 = [] ∧ PeepLeaf noW32 lo s0.nextLocal a.2 := by
    intro ks; induction ks with
    | nil =>
      intro s0 s1 arms _ _ _ _ _ hm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
      exact ⟨rfl, fun _ h => by cases h⟩
    | cons k kt ih =>
      intro s0 s1 arms err mkArm fL hfL hmk hm
      rw [List.mapM_cons] at hm; obtain ⟨hd, sm, hhd, hm⟩ := tBind_inv_w hm
      obtain ⟨tl, s2, htl, hm⟩ := tBind_inv_w hm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
      cases hce : cx.ctorEntry? k with
      | none => rw [hce] at hhd; exact False.elim (tLift_throw_false_w hhd hfL)
      | some ie =>
        rcases ie with ⟨idx, entry⟩; rw [hce] at hhd
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hhd)
        obtain ⟨rfl, hrest⟩ := ih s0 s2 tl err mkArm hfL hmk htl
        refine ⟨rfl, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact hmk _
        · exact hrest a hmem
  unfold coerceE at hco
  by_cases heq : (fromR == toR) = true
  · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl⟩ := hco; exact ⟨TStateLe.refl _, he, id, id, id⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hco
    cases fromR <;> cases toR
    all_goals try (
      dsimp only at hco
      first
      | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco); exact ⟨TStateLe.refl _, he, id, id, id⟩)
      | exact False.elim (tLift_throw_false_w (st := st) hco (fun _ _ => rfl)))
    -- Remaining non-trivial pairs (in exact `Rep` order: `irr`, `nat`, `w8`, `w16`, `w32`, `w64`, `enum`, `data`, `obj`):
    · -- irr → obj
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1, PeepInv_seq_w he (PeepLeaf_toPeepInv_w (PeepLeaf_construct_w fun _ h => by cases h)),
        fun h => by simp [seqE, erasedE, mk, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [seqE, erasedE, mk, noUserCalls, noUserCallsList, h],
        fun h => by simp [seqE, erasedE, mk, noTakesU32Args, noTakesU32ArgsList, h]⟩
    · -- nat a → nat b
      dsimp only at hco; split at hco <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco); exact ⟨TStateLe.refl _, he, id, id, id⟩)
    · -- nat a → w8
      dsimp only at hco; split at hco
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco); exact ⟨TStateLe.refl _, he, id, id, id⟩
      · obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
        obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨tmp, s2, h2, hco⟩ := tBind_inv_w hco
        obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w h2 (fun _ => rfl)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        have hBody : PeepLeaf noW32 (st.nextLocal + 1) (st.nextLocal + 1)
            (seqE (callE "check_u8" [vE (localName st.nextLocal)]) (vE (localName st.nextLocal))) :=
          PeepLeaf_seq_w (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide)
            fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_var_w _) (PeepLeaf_var_w _)
        refine ⟨hle1.trans hle2, PeepInv_letLocal_w hlo (Nat.lt_succ_self _) (PeepInv_mono_w (le_refl _) (Nat.le_succ _) he) (PeepLeaf_toPeepInv_w hBody),
          fun h => by simp [letE, seqE, callE, vE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
          fun h => by simp [letE, seqE, callE, vE, noUserCalls, noUserCallsList, h]; decide,
          fun h => by simp [letE, seqE, callE, vE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
    · -- nat a → w16
      dsimp only at hco; split at hco
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco); exact ⟨TStateLe.refl _, he, id, id, id⟩
      · obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
        obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨tmp, s2, h2, hco⟩ := tBind_inv_w hco
        obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w h2 (fun _ => rfl)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        have hBody : PeepLeaf noW32 (st.nextLocal + 1) (st.nextLocal + 1)
            (seqE (callE "check_u16" [vE (localName st.nextLocal)]) (vE (localName st.nextLocal))) :=
          PeepLeaf_seq_w (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide)
            fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_var_w _) (PeepLeaf_var_w _)
        refine ⟨hle1.trans hle2, PeepInv_letLocal_w hlo (Nat.lt_succ_self _) (PeepInv_mono_w (le_refl _) (Nat.le_succ _) he) (PeepLeaf_toPeepInv_w hBody),
          fun h => by simp [letE, seqE, callE, vE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
          fun h => by simp [letE, seqE, callE, vE, noUserCalls, noUserCallsList, h]; decide,
          fun h => by simp [letE, seqE, callE, vE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
    · -- nat a → w32
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      have hnf := hnwT_false rfl
      refine ⟨hle1, ⟨by simp [callE, Peephole.isSimpleExpr, Peephole.isSimpleExprList, he.simple],
        by simp [callE, Peephole.literalsBounded, hl56 rfl rfl, he.lits],
        fun b hb => by simp [callE, Peephole.noLetShadow, Peephole.noLetShadowList, he.noShadow b hb],
        by simp [callE, noPolyCalls, noPolyCallsList, he.noPoly],
        by simp [callE, peepholeArgsClean, peepholeArgsCleanList, he.argsClean]; left; decide,
        fun h => by rw [hnf] at h; cases h⟩,
        fun h => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [callE, noUserCalls, noUserCallsList, h]; decide,
        fun h => by simp [callE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
    · -- nat a → w64
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1, PeepInv_callNonTakes_w (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact he),
        fun h => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [callE, noUserCalls, noUserCallsList, h]; decide,
        fun h => by simp [callE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
    · -- nat a → obj
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1, PeepInv_construct_w (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact he),
        fun h => by simp [natE, mk, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [natE, mk, noUserCalls, noUserCallsList, h],
        fun h => by simp [natE, mk, noTakesU32Args, noTakesU32ArgsList, h]⟩
    · -- w8 → w32
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      have hnf := hnwT_false rfl
      refine ⟨hle1, ⟨by simp [callE, Peephole.isSimpleExpr, Peephole.isSimpleExprList, he.simple],
        by simp [callE, Peephole.literalsBounded, hl56 rfl rfl, he.lits],
        fun b hb => by simp [callE, Peephole.noLetShadow, Peephole.noLetShadowList, he.noShadow b hb],
        by simp [callE, noPolyCalls, noPolyCallsList, he.noPoly],
        by simp [callE, peepholeArgsClean, peepholeArgsCleanList, he.argsClean]; left; decide,
        fun h => by rw [hnf] at h; cases h⟩,
        fun h => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [callE, noUserCalls, noUserCallsList, h]; decide,
        fun h => by simp [callE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
    · -- w8 → w64
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1, PeepInv_callNonTakes_w (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact he),
        fun h => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [callE, noUserCalls, noUserCallsList, h]; decide,
        fun h => by simp [callE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
    · -- w8 → obj
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1, PeepInv_construct_w (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact he),
        fun h => by simp [natE, mk, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [natE, mk, noUserCalls, noUserCallsList, h],
        fun h => by simp [natE, mk, noTakesU32Args, noTakesU32ArgsList, h]⟩
    · -- w16 → w32
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      have hnf := hnwT_false rfl
      refine ⟨hle1, ⟨by simp [callE, Peephole.isSimpleExpr, Peephole.isSimpleExprList, he.simple],
        by simp [callE, Peephole.literalsBounded, hl56 rfl rfl, he.lits],
        fun b hb => by simp [callE, Peephole.noLetShadow, Peephole.noLetShadowList, he.noShadow b hb],
        by simp [callE, noPolyCalls, noPolyCallsList, he.noPoly],
        by simp [callE, peepholeArgsClean, peepholeArgsCleanList, he.argsClean]; left; decide,
        fun h => by rw [hnf] at h; cases h⟩,
        fun h => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [callE, noUserCalls, noUserCallsList, h]; decide,
        fun h => by simp [callE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
    · -- w16 → w64
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1, PeepInv_callNonTakes_w (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact he),
        fun h => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [callE, noUserCalls, noUserCallsList, h]; decide,
        fun h => by simp [callE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
    · -- w16 → obj
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1, PeepInv_construct_w (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact he),
        fun h => by simp [natE, mk, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [natE, mk, noUserCalls, noUserCallsList, h],
        fun h => by simp [natE, mk, noTakesU32Args, noTakesU32ArgsList, h]⟩
    · -- w32 → nat
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco); exact ⟨TStateLe.refl _, hToF rfl⟩
    · -- w32 → w8
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco); exact ⟨TStateLe.refl _, hToF rfl⟩
    · -- w32 → w16
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco); exact ⟨TStateLe.refl _, hToF rfl⟩
    · -- w32 → w64
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      obtain ⟨h1', h2', h3', h4'⟩ := hToF rfl
      refine ⟨hle1, PeepInv_callNonTakes_w (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact h1'),
        fun h => by simp only [callE, Peephole.allLitsLt, Peephole.allLitsLtList, Bool.and_true]; exact h2' h,
        fun h => by simp [callE, noUserCalls, noUserCallsList]; exact ⟨by decide, h3' h⟩,
        fun h => by simp [callE, noTakesU32Args, noTakesU32ArgsList]; exact ⟨by decide, h4' h⟩⟩
    · -- w32 → obj
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      obtain ⟨h1', h2', h3', h4'⟩ := hToF rfl
      refine ⟨hle1, PeepInv_construct_w (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact h1'),
        fun h => by simp only [natE, mk, Peephole.allLitsLt, Peephole.allLitsLtList, Bool.and_true]; exact h2' h,
        fun h => by simp only [natE, mk, noUserCalls, noUserCallsList, Bool.and_true]; exact h3' h,
        fun h => by simp only [natE, mk, noTakesU32Args, noTakesU32ArgsList, Bool.and_true]; exact h4' h⟩
    · -- w64 → nat
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1, PeepInv_callNonTakes_w (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact he),
        fun h => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [callE, noUserCalls, noUserCallsList, h]; decide,
        fun h => by simp [callE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
    · -- w64 → w8
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1, PeepInv_callNonTakes_w (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact he),
        fun h => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [callE, noUserCalls, noUserCallsList, h]; decide,
        fun h => by simp [callE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
    · -- w64 → w16
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1, PeepInv_callNonTakes_w (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact he),
        fun h => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [callE, noUserCalls, noUserCallsList, h]; decide,
        fun h => by simp [callE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
    · -- w64 → w32
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tmp, s2, h2, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w h2 (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      have hnf := hnwT_false rfl
      have hBody : PeepLeaf noW32 (st.nextLocal + 1) (st.nextLocal + 1)
          (callE "UInt32::from_bytes" [.array [.index (vE (localName st.nextLocal)) 0,
            .index (vE (localName st.nextLocal)) 1, .index (vE (localName st.nextLocal)) 2,
            .index (vE (localName st.nextLocal)) 3]]) :=
        PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun h => by rw [hnf] at h; cases h) fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          refine PeepLeaf_array_w fun y hy => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> exact PeepLeaf_index_w _ (PeepLeaf_var_w _)
      refine ⟨hle1.trans hle2, PeepInv_letLocal_w hlo (Nat.lt_succ_self _) (PeepInv_mono_w (le_refl _) (Nat.le_succ _) he) (PeepLeaf_toPeepInv_w hBody),
        fun h => by simp [letE, callE, vE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [letE, callE, vE, noUserCalls, noUserCallsList, h]; decide,
        fun h => by simp [letE, callE, vE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
    · -- w64 → obj
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1, PeepInv_construct_w (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          exact PeepInv_callNonTakes_w (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
            (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact he)),
        fun h => by simp [natE, mk, callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
        fun h => by simp [natE, mk, callE, noUserCalls, noUserCallsList, h]; decide,
        fun h => by simp [natE, mk, callE, noTakesU32Args, noTakesU32ArgsList, h]; decide⟩
    · -- enum ind → obj
      rename_i ind
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      cases hE : cx.cert.enum? ind with
      | none => simp only [hE] at hco; exact False.elim (tLift_throw_false_w hco (fun _ _ => rfl))
      | some ks =>
        simp only [hE] at hco; obtain ⟨arms, s2, hmap, hco⟩ := tBind_inv_w hco
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        obtain ⟨rfl, harms⟩ := hmapEnum ks _ s2 arms "coerce enum: missing ctor"
          (fun nm => (.construct (.named (enumName ind) []) nm [], mk nm [])) (fun _ _ => rfl)
          (fun _ => ⟨rfl, rfl, rfl, PeepLeaf_construct_w fun _ h => by cases h⟩) hmap
        refine ⟨hle1, PeepInv_matchArms_w he fun a ha => by
            obtain ⟨hs1, hs2, hbn, hpl⟩ := harms a ha
            exact ⟨hs1, hs2, lo, st.nextLocal, le_refl _, le_refl _, (fun _ _ _ hm => by rw [hbn] at hm; cases hm), PeepLeaf_toPeepInv_w hpl⟩,
          fun h => by simp only [matchE, Peephole.allLitsLt, h, Bool.true_and]; exact allLitsLtArms_iff_w.mpr fun a ha => (harms a ha).2.2.2.lits56,
          fun h => by simp only [matchE, noUserCalls, h, Bool.true_and]; exact noUserCallsArms_iff.mpr fun a hm => (harms a hm).2.2.2.noUser,
          fun h => by simp only [matchE, noTakesU32Args, h, Bool.true_and]; exact noTakesU32ArgsArms_iff.mpr fun a hm => (harms a hm).2.2.2.noTakes⟩
    · -- data d → obj
      rename_i d
      dsimp only at hco; split at hco
      · obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
        obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro h0; simp [h0]))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        have hhd := takesU32Args_of_head_w (dataToObjFnName_head_w d) (by decide) (by decide) (by decide)
        refine ⟨hle1, PeepInv_callNonTakes_w hhd.1 hhd.2.2.1 hhd.2.2.2.1 hhd.2.2.2.2 (fun _ => hhd.2.1)
          (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact he),
          fun h => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
          fun h => by simp only [callE, noUserCalls, noUserCallsList, isUserOrJpName_qualify_dataToObj_w d, h]; rfl,
          fun h => by simp only [callE, noTakesU32Args, noTakesU32ArgsList, hhd.1, h]; rfl⟩
      · exact False.elim (tLift_throw_false_w (st := st) hco (fun _ _ => rfl))
    · -- obj → irr
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1, PeepInv_matchArms_w he (fun a ha => by
          simp only [List.mem_singleton] at ha; subst ha
          exact ⟨rfl, rfl, lo, st.nextLocal, le_refl _, le_refl _, (fun _ _ _ h => by cases h),
            PeepLeaf_toPeepInv_w (PeepLeaf_tuple_w fun _ h => by cases h)⟩),
        fun h => by simp [matchE, Peephole.allLitsLt, Peephole.allLitsLtArms, Peephole.allLitsLtList, h],
        fun h => by simp [matchE, noUserCalls, noUserCallsArms, noUserCallsList, h],
        fun h => by simp [matchE, noTakesU32Args, noTakesU32ArgsArms, noTakesU32ArgsList, h]⟩
    · -- obj → nat
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tmp, s2, h2, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w h2 (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1.trans hle2, PeepInv_matchArms_w (PeepInv_mono_w (le_refl _) (Nat.le_succ _) he) (fun a ha => by
          simp only [List.mem_singleton] at ha; subst ha
          exact ⟨rfl, rfl, st.nextLocal + 1, st.nextLocal + 1, by omega, le_refl _, (fun _ hk1 hk2 _ => by omega),
            PeepLeaf_toPeepInv_w (PeepLeaf_var_w _)⟩),
        fun h => by simp [matchE, vE, Peephole.allLitsLt, Peephole.allLitsLtArms, h],
        fun h => by simp [matchE, vE, noUserCalls, noUserCallsArms, h],
        fun h => by simp [matchE, vE, noTakesU32Args, noTakesU32ArgsArms, h]⟩
    · -- obj → w8
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tmp, s2, h2, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w h2 (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1.trans hle2, PeepInv_matchArms_w (PeepInv_mono_w (le_refl _) (Nat.le_succ _) he) (fun a ha => by
          simp only [List.mem_singleton] at ha; subst ha
          exact ⟨rfl, rfl, st.nextLocal + 1, st.nextLocal + 1, by omega, le_refl _, (fun _ hk1 hk2 _ => by omega),
            PeepLeaf_toPeepInv_w (PeepLeaf_var_w _)⟩),
        fun h => by simp [matchE, vE, Peephole.allLitsLt, Peephole.allLitsLtArms, h],
        fun h => by simp [matchE, vE, noUserCalls, noUserCallsArms, h],
        fun h => by simp [matchE, vE, noTakesU32Args, noTakesU32ArgsArms, h]⟩
    · -- obj → w16
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tmp, s2, h2, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w h2 (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1.trans hle2, PeepInv_matchArms_w (PeepInv_mono_w (le_refl _) (Nat.le_succ _) he) (fun a ha => by
          simp only [List.mem_singleton] at ha; subst ha
          exact ⟨rfl, rfl, st.nextLocal + 1, st.nextLocal + 1, by omega, le_refl _, (fun _ hk1 hk2 _ => by omega),
            PeepLeaf_toPeepInv_w (PeepLeaf_var_w _)⟩),
        fun h => by simp [matchE, vE, Peephole.allLitsLt, Peephole.allLitsLtArms, h],
        fun h => by simp [matchE, vE, noUserCalls, noUserCallsArms, h],
        fun h => by simp [matchE, vE, noTakesU32Args, noTakesU32ArgsArms, h]⟩
    · -- obj → w32
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tmp, s2, h2, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w h2 (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      have hnf := hnwT_false rfl
      refine ⟨hle1.trans hle2, PeepInv_matchArms_w (PeepInv_mono_w (le_refl _) (Nat.le_succ _) he) (fun a ha => by
          simp only [List.mem_singleton] at ha; subst ha
          exact ⟨rfl, rfl, st.nextLocal + 1, st.nextLocal + 1, by omega, le_refl _, (fun _ hk1 hk2 _ => by omega),
            PeepLeaf_toPeepInv_w (PeepLeaf_callPlain_w (by decide) (by decide) (by decide)
              (fun h => by rw [hnf] at h; cases h) fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_var_w _)⟩),
        fun h => by simp [matchE, callE, vE, Peephole.allLitsLt, Peephole.allLitsLtArms, Peephole.allLitsLtList, h],
        fun h => by simp [matchE, callE, vE, noUserCalls, noUserCallsArms, noUserCallsList, h]; decide,
        fun h => by simp [matchE, callE, vE, noTakesU32Args, noTakesU32ArgsArms, noTakesU32ArgsList, h]; decide⟩
    · -- obj → w64
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tmp, s2, h2, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w h2 (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
      refine ⟨hle1.trans hle2, PeepInv_matchArms_w (PeepInv_mono_w (le_refl _) (Nat.le_succ _) he) (fun a ha => by
          simp only [List.mem_singleton] at ha; subst ha
          exact ⟨rfl, rfl, st.nextLocal + 1, st.nextLocal + 1, by omega, le_refl _, (fun _ hk1 hk2 _ => by omega),
            PeepLeaf_toPeepInv_w (PeepLeaf_callPlain_w (by decide) (by decide) (by decide)
              (fun _ => by decide) fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_var_w _)⟩),
        fun h => by simp [matchE, callE, vE, Peephole.allLitsLt, Peephole.allLitsLtArms, Peephole.allLitsLtList, h],
        fun h => by simp [matchE, callE, vE, noUserCalls, noUserCallsArms, noUserCallsList, h]; decide,
        fun h => by simp [matchE, callE, vE, noTakesU32Args, noTakesU32ArgsArms, noTakesU32ArgsList, h]; decide⟩
    · -- obj → enum ind
      rename_i ind
      obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      cases hE : cx.cert.enum? ind with
      | none => simp only [hE] at hco; exact False.elim (tLift_throw_false_w hco (fun _ _ => rfl))
      | some ks =>
        simp only [hE] at hco; obtain ⟨arms, s2, hmap, hco⟩ := tBind_inv_w hco
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        obtain ⟨rfl, harms⟩ := hmapEnum ks _ s2 arms "coerce obj→enum: missing ctor"
          (fun nm => (pC nm [], .construct (enumName ind) (some []) nm [])) (fun _ _ => rfl)
          (fun _ => ⟨rfl, rfl, rfl, PeepLeaf_construct_w fun _ h => by cases h⟩) hmap
        refine ⟨hle1, PeepInv_matchArms_w he fun a ha => by
            obtain ⟨hs1, hs2, hbn, hpl⟩ := harms a ha
            exact ⟨hs1, hs2, lo, st.nextLocal, le_refl _, le_refl _, (fun _ _ _ hm => by rw [hbn] at hm; cases hm), PeepLeaf_toPeepInv_w hpl⟩,
          fun h => by simp only [matchE, Peephole.allLitsLt, h, Bool.true_and]; exact allLitsLtArms_iff_w.mpr fun a ha => (harms a ha).2.2.2.lits56,
          fun h => by simp only [matchE, noUserCalls, h, Bool.true_and]; exact noUserCallsArms_iff.mpr fun a hm => (harms a hm).2.2.2.noUser,
          fun h => by simp only [matchE, noTakesU32Args, h, Bool.true_and]; exact noTakesU32ArgsArms_iff.mpr fun a hm => (harms a hm).2.2.2.noTakes⟩
    · -- obj → data d
      rename_i d
      dsimp only at hco; split at hco
      · obtain ⟨_, s1, h1, hco⟩ := tBind_inv_w hco
        obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro h0; simp [h0]))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
        have hhd := takesU32Args_of_head_w (objToDataFnName_head_w d) (by decide) (by decide) (by decide)
        refine ⟨hle1, PeepInv_callNonTakes_w hhd.1 hhd.2.2.1 hhd.2.2.2.1 hhd.2.2.2.2 (fun _ => hhd.2.1)
          (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact he),
          fun h => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
          fun h => by simp only [callE, noUserCalls, noUserCallsList, isUserOrJpName_qualify_objToData_w d, h]; rfl,
          fun h => by simp only [callE, noTakesU32Args, noTakesU32ArgsList, hhd.1, h]; rfl⟩
      · exact False.elim (tLift_throw_false_w (st := st) hco (fun _ _ => rfl))

private theorem peepLeaf_coerceE_w {cx : TCx} {noW32 : Bool} {fromR toR : Rep}
    {lo : Nat} {e res : Lower.Expr} {st st' : TState}
    (hlo : lo ≤ st.nextLocal) (hnwFrom : noW32 = true → fromR ≠ .w32) (hnwTo : noW32 = true → toR ≠ .w32)
    (he : PeepLeaf noW32 lo st.nextLocal e) (hco : coerceE cx fromR toR e st = .ok (res, st')) :
    TStateLe st st' ∧ PeepLeaf noW32 lo st'.nextLocal res := by
  obtain ⟨hle, hpi, hl56, hnu, hnt⟩ := coerceE_peep_core_w hlo hnwFrom hnwTo (PeepLeaf_toPeepInv_w he) (fun _ _ => he.lits56) hco
  exact ⟨hle, ⟨hpi.simple, hpi.lits, hl56 he.lits56, hpi.noShadow, hpi.noPoly, hnu he.noUser, hnt he.noTakes, hpi.clean⟩⟩

private theorem peepInv_coerceE_w {cx : TCx} {noW32 : Bool} {fromR toR : Rep}
    {lo : Nat} {e res : Lower.Expr} {st st' : TState}
    (hlo : lo ≤ st.nextLocal) (hnwFrom : noW32 = true → fromR ≠ .w32) (hnwTo : noW32 = true → toR ≠ .w32)
    (he : PeepInv noW32 lo st.nextLocal e)
    (hl56 : toR = .w32 → fromR.isFieldNat = true → Peephole.allLitsLt natLimit e = true)
    (hco : coerceE cx fromR toR e st = .ok (res, st')) :
    TStateLe st st' ∧ PeepInv noW32 lo st'.nextLocal res ∧ (noTakesU32Args e = true → noTakesU32Args res = true) := by
  obtain ⟨hle, hpi, _, _, hnt⟩ := coerceE_peep_core_w hlo hnwFrom hnwTo he hl56 hco
  exact ⟨hle, hpi, hnt⟩

private theorem peepLeaf_tArgRaw_w {cx : TCx} {noW32 : Bool} {vm : TVarMap} {a : Arg}
    {e : Lower.Expr} {r : Rep} {st st' : TState}
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .w32)
    (h : TypedLower.tArgRaw cx vm a st = .ok ((e, r), st')) :
    TStateLe st st' ∧ (noW32 = true → r ≠ .w32) ∧ PeepLeaf noW32 st.nextLocal st'.nextLocal e := by
  unfold TypedLower.tArgRaw at h
  cases a with
  | var x =>
    cases hlu : vm.lookup x with
    | none => simp only [hlu] at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl))
    | some p =>
      rcases p with ⟨nx, rx⟩; simp only [hlu] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨TStateLe.refl _, fun ht => hvm ht (x, nx, r) (mem_of_lookup_eq_some_w hlu), PeepLeaf_var_w nx⟩
  | lit l =>
    cases l with
    | nat n =>
      dsimp only at h
      split at h
      · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact ⟨TStateLe.refl _, (fun _ h0 => by cases h0), PeepLeaf_lit_w ‹_›⟩
      · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    | str s =>
      obtain ⟨_, s1, h1, h⟩ := tBind_inv_w h
      obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨hle1, (fun _ h0 => by cases h0), PeepLeaf_strE_w s⟩
  | erased =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨TStateLe.refl _, (fun _ h0 => by cases h0), PeepLeaf_tuple_w (fun _ hm => by cases hm)⟩

private theorem peepLeaf_tArgE_w {cx : TCx} {noW32 : Bool} {vm : TVarMap} {a : Arg}
    {target : Rep} {e : Lower.Expr} {st st' : TState}
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .w32)
    (hnwT : noW32 = true → target ≠ .w32)
    (h : TypedLower.tArgE cx vm a target st = .ok (e, st')) :
    TStateLe st st' ∧ PeepLeaf noW32 st.nextLocal st'.nextLocal e := by
  have hFall : (do let (e0, r) ← TypedLower.tArgRaw cx vm a; coerceE cx r target e0) st = .ok (e, st') →
      TStateLe st st' ∧ PeepLeaf noW32 st.nextLocal st'.nextLocal e := fun h0 => by
    obtain ⟨⟨e0, r⟩, s1, hr, hc⟩ := tBind_inv_w h0
    obtain ⟨hle1, hnwR, hpl1⟩ := peepLeaf_tArgRaw_w hvm hr
    obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwR hnwT hpl1 hc
    exact ⟨hle1.trans hle2, hpl2⟩
  unfold TypedLower.tArgE at h
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      cases target with
      | w64 =>
        dsimp only at h
        split at h
        · obtain ⟨_, s1, h1, h⟩ := tBind_inv_w h
          obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          exact ⟨hle1, PeepLeaf_u64LitExpr_w n⟩
        · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
      | _ => exact hFall h
    | str _ => exact hFall h
  | var _ | erased => exact hFall h

private theorem peepLeaf_boolPairExpr_w {cx : TCx} {noW32 : Bool} {target : Rep}
    {st st' : TState} {ttE ffE : Lower.Expr}
    (h : TypedLower.boolPairExpr cx target st = .ok ((ttE, ffE), st')) :
    TStateLe st st' ∧ st'.nextLocal = st.nextLocal ∧
    PeepLeaf noW32 st.nextLocal st'.nextLocal ttE ∧ PeepLeaf noW32 st.nextLocal st'.nextLocal ffE := by
  unfold TypedLower.boolPairExpr at h
  cases target with
  | «enum» ind =>
    cases hb : cx.boolEnum? with
    | none => simp only [hb] at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl))
    | some btf =>
      rcases btf with ⟨bind, tt, ff⟩; simp only [hb] at h
      split at h
      · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact ⟨TStateLe.refl _, rfl, PeepLeaf_construct_w (fun _ hm => by cases hm), PeepLeaf_construct_w (fun _ hm => by cases hm)⟩
      · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
  | obj =>
    obtain ⟨_, s1, h1, h⟩ := tBind_inv_w h
    obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    cases hb : (Lower.Cx.mk cx.P).boolNames with
    | none => simp only [hb] at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl))
    | some tf =>
      rcases tf with ⟨tt, ff⟩; simp only [hb] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨hle1, rfl, PeepLeaf_construct_w (fun _ hm => by cases hm), PeepLeaf_construct_w (fun _ hm => by cases hm)⟩
  | _ => dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))

private theorem peepLeaf_wrapBool_w {cx : TCx} {noW32 : Bool} {lo : Nat}
    {condE res : Lower.Expr} {target : Rep} {st st' : TState}
    {fW : TCx → Lower.Expr → Rep → TLowerM Lower.Expr}
    {fM : (Demand → Demand) → TLowerM Unit} {fL : {α : Type} → Except String α → TLowerM α}
    (h : fW cx condE target st = .ok (res, st'))
    (hc : PeepLeaf noW32 lo st.nextLocal condE)
    (hWDef : ∀ cx c t, fW cx c t = match t with
      | .enum ind => match cx.boolEnum? with
        | some (bind, tt, ff) => if bind == ind then pure (matchE c [(.literal 0, .construct (enumName ind) (some []) ff []),
            (.wildcard, .construct (enumName ind) (some []) tt [])]) else fL (throw "wrapBool: enum mismatch")
        | none => fL (throw "wrapBool: Bool enum missing")
      | .obj => do
        fM fun d => { d with needObj := true }
        let some (tt, ff) := (Lower.Cx.mk cx.P).boolNames | fL (throw "wrapBool: Bool pins missing")
        pure (matchE c [(.literal 0, mk ff []), (.wildcard, mk tt [])])
      | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr t}"))
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand }))
    (hfL : ∀ {α : Type} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error e => .error e) :
    TStateLe st st' ∧ PeepLeaf noW32 lo st'.nextLocal res := by
  rw [hWDef] at h
  cases target with
  | «enum» ind =>
    cases hb : cx.boolEnum? with
    | none => simp only [hb] at h; exact False.elim (tLift_throw_false_w h hfL)
    | some btf =>
      rcases btf with ⟨bind, tt, ff⟩; simp only [hb] at h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        refine ⟨TStateLe.refl _, PeepLeaf_matchArms_w hc fun a ha => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact ⟨rfl, rfl, lo, st.nextLocal, le_refl _, le_refl _,
          (fun _ _ _ hm => by cases hm), PeepLeaf_construct_w fun _ hm => by cases hm⟩
      · exact False.elim (tLift_throw_false_w (st := st) h hfL)
  | obj =>
    obtain ⟨_, s1, h1, h⟩ := tBind_inv_w h
    obtain ⟨rfl, hle1⟩ := tMark_inv_w h1 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    cases hb : (Lower.Cx.mk cx.P).boolNames with
    | none => simp only [hb] at h; exact False.elim (tLift_throw_false_w h hfL)
    | some tf =>
      rcases tf with ⟨tt, ff⟩; simp only [hb] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      refine ⟨hle1, PeepLeaf_matchArms_w hc fun a ha => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact ⟨rfl, rfl, lo, st.nextLocal, le_refl _, le_refl _,
        (fun _ _ _ hm => by cases hm), PeepLeaf_construct_w fun _ hm => by cases hm⟩
  | _ => dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h hfL)

private theorem peepLeaf_tDivModE_w {isMod : Bool} {cx : TCx} {noW32 : Bool}
    {vm : TVarMap} {a b : Arg} {target : Rep} {st st' : TState} {res : Lower.Expr}
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .w32) (hnwT : noW32 = true → target ≠ .w32)
    (h : TypedLower.tDivModE isMod cx vm a b target st = .ok (res, st')) :
    TStateLe st st' ∧ PeepLeaf noW32 st.nextLocal st'.nextLocal res := by
  unfold TypedLower.tDivModE at h
  obtain ⟨⟨ea, ra⟩, s1, hra, h⟩ := tBind_inv_w h
  obtain ⟨xa, s2, hca, h⟩ := tBind_inv_w h
  obtain ⟨hle1, hnwA, hpl1⟩ := peepLeaf_tArgRaw_w hvm hra
  obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwA (fun _ h0 => by cases h0) hpl1 hca
  have hle12 := hle1.trans hle2
  have hDyn : ∀ {fM : (Demand → Demand) → TLowerM Unit} {fF : TLowerM String}
      {dmName : String} {outB : Nat} {sA : TState},
      (do
        let (eb, rb) ← TypedLower.tArgRaw cx vm b
        let xb ← coerceE cx rb (.nat natLimit) eb
        fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true }
        let tx ← fF
        let ty ← fF
        let e0 := letE tx xa <| letE ty xb <|
          matchE (vE ty) [(.literal 0, if isMod then vE tx else litE 0),
            (.wildcard, .project (callE dmName [vE tx, vE ty]) (if isMod then 1 else 0))]
        coerceE cx (.nat outB) target e0) sA = .ok (res, st') →
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
      Peephole.takesU32Args dmName = false → isUserOrJpName (qualifyName dmName) = false →
      dmName ≠ "UInt32::from_field" → isPeepholeU32Name dmName = false →
      TStateLe st sA →
      PeepLeaf noW32 st.nextLocal sA.nextLocal xa →
      TStateLe st st' ∧ PeepLeaf noW32 st.nextLocal st'.nextLocal res := by
    intro fM fF dmName outB sA hd hfM hfF hnt hnu hnf hcl hleA hxa
    obtain ⟨⟨eb, rb⟩, s3, hrb, hd⟩ := tBind_inv_w hd
    obtain ⟨xb, s4, hcb, hd⟩ := tBind_inv_w hd
    obtain ⟨_, s5, h5, hd⟩ := tBind_inv_w hd
    obtain ⟨rfl, hle5⟩ := tMark_inv_w h5 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨tx, s6, h6, hd⟩ := tBind_inv_w hd
    obtain ⟨rfl, rfl, hle6⟩ := tFreshLocal_inv_w h6 hfF
    obtain ⟨ty, s7, h7, hco⟩ := tBind_inv_w hd
    obtain ⟨rfl, rfl, hle7⟩ := tFreshLocal_inv_w h7 hfF
    obtain ⟨hle3, hnwB, hpl3⟩ := peepLeaf_tArgRaw_w hvm hrb
    obtain ⟨hle4, hpl4⟩ := peepLeaf_coerceE_w hle3.nextLocal hnwB (fun _ h0 => by cases h0) hpl3 hcb
    have hleP := (((hleA.trans hle3).trans hle4).trans hle5)
    have hleAll := (hleP.trans hle6).trans hle7
    have hBody : PeepLeaf noW32 st.nextLocal (s4.nextLocal + 1 + 1)
        (letE (localName s4.nextLocal) xa <| letE (localName (s4.nextLocal + 1)) xb <|
          matchE (vE (localName (s4.nextLocal + 1))) [(.literal 0, if isMod then vE (localName s4.nextLocal) else litE 0),
            (.wildcard, .project (callE dmName [vE (localName s4.nextLocal), vE (localName (s4.nextLocal + 1))]) (if isMod then 1 else 0))]) :=
      PeepLeaf_letLocal2_w hleP.nextLocal (Nat.lt_succ_self _) (Nat.lt_succ_self _)
        (PeepLeaf_mono_w (le_refl _) (hle3.trans hle4).nextLocal hxa)
        (PeepLeaf_mono_w hleA.nextLocal (le_refl _) hpl4)
        (PeepLeaf_matchArms_w (PeepLeaf_var_w _) fun arm harm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
          rcases harm with rfl | rfl
          · refine ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), ?_⟩
            cases isMod <;> first | exact PeepLeaf_var_w _ | exact PeepLeaf_lit_w (by decide)
          · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm),
              PeepLeaf_project_w _ (PeepLeaf_callPlain_w hnt hnu hnf (fun _ => hcl) fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact PeepLeaf_var_w _)⟩)
    obtain ⟨hleC, hplC⟩ := peepLeaf_coerceE_w hleAll.nextLocal (fun _ h0 => by cases h0) hnwT hBody hco
    exact ⟨hleAll.trans hleC, hplC⟩
  have hCoL : ∀ {outB : Nat} {e0 : Lower.Expr} {sA : TState}, TStateLe st sA →
      PeepLeaf noW32 st.nextLocal sA.nextLocal e0 → coerceE cx (.nat outB) target e0 sA = .ok (res, st') →
      TStateLe st st' ∧ PeepLeaf noW32 st.nextLocal st'.nextLocal res := fun hleA hplA hco => by
    obtain ⟨hleC, hplC⟩ := peepLeaf_coerceE_w hleA.nextLocal (fun _ h0 => by cases h0) hnwT hplA hco
    exact ⟨hleA.trans hleC, hplC⟩
  cases b with
  | lit l =>
    cases l with
    | nat k =>
      dsimp only at h
      by_cases hk : (1 ≤ k && k < natLimit) = true
      · simp only [hk, ↓reduceIte] at h
        have hkLt : k < natLimit := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.2
        by_cases hk1 : (k == 1) = true
        · simp only [hk1, ↓reduceIte] at h
          cases isMod <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
          · exact hCoL hle12 hpl2 h
          · exact hCoL hle12 (PeepLeaf_seq_w hpl2 (PeepLeaf_lit_w (by decide))) h
        · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hu8 : (ra.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (k ≤ 256)) = true
          · simp only [hu8, ↓reduceIte] at h
            obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h
            obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            exact hCoL (hle12.trans hle3) (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide)
              fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact hpl2
                · exact PeepLeaf_lit_w hkLt)) hco
          · simp only [hu8, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hk256 : (k == 256) = true
            · simp only [hk256, ↓reduceIte] at h
              obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h
              obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
              exact hCoL (hle12.trans hle3) (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide)
                fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hpl2)) hco
            · simp only [hk256, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hk255 : k ≤ 255
              · simp only [hk255, ↓reduceIte] at h
                obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h
                obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
                exact hCoL (hle12.trans hle3) (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide)
                  fun x hx => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl
                    · exact hpl2
                    · exact PeepLeaf_lit_w hkLt)) hco
              · simp only [hk255, ↓reduceIte] at h
                obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h
                obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
                exact hCoL (hle12.trans hle3) (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide)
                  fun x hx => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl
                    · exact hpl2
                    · exact PeepLeaf_lit_w hkLt)) hco
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
        exact hDyn h (fun _ _ => rfl) (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) hle12 hpl2
    | str _ =>
      dsimp only at h
      obtain ⟨⟨eb, rb⟩, s3, hrb, h⟩ := tBind_inv_w h
      obtain ⟨xb, s4, hcb, h⟩ := tBind_inv_w h
      obtain ⟨_, s5, h5, h⟩ := tBind_inv_w h
      obtain ⟨rfl, hle5⟩ := tMark_inv_w h5 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tx, s6, h6, h⟩ := tBind_inv_w h
      obtain ⟨rfl, rfl, hle6⟩ := tFreshLocal_inv_w h6 (fun _ => rfl)
      obtain ⟨ty, s7, h7, hco⟩ := tBind_inv_w h
      obtain ⟨rfl, rfl, hle7⟩ := tFreshLocal_inv_w h7 (fun _ => rfl)
      obtain ⟨hle3, hnwB, hpl3⟩ := peepLeaf_tArgRaw_w hvm hrb
      obtain ⟨hle4, hpl4⟩ := peepLeaf_coerceE_w hle3.nextLocal hnwB (fun _ h0 => by cases h0) hpl3 hcb
      have hleP := ((hle12.trans hle3).trans hle4).trans hle5
      have hleAll := (hleP.trans hle6).trans hle7
      have hdm : Peephole.takesU32Args (if ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256) then "divmod_u8"
          else if rb.isFieldNat && decide (rb.fieldBound ≤ 256) then "divmod_small_56" else "divmod_56") = false ∧
          isUserOrJpName (qualifyName (if ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256) then "divmod_u8"
          else if rb.isFieldNat && decide (rb.fieldBound ≤ 256) then "divmod_small_56" else "divmod_56")) = false ∧
          (if ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256) then "divmod_u8"
          else if rb.isFieldNat && decide (rb.fieldBound ≤ 256) then "divmod_small_56" else "divmod_56") ≠ "UInt32::from_field" ∧
          isPeepholeU32Name (if ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256) then "divmod_u8"
          else if rb.isFieldNat && decide (rb.fieldBound ≤ 256) then "divmod_small_56" else "divmod_56") = false := by
        split
        · decide
        · split <;> decide
      have hBody : PeepLeaf noW32 st.nextLocal (s4.nextLocal + 1 + 1)
          (letE (localName s4.nextLocal) xa <| letE (localName (s4.nextLocal + 1)) xb <|
            matchE (vE (localName (s4.nextLocal + 1))) [(.literal 0, if isMod then vE (localName s4.nextLocal) else litE 0),
              (.wildcard, .project (callE (if ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256) then "divmod_u8"
                else if rb.isFieldNat && decide (rb.fieldBound ≤ 256) then "divmod_small_56" else "divmod_56")
                [vE (localName s4.nextLocal), vE (localName (s4.nextLocal + 1))]) (if isMod then 1 else 0))]) :=
        PeepLeaf_letLocal2_w hleP.nextLocal (Nat.lt_succ_self _) (Nat.lt_succ_self _)
          (PeepLeaf_mono_w (le_refl _) (hle3.trans hle4).nextLocal hpl2)
          (PeepLeaf_mono_w hle12.nextLocal (le_refl _) hpl4)
          (PeepLeaf_matchArms_w (PeepLeaf_var_w _) fun arm harm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
            rcases harm with rfl | rfl
            · refine ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), ?_⟩
              cases isMod <;> first | exact PeepLeaf_var_w _ | exact PeepLeaf_lit_w (by decide)
            · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm),
                PeepLeaf_project_w _ (PeepLeaf_callPlain_w hdm.1 hdm.2.1 hdm.2.2.1 (fun _ => hdm.2.2.2) fun x hx => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact PeepLeaf_var_w _)⟩)
      exact hCoL hleAll hBody hco
  | var _ | erased =>
    dsimp only at h
    obtain ⟨⟨eb, rb⟩, s3, hrb, h⟩ := tBind_inv_w h
    obtain ⟨xb, s4, hcb, h⟩ := tBind_inv_w h
    obtain ⟨_, s5, h5, h⟩ := tBind_inv_w h
    obtain ⟨rfl, hle5⟩ := tMark_inv_w h5 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨tx, s6, h6, h⟩ := tBind_inv_w h
    obtain ⟨rfl, rfl, hle6⟩ := tFreshLocal_inv_w h6 (fun _ => rfl)
    obtain ⟨ty, s7, h7, hco⟩ := tBind_inv_w h
    obtain ⟨rfl, rfl, hle7⟩ := tFreshLocal_inv_w h7 (fun _ => rfl)
    obtain ⟨hle3, hnwB, hpl3⟩ := peepLeaf_tArgRaw_w hvm hrb
    obtain ⟨hle4, hpl4⟩ := peepLeaf_coerceE_w hle3.nextLocal hnwB (fun _ h0 => by cases h0) hpl3 hcb
    have hleP := ((hle12.trans hle3).trans hle4).trans hle5
    have hleAll := (hleP.trans hle6).trans hle7
    have hdm : Peephole.takesU32Args (if ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256) then "divmod_u8"
        else if rb.isFieldNat && decide (rb.fieldBound ≤ 256) then "divmod_small_56" else "divmod_56") = false ∧
        isUserOrJpName (qualifyName (if ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256) then "divmod_u8"
        else if rb.isFieldNat && decide (rb.fieldBound ≤ 256) then "divmod_small_56" else "divmod_56")) = false ∧
        (if ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256) then "divmod_u8"
        else if rb.isFieldNat && decide (rb.fieldBound ≤ 256) then "divmod_small_56" else "divmod_56") ≠ "UInt32::from_field" ∧
        isPeepholeU32Name (if ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256) then "divmod_u8"
        else if rb.isFieldNat && decide (rb.fieldBound ≤ 256) then "divmod_small_56" else "divmod_56") = false := by
      split
      · decide
      · split <;> decide
    have hBody : PeepLeaf noW32 st.nextLocal (s4.nextLocal + 1 + 1)
        (letE (localName s4.nextLocal) xa <| letE (localName (s4.nextLocal + 1)) xb <|
          matchE (vE (localName (s4.nextLocal + 1))) [(.literal 0, if isMod then vE (localName s4.nextLocal) else litE 0),
            (.wildcard, .project (callE (if ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256) then "divmod_u8"
              else if rb.isFieldNat && decide (rb.fieldBound ≤ 256) then "divmod_small_56" else "divmod_56")
              [vE (localName s4.nextLocal), vE (localName (s4.nextLocal + 1))]) (if isMod then 1 else 0))]) :=
      PeepLeaf_letLocal2_w hleP.nextLocal (Nat.lt_succ_self _) (Nat.lt_succ_self _)
        (PeepLeaf_mono_w (le_refl _) (hle3.trans hle4).nextLocal hpl2)
        (PeepLeaf_mono_w hle12.nextLocal (le_refl _) hpl4)
        (PeepLeaf_matchArms_w (PeepLeaf_var_w _) fun arm harm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
          rcases harm with rfl | rfl
          · refine ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), ?_⟩
            cases isMod <;> first | exact PeepLeaf_var_w _ | exact PeepLeaf_lit_w (by decide)
          · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm),
              PeepLeaf_project_w _ (PeepLeaf_callPlain_w hdm.1 hdm.2.1 hdm.2.2.1 (fun _ => hdm.2.2.2) fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact PeepLeaf_var_w _)⟩)
    exact hCoL hleAll hBody hco

private theorem shape_le_natLt_trans_w {s1 s2 : Shape} {k : Nat}
    (h1 : s1.le s2 = true) (h2 : s2.le (.natLt k) = true) : s1.le (.natLt k) = true := by
  cases s2 with
  | natLt b2 =>
    have hb : b2 ≤ k := by simpa [Shape.le] using h2
    cases s1 with
    | natLt b1 => simp only [Shape.le, decide_eq_true_eq] at h1 ⊢; omega
    | word w1 => simp only [Shape.le, decide_eq_true_eq] at h1 ⊢; omega
    | _ => simp [Shape.le] at h1
  | word w2 =>
    have hb : w2.size ≤ k := by simpa [Shape.le] using h2
    cases s1 with
    | word w1 =>
      have hw : w1 = w2 := by simpa [Shape.le] using h1
      subst hw; simpa [Shape.le] using hb
    | natLt b1 =>
      simp only [Shape.le, decide_eq_true_eq] at h1 ⊢; omega
    | _ => simp [Shape.le] at h1
  | _ => simp [Shape.le] at h2

private theorem argRaw_of_argOk_le_natLt_w {cx : TCx} {fsh : FunShapes} {vm : TVarMap}
    {a : Arg} {σ : Shape} {k : Nat} {e : Lower.Expr} {r : Rep} {s0 s1 : TState}
    (hvmA : ∀ x nm rx, a = .var x → vm.lookup x = some (nm, rx) → rx = cx.rep (fsh.var x))
    (hOk : ArgOk fsh a σ) (hle : σ.le (.natLt k) = true) (hk : k < 2 ^ 32)
    (hraw : TypedLower.tArgRaw cx vm a s0 = .ok ((e, r), s1)) :
    r.isFieldNat = true ∧ r.fieldBound ≤ 2 ^ 32 := by
  cases hOk with
  | var h1 =>
    rename_i x
    have hlt := shape_le_natLt_trans_w h1 hle
    unfold TypedLower.tArgRaw at hraw
    cases hlu : vm.lookup x with
    | none => simp only [hlu] at hraw; exact False.elim (tLift_throw_false_w hraw (fun _ _ => rfl))
    | some p =>
      rcases p with ⟨nx, rx⟩; simp only [hlu] at hraw
      obtain ⟨⟨_, rfl⟩, _⟩ := Prod.mk.inj (Except.ok.inj hraw)
      rw [hvmA x nx r rfl hlu]
      cases hfx : fsh.var x with
      | natLt b =>
        rw [hfx] at hlt; have hbk : b ≤ k := by simpa [Shape.le] using hlt
        simp only [TCx.rep, repOf]
        split
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; omega
        · split
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; omega
          · split
            · exact ⟨rfl, by simp [Rep.fieldBound]; omega⟩
            · unfold natLimit at *; omega
      | word w =>
        rw [hfx] at hlt; have hbk : w.size ≤ k := by simpa [Shape.le] using hlt
        cases w with
        | w8 => simp [TCx.rep, repOf, Rep.isFieldNat, Rep.fieldBound]
        | w16 => simp [TCx.rep, repOf, Rep.isFieldNat, Rep.fieldBound]
        | w32 => have : (IxCC.Src.Width.w32).size = 2 ^ 32 := rfl; omega
        | w64 => have : (IxCC.Src.Width.w64).size = 2 ^ 64 := rfl; omega
      | _ => rw [hfx] at hlt; simp [Shape.le] at hlt
  | nat h1 =>
    rename_i n
    have hlt := shape_le_natLt_trans_w h1 hle
    have hn : n + 1 ≤ k := by simpa [Shape.le] using hlt
    unfold TypedLower.tArgRaw at hraw
    have hnLim : n < natLimit := by unfold natLimit; omega
    simp only [hnLim, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
    obtain ⟨⟨_, rfl⟩, _⟩ := hraw; exact ⟨rfl, by simp [Rep.fieldBound]; omega⟩
  | str => simp [Shape.le] at hle
  | erased h1 => have := shape_le_natLt_trans_w h1 hle; simp [Shape.le] at this

private theorem natAdd_target_w32_fastpath_w {cx : TCx} {fsh : FunShapes} {vm : TVarMap}
    {a b : Arg} {σT τ : Shape} {ea eb : Lower.Expr} {ra rb : Rep} {s0 s1 s2 : TState}
    (hvmA : ∀ x nm rx, a = .var x → vm.lookup x = some (nm, rx) → rx = cx.rep (fsh.var x))
    (hvmB : ∀ x nm rx, b = .var x → vm.lookup x = some (nm, rx) → rx = cx.rep (fsh.var x))
    (hRhs : RhsOk cx.P cx.cert fsh (.prim .natAdd [a, b]) τ)
    (hleT : τ.le σT = true) (hrepT : cx.rep σT = .w32)
    (hra : TypedLower.tArgRaw cx vm a s0 = .ok ((ea, ra), s1))
    (hrb : TypedLower.tArgRaw cx vm b s1 = .ok ((eb, rb), s2))
    (hlit1 : (TypedLower.isLitNat 1 a || TypedLower.isLitNat 1 b) = true) :
    (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound + rb.fieldBound ≤ natLimit)) = true := by
  have hle32 : τ.le (.natLt (2 ^ 32)) = true := by
    have hσT : σT.le (.natLt (2 ^ 32)) = true := by
      cases σT with
      | word w => cases w <;> simp [TCx.rep, repOf] at hrepT; decide
      | natLt b0 =>
        simp only [TCx.rep, repOf] at hrepT
        split at hrepT
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; simp [Shape.le, hc.2]
        · split at hrepT
          · cases hrepT
          · split at hrepT <;> cases hrepT
      | «enum» _ => simp only [TCx.rep, repOf] at hrepT; split at hrepT <;> cases hrepT
      | data _ => simp only [TCx.rep, repOf] at hrepT; split at hrepT <;> cases hrepT
      | _ => simp [TCx.rep, repOf] at hrepT
    exact shape_le_natLt_trans_w hleT hσT
  have hMain : ∀ {r : Rhs} {τ0 : Shape}, RhsOk cx.P cx.cert fsh r τ0 →
      r = .prim .natAdd [a, b] → τ0.le (.natLt (2 ^ 32)) = true →
      (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound + rb.fieldBound ≤ natLimit)) = true := by
    intro r τ0 hr
    induction hr with
    | weaken _ hstep ih => intro heq hle'; exact ih heq (shape_le_natLt_trans_w hstep hle')
    | prim hArgs hPrim =>
      intro heq hle'; cases heq
      cases hArgs with
      | cons hOkA hArgs1 =>
        cases hArgs1 with
        | cons hOkB hArgs2 =>
          cases hArgs2
          cases hPrim with
          | add hle1 hle2 =>
            rename_i k1 k2
            have hsum : k1 + k2 ≤ 2 ^ 32 := by simpa [Shape.le] using hle'
            have hLitGe2 : ∀ (x : Arg) (σ : Shape) (k : Nat),
                TypedLower.isLitNat 1 x = true → ArgOk fsh x σ → σ.le (.natLt k) = true → 2 ≤ k := by
              intro x σ k h1 hOk hlk
              cases x with
              | lit l =>
                cases l with
                | nat n =>
                  simp only [TypedLower.isLitNat, beq_iff_eq] at h1; subst h1
                  cases hOk with | nat h2 => simpa [Shape.le] using shape_le_natLt_trans_w h2 hlk
                | str _ => simp [TypedLower.isLitNat] at h1
              | _ => simp [TypedLower.isLitNat] at h1
            simp only [Bool.or_eq_true] at hlit1
            rcases hlit1 with ha1 | hb1
            · have hk1 := hLitGe2 a _ k1 ha1 hOkA hle1
              have ⟨hfa, hba⟩ : ra.isFieldNat = true ∧ ra.fieldBound ≤ 2 := by
                cases a with
                | lit l =>
                  cases l with
                  | nat n =>
                    simp only [TypedLower.isLitNat, beq_iff_eq] at ha1; subst ha1
                    unfold TypedLower.tArgRaw at hra
                    simp only [show (1 : Nat) < natLimit by decide, ↓reduceIte, pure, StateT.pure, Except.pure,
                      Except.ok.injEq, Prod.mk.injEq] at hra
                    obtain ⟨⟨_, rfl⟩, _⟩ := hra; exact ⟨rfl, by simp [Rep.fieldBound]⟩
                  | str _ => simp [TypedLower.isLitNat] at ha1
                | _ => simp [TypedLower.isLitNat] at ha1
              have ⟨hfb, hbb⟩ := argRaw_of_argOk_le_natLt_w hvmB hOkB hle2 (by omega) hrb
              simp only [hfa, hfb, Bool.and_self, Bool.true_and, decide_eq_true_eq]; unfold natLimit; omega
            · have hk2 := hLitGe2 b _ k2 hb1 hOkB hle2
              have ⟨hfb, hbb⟩ : rb.isFieldNat = true ∧ rb.fieldBound ≤ 2 := by
                cases b with
                | lit l =>
                  cases l with
                  | nat n =>
                    simp only [TypedLower.isLitNat, beq_iff_eq] at hb1; subst hb1
                    unfold TypedLower.tArgRaw at hrb
                    simp only [show (1 : Nat) < natLimit by decide, ↓reduceIte, pure, StateT.pure, Except.pure,
                      Except.ok.injEq, Prod.mk.injEq] at hrb
                    obtain ⟨⟨_, rfl⟩, _⟩ := hrb; exact ⟨rfl, by simp [Rep.fieldBound]⟩
                  | str _ => simp [TypedLower.isLitNat] at hb1
                | _ => simp [TypedLower.isLitNat] at hb1
              have ⟨hfa, hba⟩ := argRaw_of_argOk_le_natLt_w hvmA hOkA hle1 (by omega) hra
              simp only [hfa, hfb, Bool.and_self, Bool.true_and, decide_eq_true_eq]; unfold natLimit; omega
          | _ => simp [IxCC.Fir.Shape.natPrimResult, Shape.le] at hle'
    | _ => intro heq hle'; cases heq <;> simp [Shape.le] at hle'
  exact hMain hRhs rfl hle32

/-- Predicate capturing the exact 7 `TypedLower.tPrimE` ops that emit a `Peephole.takesU32Args` call. -/
private def isTakesU32PrimOp (op : Prim) : Bool :=
  match op with
  | .word .w32 .add | .word .w32 .sub | .word .w32 .lor | .word .w32 .xor
  | .word .w32 .shiftLeft | .word .w32 .shiftRight | .word .w32 .neg => true
  | _ => false

private theorem peepInv_tPrimE_w32_w {cx : TCx} {noW32 : Bool} {vm : TVarMap}
    {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep} {st st' : TState} {res : Lower.Expr}
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .w32)
    (hnwT : noW32 = true → target ≠ .w32)
    (hnwOp : noW32 = true → ∀ w wop', Prim.word .w32 wop = .word w wop' → w ≠ .w32 ∧ wop'.resultWidth w ≠ .w32)
    (h : TypedLower.tPrimE cx vm (.word .w32 wop) as target st = .ok (res, st')) :
    TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
    (isTakesU32PrimOp (.word .w32 wop) = false → noTakesU32Args res = true) ∧
    (Prim.word .w32 wop ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
  let op : Prim := .word .w32 wop
  have hFromLeaf : ∀ {s1 : TState}, TStateLe st s1 → PeepLeaf noW32 st.nextLocal s1.nextLocal res → s1 = st' →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle hpl hs => by
    subst hs; exact ⟨hle, PeepLeaf_toPeepInv_w hpl, fun _ => hpl.noTakes, fun _ => hpl.lits56⟩
  have hCoLeaf : ∀ {fromR : Rep} {e0 : Lower.Expr} {s1 : TState},
      TStateLe st s1 → (noW32 = true → fromR ≠ .w32) → PeepLeaf noW32 st.nextLocal s1.nextLocal e0 →
      coerceE cx fromR target e0 s1 = .ok (res, st') →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle1 hnwF hpl1 hco => by
    obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwF hnwT hpl1 hco
    exact hFromLeaf (hle1.trans hle2) hpl2 rfl
  have hCoInv : ∀ {fromR : Rep} {e0 : Lower.Expr} {s1 : TState},
      TStateLe st s1 → (noW32 = true → fromR ≠ .w32) → PeepInv noW32 st.nextLocal s1.nextLocal e0 →
      (target = .w32 → fromR.isFieldNat = true → Peephole.allLitsLt natLimit e0 = true) →
      (isTakesU32PrimOp op = false → noTakesU32Args e0 = true) →
      (op ≠ .natAdd → Peephole.allLitsLt natLimit e0 = true) →
      coerceE cx fromR target e0 s1 = .ok (res, st') →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle1 hnwF hpi1 hl56 hnt1 hne1 hco => by
    obtain ⟨hle2, hpi2, hl56', _, hnt2⟩ := coerceE_peep_core_w hle1.nextLocal hnwF hnwT hpi1 hl56 hco
    exact ⟨hle1.trans hle2, hpi2, fun ho => hnt2 (hnt1 ho), fun hne => hl56' (hne1 hne)⟩
  have hArg2Plain : ∀ {r1 r2 outR : Rep} {a b : Arg} {nm : String}
      {fM : (Demand → Demand) → TLowerM Unit} {u : Demand → Demand}
      (fWrap : Lower.Expr → Lower.Expr)
      (h0 : (do let xa ← TypedLower.tArgE cx vm a r1; let xb ← TypedLower.tArgE cx vm b r2
                fM u; coerceE cx outR target (fWrap (callE nm [xa, xb]))) st = .ok (res, st'))
      (hnw1 : noW32 = true → r1 ≠ .w32) (hnw2 : noW32 = true → r2 ≠ .w32) (hnwO : noW32 = true → outR ≠ .w32)
      (hnt : Peephole.takesU32Args nm = false) (hnu : isUserOrJpName (qualifyName nm) = false)
      (hnf : nm ≠ "UInt32::from_field") (hcl : noW32 = true → isPeepholeU32Name nm = false)
      (hWrap : ∀ {lo hi e}, PeepLeaf noW32 lo hi e → PeepLeaf noW32 lo hi (fWrap e))
      (hu : ∀ d, DemandLe d (u d)) (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand })),
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
    intro r1 r2 outR a b nm fM u fWrap h0 hnw1 hnw2 hnwO hnt hnu hnf hcl hWrap hu hfM
    obtain ⟨xa, s1, ha, h0⟩ := tBind_inv_w h0
    obtain ⟨xb, s2, hb, h0⟩ := tBind_inv_w h0
    obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h0
    obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 hfM hu
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm hnw1 ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm hnw2 hb
    have hleP := (hle1.trans hle2).trans hle3
    refine hCoLeaf hleP hnwO (hWrap (PeepLeaf_callPlain_w hnt hnu hnf hcl fun x hx => ?_)) hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact PeepLeaf_mono_w (le_refl _) (hle2.trans hle3).nextLocal hpl1
    · exact PeepLeaf_mono_w hle1.nextLocal hle3.nextLocal hpl2
  unfold TypedLower.tPrimE at h
  have hnf : noW32 = false := Bool.eq_false_iff.mpr fun ht => (hnwOp ht .w32 wop rfl).1 rfl
  have hnw32 : noW32 = true → Rep.w32 ≠ .w32 := fun ht => by rw [hnf] at ht; cases ht
  cases wop with
  | add | sub | lor | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h
    obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, hco⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm hnw32 ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm hnw32 hb
    exact hCoInv (hle1.trans hle2) hnw32 (PeepInv_callTakesU32_w hnf (by decide) (by decide) (by decide) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
      · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2)
      (fun _ h0 => by cases h0) (fun ho => by simp [isTakesU32PrimOp] at ho)
      (fun _ => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, hpl1.lits56, hpl2.lits56]) hco
  | shiftLeft | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h
    obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, h⟩ := tBind_inv_w h
    obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h
    obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm hnw32 ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm hnw32 hb
    exact hCoInv ((hle1.trans hle2).trans hle3) hnw32 (PeepInv_callTakesU32_w hnf (by decide) (by decide) (by decide) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
      · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2)
      (fun _ h0 => by cases h0) (fun ho => by simp [isTakesU32PrimOp] at ho)
      (fun _ => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, hpl1.lits56, hpl2.lits56]) hco
  | mul | div | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    exact hArg2Plain id h hnw32 hnw32 hnw32 (by decide) (by decide) (by decide) (fun ht => by rw [hnf] at ht; cases ht)
      (fun h0 => h0) (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
  | land =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h
    obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, hco⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm hnw32 ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm hnw32 hb
    exact hCoLeaf (hle1.trans hle2) hnw32
      (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun ht => by rw [hnf] at ht; cases ht) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
        · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2) hco
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h
    obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨_, s2, h2, hco⟩ := tBind_inv_w h
    obtain ⟨rfl, hle2⟩ := tMark_inv_w h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm hnw32 ha
    exact hCoLeaf (hle1.trans hle2) hnw32
      (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun ht => by rw [hnf] at ht; cases ht) fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hpl1) hco
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h
    obtain ⟨xa, s1, ha, hco⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm hnw32 ha
    exact hCoInv hle1 hnw32 (PeepInv_callTakesU32_w hnf (by decide) (by decide) (by decide) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact PeepLeaf_callU32FromField_w hnf (by decide)
      · exact hpl1) (fun _ h0 => by cases h0) (fun ho => by simp [isTakesU32PrimOp] at ho)
      (fun _ => by simp [callE, litE, Peephole.allLitsLt, Peephole.allLitsLtList, show (0 : Nat) < natLimit by decide, hpl1.lits56]) hco
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    have hNonLit : ∀ {fM : (Demand → Demand) → TLowerM Unit},
        (if argIsW64Var vm a then (do let xa ← TypedLower.tArgE cx vm a .w64; coerceE cx .w64 .w32 xa >>= coerceE cx .w32 target)
         else if argIsW32Var vm a then (do let xa ← TypedLower.tArgE cx vm a .w32; coerceE cx .w32 target xa)
         else (do let xa ← TypedLower.tArgE cx vm a (.nat natLimit); fM fun d => { d with needU32OfField := true }
                  coerceE cx .w32 target (callE "u32_of_field" [xa]))) st = .ok (res, st') →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧ (isTakesU32PrimOp (.word .w32 .ofNat) = false → noTakesU32Args res = true) ∧ (Prim.word .w32 .ofNat ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
      intro fM h0 hfM
      split at h0
      · obtain ⟨xa, s1, ha, h0⟩ := tBind_inv_w h0; obtain ⟨xb, s2, h1, h2⟩ := tBind_inv_w h0
        obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
        obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal (fun _ h0 => by cases h0) hnw32 hpl1 h1
        exact hCoLeaf (hle1.trans hle2) hnw32 hpl2 h2
      · split at h0
        · obtain ⟨xa, s1, ha, hco⟩ := tBind_inv_w h0
          obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm hnw32 ha
          exact hCoLeaf hle1 hnw32 hpl1 hco
        · obtain ⟨xa, s1, ha, h0⟩ := tBind_inv_w h0; obtain ⟨_, s2, h2, hco⟩ := tBind_inv_w h0
          obtain ⟨rfl, hle2⟩ := tMark_inv_w h2 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
          exact hCoLeaf (hle1.trans hle2) hnw32 (PeepLeaf_callPlain_w (by decide) (by decide) (by decide)
            (fun ht => by rw [hnf] at ht; cases ht) fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hpl1) hco
    cases a with
    | lit l =>
      cases l with
      | nat n => exact hCoLeaf (TStateLe.refl _) hnw32 (PeepLeaf_u32LitExpr_w n hnf) h
      | str _ => exact hNonLit h (fun _ _ => rfl)
    | var _ | erased => exact hNonLit h (fun _ _ => rfl)
  | toNat =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, hco⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm hnw32 ha
    exact hCoLeaf hle1 (fun _ h0 => by cases h0)
      (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun ht => by rw [hnf] at ht; cases ht) fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun ht => by rw [hnf] at ht; cases ht) fun y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact hpl1) hco
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm hnw32 ha
    cases w' with
    | w8 =>
      exact hCoLeaf hle1 (fun _ h0 => by cases h0) (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact PeepLeaf_index_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun ht => by rw [hnf] at ht; cases ht) fun y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact hpl1)) h
    | w16 =>
      obtain ⟨tmp, s2, hf, hco⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w hf (fun _ => rfl)
      exact hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0)
        (PeepLeaf_letLocal_w hle1.nextLocal (Nat.lt_succ_self _)
          (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun ht => by rw [hnf] at ht; cases ht) fun y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact PeepLeaf_mono_w (le_refl _) (Nat.le_succ _) hpl1)
          (PeepLeaf_binary_w .add
            (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun z hz => by
              simp only [List.mem_singleton] at hz; subst hz; exact PeepLeaf_index_w _ (PeepLeaf_var_w _))
            (PeepLeaf_binary_w .mul (PeepLeaf_lit_w (by decide))
              (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun z hz => by
                simp only [List.mem_singleton] at hz; subst hz; exact PeepLeaf_index_w _ (PeepLeaf_var_w _))))) hco
    | w32 => exact hCoLeaf hle1 hnw32 hpl1 h
    | w64 =>
      obtain ⟨xb, s2, h1, h2⟩ := tBind_inv_w h
      obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnw32 (fun _ h0 => by cases h0) hpl1 h1
      exact hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0) hpl2 h2
  | _ => exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))



private theorem peepInv_tPrimE_w64_w {cx : TCx} {noW32 : Bool} {vm : TVarMap}
    {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep} {st st' : TState} {res : Lower.Expr}
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .w32)
    (hnwT : noW32 = true → target ≠ .w32)
    (hnwOp : noW32 = true → ∀ w wop', Prim.word .w64 wop = .word w wop' → w ≠ .w32 ∧ wop'.resultWidth w ≠ .w32)
    (h : TypedLower.tPrimE cx vm (.word .w64 wop) as target st = .ok (res, st')) :
    TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
    (isTakesU32PrimOp (.word .w64 wop) = false → noTakesU32Args res = true) ∧
    (Prim.word .w64 wop ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
  let op : Prim := .word .w64 wop
  have hFromLeaf : ∀ {s1 : TState}, TStateLe st s1 → PeepLeaf noW32 st.nextLocal s1.nextLocal res → s1 = st' →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle hpl hs => by
    subst hs; exact ⟨hle, PeepLeaf_toPeepInv_w hpl, fun _ => hpl.noTakes, fun _ => hpl.lits56⟩
  have hCoLeaf : ∀ {fromR : Rep} {e0 : Lower.Expr} {s1 : TState},
      TStateLe st s1 → (noW32 = true → fromR ≠ .w32) → PeepLeaf noW32 st.nextLocal s1.nextLocal e0 →
      coerceE cx fromR target e0 s1 = .ok (res, st') →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle1 hnwF hpl1 hco => by
    obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwF hnwT hpl1 hco
    exact hFromLeaf (hle1.trans hle2) hpl2 rfl
  have hCoInv : ∀ {fromR : Rep} {e0 : Lower.Expr} {s1 : TState},
      TStateLe st s1 → (noW32 = true → fromR ≠ .w32) → PeepInv noW32 st.nextLocal s1.nextLocal e0 →
      (target = .w32 → fromR.isFieldNat = true → Peephole.allLitsLt natLimit e0 = true) →
      (isTakesU32PrimOp op = false → noTakesU32Args e0 = true) →
      (op ≠ .natAdd → Peephole.allLitsLt natLimit e0 = true) →
      coerceE cx fromR target e0 s1 = .ok (res, st') →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle1 hnwF hpi1 hl56 hnt1 hne1 hco => by
    obtain ⟨hle2, hpi2, hl56', _, hnt2⟩ := coerceE_peep_core_w hle1.nextLocal hnwF hnwT hpi1 hl56 hco
    exact ⟨hle1.trans hle2, hpi2, fun ho => hnt2 (hnt1 ho), fun hne => hl56' (hne1 hne)⟩
  have hArg2Plain : ∀ {r1 r2 outR : Rep} {a b : Arg} {nm : String}
      {fM : (Demand → Demand) → TLowerM Unit} {u : Demand → Demand}
      (fWrap : Lower.Expr → Lower.Expr)
      (h0 : (do let xa ← TypedLower.tArgE cx vm a r1; let xb ← TypedLower.tArgE cx vm b r2
                fM u; coerceE cx outR target (fWrap (callE nm [xa, xb]))) st = .ok (res, st'))
      (hnw1 : noW32 = true → r1 ≠ .w32) (hnw2 : noW32 = true → r2 ≠ .w32) (hnwO : noW32 = true → outR ≠ .w32)
      (hnt : Peephole.takesU32Args nm = false) (hnu : isUserOrJpName (qualifyName nm) = false)
      (hnf : nm ≠ "UInt32::from_field") (hcl : noW32 = true → isPeepholeU32Name nm = false)
      (hWrap : ∀ {lo hi e}, PeepLeaf noW32 lo hi e → PeepLeaf noW32 lo hi (fWrap e))
      (hu : ∀ d, DemandLe d (u d)) (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand })),
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
    intro r1 r2 outR a b nm fM u fWrap h0 hnw1 hnw2 hnwO hnt hnu hnf hcl hWrap hu hfM
    obtain ⟨xa, s1, ha, h0⟩ := tBind_inv_w h0
    obtain ⟨xb, s2, hb, h0⟩ := tBind_inv_w h0
    obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h0
    obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 hfM hu
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm hnw1 ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm hnw2 hb
    have hleP := (hle1.trans hle2).trans hle3
    refine hCoLeaf hleP hnwO (hWrap (PeepLeaf_callPlain_w hnt hnu hnf hcl fun x hx => ?_)) hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact PeepLeaf_mono_w (le_refl _) (hle2.trans hle3).nextLocal hpl1
    · exact PeepLeaf_mono_w hle1.nextLocal hle3.nextLocal hpl2
  unfold TypedLower.tPrimE at h
  obtain ⟨_, sM0, hM0, h⟩ := tBind_inv_w h
  obtain ⟨rfl, hleM0⟩ := tMark_inv_w hM0 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
  have hCo64 : ∀ {fromR : Rep} {e0 : Lower.Expr} {s1 : TState},
      TStateLe { st with demand := { st.demand with needU64Bitwise := true } } s1 → (noW32 = true → fromR ≠ .w32) →
      PeepLeaf noW32 st.nextLocal s1.nextLocal e0 → coerceE cx fromR target e0 s1 = .ok (res, st') →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp (.word .w64 wop) = false → noTakesU32Args res = true) ∧
      (Prim.word .w64 wop ≠ .natAdd → Peephole.allLitsLt natLimit res = true) :=
    fun hle1 hnwF hpl1 hco => hCoLeaf (hleM0.trans hle1) hnwF hpl1 hco
  cases wop with
  | add | sub | mul | mulWideLo | mulWideHi =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, hco⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
    exact hCo64 (hle1.trans hle2) (fun _ h0 => by cases h0)
      (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
        · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2)) hco
  | land | lor | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, hco⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
    exact hCo64 (hle1.trans hle2) (fun _ h0 => by cases h0)
      (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
        · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2) hco
  | div | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, h⟩ := tBind_inv_w h
    obtain ⟨_, s3, h3, h⟩ := tBind_inv_w h
    obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨tx, s4, h4, h⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle4⟩ := tFreshLocal_inv_w h4 (fun _ => rfl)
    obtain ⟨ty, s5, h5, hco⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle5⟩ := tFreshLocal_inv_w h5 (fun _ => rfl)
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
    have hleP := ((hle1.trans hle2).trans hle3).trans (hle4.trans hle5)
    refine hCo64 hleP (fun _ h0 => by cases h0)
      (PeepLeaf_letLocal2_w (hle1.trans hle2).nextLocal (Nat.lt_succ_self _) (Nat.lt_succ_self _)
        (PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1) (PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2)
        (PeepLeaf_matchArms_w (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_var_w _) fun arm harm => ?_)) hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
    rcases harm with rfl | rfl
    · refine ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), ?_⟩
      first
      | exact PeepLeaf_var_w _
      | exact PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_lit_w (by decide)
    · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm),
        PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact PeepLeaf_var_w _)⟩
  | shiftLeft =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, h⟩ := tBind_inv_w h
    obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h
    obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
    exact hCo64 ((hle1.trans hle2).trans hle3) (fun _ h0 => by cases h0)
      (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
        · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2) hco
  | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    have hGenShr : ∀ {fM : (Demand → Demand) → TLowerM Unit},
        (do let xb ← TypedLower.tArgE cx vm b .w64
            fM fun d => { d with needU64Shr := true, needDivMod56 := true, needPow56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true }
            coerceE cx .w64 target (callE "u64_shr" [xa, xb])) s1 = .ok (res, st') →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧ (isTakesU32PrimOp (.word .w64 .shiftRight) = false → noTakesU32Args res = true) ∧ (Prim.word .w64 .shiftRight ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
      intro fM h0 hfM
      obtain ⟨xb, s2, hb, h0⟩ := tBind_inv_w h0; obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h0
      obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
      exact hCo64 ((hle1.trans hle2).trans hle3) (fun _ h0 => by cases h0)
        (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
          · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2) hco
    split at h
    · obtain ⟨tmp, s2, h2, h⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w h2 (fun _ => rfl)
      obtain ⟨z0, s3, h3, hco⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle3⟩ := tFreshLocal_inv_w h3 (fun _ => rfl)
      exact hCo64 ((hle1.trans hle2).trans hle3) (fun _ h0 => by cases h0)
        (PeepLeaf_letLocal_w hle1.nextLocal (by dsimp only; omega) (PeepLeaf_mono_w (le_refl _) (by dsimp only; omega) hpl1)
          (PeepLeaf_letTupleLocalWild_w (le_refl _) (Nat.lt_succ_self _)
            (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact PeepLeaf_lit_w (by decide))
            (PeepLeaf_array_w fun y hy => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact PeepLeaf_index_w _ (PeepLeaf_var_w _) | exact PeepLeaf_var_w _))) hco
    · exact hGenShr h (fun _ _ => rfl)
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨tmp, s2, h2, hco⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w h2 (fun _ => rfl)
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    exact hCo64 (hle1.trans hle2) (fun _ h0 => by cases h0)
      (PeepLeaf_letLocal_w hle1.nextLocal (Nat.lt_succ_self _) (PeepLeaf_mono_w (le_refl _) (Nat.le_succ _) hpl1)
        (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          refine PeepLeaf_array_w fun y hy => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact PeepLeaf_binary_w .sub (PeepLeaf_lit_w (by decide))
              (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun z hz => by
                simp only [List.mem_singleton] at hz; subst hz; exact PeepLeaf_index_w _ (PeepLeaf_var_w _)))) hco
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, hco⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    exact hCo64 hle1 (fun _ h0 => by cases h0)
      (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun z hz => by
            simp only [List.mem_singleton] at hz; subst hz; exact PeepLeaf_lit_w (by decide)
        · exact hpl1)) hco
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl)))
    have hNL : (if argIsW64Var vm a then (do let xa ← TypedLower.tArgE cx vm a .w64; coerceE cx .w64 target xa)
        else (do let xa ← TypedLower.tArgE cx vm a (.nat natLimit); coerceE cx .w64 target (callE "UInt64::from_field" [xa])))
          { st with demand := { st.demand with needU64Bitwise := true } } = .ok (res, st') →
        TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧ (isTakesU32PrimOp (.word .w64 .ofNat) = false → noTakesU32Args res = true) ∧ (Prim.word .w64 .ofNat ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun h0 => by
      split at h0
      · obtain ⟨xa, s1, ha, hco⟩ := tBind_inv_w h0
        obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
        exact hCo64 hle1 (fun _ h0 => by cases h0) hpl1 hco
      · obtain ⟨xa, s1, ha, hco⟩ := tBind_inv_w h0
        obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
        exact hCo64 hle1 (fun _ h0 => by cases h0)
          (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx; exact hpl1) hco
    cases a with
    | lit l =>
      cases l with
      | nat n => exact hCo64 (TStateLe.refl _) (fun _ h0 => by cases h0) (PeepLeaf_u64LitExpr_w n) h
      | str _ => exact hNL h
    | var _ | erased => exact hNL h
  | toNat =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact hFromLeaf (hleM0.trans hle1) hpl1 rfl
    · exact hCo64 hle1 (fun _ h0 => by cases h0)
        (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact hpl1) h
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    cases w' with
    | w8 =>
      exact hCo64 hle1 (fun _ h0 => by cases h0) (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_index_w _ hpl1) h
    | w16 =>
      obtain ⟨tmp, s2, hf, hco⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w hf (fun _ => rfl)
      exact hCo64 (hle1.trans hle2) (fun _ h0 => by cases h0)
        (PeepLeaf_letLocal_w hle1.nextLocal (Nat.lt_succ_self _) (PeepLeaf_mono_w (le_refl _) (Nat.le_succ _) hpl1)
          (PeepLeaf_binary_w .add
            (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun z hz => by
              simp only [List.mem_singleton] at hz; subst hz; exact PeepLeaf_index_w _ (PeepLeaf_var_w _))
            (PeepLeaf_binary_w .mul (PeepLeaf_lit_w (by decide))
              (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun z hz => by
                simp only [List.mem_singleton] at hz; subst hz; exact PeepLeaf_index_w _ (PeepLeaf_var_w _))))) hco
    | w32 =>
      have hnw32 : noW32 = true → Rep.w32 ≠ .w32 := fun ht => absurd rfl (hnwOp ht .w64 (.convert .w32) rfl).2
      obtain ⟨xb, s2, h1, h2⟩ := tBind_inv_w h
      obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal (fun _ h0 => by cases h0) hnw32 hpl1 h1
      exact hCo64 (hle1.trans hle2) hnw32 hpl2 h2
    | w64 => exact hCo64 hle1 (fun _ h0 => by cases h0) hpl1 h
  | _ => dsimp only at h; exact False.elim (tLift_throw_false_w h (fun _ _ => rfl))

private theorem peepInv_tPrimE_w8_w {cx : TCx} {noW32 : Bool} {vm : TVarMap}
    {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep} {st st' : TState} {res : Lower.Expr}
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .w32)
    (hnwT : noW32 = true → target ≠ .w32)
    (hnwOp : noW32 = true → ∀ w wop', Prim.word .w8 wop = .word w wop' → w ≠ .w32 ∧ wop'.resultWidth w ≠ .w32)
    (h : TypedLower.tPrimE cx vm (.word .w8 wop) as target st = .ok (res, st')) :
    TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
    (isTakesU32PrimOp (.word .w8 wop) = false → noTakesU32Args res = true) ∧
    (Prim.word .w8 wop ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
  let op : Prim := .word .w8 wop
  have hFromLeaf : ∀ {s1 : TState}, TStateLe st s1 → PeepLeaf noW32 st.nextLocal s1.nextLocal res → s1 = st' →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle hpl hs => by
    subst hs; exact ⟨hle, PeepLeaf_toPeepInv_w hpl, fun _ => hpl.noTakes, fun _ => hpl.lits56⟩
  have hCoLeaf : ∀ {fromR : Rep} {e0 : Lower.Expr} {s1 : TState},
      TStateLe st s1 → (noW32 = true → fromR ≠ .w32) → PeepLeaf noW32 st.nextLocal s1.nextLocal e0 →
      coerceE cx fromR target e0 s1 = .ok (res, st') →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle1 hnwF hpl1 hco => by
    obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwF hnwT hpl1 hco
    exact hFromLeaf (hle1.trans hle2) hpl2 rfl
  have hCoInv : ∀ {fromR : Rep} {e0 : Lower.Expr} {s1 : TState},
      TStateLe st s1 → (noW32 = true → fromR ≠ .w32) → PeepInv noW32 st.nextLocal s1.nextLocal e0 →
      (target = .w32 → fromR.isFieldNat = true → Peephole.allLitsLt natLimit e0 = true) →
      (isTakesU32PrimOp op = false → noTakesU32Args e0 = true) →
      (op ≠ .natAdd → Peephole.allLitsLt natLimit e0 = true) →
      coerceE cx fromR target e0 s1 = .ok (res, st') →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle1 hnwF hpi1 hl56 hnt1 hne1 hco => by
    obtain ⟨hle2, hpi2, hl56', _, hnt2⟩ := coerceE_peep_core_w hle1.nextLocal hnwF hnwT hpi1 hl56 hco
    exact ⟨hle1.trans hle2, hpi2, fun ho => hnt2 (hnt1 ho), fun hne => hl56' (hne1 hne)⟩
  have hArg2Plain : ∀ {r1 r2 outR : Rep} {a b : Arg} {nm : String}
      {fM : (Demand → Demand) → TLowerM Unit} {u : Demand → Demand}
      (fWrap : Lower.Expr → Lower.Expr)
      (h0 : (do let xa ← TypedLower.tArgE cx vm a r1; let xb ← TypedLower.tArgE cx vm b r2
                fM u; coerceE cx outR target (fWrap (callE nm [xa, xb]))) st = .ok (res, st'))
      (hnw1 : noW32 = true → r1 ≠ .w32) (hnw2 : noW32 = true → r2 ≠ .w32) (hnwO : noW32 = true → outR ≠ .w32)
      (hnt : Peephole.takesU32Args nm = false) (hnu : isUserOrJpName (qualifyName nm) = false)
      (hnf : nm ≠ "UInt32::from_field") (hcl : noW32 = true → isPeepholeU32Name nm = false)
      (hWrap : ∀ {lo hi e}, PeepLeaf noW32 lo hi e → PeepLeaf noW32 lo hi (fWrap e))
      (hu : ∀ d, DemandLe d (u d)) (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand })),
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
    intro r1 r2 outR a b nm fM u fWrap h0 hnw1 hnw2 hnwO hnt hnu hnf hcl hWrap hu hfM
    obtain ⟨xa, s1, ha, h0⟩ := tBind_inv_w h0
    obtain ⟨xb, s2, hb, h0⟩ := tBind_inv_w h0
    obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h0
    obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 hfM hu
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm hnw1 ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm hnw2 hb
    have hleP := (hle1.trans hle2).trans hle3
    refine hCoLeaf hleP hnwO (hWrap (PeepLeaf_callPlain_w hnt hnu hnf hcl fun x hx => ?_)) hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact PeepLeaf_mono_w (le_refl _) (hle2.trans hle3).nextLocal hpl1
    · exact PeepLeaf_mono_w hle1.nextLocal hle3.nextLocal hpl2
  unfold TypedLower.tPrimE at h
  cases wop with
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    have hNL : ∀ {fM : (Demand → Demand) → TLowerM Unit},
        (do let (ea, ra) ← TypedLower.tArgRaw cx vm a; let xa ← coerceE cx ra (.nat natLimit) ea
            if ra.isFieldNat && ra.fieldBound ≤ 256 then coerceE cx .w8 target xa
            else do fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true }
                    coerceE cx .w8 target (.project (callE "divmod_256_56" [xa]) 1)) st = .ok (res, st') →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧ (isTakesU32PrimOp (.word .w8 .ofNat) = false → noTakesU32Args res = true) ∧ (Prim.word .w8 .ofNat ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
      intro fM h0 hfM
      obtain ⟨⟨ea, ra⟩, s1, hra, h0⟩ := tBind_inv_w h0; obtain ⟨xa, s2, hca, h0⟩ := tBind_inv_w h0
      obtain ⟨hle1, hnwA, hpl1⟩ := peepLeaf_tArgRaw_w hvm hra
      obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwA (fun _ h0 => by cases h0) hpl1 hca
      split at h0
      · exact hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0) hpl2 h0
      · obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h0
        obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        exact hCoLeaf ((hle1.trans hle2).trans hle3) (fun _ h0 => by cases h0)
          (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx; exact hpl2)) hco
    cases a with
    | lit l =>
      cases l with
      | nat n => exact hCoLeaf (TStateLe.refl _) (fun _ h0 => by cases h0) (PeepLeaf_lit_w (lt_trans (Nat.mod_lt n (by decide)) (by decide))) h
      | str _ => exact hNL h (fun _ _ => rfl)
    | var _ | erased => exact hNL h (fun _ _ => rfl)
  | toNat =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, hco⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    exact hCoLeaf hle1 (fun _ h0 => by cases h0) hpl1 hco
  | add | sub | mul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, h⟩ := tBind_inv_w h
    obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h
    obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
    have h1' := PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
    have h2' := PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2
    refine hCoLeaf ((hle1.trans hle2).trans hle3) (fun _ h0 => by cases h0)
      (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => ?_)) hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · first | exact PeepLeaf_binary_w .add h1' h2' | exact PeepLeaf_binary_w .mul h1' h2' | exact PeepLeaf_binary_w .sub (PeepLeaf_binary_w .add h1' (PeepLeaf_lit_w (by decide))) h2'
    · exact PeepLeaf_lit_w (by decide)
  | div =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    have hDyn8 : ∀ {fM : (Demand → Demand) → TLowerM Unit} {fF : TLowerM String},
        (do let xb ← TypedLower.tArgE cx vm b .w8
            fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true }
            let tx ← fF; let ty ← fF
            coerceE cx .w8 target (letE tx xa <| letE ty xb <|
              matchE (vE ty) [(.literal 0, litE 0), (.wildcard, .project (callE "divmod_u8" [vE tx, vE ty]) 0)])) s1 = .ok (res, st') →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
        TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧ (isTakesU32PrimOp (.word .w8 .div) = false → noTakesU32Args res = true) ∧ (Prim.word .w8 .div ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
      intro fM fF h0 hfM hfF
      obtain ⟨xb, s2, hb, h0⟩ := tBind_inv_w h0; obtain ⟨_, s3, h3, h0⟩ := tBind_inv_w h0
      obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tx, s4, h4, h0⟩ := tBind_inv_w h0; obtain ⟨rfl, rfl, hle4⟩ := tFreshLocal_inv_w h4 hfF
      obtain ⟨ty, s5, h5, hco⟩ := tBind_inv_w h0; obtain ⟨rfl, rfl, hle5⟩ := tFreshLocal_inv_w h5 hfF
      obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
      refine hCoLeaf (((hle1.trans hle2).trans hle3).trans (hle4.trans hle5)) (fun _ h0 => by cases h0)
        (PeepLeaf_letLocal2_w (hle1.trans hle2).nextLocal (Nat.lt_succ_self _) (Nat.lt_succ_self _)
          (PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1) (PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2)
          (PeepLeaf_matchArms_w (PeepLeaf_var_w _) fun arm harm => ?_)) hco
      simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
      rcases harm with rfl | rfl
      · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_lit_w (by decide)⟩
      · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm),
          PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact PeepLeaf_var_w _)⟩
    cases b with
    | lit l =>
      cases l with
      | nat k =>
        dsimp only at h; split at h
        · exact hCoLeaf hle1 (fun _ h0 => by cases h0) (PeepLeaf_seq_w hpl1 (PeepLeaf_lit_w (by decide))) h
        · split at h
          · exact hCoLeaf hle1 (fun _ h0 => by cases h0) hpl1 h
          · obtain ⟨_, s2, h2, hco⟩ := tBind_inv_w h
            obtain ⟨rfl, hle2⟩ := tMark_inv_w h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            exact hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0)
              (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact hpl1
                · exact PeepLeaf_lit_w (lt_trans (Nat.mod_lt k (by decide)) (by decide)))) hco
      | str _ => dsimp only at h; exact hDyn8 h (fun _ _ => rfl) (fun _ => rfl)
    | var _ | erased => dsimp only at h; exact hDyn8 h (fun _ _ => rfl) (fun _ => rfl)
  | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    have hDyn8 : ∀ {fM : (Demand → Demand) → TLowerM Unit} {fF : TLowerM String},
        (do let xb ← TypedLower.tArgE cx vm b .w8
            fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true }
            let tx ← fF; let ty ← fF
            coerceE cx .w8 target (letE tx xa <| letE ty xb <|
              matchE (vE ty) [(.literal 0, vE tx), (.wildcard, .project (callE "divmod_u8" [vE tx, vE ty]) 1)])) s1 = .ok (res, st') →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
        TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧ (isTakesU32PrimOp (.word .w8 .mod) = false → noTakesU32Args res = true) ∧ (Prim.word .w8 .mod ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
      intro fM fF h0 hfM hfF
      obtain ⟨xb, s2, hb, h0⟩ := tBind_inv_w h0; obtain ⟨_, s3, h3, h0⟩ := tBind_inv_w h0
      obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tx, s4, h4, h0⟩ := tBind_inv_w h0; obtain ⟨rfl, rfl, hle4⟩ := tFreshLocal_inv_w h4 hfF
      obtain ⟨ty, s5, h5, hco⟩ := tBind_inv_w h0; obtain ⟨rfl, rfl, hle5⟩ := tFreshLocal_inv_w h5 hfF
      obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
      refine hCoLeaf (((hle1.trans hle2).trans hle3).trans (hle4.trans hle5)) (fun _ h0 => by cases h0)
        (PeepLeaf_letLocal2_w (hle1.trans hle2).nextLocal (Nat.lt_succ_self _) (Nat.lt_succ_self _)
          (PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1) (PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2)
          (PeepLeaf_matchArms_w (PeepLeaf_var_w _) fun arm harm => ?_)) hco
      simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
      rcases harm with rfl | rfl
      · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_var_w _⟩
      · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm),
          PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact PeepLeaf_var_w _)⟩
    cases b with
    | lit l =>
      cases l with
      | nat k =>
        dsimp only at h; split at h
        · exact hCoLeaf hle1 (fun _ h0 => by cases h0) hpl1 h
        · split at h
          · exact hCoLeaf hle1 (fun _ h0 => by cases h0) (PeepLeaf_seq_w hpl1 (PeepLeaf_lit_w (by decide))) h
          · obtain ⟨_, s2, h2, hco⟩ := tBind_inv_w h
            obtain ⟨rfl, hle2⟩ := tMark_inv_w h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            exact hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0)
              (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact hpl1
                · exact PeepLeaf_lit_w (lt_trans (Nat.mod_lt k (by decide)) (by decide)))) hco
      | str _ => dsimp only at h; exact hDyn8 h (fun _ _ => rfl) (fun _ => rfl)
    | var _ | erased => dsimp only at h; exact hDyn8 h (fun _ _ => rfl) (fun _ => rfl)
  | land | lor | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    exact hArg2Plain (fun e => callE "UInt8::to_field" [e]) h (fun _ h0 => by cases h0) (fun _ h0 => by cases h0) (fun _ h0 => by cases h0)
      (by decide) (by decide) (by decide) (fun _ => by decide)
      (fun he => PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact he)
      (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
  | shiftLeft =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    have hDynS8 : ∀ {fM : (Demand → Demand) → TLowerM Unit} {fF : TLowerM String},
        (do let xb ← TypedLower.tArgE cx vm b .w8
            fM fun d => { d with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true }
            let tk ← fF; let tp ← fF
            coerceE cx .w8 target (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_u8" [xb, litE 8]) <|
              letE tp (callE "pow_56" [litE 2, vE tk]) <|
              .project (callE "divmod_u8" [mulE xa (vE tp), litE 256]) 1)) s1 = .ok (res, st') →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
        TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧ (isTakesU32PrimOp (.word .w8 .shiftLeft) = false → noTakesU32Args res = true) ∧ (Prim.word .w8 .shiftLeft ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
      intro fM fF h0 hfM hfF
      obtain ⟨xb, s2, hb, h0⟩ := tBind_inv_w h0; obtain ⟨_, s3, h3, h0⟩ := tBind_inv_w h0
      obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tk, s4, h4, h0⟩ := tBind_inv_w h0; obtain ⟨rfl, rfl, hle4⟩ := tFreshLocal_inv_w h4 hfF
      obtain ⟨tp, s5, h5, hco⟩ := tBind_inv_w h0; obtain ⟨rfl, rfl, hle5⟩ := tFreshLocal_inv_w h5 hfF
      obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
      have hxbCall : PeepLeaf noW32 st.nextLocal s2.nextLocal (callE "divmod_u8" [xb, litE 8]) :=
        PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2
          · exact PeepLeaf_lit_w (by decide)
      have hpowCall : PeepLeaf noW32 st.nextLocal s2.nextLocal (callE "pow_56" [litE 2, vE (localName s2.nextLocal)]) :=
        PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_lit_w (by decide)
          · exact PeepLeaf_var_w _
      have hInner : PeepLeaf noW32 st.nextLocal s2.nextLocal
          (callE "divmod_u8" [mulE xa (vE (localName (s2.nextLocal + 1))), litE 256]) :=
        PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_binary_w .mul (PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1) (PeepLeaf_var_w _)
          · exact PeepLeaf_lit_w (by decide)
      dsimp only at hco
      refine hCoLeaf (((hle1.trans hle2).trans hle3).trans (hle4.trans hle5)) (fun _ h0 => by cases h0) ?_ hco
      exact ⟨by simp [letE, Peephole.isSimpleExpr, Peephole.isSimplePat, Peephole.isSimplePatList, hxbCall.simple, hpowCall.simple, hInner.simple],
        by simp [letE, Peephole.literalsBounded, hxbCall.lits, hpowCall.lits, hInner.lits],
        by simp [letE, Peephole.allLitsLt, hxbCall.lits56, hpowCall.lits56, hInner.lits56],
        fun bd hbd => by
          dsimp only at hbd
          have hle12 := (hle1.trans hle2).nextLocal
          have hnot1 : localName s2.nextLocal ∉ bd := hbd s2.nextLocal hle12 (by omega)
          have hnot2 : localName (s2.nextLocal + 1) ∉ bd := hbd (s2.nextLocal + 1) (by omega) (by omega)
          have hne12 : localName (s2.nextLocal + 1) ≠ localName s2.nextLocal := fun heq => by have := localName_inj heq; omega
          have h1' := hxbCall.noShadow bd (fun j hj1 hj2 => hbd j hj1 (by omega))
          have h2' := hpowCall.noShadow (localName s2.nextLocal :: bd) fun j hj1 hj2 hm => by
            rcases List.mem_cons.mp hm with heq | hm'
            · have := localName_inj heq; omega
            · exact hbd j hj1 (by omega) hm'
          have h3' := hInner.noShadow (localName (s2.nextLocal + 1) :: localName s2.nextLocal :: bd) fun j hj1 hj2 hm => by
            rcases List.mem_cons.mp hm with heq | hm1
            · have := localName_inj heq; omega
            · rcases List.mem_cons.mp hm1 with heq | hm2
              · have := localName_inj heq; omega
              · exact hbd j hj1 (by omega) hm2
          simp [letE, Peephole.noLetShadow, Peephole.patBoundNames, Peephole.patBoundNamesList, hnot1, hnot2, hne12, h1', h2', h3'],
        by simp [letE, noPolyCalls, hxbCall.noPoly, hpowCall.noPoly, hInner.noPoly],
        by simp [letE, noUserCalls, hxbCall.noUser, hpowCall.noUser, hInner.noUser],
        by simp [letE, noTakesU32Args, hxbCall.noTakes, hpowCall.noTakes, hInner.noTakes],
        fun ht => by simp [letE, isCleanNoU32, isSimplePat, isSimplePatList, hxbCall.clean ht, hpowCall.clean ht, hInner.clean ht]⟩
    cases b with
    | lit l =>
      cases l with
      | nat k =>
        dsimp only at h; split at h
        · split at h
          · exact hCoLeaf hle1 (fun _ h0 => by cases h0) hpl1 h
          · obtain ⟨_, s2, h2, hco⟩ := tBind_inv_w h
            obtain ⟨rfl, hle2⟩ := tMark_inv_w h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            have h2p : 2 ^ (k % 8) < natLimit := by have : k % 8 < 8 := Nat.mod_lt k (by decide); have : 2 ^ (k % 8) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega); unfold natLimit; omega
            refine hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0)
              (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => ?_)) hco
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact PeepLeaf_binary_w .mul hpl1 (PeepLeaf_lit_w h2p)
            · exact PeepLeaf_lit_w (by decide)
        · exact hDynS8 h (fun _ _ => rfl) (fun _ => rfl)
      | str _ => dsimp only at h; exact hDynS8 h (fun _ _ => rfl) (fun _ => rfl)
    | var _ | erased => dsimp only at h; exact hDynS8 h (fun _ _ => rfl) (fun _ => rfl)
  | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    have hDynS8 : ∀ {fM : (Demand → Demand) → TLowerM Unit} {fF : TLowerM String},
        (do let xb ← TypedLower.tArgE cx vm b .w8
            fM fun d => { d with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true }
            let tk ← fF; let tp ← fF
            coerceE cx .w8 target (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_u8" [xb, litE 8]) <|
              letE tp (callE "pow_56" [litE 2, vE tk]) <|
              .project (callE "divmod_u8" [xa, vE tp]) 0)) s1 = .ok (res, st') →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
        TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧ (isTakesU32PrimOp (.word .w8 .shiftRight) = false → noTakesU32Args res = true) ∧ (Prim.word .w8 .shiftRight ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
      intro fM fF h0 hfM hfF
      obtain ⟨xb, s2, hb, h0⟩ := tBind_inv_w h0; obtain ⟨_, s3, h3, h0⟩ := tBind_inv_w h0
      obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tk, s4, h4, h0⟩ := tBind_inv_w h0; obtain ⟨rfl, rfl, hle4⟩ := tFreshLocal_inv_w h4 hfF
      obtain ⟨tp, s5, h5, hco⟩ := tBind_inv_w h0; obtain ⟨rfl, rfl, hle5⟩ := tFreshLocal_inv_w h5 hfF
      obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
      have hxbCall : PeepLeaf noW32 st.nextLocal s2.nextLocal (callE "divmod_u8" [xb, litE 8]) :=
        PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2
          · exact PeepLeaf_lit_w (by decide)
      have hpowCall : PeepLeaf noW32 st.nextLocal s2.nextLocal (callE "pow_56" [litE 2, vE (localName s2.nextLocal)]) :=
        PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_lit_w (by decide)
          · exact PeepLeaf_var_w _
      have hInner : PeepLeaf noW32 st.nextLocal s2.nextLocal
          (callE "divmod_u8" [xa, vE (localName (s2.nextLocal + 1))]) :=
        PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
          · exact PeepLeaf_var_w _
      dsimp only at hco
      refine hCoLeaf (((hle1.trans hle2).trans hle3).trans (hle4.trans hle5)) (fun _ h0 => by cases h0) ?_ hco
      exact ⟨by simp [letE, Peephole.isSimpleExpr, Peephole.isSimplePat, Peephole.isSimplePatList, hxbCall.simple, hpowCall.simple, hInner.simple],
        by simp [letE, Peephole.literalsBounded, hxbCall.lits, hpowCall.lits, hInner.lits],
        by simp [letE, Peephole.allLitsLt, hxbCall.lits56, hpowCall.lits56, hInner.lits56],
        fun bd hbd => by
          dsimp only at hbd
          have hle12 := (hle1.trans hle2).nextLocal
          have hnot1 : localName s2.nextLocal ∉ bd := hbd s2.nextLocal hle12 (by omega)
          have hnot2 : localName (s2.nextLocal + 1) ∉ bd := hbd (s2.nextLocal + 1) (by omega) (by omega)
          have hne12 : localName (s2.nextLocal + 1) ≠ localName s2.nextLocal := fun heq => by have := localName_inj heq; omega
          have h1' := hxbCall.noShadow bd (fun j hj1 hj2 => hbd j hj1 (by omega))
          have h2' := hpowCall.noShadow (localName s2.nextLocal :: bd) fun j hj1 hj2 hm => by
            rcases List.mem_cons.mp hm with heq | hm'
            · have := localName_inj heq; omega
            · exact hbd j hj1 (by omega) hm'
          have h3' := hInner.noShadow (localName (s2.nextLocal + 1) :: localName s2.nextLocal :: bd) fun j hj1 hj2 hm => by
            rcases List.mem_cons.mp hm with heq | hm1
            · have := localName_inj heq; omega
            · rcases List.mem_cons.mp hm1 with heq | hm2
              · have := localName_inj heq; omega
              · exact hbd j hj1 (by omega) hm2
          simp [letE, Peephole.noLetShadow, Peephole.patBoundNames, Peephole.patBoundNamesList, hnot1, hnot2, hne12, h1', h2', h3'],
        by simp [letE, noPolyCalls, hxbCall.noPoly, hpowCall.noPoly, hInner.noPoly],
        by simp [letE, noUserCalls, hxbCall.noUser, hpowCall.noUser, hInner.noUser],
        by simp [letE, noTakesU32Args, hxbCall.noTakes, hpowCall.noTakes, hInner.noTakes],
        fun ht => by simp [letE, isCleanNoU32, isSimplePat, isSimplePatList, hxbCall.clean ht, hpowCall.clean ht, hInner.clean ht]⟩
    cases b with
    | lit l =>
      cases l with
      | nat k =>
        dsimp only at h; split at h
        · split at h
          · exact hCoLeaf hle1 (fun _ h0 => by cases h0) hpl1 h
          · obtain ⟨_, s2, h2, hco⟩ := tBind_inv_w h
            obtain ⟨rfl, hle2⟩ := tMark_inv_w h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            have h2p : 2 ^ (k % 8) < natLimit := by have : k % 8 < 8 := Nat.mod_lt k (by decide); have : 2 ^ (k % 8) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega); unfold natLimit; omega
            refine hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0)
              (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => ?_)) hco
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hpl1
            · exact PeepLeaf_lit_w h2p
        · exact hDynS8 h (fun _ _ => rfl) (fun _ => rfl)
      | str _ => dsimp only at h; exact hDynS8 h (fun _ _ => rfl) (fun _ => rfl)
    | var _ | erased => dsimp only at h; exact hDynS8 h (fun _ _ => rfl) (fun _ => rfl)
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, hco⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    exact hCoLeaf hle1 (fun _ h0 => by cases h0) (PeepLeaf_binary_w .sub (PeepLeaf_lit_w (by decide)) hpl1) hco
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨tmp, s2, hf, hco⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w hf (fun _ => rfl)
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    refine hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0)
      (PeepLeaf_letLocal_w hle1.nextLocal (Nat.lt_succ_self _) (PeepLeaf_mono_w (le_refl _) (Nat.le_succ _) hpl1)
        (PeepLeaf_matchArms_w (PeepLeaf_var_w _) fun arm harm => ?_)) hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
    rcases harm with rfl | rfl
    · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_lit_w (by decide)⟩
    · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_binary_w .sub (PeepLeaf_lit_w (by decide)) (PeepLeaf_var_w _)⟩
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    cases w' with
    | w8 | w16 => exact hCoLeaf hle1 (fun _ h0 => by cases h0) hpl1 h
    | w32 =>
      have hnw32 : noW32 = true → Rep.w32 ≠ .w32 := fun ht => absurd rfl (hnwOp ht .w8 (.convert .w32) rfl).2
      obtain ⟨xb, s2, h1, h2⟩ := tBind_inv_w h
      obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal (fun _ h0 => by cases h0) hnw32 hpl1 h1
      exact hCoLeaf (hle1.trans hle2) hnw32 hpl2 h2
    | w64 =>
      obtain ⟨xb, s2, h1, h2⟩ := tBind_inv_w h
      obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal (fun _ h0 => by cases h0) (fun _ h0 => by cases h0) hpl1 h1
      exact hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0) hpl2 h2
  | _ => exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))



private theorem peepInv_tPrimE_w16_w {cx : TCx} {noW32 : Bool} {vm : TVarMap}
    {wop : IxCC.Src.WordOp} {as : List Arg} {target : Rep} {st st' : TState} {res : Lower.Expr}
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .w32)
    (hnwT : noW32 = true → target ≠ .w32)
    (hnwOp : noW32 = true → ∀ w wop', Prim.word .w16 wop = .word w wop' → w ≠ .w32 ∧ wop'.resultWidth w ≠ .w32)
    (h : TypedLower.tPrimE cx vm (.word .w16 wop) as target st = .ok (res, st')) :
    TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
    (isTakesU32PrimOp (.word .w16 wop) = false → noTakesU32Args res = true) ∧
    (Prim.word .w16 wop ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
  let op : Prim := .word .w16 wop
  have hFromLeaf : ∀ {s1 : TState}, TStateLe st s1 → PeepLeaf noW32 st.nextLocal s1.nextLocal res → s1 = st' →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle hpl hs => by
    subst hs; exact ⟨hle, PeepLeaf_toPeepInv_w hpl, fun _ => hpl.noTakes, fun _ => hpl.lits56⟩
  have hCoLeaf : ∀ {fromR : Rep} {e0 : Lower.Expr} {s1 : TState},
      TStateLe st s1 → (noW32 = true → fromR ≠ .w32) → PeepLeaf noW32 st.nextLocal s1.nextLocal e0 →
      coerceE cx fromR target e0 s1 = .ok (res, st') →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle1 hnwF hpl1 hco => by
    obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwF hnwT hpl1 hco
    exact hFromLeaf (hle1.trans hle2) hpl2 rfl
  have hCoInv : ∀ {fromR : Rep} {e0 : Lower.Expr} {s1 : TState},
      TStateLe st s1 → (noW32 = true → fromR ≠ .w32) → PeepInv noW32 st.nextLocal s1.nextLocal e0 →
      (target = .w32 → fromR.isFieldNat = true → Peephole.allLitsLt natLimit e0 = true) →
      (isTakesU32PrimOp op = false → noTakesU32Args e0 = true) →
      (op ≠ .natAdd → Peephole.allLitsLt natLimit e0 = true) →
      coerceE cx fromR target e0 s1 = .ok (res, st') →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle1 hnwF hpi1 hl56 hnt1 hne1 hco => by
    obtain ⟨hle2, hpi2, hl56', _, hnt2⟩ := coerceE_peep_core_w hle1.nextLocal hnwF hnwT hpi1 hl56 hco
    exact ⟨hle1.trans hle2, hpi2, fun ho => hnt2 (hnt1 ho), fun hne => hl56' (hne1 hne)⟩
  have hArg2Plain : ∀ {r1 r2 outR : Rep} {a b : Arg} {nm : String}
      {fM : (Demand → Demand) → TLowerM Unit} {u : Demand → Demand}
      (fWrap : Lower.Expr → Lower.Expr)
      (h0 : (do let xa ← TypedLower.tArgE cx vm a r1; let xb ← TypedLower.tArgE cx vm b r2
                fM u; coerceE cx outR target (fWrap (callE nm [xa, xb]))) st = .ok (res, st'))
      (hnw1 : noW32 = true → r1 ≠ .w32) (hnw2 : noW32 = true → r2 ≠ .w32) (hnwO : noW32 = true → outR ≠ .w32)
      (hnt : Peephole.takesU32Args nm = false) (hnu : isUserOrJpName (qualifyName nm) = false)
      (hnf : nm ≠ "UInt32::from_field") (hcl : noW32 = true → isPeepholeU32Name nm = false)
      (hWrap : ∀ {lo hi e}, PeepLeaf noW32 lo hi e → PeepLeaf noW32 lo hi (fWrap e))
      (hu : ∀ d, DemandLe d (u d)) (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand })),
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
    intro r1 r2 outR a b nm fM u fWrap h0 hnw1 hnw2 hnwO hnt hnu hnf hcl hWrap hu hfM
    obtain ⟨xa, s1, ha, h0⟩ := tBind_inv_w h0
    obtain ⟨xb, s2, hb, h0⟩ := tBind_inv_w h0
    obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h0
    obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 hfM hu
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm hnw1 ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm hnw2 hb
    have hleP := (hle1.trans hle2).trans hle3
    refine hCoLeaf hleP hnwO (hWrap (PeepLeaf_callPlain_w hnt hnu hnf hcl fun x hx => ?_)) hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact PeepLeaf_mono_w (le_refl _) (hle2.trans hle3).nextLocal hpl1
    · exact PeepLeaf_mono_w hle1.nextLocal hle3.nextLocal hpl2
  unfold TypedLower.tPrimE at h
  cases wop with
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    have hNL : ∀ {fM : (Demand → Demand) → TLowerM Unit},
        (do let xa ← TypedLower.tArgE cx vm a (.nat natLimit)
            fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true }
            coerceE cx .w16 target (.project (callE "divmod_56" [xa, litE 65536]) 1)) st = .ok (res, st') →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧ (isTakesU32PrimOp (.word .w16 .ofNat) = false → noTakesU32Args res = true) ∧ (Prim.word .w16 .ofNat ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
      intro fM h0 hfM
      obtain ⟨xa, s1, ha, h0⟩ := tBind_inv_w h0; obtain ⟨_, s2, h2, hco⟩ := tBind_inv_w h0
      obtain ⟨rfl, hle2⟩ := tMark_inv_w h2 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
      exact hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0)
        (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hpl1
          · exact PeepLeaf_lit_w (by decide))) hco
    cases a with
    | lit l =>
      cases l with
      | nat n => exact hCoLeaf (TStateLe.refl _) (fun _ h0 => by cases h0) (PeepLeaf_lit_w (lt_trans (Nat.mod_lt n (by decide)) (by decide))) h
      | str _ => exact hNL h (fun _ _ => rfl)
    | var _ | erased => exact hNL h (fun _ _ => rfl)
  | toNat =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, hco⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    exact hCoLeaf hle1 (fun _ h0 => by cases h0) hpl1 hco
  | add | sub | mul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, h⟩ := tBind_inv_w h
    obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h
    obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
    have h1' := PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
    have h2' := PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2
    refine hCoLeaf ((hle1.trans hle2).trans hle3) (fun _ h0 => by cases h0)
      (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => ?_)) hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · first | exact PeepLeaf_binary_w .add h1' h2' | exact PeepLeaf_binary_w .mul h1' h2' | exact PeepLeaf_binary_w .sub (PeepLeaf_binary_w .add h1' (PeepLeaf_lit_w (by decide))) h2'
    · exact PeepLeaf_lit_w (by decide)
  | div | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, h⟩ := tBind_inv_w h
    obtain ⟨_, s3, h3, h⟩ := tBind_inv_w h
    obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨tx, s4, h4, h⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle4⟩ := tFreshLocal_inv_w h4 (fun _ => rfl)
    obtain ⟨ty, s5, h5, hco⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle5⟩ := tFreshLocal_inv_w h5 (fun _ => rfl)
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
    refine hCoLeaf (((hle1.trans hle2).trans hle3).trans (hle4.trans hle5)) (fun _ h0 => by cases h0)
      (PeepLeaf_letLocal2_w (hle1.trans hle2).nextLocal (Nat.lt_succ_self _) (Nat.lt_succ_self _)
        (PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1) (PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2)
        (PeepLeaf_matchArms_w (PeepLeaf_var_w _) fun arm harm => ?_)) hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
    rcases harm with rfl | rfl
    · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), by first | exact PeepLeaf_var_w _ | exact PeepLeaf_lit_w (by decide)⟩
    · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm),
        PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact PeepLeaf_var_w _)⟩
  | land | lor | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, h⟩ := tBind_inv_w h
    obtain ⟨_, s3, h3, h⟩ := tBind_inv_w h
    obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨k1, s4, h4, h⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle4⟩ := tFreshLocal_inv_w h4 (fun _ => rfl)
    obtain ⟨k2, s5, h5, h⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle5⟩ := tFreshLocal_inv_w h5 (fun _ => rfl)
    obtain ⟨k3, s6, h6, h⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle6⟩ := tFreshLocal_inv_w h6 (fun _ => rfl)
    obtain ⟨k4, s7, h7, hco⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle7⟩ := tFreshLocal_inv_w h7 (fun _ => rfl)
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
    have hdm1 : PeepLeaf noW32 st.nextLocal s2.nextLocal (callE "divmod_u8" [xa, litE 256]) :=
      PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
        · exact PeepLeaf_lit_w (by decide)
    have hdm2 : PeepLeaf noW32 st.nextLocal s2.nextLocal (callE "divmod_u8" [xb, litE 256]) :=
      PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2
        · exact PeepLeaf_lit_w (by decide)
    exact hCoLeaf ((((hle1.trans hle2).trans hle3).trans (hle4.trans hle5)).trans (hle6.trans hle7)) (fun _ h0 => by cases h0)
      (PeepLeaf_letTupleLocal2_pair_w (hle1.trans hle2).nextLocal (Nat.lt_succ_self _) (Nat.lt_succ_self _)
        (Nat.lt_succ_self _) (Nat.lt_succ_self _) hdm1 hdm2
        (PeepLeaf_binary_w .add
          (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx
            exact PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun y hy => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> exact PeepLeaf_var_w _)
          (PeepLeaf_binary_w .mul (PeepLeaf_lit_w (by decide))
            (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
              simp only [List.mem_singleton] at hx; subst hx
              exact PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun y hy => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> exact PeepLeaf_var_w _)))) hco
  | shiftLeft =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    have hDynS16 : ∀ {fM : (Demand → Demand) → TLowerM Unit} {fF : TLowerM String},
        (do let xb ← TypedLower.tArgE cx vm b .w16
            fM fun d => { d with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true }
            let tk ← fF; let tp ← fF
            coerceE cx .w16 target (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_56" [xb, litE 16]) <|
              letE tp (callE "pow_56" [litE 2, vE tk]) <|
              .project (callE "divmod_56" [mulE xa (vE tp), litE 65536]) 1)) s1 = .ok (res, st') →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
        TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧ (isTakesU32PrimOp (.word .w16 .shiftLeft) = false → noTakesU32Args res = true) ∧ (Prim.word .w16 .shiftLeft ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
      intro fM fF h0 hfM hfF
      obtain ⟨xb, s2, hb, h0⟩ := tBind_inv_w h0; obtain ⟨_, s3, h3, h0⟩ := tBind_inv_w h0
      obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tk, s4, h4, h0⟩ := tBind_inv_w h0; obtain ⟨rfl, rfl, hle4⟩ := tFreshLocal_inv_w h4 hfF
      obtain ⟨tp, s5, h5, hco⟩ := tBind_inv_w h0; obtain ⟨rfl, rfl, hle5⟩ := tFreshLocal_inv_w h5 hfF
      obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
      have hxbCall : PeepLeaf noW32 st.nextLocal s2.nextLocal (callE "divmod_56" [xb, litE 16]) :=
        PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2
          · exact PeepLeaf_lit_w (by decide)
      have hpowCall : PeepLeaf noW32 st.nextLocal s2.nextLocal (callE "pow_56" [litE 2, vE (localName s2.nextLocal)]) :=
        PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_lit_w (by decide)
          · exact PeepLeaf_var_w _
      have hInner : PeepLeaf noW32 st.nextLocal s2.nextLocal
          (callE "divmod_56" [mulE xa (vE (localName (s2.nextLocal + 1))), litE 65536]) :=
        PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_binary_w .mul (PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1) (PeepLeaf_var_w _)
          · exact PeepLeaf_lit_w (by decide)
      dsimp only at hco
      refine hCoLeaf (((hle1.trans hle2).trans hle3).trans (hle4.trans hle5)) (fun _ h0 => by cases h0) ?_ hco
      exact ⟨by simp [letE, Peephole.isSimpleExpr, Peephole.isSimplePat, Peephole.isSimplePatList, hxbCall.simple, hpowCall.simple, hInner.simple],
        by simp [letE, Peephole.literalsBounded, hxbCall.lits, hpowCall.lits, hInner.lits],
        by simp [letE, Peephole.allLitsLt, hxbCall.lits56, hpowCall.lits56, hInner.lits56],
        fun bd hbd => by
          dsimp only at hbd
          have hle12 := (hle1.trans hle2).nextLocal
          have hnot1 : localName s2.nextLocal ∉ bd := hbd s2.nextLocal hle12 (by omega)
          have hnot2 : localName (s2.nextLocal + 1) ∉ bd := hbd (s2.nextLocal + 1) (by omega) (by omega)
          have hne12 : localName (s2.nextLocal + 1) ≠ localName s2.nextLocal := fun heq => by have := localName_inj heq; omega
          have h1' := hxbCall.noShadow bd (fun j hj1 hj2 => hbd j hj1 (by omega))
          have h2' := hpowCall.noShadow (localName s2.nextLocal :: bd) fun j hj1 hj2 hm => by
            rcases List.mem_cons.mp hm with heq | hm'
            · have := localName_inj heq; omega
            · exact hbd j hj1 (by omega) hm'
          have h3' := hInner.noShadow (localName (s2.nextLocal + 1) :: localName s2.nextLocal :: bd) fun j hj1 hj2 hm => by
            rcases List.mem_cons.mp hm with heq | hm1
            · have := localName_inj heq; omega
            · rcases List.mem_cons.mp hm1 with heq | hm2
              · have := localName_inj heq; omega
              · exact hbd j hj1 (by omega) hm2
          simp [letE, Peephole.noLetShadow, Peephole.patBoundNames, Peephole.patBoundNamesList, hnot1, hnot2, hne12, h1', h2', h3'],
        by simp [letE, noPolyCalls, hxbCall.noPoly, hpowCall.noPoly, hInner.noPoly],
        by simp [letE, noUserCalls, hxbCall.noUser, hpowCall.noUser, hInner.noUser],
        by simp [letE, noTakesU32Args, hxbCall.noTakes, hpowCall.noTakes, hInner.noTakes],
        fun ht => by simp [letE, isCleanNoU32, isSimplePat, isSimplePatList, hxbCall.clean ht, hpowCall.clean ht, hInner.clean ht]⟩
    cases b with
    | lit l =>
      cases l with
      | nat k =>
        dsimp only at h; split at h
        · split at h
          · exact hCoLeaf hle1 (fun _ h0 => by cases h0) hpl1 h
          · obtain ⟨_, s2, h2, hco⟩ := tBind_inv_w h
            obtain ⟨rfl, hle2⟩ := tMark_inv_w h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            have h2p : 2 ^ (k % 16) < natLimit := by have : k % 16 < 16 := Nat.mod_lt k (by decide); have : 2 ^ (k % 16) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega); unfold natLimit; omega
            refine hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0)
              (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => ?_)) hco
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact PeepLeaf_binary_w .mul hpl1 (PeepLeaf_lit_w h2p)
            · exact PeepLeaf_lit_w (by decide)
        · exact hDynS16 h (fun _ _ => rfl) (fun _ => rfl)
      | str _ => dsimp only at h; exact hDynS16 h (fun _ _ => rfl) (fun _ => rfl)
    | var _ | erased => dsimp only at h; exact hDynS16 h (fun _ _ => rfl) (fun _ => rfl)
  | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    have hDynS16 : ∀ {fM : (Demand → Demand) → TLowerM Unit} {fF : TLowerM String},
        (do let xb ← TypedLower.tArgE cx vm b .w16
            fM fun d => { d with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true }
            let tk ← fF; let tp ← fF
            coerceE cx .w16 target (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_56" [xb, litE 16]) <|
              letE tp (callE "pow_56" [litE 2, vE tk]) <|
              .project (callE "divmod_56" [xa, vE tp]) 0)) s1 = .ok (res, st') →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
        TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧ (isTakesU32PrimOp (.word .w16 .shiftRight) = false → noTakesU32Args res = true) ∧ (Prim.word .w16 .shiftRight ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
      intro fM fF h0 hfM hfF
      obtain ⟨xb, s2, hb, h0⟩ := tBind_inv_w h0; obtain ⟨_, s3, h3, h0⟩ := tBind_inv_w h0
      obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tk, s4, h4, h0⟩ := tBind_inv_w h0; obtain ⟨rfl, rfl, hle4⟩ := tFreshLocal_inv_w h4 hfF
      obtain ⟨tp, s5, h5, hco⟩ := tBind_inv_w h0; obtain ⟨rfl, rfl, hle5⟩ := tFreshLocal_inv_w h5 hfF
      obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
      have hxbCall : PeepLeaf noW32 st.nextLocal s2.nextLocal (callE "divmod_56" [xb, litE 16]) :=
        PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2
          · exact PeepLeaf_lit_w (by decide)
      have hpowCall : PeepLeaf noW32 st.nextLocal s2.nextLocal (callE "pow_56" [litE 2, vE (localName s2.nextLocal)]) :=
        PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_lit_w (by decide)
          · exact PeepLeaf_var_w _
      have hInner : PeepLeaf noW32 st.nextLocal s2.nextLocal
          (callE "divmod_56" [xa, vE (localName (s2.nextLocal + 1))]) :=
        PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
          · exact PeepLeaf_var_w _
      dsimp only at hco
      refine hCoLeaf (((hle1.trans hle2).trans hle3).trans (hle4.trans hle5)) (fun _ h0 => by cases h0) ?_ hco
      exact ⟨by simp [letE, Peephole.isSimpleExpr, Peephole.isSimplePat, Peephole.isSimplePatList, hxbCall.simple, hpowCall.simple, hInner.simple],
        by simp [letE, Peephole.literalsBounded, hxbCall.lits, hpowCall.lits, hInner.lits],
        by simp [letE, Peephole.allLitsLt, hxbCall.lits56, hpowCall.lits56, hInner.lits56],
        fun bd hbd => by
          dsimp only at hbd
          have hle12 := (hle1.trans hle2).nextLocal
          have hnot1 : localName s2.nextLocal ∉ bd := hbd s2.nextLocal hle12 (by omega)
          have hnot2 : localName (s2.nextLocal + 1) ∉ bd := hbd (s2.nextLocal + 1) (by omega) (by omega)
          have hne12 : localName (s2.nextLocal + 1) ≠ localName s2.nextLocal := fun heq => by have := localName_inj heq; omega
          have h1' := hxbCall.noShadow bd (fun j hj1 hj2 => hbd j hj1 (by omega))
          have h2' := hpowCall.noShadow (localName s2.nextLocal :: bd) fun j hj1 hj2 hm => by
            rcases List.mem_cons.mp hm with heq | hm'
            · have := localName_inj heq; omega
            · exact hbd j hj1 (by omega) hm'
          have h3' := hInner.noShadow (localName (s2.nextLocal + 1) :: localName s2.nextLocal :: bd) fun j hj1 hj2 hm => by
            rcases List.mem_cons.mp hm with heq | hm1
            · have := localName_inj heq; omega
            · rcases List.mem_cons.mp hm1 with heq | hm2
              · have := localName_inj heq; omega
              · exact hbd j hj1 (by omega) hm2
          simp [letE, Peephole.noLetShadow, Peephole.patBoundNames, Peephole.patBoundNamesList, hnot1, hnot2, hne12, h1', h2', h3'],
        by simp [letE, noPolyCalls, hxbCall.noPoly, hpowCall.noPoly, hInner.noPoly],
        by simp [letE, noUserCalls, hxbCall.noUser, hpowCall.noUser, hInner.noUser],
        by simp [letE, noTakesU32Args, hxbCall.noTakes, hpowCall.noTakes, hInner.noTakes],
        fun ht => by simp [letE, isCleanNoU32, isSimplePat, isSimplePatList, hxbCall.clean ht, hpowCall.clean ht, hInner.clean ht]⟩
    cases b with
    | lit l =>
      cases l with
      | nat k =>
        dsimp only at h; split at h
        · split at h
          · exact hCoLeaf hle1 (fun _ h0 => by cases h0) hpl1 h
          · obtain ⟨_, s2, h2, hco⟩ := tBind_inv_w h
            obtain ⟨rfl, hle2⟩ := tMark_inv_w h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            have h2p : 2 ^ (k % 16) < natLimit := by have : k % 16 < 16 := Nat.mod_lt k (by decide); have : 2 ^ (k % 16) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega); unfold natLimit; omega
            refine hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0)
              (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => ?_)) hco
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hpl1
            · exact PeepLeaf_lit_w h2p
        · exact hDynS16 h (fun _ _ => rfl) (fun _ => rfl)
      | str _ => dsimp only at h; exact hDynS16 h (fun _ _ => rfl) (fun _ => rfl)
    | var _ | erased => dsimp only at h; exact hDynS16 h (fun _ _ => rfl) (fun _ => rfl)
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, hco⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    exact hCoLeaf hle1 (fun _ h0 => by cases h0) (PeepLeaf_binary_w .sub (PeepLeaf_lit_w (by decide)) hpl1) hco
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨tmp, s2, hf, hco⟩ := tBind_inv_w h; obtain ⟨rfl, rfl, hle2⟩ := tFreshLocal_inv_w hf (fun _ => rfl)
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    refine hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0)
      (PeepLeaf_letLocal_w hle1.nextLocal (Nat.lt_succ_self _) (PeepLeaf_mono_w (le_refl _) (Nat.le_succ _) hpl1)
        (PeepLeaf_matchArms_w (PeepLeaf_var_w _) fun arm harm => ?_)) hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
    rcases harm with rfl | rfl
    · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_lit_w (by decide)⟩
    · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_binary_w .sub (PeepLeaf_lit_w (by decide)) (PeepLeaf_var_w _)⟩
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩
    all_goals try (dsimp only at h; exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl)))
    dsimp only at h; obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
    cases w' with
    | w8 =>
      obtain ⟨_, s2, h2, hco⟩ := tBind_inv_w h
      obtain ⟨rfl, hle2⟩ := tMark_inv_w h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      exact hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0)
        (PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hpl1
          · exact PeepLeaf_lit_w (by decide))) hco
    | w16 => exact hCoLeaf hle1 (fun _ h0 => by cases h0) hpl1 h
    | w32 =>
      have hnw32 : noW32 = true → Rep.w32 ≠ .w32 := fun ht => absurd rfl (hnwOp ht .w16 (.convert .w32) rfl).2
      obtain ⟨xb, s2, h1, h2⟩ := tBind_inv_w h
      obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal (fun _ h0 => by cases h0) hnw32 hpl1 h1
      exact hCoLeaf (hle1.trans hle2) hnw32 hpl2 h2
    | w64 =>
      obtain ⟨xb, s2, h1, h2⟩ := tBind_inv_w h
      obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal (fun _ h0 => by cases h0) (fun _ h0 => by cases h0) hpl1 h1
      exact hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0) hpl2 h2
  | _ => exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))


private theorem peepInv_tPrimE_w {cx : TCx} {noW32 : Bool} {fsh : FunShapes} {vm : TVarMap}
    {op : Prim} {as : List Arg} {target : Rep} {st st' : TState} {res : Lower.Expr}
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .w32)
    (hnwT : noW32 = true → target ≠ .w32)
    (hnwOp : noW32 = true → ∀ w wop, op = .word w wop → w ≠ .w32 ∧ wop.resultWidth w ≠ .w32)
    (hNatAdd : op = .natAdd → target = .w32 →
      ∀ a b, as = [a, b] →
        (∀ x nm rx, a = .var x → vm.lookup x = some (nm, rx) → rx = cx.rep (fsh.var x)) ∧
        (∀ x nm rx, b = .var x → vm.lookup x = some (nm, rx) → rx = cx.rep (fsh.var x)) ∧
        ∃ σT τ, RhsOk cx.P cx.cert fsh (.prim .natAdd [a, b]) τ ∧ τ.le σT = true ∧ cx.rep σT = .w32)
    (h : TypedLower.tPrimE cx vm op as target st = .ok (res, st')) :
    TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
    (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
    (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
  have hFromLeaf : ∀ {s1 : TState}, TStateLe st s1 → PeepLeaf noW32 st.nextLocal s1.nextLocal res → s1 = st' →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle hpl hs => by
    subst hs; exact ⟨hle, PeepLeaf_toPeepInv_w hpl, fun _ => hpl.noTakes, fun _ => hpl.lits56⟩
  have hCoLeaf : ∀ {fromR : Rep} {e0 : Lower.Expr} {s1 : TState},
      TStateLe st s1 → (noW32 = true → fromR ≠ .w32) → PeepLeaf noW32 st.nextLocal s1.nextLocal e0 →
      coerceE cx fromR target e0 s1 = .ok (res, st') →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle1 hnwF hpl1 hco => by
    obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwF hnwT hpl1 hco
    exact hFromLeaf (hle1.trans hle2) hpl2 rfl
  have hCoInv : ∀ {fromR : Rep} {e0 : Lower.Expr} {s1 : TState},
      TStateLe st s1 → (noW32 = true → fromR ≠ .w32) → PeepInv noW32 st.nextLocal s1.nextLocal e0 →
      (target = .w32 → fromR.isFieldNat = true → Peephole.allLitsLt natLimit e0 = true) →
      (isTakesU32PrimOp op = false → noTakesU32Args e0 = true) →
      (op ≠ .natAdd → Peephole.allLitsLt natLimit e0 = true) →
      coerceE cx fromR target e0 s1 = .ok (res, st') →
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := fun hle1 hnwF hpi1 hl56 hnt1 hne1 hco => by
    obtain ⟨hle2, hpi2, hl56', _, hnt2⟩ := coerceE_peep_core_w hle1.nextLocal hnwF hnwT hpi1 hl56 hco
    exact ⟨hle1.trans hle2, hpi2, fun ho => hnt2 (hnt1 ho), fun hne => hl56' (hne1 hne)⟩
  have hArg2Plain : ∀ {r1 r2 outR : Rep} {a b : Arg} {nm : String}
      {fM : (Demand → Demand) → TLowerM Unit} {u : Demand → Demand}
      (fWrap : Lower.Expr → Lower.Expr)
      (h0 : (do let xa ← TypedLower.tArgE cx vm a r1; let xb ← TypedLower.tArgE cx vm b r2
                fM u; coerceE cx outR target (fWrap (callE nm [xa, xb]))) st = .ok (res, st'))
      (hnw1 : noW32 = true → r1 ≠ .w32) (hnw2 : noW32 = true → r2 ≠ .w32) (hnwO : noW32 = true → outR ≠ .w32)
      (hnt : Peephole.takesU32Args nm = false) (hnu : isUserOrJpName (qualifyName nm) = false)
      (hnf : nm ≠ "UInt32::from_field") (hcl : noW32 = true → isPeepholeU32Name nm = false)
      (hWrap : ∀ {lo hi e}, PeepLeaf noW32 lo hi e → PeepLeaf noW32 lo hi (fWrap e))
      (hu : ∀ d, DemandLe d (u d)) (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand })),
      TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧
      (isTakesU32PrimOp op = false → noTakesU32Args res = true) ∧
      (op ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
    intro r1 r2 outR a b nm fM u fWrap h0 hnw1 hnw2 hnwO hnt hnu hnf hcl hWrap hu hfM
    obtain ⟨xa, s1, ha, h0⟩ := tBind_inv_w h0
    obtain ⟨xb, s2, hb, h0⟩ := tBind_inv_w h0
    obtain ⟨_, s3, h3, hco⟩ := tBind_inv_w h0
    obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 hfM hu
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm hnw1 ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm hnw2 hb
    have hleP := (hle1.trans hle2).trans hle3
    refine hCoLeaf hleP hnwO (hWrap (PeepLeaf_callPlain_w hnt hnu hnf hcl fun x hx => ?_)) hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact PeepLeaf_mono_w (le_refl _) (hle2.trans hle3).nextLocal hpl1
    · exact PeepLeaf_mono_w hle1.nextLocal hle3.nextLocal hpl2
  unfold TypedLower.tPrimE at h
  cases op with
  | natPred =>
    rcases as with _ | ⟨a, _ | _⟩
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · dsimp only at h
      obtain ⟨⟨ea, ra⟩, s1, hra, h⟩ := tBind_inv_w h
      obtain ⟨xf, s2, hca, h⟩ := tBind_inv_w h
      obtain ⟨tmp, s3, hf, hco⟩ := tBind_inv_w h
      obtain ⟨hle1, hnwA, hpl1⟩ := peepLeaf_tArgRaw_w hvm hra
      obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwA (fun _ h0 => by cases h0) hpl1 hca
      obtain ⟨rfl, rfl, hle3⟩ := tFreshLocal_inv_w hf (fun _ => rfl)
      have hleP := (hle1.trans hle2).trans hle3
      refine hCoLeaf hleP (fun _ h0 => by cases h0) (PeepLeaf_letLocal_w (hle1.trans hle2).nextLocal (Nat.lt_succ_self _)
        (PeepLeaf_mono_w (le_refl _) (Nat.le_succ _) hpl2) (PeepLeaf_matchArms_w (PeepLeaf_var_w _) fun arm harm => ?_)) hco
      simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
      rcases harm with rfl | rfl
      · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_lit_w (by decide)⟩
      · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_binary_w .sub (PeepLeaf_var_w _) (PeepLeaf_lit_w (by decide))⟩
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
  | natAdd =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · dsimp only at h
      obtain ⟨⟨ea, ra⟩, s1, hra, h⟩ := tBind_inv_w h
      obtain ⟨⟨eb, rb⟩, s2, hrb, h⟩ := tBind_inv_w h
      obtain ⟨xa, s3, hca, h⟩ := tBind_inv_w h
      obtain ⟨xb, s4, hcb, h⟩ := tBind_inv_w h
      obtain ⟨hle1, hnwA, hpl1⟩ := peepLeaf_tArgRaw_w hvm hra
      obtain ⟨hle2, hnwB, hpl2⟩ := peepLeaf_tArgRaw_w hvm hrb
      obtain ⟨hle3, hpl3⟩ := peepLeaf_coerceE_w (hle1.trans hle2).nextLocal hnwA (fun _ h0 => by cases h0)
        (PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1) hca
      obtain ⟨hle4, hpl4⟩ := peepLeaf_coerceE_w (hle2.trans hle3).nextLocal hnwB (fun _ h0 => by cases h0)
        (PeepLeaf_mono_w (le_refl _) hle3.nextLocal hpl2) hcb
      have hleP := ((hle1.trans hle2).trans hle3).trans hle4
      have hSum : PeepLeaf noW32 st.nextLocal s4.nextLocal (addE xa xb) :=
        PeepLeaf_binary_w .add (PeepLeaf_mono_w (le_refl _) hle4.nextLocal hpl3) (PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl4)
      by_cases hfast : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound + rb.fieldBound ≤ natLimit)) = true
      · simp only [hfast, ↓reduceIte] at h; exact hCoLeaf hleP (fun _ h0 => by cases h0) hSum h
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlit0 : (TypedLower.isLitNat 0 a || TypedLower.isLitNat 0 b) = true
        · simp only [hlit0, ↓reduceIte] at h; exact hCoLeaf hleP (fun _ h0 => by cases h0) hSum h
        · simp only [hlit0, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hlit1 : (TypedLower.isLitNat 1 a || TypedLower.isLitNat 1 b) = true
          · simp only [hlit1, ↓reduceIte] at h
            obtain ⟨tmp, s5, hf, hco⟩ := tBind_inv_w h
            obtain ⟨rfl, rfl, hle5⟩ := tFreshLocal_inv_w hf (fun _ => rfl)
            have hNot32 : target ≠ .w32 := fun ht => by
              obtain ⟨hvmA, hvmB, σT, τ, hRhs, hleT, hrepT⟩ := hNatAdd rfl ht a b rfl
              exact hfast (natAdd_target_w32_fastpath_w hvmA hvmB hRhs hleT hrepT hra hrb hlit1)
            have hInv : PeepInv noW32 st.nextLocal (s4.nextLocal + 1)
                (letE (localName s4.nextLocal) (addE xa xb)
                  (seqE (.binary .div (litE 1) (subE (vE (localName s4.nextLocal)) (litE natLimit))) (vE (localName s4.nextLocal)))) :=
              PeepInv_letLocal_w hleP.nextLocal (Nat.lt_succ_self _)
                (PeepLeaf_toPeepInv_w (PeepLeaf_mono_w (le_refl _) (Nat.le_succ _) hSum))
                ⟨by simp [seqE, subE, vE, litE, Peephole.isSimpleExpr, Peephole.isSimplePat],
                 by simp [seqE, subE, vE, litE, Peephole.literalsBounded],
                 fun _ _ => by simp [seqE, subE, vE, litE, Peephole.noLetShadow, Peephole.patBoundNames],
                 by simp [seqE, subE, vE, litE, noPolyCalls],
                 by simp [seqE, subE, vE, litE, peepholeArgsClean],
                 fun _ => by simp [seqE, subE, vE, litE, isCleanNoU32, isSimplePat]⟩
            exact hCoInv (hleP.trans hle5) (fun _ h0 => by cases h0) hInv (fun ht _ => absurd ht hNot32)
              (fun _ => by simp [letE, seqE, subE, vE, litE, noTakesU32Args, hSum.noTakes]) (fun hne => absurd rfl hne) hco
          · simp only [hlit1, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨_, s5, h5, h⟩ := tBind_inv_w h
            obtain ⟨rfl, hle5⟩ := tMark_inv_w h5 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨tmp, s6, hf, hco⟩ := tBind_inv_w h
            obtain ⟨rfl, rfl, hle6⟩ := tFreshLocal_inv_w hf (fun _ => rfl)
            refine hCoLeaf ((hleP.trans hle5).trans hle6) (fun _ h0 => by cases h0)
              (PeepLeaf_letLocal_w hleP.nextLocal (Nat.lt_succ_self _) (PeepLeaf_mono_w (le_refl _) (Nat.le_succ _) hSum)
                (PeepLeaf_seq_w (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide)
                  fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_var_w _) (PeepLeaf_var_w _))) hco
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
  | natSub =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · dsimp only at h
      obtain ⟨⟨ea, ra⟩, s1, hra, h⟩ := tBind_inv_w h
      obtain ⟨xa, s2, hca, h⟩ := tBind_inv_w h
      obtain ⟨hle1, hnwA, hpl1⟩ := peepLeaf_tArgRaw_w hvm hra
      obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwA (fun _ h0 => by cases h0) hpl1 hca
      have hle12 := hle1.trans hle2
      have hSubGen : ∀ {fM : (Demand → Demand) → TLowerM Unit},
          (do let (eb, rb) ← TypedLower.tArgRaw cx vm b; let xb ← coerceE cx rb (.nat natLimit) eb
              fM fun d => { d with needSubBorrow56 := true }
              coerceE cx (.nat ra.fieldBound) target (.project (callE (TypedLower.subBorrowFnName ra rb) [xa, xb]) 0)) s2 = .ok (res, st') →
          (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
          TStateLe st st' ∧ PeepInv noW32 st.nextLocal st'.nextLocal res ∧ (isTakesU32PrimOp .natSub = false → noTakesU32Args res = true) ∧ (Prim.natSub ≠ .natAdd → Peephole.allLitsLt natLimit res = true) := by
        intro fM hf hfM
        obtain ⟨⟨eb, rb⟩, s3, hrb, hf⟩ := tBind_inv_w hf
        obtain ⟨xb, s4, hcb, hf⟩ := tBind_inv_w hf
        obtain ⟨_, s5, h5, hco⟩ := tBind_inv_w hf
        obtain ⟨rfl, hle5⟩ := tMark_inv_w h5 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨hle3, hnwB, hpl3⟩ := peepLeaf_tArgRaw_w hvm hrb
        obtain ⟨hle4, hpl4⟩ := peepLeaf_coerceE_w hle3.nextLocal hnwB (fun _ h0 => by cases h0) hpl3 hcb
        have hsb := subBorrowFnName_plain_w ra rb
        exact hCoLeaf (((hle12.trans hle3).trans hle4).trans hle5) (fun _ h0 => by cases h0)
          (PeepLeaf_project_w _ (PeepLeaf_callPlain_w hsb.1 hsb.2.1 hsb.2.2.1 (fun _ => hsb.2.2.2) fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact PeepLeaf_mono_w (le_refl _) (hle3.trans hle4).nextLocal hpl2
            · exact PeepLeaf_mono_w hle12.nextLocal (le_refl _) hpl4)) hco
      cases b with
      | lit l =>
        cases l with
        | nat k =>
          cases k with
          | zero => exact hCoLeaf hle12 (fun _ h0 => by cases h0) hpl2 h
          | succ k' =>
            dsimp only at h
            by_cases hk4 : k' + 1 ≤ 4
            · simp only [hk4, ↓reduceIte] at h
              obtain ⟨tmp, s3, hf, hco⟩ := tBind_inv_w h
              obtain ⟨rfl, rfl, hle3⟩ := tFreshLocal_inv_w hf (fun _ => rfl)
              exact hCoLeaf (hle12.trans hle3) (fun _ h0 => by cases h0)
                (PeepLeaf_letLocal_w hle12.nextLocal (Nat.lt_succ_self _) (PeepLeaf_mono_w (le_refl _) (Nat.le_succ _) hpl2)
                  (PeepLeaf_constSubMatch_w (PeepLeaf_var_w _) (by unfold natLimit; omega))) hco
            · simp only [hk4, ↓reduceIte] at h; exact hSubGen h (fun _ _ => rfl)
        | str _ => exact hSubGen h (fun _ _ => rfl)
      | var _ | erased => exact hSubGen h (fun _ _ => rfl)
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
  | natMul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · dsimp only at h
      obtain ⟨⟨ea, ra⟩, s1, hra, h⟩ := tBind_inv_w h
      obtain ⟨⟨eb, rb⟩, s2, hrb, h⟩ := tBind_inv_w h
      obtain ⟨xa, s3, hca, h⟩ := tBind_inv_w h
      obtain ⟨xb, s4, hcb, h⟩ := tBind_inv_w h
      obtain ⟨hle1, hnwA, hpl1⟩ := peepLeaf_tArgRaw_w hvm hra
      obtain ⟨hle2, hnwB, hpl2⟩ := peepLeaf_tArgRaw_w hvm hrb
      obtain ⟨hle3, hpl3⟩ := peepLeaf_coerceE_w (hle1.trans hle2).nextLocal hnwA (fun _ h0 => by cases h0) (PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1) hca
      obtain ⟨hle4, hpl4⟩ := peepLeaf_coerceE_w (hle2.trans hle3).nextLocal hnwB (fun _ h0 => by cases h0) (PeepLeaf_mono_w (le_refl _) hle3.nextLocal hpl2) hcb
      have hleP := ((hle1.trans hle2).trans hle3).trans hle4
      split at h
      · exact hCoLeaf hleP (fun _ h0 => by cases h0)
          (PeepLeaf_binary_w .mul (PeepLeaf_mono_w (le_refl _) hle4.nextLocal hpl3) (PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl4)) h
      · obtain ⟨_, s5, h5, hco⟩ := tBind_inv_w h
        obtain ⟨rfl, hle5⟩ := tMark_inv_w h5 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        exact hCoLeaf (hleP.trans hle5) (fun _ h0 => by cases h0)
          (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact PeepLeaf_mono_w (le_refl _) hle4.nextLocal hpl3
            · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl4) hco
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
  | natDiv | natMod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · obtain ⟨hleD, hplD⟩ := peepLeaf_tDivModE_w hvm hnwT h; exact hFromLeaf hleD hplD rfl
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
  | natPow | natGcd | natShl | natShr =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · exact hArg2Plain id h (fun _ h0 => by cases h0) (fun _ h0 => by cases h0) (fun _ h0 => by cases h0)
        (by decide) (by decide) (by decide) (fun _ => by decide) (fun h0 => h0)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
  | natBeq =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · dsimp only at h; split at h
      · obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, h⟩ := tBind_inv_w h
        obtain ⟨_, s3, h3, hw⟩ := tBind_inv_w h
        obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
        obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
        have hc : PeepLeaf noW32 st.nextLocal s2.nextLocal (callE "UInt64::eq" [xa, xb]) :=
          PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
            · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2
        obtain ⟨hleW, hplW⟩ := peepLeaf_wrapBool_w hw hc (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        exact hFromLeaf (((hle1.trans hle2).trans hle3).trans hleW) hplW rfl
      · obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, hw⟩ := tBind_inv_w h
        obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
        obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
        have hc : PeepLeaf noW32 st.nextLocal s2.nextLocal (matchE (subE xa xb) [(.literal 0, litE 1), (.wildcard, litE 0)]) :=
          PeepLeaf_matchArms_w (PeepLeaf_binary_w .sub (PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1) (PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2))
            fun arm harm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
              rcases harm with rfl | rfl <;> exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_lit_w (by decide)⟩
        obtain ⟨hleW, hplW⟩ := peepLeaf_wrapBool_w hw hc (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        exact hFromLeaf ((hle1.trans hle2).trans hleW) hplW rfl
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
  | natBle =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · dsimp only at h; split at h
      · obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, h⟩ := tBind_inv_w h
        obtain ⟨_, s3, h3, hw⟩ := tBind_inv_w h
        obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
        obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
        have hlt : PeepLeaf noW32 st.nextLocal s2.nextLocal (.project (callE "UInt64::sub_with_borrow" [xb, xa]) 1) :=
          PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2
            · exact PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1)
        obtain ⟨hleW, hplW⟩ := peepLeaf_wrapBool_w hw (PeepLeaf_binary_w .sub (PeepLeaf_lit_w (by decide)) hlt) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        exact hFromLeaf (((hle1.trans hle2).trans hle3).trans hleW) hplW rfl
      · cases hb3 : TypedLower.smallLitNat? 3 b with
        | some k =>
          simp only [hb3] at h
          obtain ⟨⟨ea, ra⟩, s1, hra, h⟩ := tBind_inv_w h; obtain ⟨xa, s2, hca, h⟩ := tBind_inv_w h
          obtain ⟨⟨ttE, ffE⟩, s3, hbp, h⟩ := tBind_inv_w h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          obtain ⟨hle1, hnwA, hpl1⟩ := peepLeaf_tArgRaw_w hvm hra
          obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwA (fun _ h0 => by cases h0) hpl1 hca
          obtain ⟨hle3, hnl3, htt, hff⟩ := peepLeaf_boolPairExpr_w hbp
          exact hFromLeaf ((hle1.trans hle2).trans hle3) (PeepLeaf_constCmpExpr_w (by rw [hnl3]; exact hpl2)
            (PeepLeaf_mono_w (hle1.trans hle2).nextLocal (le_refl _) htt) (PeepLeaf_mono_w (hle1.trans hle2).nextLocal (le_refl _) hff) _) rfl
        | none =>
          simp only [hb3] at h
          cases ha3 : TypedLower.smallLitNat? 3 a with
          | some k =>
            simp only [ha3] at h
            obtain ⟨⟨eb, rb⟩, s1, hrb, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hcb, h⟩ := tBind_inv_w h
            obtain ⟨⟨ttE, ffE⟩, s3, hbp, h⟩ := tBind_inv_w h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
            obtain ⟨hle1, hnwB, hpl1⟩ := peepLeaf_tArgRaw_w hvm hrb
            obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwB (fun _ h0 => by cases h0) hpl1 hcb
            obtain ⟨hle3, hnl3, htt, hff⟩ := peepLeaf_boolPairExpr_w hbp
            exact hFromLeaf ((hle1.trans hle2).trans hle3) (PeepLeaf_constCmpExpr_w (by rw [hnl3]; exact hpl2)
              (PeepLeaf_mono_w (hle1.trans hle2).nextLocal (le_refl _) hff) (PeepLeaf_mono_w (hle1.trans hle2).nextLocal (le_refl _) htt) _) rfl
          | none =>
            simp only [ha3] at h
            obtain ⟨⟨ea, ra⟩, s1, hra, h⟩ := tBind_inv_w h; obtain ⟨⟨eb, rb⟩, s2, hrb, h⟩ := tBind_inv_w h
            obtain ⟨xa, s3, hca, h⟩ := tBind_inv_w h; obtain ⟨xb, s4, hcb, h⟩ := tBind_inv_w h
            obtain ⟨_, s5, h5, hw⟩ := tBind_inv_w h
            obtain ⟨rfl, hle5⟩ := tMark_inv_w h5 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨hle1, hnwA, hpl1⟩ := peepLeaf_tArgRaw_w hvm hra
            obtain ⟨hle2, hnwB, hpl2⟩ := peepLeaf_tArgRaw_w hvm hrb
            obtain ⟨hle3, hpl3⟩ := peepLeaf_coerceE_w (hle1.trans hle2).nextLocal hnwA (fun _ h0 => by cases h0) (PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1) hca
            obtain ⟨hle4, hpl4⟩ := peepLeaf_coerceE_w (hle2.trans hle3).nextLocal hnwB (fun _ h0 => by cases h0) (PeepLeaf_mono_w (le_refl _) hle3.nextLocal hpl2) hcb
            have hsb := subBorrowFnName_plain_w ra rb
            have hge : PeepLeaf noW32 st.nextLocal s4.nextLocal (.project (callE (TypedLower.subBorrowFnName ra rb) [xb, xa]) 1) :=
              PeepLeaf_project_w _ (PeepLeaf_callPlain_w hsb.1 hsb.2.1 hsb.2.2.1 (fun _ => hsb.2.2.2) fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl4
                · exact PeepLeaf_mono_w (le_refl _) hle4.nextLocal hpl3)
            obtain ⟨hleW, hplW⟩ := peepLeaf_wrapBool_w hw hge (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            exact hFromLeaf (((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hleW) hplW rfl
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
  | natBlt =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · dsimp only at h; split at h
      · obtain ⟨xa, s1, ha, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hb, h⟩ := tBind_inv_w h
        obtain ⟨_, s3, h3, hw⟩ := tBind_inv_w h
        obtain ⟨rfl, hle3⟩ := tMark_inv_w h3 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) ha
        obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgE_w hvm (fun _ h0 => by cases h0) hb
        have hlt : PeepLeaf noW32 st.nextLocal s2.nextLocal (.project (callE "UInt64::sub_with_borrow" [xa, xb]) 1) :=
          PeepLeaf_project_w _ (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1
            · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl2)
        obtain ⟨hleW, hplW⟩ := peepLeaf_wrapBool_w hw hlt (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        exact hFromLeaf (((hle1.trans hle2).trans hle3).trans hleW) hplW rfl
      · cases hb4 : TypedLower.smallLitNat? 4 b with
        | some k =>
          simp only [hb4] at h
          obtain ⟨⟨ea, ra⟩, s1, hra, h⟩ := tBind_inv_w h; obtain ⟨xa, s2, hca, h⟩ := tBind_inv_w h
          obtain ⟨⟨ttE, ffE⟩, s3, hbp, h⟩ := tBind_inv_w h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          obtain ⟨hle1, hnwA, hpl1⟩ := peepLeaf_tArgRaw_w hvm hra
          obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwA (fun _ h0 => by cases h0) hpl1 hca
          obtain ⟨hle3, hnl3, htt, hff⟩ := peepLeaf_boolPairExpr_w hbp
          exact hFromLeaf ((hle1.trans hle2).trans hle3) (PeepLeaf_constCmpExpr_w (by rw [hnl3]; exact hpl2)
            (PeepLeaf_mono_w (hle1.trans hle2).nextLocal (le_refl _) htt) (PeepLeaf_mono_w (hle1.trans hle2).nextLocal (le_refl _) hff) _) rfl
        | none =>
          simp only [hb4] at h
          cases ha3 : TypedLower.smallLitNat? 3 a with
          | some k =>
            simp only [ha3] at h
            obtain ⟨⟨eb, rb⟩, s1, hrb, h⟩ := tBind_inv_w h; obtain ⟨xb, s2, hcb, h⟩ := tBind_inv_w h
            obtain ⟨⟨ttE, ffE⟩, s3, hbp, h⟩ := tBind_inv_w h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
            obtain ⟨hle1, hnwB, hpl1⟩ := peepLeaf_tArgRaw_w hvm hrb
            obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceE_w hle1.nextLocal hnwB (fun _ h0 => by cases h0) hpl1 hcb
            obtain ⟨hle3, hnl3, htt, hff⟩ := peepLeaf_boolPairExpr_w hbp
            exact hFromLeaf ((hle1.trans hle2).trans hle3) (PeepLeaf_constCmpExpr_w (by rw [hnl3]; exact hpl2)
              (PeepLeaf_mono_w (hle1.trans hle2).nextLocal (le_refl _) hff) (PeepLeaf_mono_w (hle1.trans hle2).nextLocal (le_refl _) htt) _) rfl
          | none =>
            simp only [ha3] at h
            obtain ⟨⟨ea, ra⟩, s1, hra, h⟩ := tBind_inv_w h; obtain ⟨⟨eb, rb⟩, s2, hrb, h⟩ := tBind_inv_w h
            obtain ⟨xa, s3, hca, h⟩ := tBind_inv_w h; obtain ⟨xb, s4, hcb, h⟩ := tBind_inv_w h
            obtain ⟨_, s5, h5, hw⟩ := tBind_inv_w h
            obtain ⟨rfl, hle5⟩ := tMark_inv_w h5 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨hle1, hnwA, hpl1⟩ := peepLeaf_tArgRaw_w hvm hra
            obtain ⟨hle2, hnwB, hpl2⟩ := peepLeaf_tArgRaw_w hvm hrb
            obtain ⟨hle3, hpl3⟩ := peepLeaf_coerceE_w (hle1.trans hle2).nextLocal hnwA (fun _ h0 => by cases h0) (PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1) hca
            obtain ⟨hle4, hpl4⟩ := peepLeaf_coerceE_w (hle2.trans hle3).nextLocal hnwB (fun _ h0 => by cases h0) (PeepLeaf_mono_w (le_refl _) hle3.nextLocal hpl2) hcb
            have hsb := subBorrowFnName_plain_w ra rb
            have hge : PeepLeaf noW32 st.nextLocal s4.nextLocal (.project (callE (TypedLower.subBorrowFnName ra rb) [xa, xb]) 1) :=
              PeepLeaf_project_w _ (PeepLeaf_callPlain_w hsb.1 hsb.2.1 hsb.2.2.1 (fun _ => hsb.2.2.2) fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact PeepLeaf_mono_w (le_refl _) hle4.nextLocal hpl3
                · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl4)
            obtain ⟨hleW, hplW⟩ := peepLeaf_wrapBool_w hw (PeepLeaf_binary_w .sub (PeepLeaf_lit_w (by decide)) hge) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            exact hFromLeaf (((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hleW) hplW rfl
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
  | natLand | natLor | natXor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
    · dsimp only at h
      obtain ⟨⟨ea, ra⟩, s1, hra, h⟩ := tBind_inv_w h; obtain ⟨⟨eb, rb⟩, s2, hrb, h⟩ := tBind_inv_w h
      obtain ⟨xa, s3, hca, h⟩ := tBind_inv_w h; obtain ⟨xb, s4, hcb, h⟩ := tBind_inv_w h
      obtain ⟨_, s5, h5, h⟩ := tBind_inv_w h
      obtain ⟨rfl, hle5⟩ := tMark_inv_w h5 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨hle1, hnwA, hpl1⟩ := peepLeaf_tArgRaw_w hvm hra
      obtain ⟨hle2, hnwB, hpl2⟩ := peepLeaf_tArgRaw_w hvm hrb
      obtain ⟨hle3, hpl3⟩ := peepLeaf_coerceE_w (hle1.trans hle2).nextLocal hnwA (fun _ h0 => by cases h0) (PeepLeaf_mono_w (le_refl _) hle2.nextLocal hpl1) hca
      obtain ⟨hle4, hpl4⟩ := peepLeaf_coerceE_w (hle2.trans hle3).nextLocal hnwB (fun _ h0 => by cases h0) (PeepLeaf_mono_w (le_refl _) hle3.nextLocal hpl2) hcb
      have hleP := (((hle1.trans hle2).trans hle3).trans hle4).trans hle5
      split at h
      · exact hCoLeaf hleP (fun _ h0 => by cases h0)
          (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx
            exact PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun y hy => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl
              · exact PeepLeaf_mono_w (le_refl _) hle4.nextLocal hpl3
              · exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl4) h
      · exact hCoLeaf hleP (fun _ h0 => by cases h0)
          (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx
            exact PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun y hy => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl
              · exact PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun z hz => by
                  simp only [List.mem_singleton] at hz; subst hz; exact PeepLeaf_mono_w (le_refl _) hle4.nextLocal hpl3
              · exact PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun z hz => by
                  simp only [List.mem_singleton] at hz; subst hz; exact PeepLeaf_mono_w hle1.nextLocal (le_refl _) hpl4) h
    · exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
  | arr _ => exact False.elim (tLift_throw_false_w (st := st) h (fun _ _ => rfl))
  | word w wop =>
    cases w with
    | w32 => exact peepInv_tPrimE_w32_w hvm hnwT hnwOp h
    | w64 => exact peepInv_tPrimE_w64_w hvm hnwT hnwOp h
    | w8 => exact peepInv_tPrimE_w8_w hvm hnwT hnwOp h
    | w16 => exact peepInv_tPrimE_w16_w hvm hnwT hnwOp h

/-- Unified active-peephole invariant preservation for `BigNatLower.coerceBigE`. -/
private theorem coerceBigE_peep_core_w {cx : BigCx} {noW32 : Bool} {fromR toR : BigRep}
    {lo : Nat} {e res : Lower.Expr} {st st' : BState}
    (hlo : lo ≤ st.base.nextLocal)
    (hnwFrom : noW32 = true → fromR ≠ .base .w32)
    (hnwTo : noW32 = true → toR ≠ .base .w32)
    (he : PeepInv noW32 lo st.base.nextLocal e)
    (hl56 : toR = .base .w32 → fromR.isFieldNat = true → Peephole.allLitsLt natLimit e = true)
    (hco : coerceBigE cx fromR toR e st = .ok (res, st')) :
    BStateLe st st' ∧ PeepInv noW32 lo st'.base.nextLocal res ∧
    (Peephole.allLitsLt natLimit e = true → Peephole.allLitsLt natLimit res = true) ∧
    (noUserCalls isUserOrJpName e = true → noUserCalls isUserOrJpName res = true) ∧
    (noTakesU32Args e = true → noTakesU32Args res = true) := by
  have hle := (coerceBigE_spec hco).1
  refine ⟨hle, ?_⟩
  have hCall1 : ∀ {nm : String},
      st'.base.nextLocal = st.base.nextLocal → res = callE nm [e] →
      Peephole.takesU32Args nm = false → isUserOrJpName (qualifyName nm) = false →
      nm ≠ "UInt32::from_field" → nm ≠ "u32_of_field" → nm ≠ "Prog::u32_of_field" →
      (noW32 = true → isPeepholeU32Name nm = false) →
      PeepInv noW32 lo st'.base.nextLocal res ∧
      (Peephole.allLitsLt natLimit e = true → Peephole.allLitsLt natLimit res = true) ∧
      (noUserCalls isUserOrJpName e = true → noUserCalls isUserOrJpName res = true) ∧
      (noTakesU32Args e = true → noTakesU32Args res = true) := by
    intro nm hnl hres hnt hnu hnf hnu1 hnp hcl
    subst hres; rw [hnl]
    refine ⟨PeepInv_callNonTakes_w hnt hnf hnu1 hnp hcl (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact he),
      fun h => by simp [callE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
      fun h => by simp only [callE, noUserCalls, noUserCallsList, hnu, h]; rfl,
      fun h => by simp only [callE, noTakesU32Args, noTakesU32ArgsList, hnt, h]; rfl⟩
  have hLetCheck : ∀ {fn1 fn2 : String},
      res = letE (localName st.base.nextLocal) (callE fn1 [e]) (seqE (callE fn2 [vE (localName st.base.nextLocal)]) (vE (localName st.base.nextLocal))) →
      st'.base.nextLocal = st.base.nextLocal + 1 →
      Peephole.takesU32Args fn1 = false → isUserOrJpName (qualifyName fn1) = false →
      fn1 ≠ "UInt32::from_field" → fn1 ≠ "u32_of_field" → fn1 ≠ "Prog::u32_of_field" → isPeepholeU32Name fn1 = false →
      Peephole.takesU32Args fn2 = false → isUserOrJpName (qualifyName fn2) = false →
      fn2 ≠ "UInt32::from_field" → isPeepholeU32Name fn2 = false →
      PeepInv noW32 lo st'.base.nextLocal res ∧
      (Peephole.allLitsLt natLimit e = true → Peephole.allLitsLt natLimit res = true) ∧
      (noUserCalls isUserOrJpName e = true → noUserCalls isUserOrJpName res = true) ∧
      (noTakesU32Args e = true → noTakesU32Args res = true) := by
    intro fn1 fn2 hres hnl' hnt1 hnu1 hnf1 hnu1' hnp1 hcl1 hnt2 hnu2 hnf2 hcl2
    subst hres; rw [hnl']
    have hV : PeepInv noW32 lo (st.base.nextLocal + 1) (callE fn1 [e]) :=
      PeepInv_callNonTakes_w hnt1 hnf1 hnu1' hnp1 (fun _ => hcl1) fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact PeepInv_mono_w (le_refl _) (Nat.le_succ _) he
    have hB : PeepLeaf noW32 (st.base.nextLocal + 1) (st.base.nextLocal + 1)
        (seqE (callE fn2 [vE (localName st.base.nextLocal)]) (vE (localName st.base.nextLocal))) :=
      PeepLeaf_seq_w (PeepLeaf_callPlain_w hnt2 hnu2 hnf2 (fun _ => hcl2) fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_var_w _) (PeepLeaf_var_w _)
    refine ⟨PeepInv_letLocal_w hlo (Nat.lt_succ_self _) hV (PeepLeaf_toPeepInv_w hB),
      fun h => by simp [letE, seqE, callE, vE, Peephole.allLitsLt, Peephole.allLitsLtList, h],
      fun h => by simp only [letE, seqE, callE, vE, noUserCalls, noUserCallsList, hnu1, hnu2, h]; rfl,
      fun h => by simp only [letE, seqE, callE, vE, noTakesU32Args, noTakesU32ArgsList, hnt1, hnt2, h]; rfl⟩
  have hBaseFallback : ∀ {r1 r2 : Rep}, fromR = .base r1 → toR = .base r2 →
      liftBasePub (TypedLower.coerceE cx.base r1 r2 e) st = .ok (res, st') →
      PeepInv noW32 lo st'.base.nextLocal res ∧
      (Peephole.allLitsLt natLimit e = true → Peephole.allLitsLt natLimit res = true) ∧
      (noUserCalls isUserOrJpName e = true → noUserCalls isUserOrJpName res = true) ∧
      (noTakesU32Args e = true → noTakesU32Args res = true) := fun hf ht hL => by
    subst hf; subst ht
    obtain ⟨b', hco', rfl⟩ := liftBase_inv_w (fL := liftBasePub) hL (fun _ _ => rfl)
    obtain ⟨_, hpi, h1, h2, h3⟩ := coerceE_peep_core_w hlo (fun ht h => hnwFrom ht (congrArg BigRep.base h))
      (fun ht h => hnwTo ht (congrArg BigRep.base h)) he (fun ht hf => hl56 (congrArg BigRep.base ht) hf) hco'
    exact ⟨hpi, h1, h2, h3⟩
  unfold coerceBigE at hco
  by_cases heq : (fromR == toR) = true
  · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl⟩ := hco; exact ⟨he, id, id, id⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hco
    cases fromR with
    | bigNat =>
      cases toR with
      | bigNat => exact False.elim (heq (by simp))
      | base r2 =>
        cases r2 with
        | nat _ =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          have hnl1 : s1.base.nextLocal = st.base.nextLocal := by
            have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) → (∀ s, fM s = bMarkBigNatPub s) → s1.base.nextLocal = st.base.nextLocal :=
              fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
            exact aux _ h1 (fun _ => rfl)
          exact hCall1 hnl1 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
        | w8 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
          obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
          obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          have hnl1 : s1.base.nextLocal = st.base.nextLocal := by
            have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) → (∀ s, fM s = bMarkBigNatPub s) → s1.base.nextLocal = st.base.nextLocal :=
              fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
            exact aux _ h1 (fun _ => rfl)
          obtain ⟨rfl, _⟩ := bMark_stateLe h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe h3 (fun _ => rfl)
          exact hLetCheck (fn1 := "KernelPrim::klimbs_to_field") (fn2 := "check_u8") (by simp [hnl1]) (by simp [hnl1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
        | w16 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
          obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
          obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          have hnl1 : s1.base.nextLocal = st.base.nextLocal := by
            have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) → (∀ s, fM s = bMarkBigNatPub s) → s1.base.nextLocal = st.base.nextLocal :=
              fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
            exact aux _ h1 (fun _ => rfl)
          obtain ⟨rfl, _⟩ := bMark_stateLe h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe h3 (fun _ => rfl)
          exact hLetCheck (fn1 := "KernelPrim::klimbs_to_field") (fn2 := "check_u16") (by simp [hnl1]) (by simp [hnl1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
        | w32 | w64 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          have hnl1 : s1.base.nextLocal = st.base.nextLocal := by
            have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) → (∀ s, fM s = bMarkBigNatPub s) → s1.base.nextLocal = st.base.nextLocal :=
              fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
            exact aux _ h1 (fun _ => rfl)
          exact hCall1 hnl1 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
        | obj =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          have hnl1 : s1.base.nextLocal = st.base.nextLocal := by
            have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                (∀ s, fM s = .ok ((), { s with needBigNat := true, needKlimbsToObj := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                s1.base.nextLocal = st.base.nextLocal :=
              fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
            exact aux _ h1 (fun _ => rfl)
          exact hCall1 hnl1 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
        | irr | «enum» _ | data _ => exact False.elim (bLift_throw_false (st := st) hco (fun _ _ => rfl))
    | base r1 =>
      cases toR with
      | bigNat =>
        cases r1 with
        | nat _ | w8 | w16 | w32 | w64 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          have hnl1 : s1.base.nextLocal = st.base.nextLocal := by
            have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) → (∀ s, fM s = bMarkBigNatPub s) → s1.base.nextLocal = st.base.nextLocal :=
              fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
            exact aux _ h1 (fun _ => rfl)
          exact hCall1 hnl1 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
        | obj =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
          have hnl1 : s1.base.nextLocal = st.base.nextLocal := by
            have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                (∀ s, fM s = .ok ((), { s with needBigNat := true, needObjToKlimbs := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                s1.base.nextLocal = st.base.nextLocal :=
              fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
            exact aux _ h1 (fun _ => rfl)
          exact hCall1 hnl1 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
        | irr | «enum» _ | data _ => exact False.elim (bLift_throw_false (st := st) hco (fun _ _ => rfl))
      | base r2 =>
        cases r1 with
        | obj =>
          cases r2 with
          | nat _ =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            have hnl1 : s1.base.nextLocal = st.base.nextLocal := by
              have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ s, fM s = .ok ((), { s with needBigNat := true, needObjToField := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  s1.base.nextLocal = st.base.nextLocal :=
                fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
              exact aux _ h1 (fun _ => rfl)
            exact hCall1 hnl1 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
          | w8 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
            obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            have hnl1 : s1.base.nextLocal = st.base.nextLocal := by
              have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ s, fM s = .ok ((), { s with needBigNat := true, needObjToField := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  s1.base.nextLocal = st.base.nextLocal :=
                fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
              exact aux _ h1 (fun _ => rfl)
            obtain ⟨rfl, _⟩ := bMark_stateLe h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe h3 (fun _ => rfl)
            exact hLetCheck (fn1 := "obj_to_field") (fn2 := "check_u8") (by simp [hnl1]) (by simp [hnl1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide)
          | w16 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨_, s2, h2, hco⟩ := bBind_inv hco
            obtain ⟨tmp, s3, h3, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            have hnl1 : s1.base.nextLocal = st.base.nextLocal := by
              have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ s, fM s = .ok ((), { s with needBigNat := true, needObjToField := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  s1.base.nextLocal = st.base.nextLocal :=
                fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
              exact aux _ h1 (fun _ => rfl)
            obtain ⟨rfl, _⟩ := bMark_stateLe h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe h3 (fun _ => rfl)
            exact hLetCheck (fn1 := "obj_to_field") (fn2 := "check_u16") (by simp [hnl1]) (by simp [hnl1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide)
          | w32 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            have hnl1 : s1.base.nextLocal = st.base.nextLocal := by
              have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ s, fM s = .ok ((), { s with needBigNat := true, needObjToU32 := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true, needU32OfField := true } } })) →
                  s1.base.nextLocal = st.base.nextLocal :=
                fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
              exact aux _ h1 (fun _ => rfl)
            exact hCall1 hnl1 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
          | w64 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            have hnl1 : s1.base.nextLocal = st.base.nextLocal := by
              have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ s, fM s = .ok ((), { s with needBigNat := true, needObjToU64 := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  s1.base.nextLocal = st.base.nextLocal :=
                fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
              exact aux _ h1 (fun _ => rfl)
            exact hCall1 hnl1 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
          | data d =>
            dsimp only at hco; split at hco
            · obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
              obtain ⟨rfl, _⟩ := bMark_stateLe h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro h0; simp [h0]))
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
              have hhd := takesU32Args_of_head_w (objToDataFnName_head_w d) (by decide) (by decide) (by decide)
              exact hCall1 rfl rfl hhd.1 (isUserOrJpName_qualify_objToData_w d) hhd.2.2.1 hhd.2.2.2.1 hhd.2.2.2.2 (fun _ => hhd.2.1)
            · exact False.elim (bLift_throw_false (st := st) hco (fun _ _ => rfl))
          | irr | «enum» _ | obj => exact hBaseFallback rfl rfl hco
        | w64 =>
          cases r2 with
          | obj =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
            have hnl1 : s1.base.nextLocal = st.base.nextLocal := by
              have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ s, fM s = .ok ((), { s with needBigNat := true, needU64ToObj := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  s1.base.nextLocal = st.base.nextLocal :=
                fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
              exact aux _ h1 (fun _ => rfl)
            exact hCall1 hnl1 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
          | _ => exact hBaseFallback rfl rfl hco
        | data d =>
          cases r2 with
          | obj =>
            dsimp only at hco; split at hco
            · obtain ⟨_, s1, h1, hco⟩ := bBind_inv hco
              obtain ⟨rfl, _⟩ := bMark_stateLe h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro h0; simp [h0]))
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hco)
              have hhd := takesU32Args_of_head_w (dataToObjFnName_head_w d) (by decide) (by decide) (by decide)
              exact hCall1 rfl rfl hhd.1 (isUserOrJpName_qualify_dataToObj_w d) hhd.2.2.1 hhd.2.2.2.1 hhd.2.2.2.2 (fun _ => hhd.2.1)
            · exact False.elim (bLift_throw_false (st := st) hco (fun _ _ => rfl))
          | _ => exact hBaseFallback rfl rfl hco
        | irr | nat _ | w8 | w16 | w32 | «enum» _ => exact hBaseFallback rfl rfl hco

private theorem peepLeaf_coerceBigE_w {cx : BigCx} {noW32 : Bool} {fromR toR : BigRep}
    {lo : Nat} {e res : Lower.Expr} {st st' : BState}
    (hlo : lo ≤ st.base.nextLocal) (hnwFrom : noW32 = true → fromR ≠ .base .w32) (hnwTo : noW32 = true → toR ≠ .base .w32)
    (he : PeepLeaf noW32 lo st.base.nextLocal e) (hco : coerceBigE cx fromR toR e st = .ok (res, st')) :
    BStateLe st st' ∧ PeepLeaf noW32 lo st'.base.nextLocal res := by
  obtain ⟨hle, hpi, hl56, hnu, hnt⟩ := coerceBigE_peep_core_w hlo hnwFrom hnwTo (PeepLeaf_toPeepInv_w he) (fun _ _ => he.lits56) hco
  exact ⟨hle, ⟨hpi.simple, hpi.lits, hl56 he.lits56, hpi.noShadow, hpi.noPoly, hnu he.noUser, hnt he.noTakes, hpi.clean⟩⟩

private theorem peepInv_coerceBigE_w {cx : BigCx} {noW32 : Bool} {fromR toR : BigRep}
    {lo : Nat} {e res : Lower.Expr} {st st' : BState}
    (hlo : lo ≤ st.base.nextLocal) (hnwFrom : noW32 = true → fromR ≠ .base .w32) (hnwTo : noW32 = true → toR ≠ .base .w32)
    (he : PeepInv noW32 lo st.base.nextLocal e)
    (hl56 : toR = .base .w32 → fromR.isFieldNat = true → Peephole.allLitsLt natLimit e = true)
    (hco : coerceBigE cx fromR toR e st = .ok (res, st')) :
    BStateLe st st' ∧ PeepInv noW32 lo st'.base.nextLocal res ∧ (noTakesU32Args e = true → noTakesU32Args res = true) := by
  obtain ⟨hle, hpi, _, _, hnt⟩ := coerceBigE_peep_core_w hlo hnwFrom hnwTo he hl56 hco
  exact ⟨hle, hpi, hnt⟩

private theorem peepLeaf_tArgBigRaw_w {noW32 : Bool} {vm : BVarMap} {a : Arg}
    {e : Lower.Expr} {r : BigRep} {st st' : BState}
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .base .w32)
    (h : tArgBigRaw vm a st = .ok ((e, r), st')) :
    BStateLe st st' ∧ (noW32 = true → r ≠ .base .w32) ∧ PeepLeaf noW32 st.base.nextLocal st'.base.nextLocal e := by
  unfold tArgBigRaw at h
  cases a with
  | var x =>
    cases hlu : vm.lookup x with
    | none => simp only [hlu] at h; exact False.elim (bLift_throw_false h (fun _ _ => rfl))
    | some p =>
      rcases p with ⟨nx, rx⟩; simp only [hlu] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨BStateLe.refl _, fun ht => hvm ht (x, nx, r) (mem_of_lookup_eq_some_w hlu), PeepLeaf_var_w nx⟩
  | lit l =>
    cases l with
    | nat n =>
      dsimp only at h
      split at h
      · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact ⟨BStateLe.refl _, (fun _ h0 => by cases h0), PeepLeaf_lit_w ‹_›⟩
      · obtain ⟨_, s1, h1, h⟩ := bBind_inv h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        have hle1 : BStateLe st s1 := by
          have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) → (∀ s, fM s = bMarkBigNatPub s) → BStateLe st s1 :=
            fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); exact ⟨⟨le_refl _, le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩, by constructor <;> first | exact id | (intro _; rfl)⟩
          exact aux _ h1 (fun _ => rfl)
        exact ⟨hle1, (fun _ h0 => by cases h0), PeepLeaf_natToKlimbsExpr_w n⟩
    | str s =>
      obtain ⟨_, s1, h1, h⟩ := bBind_inv h
      obtain ⟨rfl, hle1⟩ := bMark_stateLe h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨hle1, (fun _ h0 => by cases h0), PeepLeaf_strE_w s⟩
  | erased =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨BStateLe.refl _, (fun _ h0 => by cases h0), PeepLeaf_tuple_w (fun _ hm => by cases hm)⟩

private theorem peepLeaf_tArgBigE_w {cx : BigCx} {noW32 : Bool} {vm : BVarMap} {a : Arg}
    {target : BigRep} {e : Lower.Expr} {st st' : BState}
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .base .w32)
    (hnwT : noW32 = true → target ≠ .base .w32)
    (h : tArgBigE cx vm a target st = .ok (e, st')) :
    BStateLe st st' ∧ PeepLeaf noW32 st.base.nextLocal st'.base.nextLocal e := by
  have hFall : (do let (e0, r) ← tArgBigRaw vm a; coerceBigE cx r target e0) st = .ok (e, st') →
      BStateLe st st' ∧ PeepLeaf noW32 st.base.nextLocal st'.base.nextLocal e := fun h0 => by
    obtain ⟨⟨e0, r⟩, s1, hr, hc⟩ := bBind_inv h0
    obtain ⟨hle1, hnwR, hpl1⟩ := peepLeaf_tArgBigRaw_w hvm hr
    obtain ⟨hle2, hpl2⟩ := peepLeaf_coerceBigE_w hle1.base.nextLocal hnwR hnwT hpl1 hc
    exact ⟨hle1.trans hle2, hpl2⟩
  unfold tArgBigE at h
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      cases target with
      | base rb =>
        cases rb with
        | w64 =>
          dsimp only at h; split at h
          · obtain ⟨_, s1, h1, h⟩ := bBind_inv h
            obtain ⟨rfl, hle1⟩ := bMark_stateLe h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
            exact ⟨hle1, PeepLeaf_u64LitExpr_w n⟩
          · exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl))
        | _ => exact hFall h
      | bigNat =>
        obtain ⟨_, s1, h1, h⟩ := bBind_inv h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        have hle1 : BStateLe st s1 := by
          have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) → (∀ s, fM s = bMarkBigNatPub s) → BStateLe st s1 :=
            fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); exact ⟨⟨le_refl _, le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩, by constructor <;> first | exact id | (intro _; rfl)⟩
          exact aux _ h1 (fun _ => rfl)
        exact ⟨hle1, PeepLeaf_natToKlimbsExpr_w n⟩
    | str _ => exact hFall h
  | var _ | erased => exact hFall h

private theorem peepLeaf_mapM_tArgBigE_w {cx : BigCx} {noW32 : Bool} {vm : BVarMap}
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .base .w32) :
    ∀ {xs : List (Arg × BigRep)} {st st' : BState} {es : List Lower.Expr},
      (noW32 = true → ∀ p ∈ xs, p.2 ≠ .base .w32) →
      (xs.mapM (m := BLowerM) fun (a, r) => tArgBigE cx vm a r) st = .ok (es, st') →
      BStateLe st st' ∧ ∀ e ∈ es, PeepLeaf noW32 st.base.nextLocal st'.base.nextLocal e
  | [], _, _, _, _, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact ⟨BStateLe.refl _, fun _ hm => by cases hm⟩
  | (a, r) :: rest, st, st', es, hnw, h => by
    rw [List.mapM_cons] at h
    obtain ⟨ea, s1, ha, h⟩ := bBind_inv h
    obtain ⟨er, s2, hr, h⟩ := bBind_inv h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgBigE_w hvm (fun ht => hnw ht (a, r) List.mem_cons_self) ha
    obtain ⟨hle2, hpl2⟩ := peepLeaf_mapM_tArgBigE_w hvm (fun ht p hp => hnw ht p (List.mem_cons_of_mem _ hp)) hr
    refine ⟨hle1.trans hle2, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | htl
    · exact PeepLeaf_mono_w (le_refl _) hle2.base.nextLocal hpl1
    · exact PeepLeaf_mono_w hle1.base.nextLocal (le_refl _) (hpl2 e htl)

private theorem peepLeaf_wrapBigBool_w {cx : BigCx} {noW32 : Bool} {lo : Nat}
    {condE res : Lower.Expr} {target : BigRep} {st st' : BState}
    {fW : BigCx → Lower.Expr → BigRep → BLowerM Lower.Expr}
    {fM : (Demand → Demand) → BLowerM Unit} {fL : {α : Type} → Except String α → BLowerM α}
    (h : fW cx condE target st = .ok (res, st'))
    (hc : PeepLeaf noW32 lo st.base.nextLocal condE)
    (hWDef : ∀ cx c t, fW cx c t = match t with
      | .base (.enum ind) => match cx.base.boolEnum? with
        | some (bind, tt, ff) => if bind == ind then pure (matchE c [(.literal 0, .construct (enumName ind) (some []) ff []),
            (.wildcard, .construct (enumName ind) (some []) tt [])]) else fL (throw "wrapBigBool: enum mismatch")
        | none => fL (throw "wrapBigBool: Bool enum missing")
      | .base .obj => do
        fM fun d => { d with needObj := true }
        let some (tt, ff) := (Lower.Cx.mk cx.base.P).boolNames | fL (throw "wrapBigBool: Bool pins missing")
        pure (matchE c [(.literal 0, mk ff []), (.wildcard, mk tt [])])
      | _ => fL (throw s!"wrapBigBool: unexpected target rep {reprStr t}"))
    (hfM : ∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } }))
    (hfL : ∀ {α : Type} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error e => .error e) :
    BStateLe st st' ∧ PeepLeaf noW32 lo st'.base.nextLocal res := by
  rw [hWDef] at h
  cases target with
  | bigNat => dsimp only at h; exact False.elim (bLift_throw_false (st := st) h hfL)
  | base rb =>
    cases rb with
    | «enum» ind =>
      cases hb : cx.base.boolEnum? with
      | none => simp only [hb] at h; exact False.elim (bLift_throw_false h hfL)
      | some btf =>
        rcases btf with ⟨bind, tt, ff⟩; simp only [hb] at h; split at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          refine ⟨BStateLe.refl _, PeepLeaf_matchArms_w hc fun a ha => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, le_refl _,
            (fun _ _ _ hm => by cases hm), PeepLeaf_construct_w fun _ hm => by cases hm⟩
        · exact False.elim (bLift_throw_false (st := st) h hfL)
    | obj =>
      obtain ⟨_, s1, h1, h⟩ := bBind_inv h
      obtain ⟨rfl, hle1⟩ := bMark_stateLe h1 hfM (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      cases hb : (Lower.Cx.mk cx.base.P).boolNames with
      | none => simp only [hb] at h; exact False.elim (bLift_throw_false h hfL)
      | some tf =>
        rcases tf with ⟨tt, ff⟩; simp only [hb] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        refine ⟨hle1, PeepLeaf_matchArms_w hc fun a ha => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, le_refl _,
          (fun _ _ _ hm => by cases hm), PeepLeaf_construct_w fun _ hm => by cases hm⟩
    | _ => dsimp only at h; exact False.elim (bLift_throw_false (st := st) h hfL)

private theorem peepLeaf_dummyOfBigRepAux_w {cx : BigCx} {noW32 : Bool}
    (hfok : fastRepEnvWordOk cx.base.P cx.base.cert cx.base.feat cx.fast = true)
    (hDatas : noW32 = true → ∀ d D k fl sh, cx.base.cert.data? d = some D →
      validData cx.base.P cx.base.cert d = true → (k, fl) ∈ D.ctors → sh ∈ fl → cx.base.rep sh ≠ .w32)
    {fD : Nat → BigCx → BigRep → BLowerM Lower.Expr}
    (hDDef : ∀ fuel r st0, fD fuel cx r st0 =
      (match r with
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
       | .base .obj => do bMarkPub fun d => { d with needObj := true }; pure erasedE) st0) :
    ∀ (fuel : Nat) (r : BigRep) (st st' : BState) (e : Lower.Expr),
      (noW32 = true → r ≠ .base .w32) →
      (∀ d, r = .base (.data d) → validData cx.base.P cx.base.cert d = true) →
      fD fuel cx r st = .ok (e, st') →
      BStateLe st st' ∧ st'.base.nextLocal = st.base.nextLocal ∧ ∀ lo hi, PeepLeaf noW32 lo hi e := by
  intro fuel; induction fuel with
  | zero =>
    intro r st st' e hnw hvd h; rw [hDDef] at h
    cases r with
    | bigNat =>
      obtain ⟨_, s1, h1, h⟩ := bBind_inv h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      unfold bMarkBigNatPub at h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
      exact ⟨⟨⟨le_refl _, le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
        by constructor <;> first | exact id | (intro _; rfl)⟩, rfl,
        fun _ _ => PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun _ hm => by cases hm⟩
    | base rb =>
      cases rb with
      | irr =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact ⟨BStateLe.refl _, rfl, fun _ _ => PeepLeaf_tuple_w fun _ hm => by cases hm⟩
      | nat _ | w8 | w16 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact ⟨BStateLe.refl _, rfl, fun _ _ => PeepLeaf_lit_w (by decide)⟩
      | w32 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        have hnf : noW32 = false := Bool.eq_false_iff.mpr fun ht => hnw ht rfl
        exact ⟨BStateLe.refl _, rfl, fun _ _ => PeepLeaf_callU32FromField_w hnf (by decide)⟩
      | w64 =>
        obtain ⟨_, s1, h1, h⟩ := bBind_inv h
        obtain ⟨rfl, hle1⟩ := bMark_stateLe h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact ⟨hle1, rfl, fun _ _ => PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide)
          fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_lit_w (by decide)⟩
      | «enum» ind =>
        cases hE : cx.base.cert.enum? ind with
        | none => simp only [hE] at h; cases h
        | some ks =>
          cases ks with
          | nil => simp only [hE] at h; cases h
          | cons k _ =>
            simp only [hE] at h
            cases hce : cx.fast.ctorEntry? cx.base.P k with
            | none => simp only [hce] at h; cases h
            | some ie =>
              rcases ie with ⟨_, _⟩; simp only [hce] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
              exact ⟨BStateLe.refl _, rfl, fun _ _ => PeepLeaf_construct_w fun _ hm => by cases hm⟩
      | data _ => dsimp only at h; cases h
      | obj =>
        obtain ⟨_, s1, h1, h⟩ := bBind_inv h
        obtain ⟨rfl, hle1⟩ := bMark_stateLe h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact ⟨hle1, rfl, fun _ _ => PeepLeaf_construct_w fun _ hm => by cases hm⟩
  | succ fuel' ih =>
    intro r st st' e hnw hvd h
    cases r with
    | bigNat =>
      rw [hDDef] at h; obtain ⟨_, s1, h1, h⟩ := bBind_inv h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      unfold bMarkBigNatPub at h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
      exact ⟨⟨⟨le_refl _, le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
        by constructor <;> first | exact id | (intro _; rfl)⟩, rfl,
        fun _ _ => PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun _ hm => by cases hm⟩
    | base rb =>
      cases rb with
      | data d =>
        rw [hDDef] at h; dsimp only at h
        cases hD : cx.fast.datasArr[d]? with
        | none => simp only [hD] at h; cases h
        | some D =>
          simp only [hD] at h
          have hvdD := hvd d rfl
          obtain ⟨D2, hD2, hctEq⟩ := fastRepEnvWordOk_datasArr_some_inv hfok hD
          cases hpk : ((D.ctors.zipIdx.find? fun (((_ : CtorKey), (fl : List Shape)), (_ : Nat)) => fl.all fun s => match cx.fast.repOf s with | .data _ => false | _ => true)
              |>.orElse fun _ => D.ctors.zipIdx.find? fun (((_ : CtorKey), (fl : List Shape)), (_ : Nat)) => fl.all fun s => cx.fast.repOf s != Rep.data d) with
          | none => rw [hpk] at h; cases h
          | some p =>
            rcases p with ⟨⟨k, fl⟩, ci⟩; rw [hpk] at h
            have hctMem : (k, fl) ∈ D2.ctors := by
              have hmemZ : ((k, fl), ci) ∈ D.ctors.zipIdx := by
                cases h1 : D.ctors.zipIdx.find? (fun (((_ : CtorKey), (fl : List Shape)), (_ : Nat)) => fl.all fun s => match cx.fast.repOf s with | .data _ => false | _ => true) with
                | some q => rw [h1] at hpk; simp only [Option.orElse_some, Option.some.injEq] at hpk; subst hpk; exact List.mem_of_find?_eq_some h1
                | none => rw [h1] at hpk; simp only [Option.orElse_none] at hpk; exact List.mem_of_find?_eq_some hpk
              have hmemD : (k, fl) ∈ D.ctors := by
                have := List.mem_iff_getElem?.mp hmemZ
                obtain ⟨j, hj⟩ := this
                rw [List.getElem?_zipIdx] at hj
                cases hdj : D.ctors[j]? with
                | none => simp [hdj] at hj
                | some x => simp only [hdj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj; obtain ⟨rfl, _⟩ := hj; exact List.mem_of_getElem? hdj
              rw [← hctEq]; exact hmemD
            cases hce : cx.fast.ctorEntry? cx.base.P k with
            | none => simp only [hce] at h; cases h
            | some ie =>
              rcases ie with ⟨idx, entry⟩; simp only [hce] at h
              obtain ⟨args, sA, hmap, h⟩ := bBind_inv h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
              have hMapAux : ∀ (xs : List (Shape × Nat)) (s0 s1 : BState) (es : List Lower.Expr),
                  (∀ sf ∈ xs, sf.1 ∈ fl) →
                  (xs.mapM (m := BLowerM) fun (s, fi) => do
                    let fr := cx.dataFieldRep d ci fi s
                    let dv ← fD fuel' cx fr
                    pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store dv else dv)) s0 = .ok (es, s1) →
                  BStateLe s0 s1 ∧ s1.base.nextLocal = s0.base.nextLocal ∧ ∀ lo hi, ∀ x ∈ es, PeepLeaf noW32 lo hi x := by
                intro xs; induction xs with
                | nil =>
                  intro s0 s1 es _ hm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
                  exact ⟨BStateLe.refl _, rfl, fun _ _ _ hm => by cases hm⟩
                | cons sf tl ihM =>
                  intro s0 s1 es hsub hm
                  rw [List.mapM_cons] at hm
                  obtain ⟨e0, sm, hhd, hm⟩ := bBind_inv hm; obtain ⟨etl, s2, htl, hm⟩ := bBind_inv hm
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
                  obtain ⟨dv, sm', hdv, hret⟩ := bBind_inv hhd; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                  have hsfMem := hsub sf List.mem_cons_self
                  have hrepEq : cx.fast.repOf sf.1 = cx.base.rep sf.1 :=
                    (fastRepEnvWordOk_dataField hfok hD2 hctMem).2 sf.1 hsfMem
                  have hnwF : noW32 = true → cx.dataFieldRep d ci sf.2 sf.1 ≠ .base .w32 := fun ht h32 => by
                    unfold BigCx.dataFieldRep at h32; rw [hrepEq] at h32
                    cases hr : cx.base.rep sf.1 with
                    | w32 => exact hDatas ht d D2 k fl sf.1 hD2 hvdD hctMem hsfMem hr
                    | nat _ => rw [hr] at h32; split at h32 <;> cases h32
                    | _ => rw [hr] at h32; cases h32
                  have hvdF : ∀ d', cx.dataFieldRep d ci sf.2 sf.1 = .base (.data d') → validData cx.base.P cx.base.cert d' = true := fun d' hd' => by
                    unfold BigCx.dataFieldRep at hd'; rw [hrepEq] at hd'
                    cases hr : cx.base.rep sf.1 with
                    | data d0 =>
                      rw [hr] at hd'; cases hd'
                      exact (repOf_eq_data_inv_w (by simpa [TCx.rep] using hr)).2
                    | nat _ => rw [hr] at hd'; split at hd' <;> cases hd'
                    | _ => rw [hr] at hd'; cases hd'
                  obtain ⟨hle1, hnl1, hpl1⟩ := ih _ s0 sm' dv hnwF hvdF hdv
                  obtain ⟨hle2, hnl2, hpl2⟩ := ihM sm' s2 etl (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) htl
                  refine ⟨hle1.trans hle2, hnl2.trans hnl1, fun lo hi x hx => ?_⟩
                  rcases List.mem_cons.mp hx with rfl | hmem
                  · split
                    · exact PeepLeaf_store_w (hpl1 lo hi)
                    · exact hpl1 lo hi
                  · exact hpl2 lo hi x hmem
              have hsubFl : ∀ sf ∈ fl.zipIdx, sf.1 ∈ fl := fun sf hsf => by
                obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hsf; rw [List.getElem?_zipIdx] at hj
                cases hflj : fl[j]? with
                | none => simp [hflj] at hj
                | some s0 => simp only [hflj, Option.map_some, Option.some.injEq] at hj; rw [← hj]; exact List.mem_of_getElem? hflj
              obtain ⟨hleA, hnlA, hplA⟩ := hMapAux fl.zipIdx st sA args hsubFl hmap
              refine ⟨hleA, hnlA, fun lo hi => ?_⟩
              split
              · exact PeepLeaf_store_w (PeepLeaf_construct_w (hplA lo hi))
              · exact PeepLeaf_construct_w (hplA lo hi)
      | irr => rw [hDDef] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact ⟨BStateLe.refl _, rfl, fun _ _ => PeepLeaf_tuple_w fun _ hm => by cases hm⟩
      | nat _ | w8 | w16 => rw [hDDef] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact ⟨BStateLe.refl _, rfl, fun _ _ => PeepLeaf_lit_w (by decide)⟩
      | w32 =>
        rw [hDDef] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        have hnf : noW32 = false := Bool.eq_false_iff.mpr fun ht => hnw ht rfl
        exact ⟨BStateLe.refl _, rfl, fun _ _ => PeepLeaf_callU32FromField_w hnf (by decide)⟩
      | w64 =>
        rw [hDDef] at h; obtain ⟨_, s1, h1, h⟩ := bBind_inv h
        obtain ⟨rfl, hle1⟩ := bMark_stateLe h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact ⟨hle1, rfl, fun _ _ => PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide)
          fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_lit_w (by decide)⟩
      | «enum» ind =>
        rw [hDDef] at h
        cases hE : cx.base.cert.enum? ind with
        | none => simp only [hE] at h; cases h
        | some ks =>
          cases ks with
          | nil => simp only [hE] at h; cases h
          | cons k _ =>
            simp only [hE] at h
            cases hce : cx.fast.ctorEntry? cx.base.P k with
            | none => simp only [hce] at h; cases h
            | some ie =>
              rcases ie with ⟨_, _⟩; simp only [hce] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
              exact ⟨BStateLe.refl _, rfl, fun _ _ => PeepLeaf_construct_w fun _ hm => by cases hm⟩
      | obj =>
        rw [hDDef] at h; obtain ⟨_, s1, h1, h⟩ := bBind_inv h
        obtain ⟨rfl, hle1⟩ := bMark_stateLe h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact ⟨hle1, rfl, fun _ _ => PeepLeaf_construct_w fun _ hm => by cases hm⟩

private theorem peepLeaf_bTrapE_w {cx : BigCx} {noW32 : Bool}
    (hfok : fastRepEnvWordOk cx.base.P cx.base.cert cx.base.feat cx.fast = true)
    (hDatas : noW32 = true → ∀ d D k fl sh, cx.base.cert.data? d = some D →
      validData cx.base.P cx.base.cert d = true → (k, fl) ∈ D.ctors → sh ∈ fl → cx.base.rep sh ≠ .w32)
    {fT : BigCx → BigRep → String → BLowerM Lower.Expr}
    {fD : Nat → BigCx → BigRep → BLowerM Lower.Expr}
    {r : BigRep} {msg : String} {st st' : BState} {e : Lower.Expr}
    (hnw : noW32 = true → r ≠ .base .w32)
    (hvd : ∀ d, r = .base (.data d) → validData cx.base.P cx.base.cert d = true)
    (ht : fT cx r msg st = .ok (e, st'))
    (hTDef : fT cx r msg st = (do let dv ← fD (cx.base.cert.datas.length + 2) cx r; pure (seqE (.builtin (.assertEq (assertion msg)) [litE 0, litE 1]) dv)) st)
    (hDDef : ∀ fuel r' st0, fD fuel cx r' st0 =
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
       | .base .obj => do bMarkPub fun d => { d with needObj := true }; pure erasedE) st0) :
    BStateLe st st' ∧ st'.base.nextLocal = st.base.nextLocal ∧ ∀ lo hi, PeepLeaf noW32 lo hi e := by
  rw [hTDef] at ht; obtain ⟨dv, sD, hdv, hret⟩ := bBind_inv ht; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
  obtain ⟨hle, hnl, hpl⟩ := peepLeaf_dummyOfBigRepAux_w hfok hDatas hDDef _ r st sD dv hnw hvd hdv
  refine ⟨hle, hnl, fun lo hi => PeepLeaf_seq_w (PeepLeaf_builtin_w fun x hx => ?_) (hpl lo hi)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact PeepLeaf_lit_w (by decide)

private theorem bvmToTvmPub_noW32_w {vm : BVarMap} {noW32 : Bool}
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .base .w32) :
    noW32 = true → ∀ p ∈ bvmToTvmPub vm, p.2.2 ≠ .w32 := by
  intro ht p hp h32
  obtain ⟨⟨v, nm, br⟩, hq, rfl⟩ := List.mem_map.mp hp
  cases br with
  | bigNat => cases h32
  | base rb => cases h32; exact hvm ht (v, nm, .base .w32) hq rfl

private theorem bvmToTvmPub_lookup_nonBig_w {vm : BVarMap} {x : Var} {nx : String} {r : Rep}
    (hnb : isBigArgPub vm (.var x) = false)
    (hlu : (bvmToTvmPub vm).lookup x = some (nx, r)) :
    vm.lookup x = some (nx, .base r) := by
  rw [lookup_bvmToTvmPub] at hlu
  cases hl : vm.lookup x with
  | none => rw [hl] at hlu; cases hlu
  | some p =>
    rcases p with ⟨nm, br⟩; rw [hl] at hlu
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlu
    obtain ⟨rfl, hrEq⟩ := hlu
    cases br with
    | bigNat => simp [isBigArgPub, hl] at hnb
    | base rb => simp [BigRep.toBaseRep] at hrEq; subst hrEq; rfl

private theorem peepInv_tPrimBigE_w {cx : BigCx} {noW32 : Bool} {fsh : FunShapes} {vm : BVarMap}
    {op : Prim} {as : List Arg} {target : BigRep} {st st' : BState} {res : Lower.Expr}
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .base .w32)
    (hnwT : noW32 = true → target ≠ .base .w32)
    (hnwOp : noW32 = true → ∀ w wop, op = .word w wop → w ≠ .w32 ∧ wop.resultWidth w ≠ .w32)
    (hNatAdd : op = .natAdd → target = .base .w32 →
      ∀ a b, as = [a, b] →
        (∀ x nm rx, a = .var x → vm.lookup x = some (nm, .base rx) → rx = cx.base.rep (fsh.var x)) ∧
        (∀ x nm rx, b = .var x → vm.lookup x = some (nm, .base rx) → rx = cx.base.rep (fsh.var x)) ∧
        ∃ σT τ, RhsOk cx.base.P cx.base.cert fsh (.prim .natAdd [a, b]) τ ∧ τ.le σT = true ∧ cx.base.rep σT = .w32)
    (h : tPrimBigE cx vm op as target st = .ok (res, st')) :
    BStateLe st st' ∧ PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧
    (isTakesU32PrimOp op = false → noTakesU32Args res = true) := by
  have hle := tPrimBigE_stateLe h
  refine ⟨hle, ?_⟩
  have hFromLeaf : ∀ {s1 : BState}, s1 = st' → PeepLeaf noW32 st.base.nextLocal s1.base.nextLocal res →
      PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (isTakesU32PrimOp op = false → noTakesU32Args res = true) :=
    fun hs hpl => by subst hs; exact ⟨PeepLeaf_toPeepInv_w hpl, fun _ => hpl.noTakes⟩
  have hCoLeaf : ∀ {fromR : BigRep} {e0 : Lower.Expr} {s1 : BState},
      BStateLe st s1 → (noW32 = true → fromR ≠ .base .w32) → PeepLeaf noW32 st.base.nextLocal s1.base.nextLocal e0 →
      coerceBigE cx fromR target e0 s1 = .ok (res, st') →
      PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (isTakesU32PrimOp op = false → noTakesU32Args res = true) :=
    fun hle1 hnwF hpl1 hco => by
      obtain ⟨_, hpl2⟩ := peepLeaf_coerceBigE_w hle1.base.nextLocal hnwF hnwT hpl1 hco
      exact hFromLeaf rfl hpl2
  have hBaseFallback : ∀ {tr : Rep}, target = .base tr →
      (op = .natAdd → tr = .w32 → ∀ a ∈ as, isBigArgPub vm a = false) →
      liftBasePub (TypedLower.tPrimE cx.base (bvmToTvmPub vm) op as tr) st = .ok (res, st') →
      PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (isTakesU32PrimOp op = false → noTakesU32Args res = true) := by
    intro tr ht hnb hL
    subst ht
    obtain ⟨b', hp', rfl⟩ := liftBase_inv_w (fL := liftBasePub) hL (fun _ _ => rfl)
    obtain ⟨_, hpi, hnt, _⟩ := peepInv_tPrimE_w (fsh := fsh) (bvmToTvmPub_noW32_w hvm)
      (fun ht h32 => hnwT ht (congrArg BigRep.base h32)) hnwOp
      (fun hop hw32 a b has => by
        obtain ⟨hA, hB, hEx⟩ := hNatAdd hop (congrArg BigRep.base hw32) a b has
        have hnbA : isBigArgPub vm a = false := hnb hop hw32 a (by rw [has]; exact List.mem_cons_self)
        have hnbB : isBigArgPub vm b = false := hnb hop hw32 b (by rw [has]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        exact ⟨fun x nm rx ha hlu => hA x nm rx ha (bvmToTvmPub_lookup_nonBig_w (ha ▸ hnbA) hlu),
          fun x nm rx hb hlu => hB x nm rx hb (bvmToTvmPub_lookup_nonBig_w (hb ▸ hnbB) hlu), hEx⟩) hp'
    exact ⟨hpi, hnt⟩
  have hMarkBN : ∀ {fM : BLowerM Unit} {s0 s1 : BState}, fM s0 = .ok ((), s1) → (∀ s, fM s = bMarkBigNatPub s) → BStateLe s0 s1 :=
    fun {fM s0 s1} hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                               exact ⟨⟨le_refl _, le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                                 by constructor <;> first | exact id | (intro _; rfl)⟩
  have hMarkK2O : ∀ {fM : BLowerM Unit} {s0 s1 : BState}, fM s0 = .ok ((), s1) →
      (∀ s, fM s = .ok ((), { s with needBigNat := true, needKlimbsToObj := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
      BStateLe s0 s1 :=
    fun {fM s0 s1} hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                               exact ⟨⟨le_refl _, le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                                 by constructor <;> first | exact id | (intro _; rfl)⟩
  have hMarkO2K : ∀ {fM : BLowerM Unit} {s0 s1 : BState}, fM s0 = .ok ((), s1) →
      (∀ s, fM s = .ok ((), { s with needBigNat := true, needObjToKlimbs := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
      BStateLe s0 s1 :=
    fun {fM s0 s1} hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                               exact ⟨⟨le_refl _, le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                                 by constructor <;> first | exact id | (intro _; rfl)⟩
  have hBinFlat : ∀ {a b : Arg} {s1 : BState} (fnName : String),
      BStateLe st s1 →
      (do let xa ← tArgBigE cx vm a .bigNat; let xb ← tArgBigE cx vm b .bigNat
          let res0 ← (pure (callE fnName [xa, xb]) : BLowerM Lower.Expr)
          coerceBigE cx .bigNat target res0) s1 = .ok (res, st') →
      Peephole.takesU32Args fnName = false → isUserOrJpName (qualifyName fnName) = false →
      fnName ≠ "UInt32::from_field" → isPeepholeU32Name fnName = false →
      PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (isTakesU32PrimOp op = false → noTakesU32Args res = true) := by
    intro a b s1 fnName hle1 h0 hnt hnu hnf hcl
    obtain ⟨xa, sa, ha, h0⟩ := bBind_inv h0; obtain ⟨xb, sb, hb, h0⟩ := bBind_inv h0
    obtain ⟨r0, sr, hr0, hco⟩ := bBind_inv h0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hr0)
    obtain ⟨hlea, hpla⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
    obtain ⟨hleb, hplb⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) hb
    exact hCoLeaf ((hle1.trans hlea).trans hleb) (fun _ h0 => by cases h0)
      (PeepLeaf_callPlain_w hnt hnu hnf (fun _ => hcl) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact PeepLeaf_mono_w hle1.base.nextLocal hleb.base.nextLocal hpla
        · exact PeepLeaf_mono_w (hle1.trans hlea).base.nextLocal (le_refl _) hplb) hco
  have hObjBinAfterArgs : ∀ {s1 s2 s3 s4 : BState} {xa xb : Lower.Expr} {fnName : String},
      BStateLe st s1 → BStateLe s1 s2 →
      PeepLeaf noW32 s1.base.nextLocal s2.base.nextLocal xa →
      BStateLe s2 s3 →
      PeepLeaf noW32 s2.base.nextLocal s3.base.nextLocal xb →
      coerceBigE cx (.base .obj) target (callE fnName [xa, xb]) s4 = .ok (res, st') →
      (BStateLe s3 s4 ∧ Peephole.takesU32Args fnName = false ∧
        isUserOrJpName (qualifyName fnName) = false ∧ fnName ≠ "UInt32::from_field" ∧ isPeepholeU32Name fnName = false) →
      PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (isTakesU32PrimOp op = false → noTakesU32Args res = true) := by
    intro s1 s2 s3 s4 xa xb fnName hle1 hle2 hpl2 hle3 hpl3 hco hspec
    exact hCoLeaf (((hle1.trans hle2).trans hle3).trans hspec.1) (fun _ h0 => by cases h0)
      (PeepLeaf_callPlain_w hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 (fun _ => hspec.2.2.2.2) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact PeepLeaf_mono_w hle1.base.nextLocal (hle3.trans hspec.1).base.nextLocal hpl2
        · exact PeepLeaf_mono_w (hle1.trans hle2).base.nextLocal hspec.1.base.nextLocal hpl3) hco
  unfold tPrimBigE at h
  cases op with
  | natPred =>
    dsimp only at h; split at h
    · rcases as with _ | ⟨a, _ | _⟩
      all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
      dsimp only at h
      obtain ⟨_, s1, h1, h⟩ := bBind_inv h; obtain ⟨xa, s2, ha, hco⟩ := bBind_inv h
      have hle1 := hMarkBN h1 (fun _ => rfl); obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
      exact hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0)
        (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_mono_w hle1.base.nextLocal (le_refl _) hpl2) hco
    · split at h
      · rcases as with _ | ⟨a, _ | _⟩
        all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
        dsimp only at h
        obtain ⟨_, s1, h1, h⟩ := bBind_inv h; obtain ⟨_, s2, h2, h⟩ := bBind_inv h
        obtain ⟨xa, s3, ha, hco⟩ := bBind_inv h
        have hle1 := hMarkK2O h1 (fun _ => rfl)
        have hle2 : BStateLe s1 s2 := (bMarkState_stateLe h2 (fun _ _ => rfl) fun s =>
          ⟨(BStateLe.refl _).base, by constructor <;> first | exact id | (intro _; rfl)⟩).2
        obtain ⟨hle3, hpl3⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
        exact hCoLeaf ((hle1.trans hle2).trans hle3) (fun _ h0 => by cases h0)
          (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_mono_w (hle1.trans hle2).base.nextLocal (le_refl _) hpl3) hco
      · cases target with
        | bigNat => exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl))
        | base tr => exact hBaseFallback rfl (fun h0 => by cases h0) h
  | natAdd =>
    dsimp only at h; split at h
    · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
      dsimp only at h
      obtain ⟨_, s1, h1, h⟩ := bBind_inv h; have hle1 := hMarkBN h1 (fun _ => rfl)
      have hUnary1 : ∀ {x0 : Arg} (fnName : String),
          (do let xa ← tArgBigE cx vm x0 .bigNat
              let res0 ← (pure (callE fnName [xa]) : BLowerM Lower.Expr)
              coerceBigE cx .bigNat target res0) s1 = .ok (res, st') →
          Peephole.takesU32Args fnName = false → isUserOrJpName (qualifyName fnName) = false →
          fnName ≠ "UInt32::from_field" → isPeepholeU32Name fnName = false →
          PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (isTakesU32PrimOp .natAdd = false → noTakesU32Args res = true) := by
        intro x0 fnName h0 hnt hnu hnf hcl
        obtain ⟨xa, sa, ha, h0⟩ := bBind_inv h0; obtain ⟨_, _, hp, hco⟩ := bBind_inv h0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
        obtain ⟨hlea, hpla⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
        exact hCoLeaf (hle1.trans hlea) (fun _ h0 => by cases h0)
          (PeepLeaf_callPlain_w hnt hnu hnf (fun _ => hcl) fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_mono_w hle1.base.nextLocal (le_refl _) hpla) hco
      have hCaseA : ∀ {b' : Arg}, b' ≠ .lit (.nat 1) →
          (match Prim.natAdd, a, b' with
           | .natAdd, _, .lit (.nat 1) => do let xa ← tArgBigE cx vm a .bigNat; let res ← pure (callE "KernelPrim::klimbs_succ" [xa]); coerceBigE cx .bigNat target res
           | .natAdd, .lit (.nat 1), _ => do let xb ← tArgBigE cx vm b' .bigNat; let res ← pure (callE "KernelPrim::klimbs_succ" [xb]); coerceBigE cx .bigNat target res
           | .natSub, _, .lit (.nat 1) => do let xa ← tArgBigE cx vm a .bigNat; let res ← pure (callE "KernelPrim::klimbs_dec" [xa]); coerceBigE cx .bigNat target res
           | _, _, _ => do let xa ← tArgBigE cx vm a .bigNat; let xb ← tArgBigE cx vm b' .bigNat; let res ← pure (callE "KernelPrim::klimbs_add" [xa, xb]); coerceBigE cx .bigNat target res) s1 = .ok (res, st') →
          PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (isTakesU32PrimOp .natAdd = false → noTakesU32Args res = true) := by
        intro b' hb' h0
        have hred : ∀ {α : Type} (e1 e2 e3 e4 : α),
            (match Prim.natAdd, a, b' with
             | .natAdd, _, .lit (.nat 1) => e1 | .natAdd, .lit (.nat 1), _ => e2 | .natSub, _, .lit (.nat 1) => e3 | _, _, _ => e4) =
            (match a with | .lit (.nat 1) => e2 | _ => e4) := by
          intro α e1 e2 e3 e4
          cases b' with
          | lit l =>
            cases l with
            | nat k =>
              cases k with
              | zero => cases a with | lit l' => (cases l' with | nat n => (cases n with | zero => rfl | succ n' => cases n' <;> rfl) | str _ => rfl) | var _ | erased => rfl
              | succ k' =>
                cases k' with
                | zero => exact absurd rfl hb'
                | succ _ => cases a with | lit l' => (cases l' with | nat n => (cases n with | zero => rfl | succ n' => cases n' <;> rfl) | str _ => rfl) | var _ | erased => rfl
            | str _ => cases a with | lit l' => (cases l' with | nat n => (cases n with | zero => rfl | succ n' => cases n' <;> rfl) | str _ => rfl) | var _ | erased => rfl
          | var _ | erased => cases a with | lit l' => (cases l' with | nat n => (cases n with | zero => rfl | succ n' => cases n' <;> rfl) | str _ => rfl) | var _ | erased => rfl
        rw [hred] at h0
        cases a with
        | lit l =>
          cases l with
          | nat k =>
            cases k with
            | zero => exact hBinFlat _ hle1 h0 (by decide) (by decide) (by decide) (by decide)
            | succ k' =>
              cases k' with
              | zero => exact hUnary1 _ h0 (by decide) (by decide) (by decide) (by decide)
              | succ _ => exact hBinFlat _ hle1 h0 (by decide) (by decide) (by decide) (by decide)
          | str _ => exact hBinFlat _ hle1 h0 (by decide) (by decide) (by decide) (by decide)
        | var _ | erased => exact hBinFlat _ hle1 h0 (by decide) (by decide) (by decide) (by decide)
      cases b with
      | lit l =>
        cases l with
        | nat k =>
          cases k with
          | zero => exact hCaseA (by decide) h
          | succ k' =>
            cases k' with
            | zero => exact hUnary1 _ h (by decide) (by decide) (by decide) (by decide)
            | succ _ => exact hCaseA (fun h0 => by cases h0) h
        | str _ => exact hCaseA (by intro h0; cases h0) h
      | var _ | erased => exact hCaseA (by intro h0; cases h0) h
    · rename_i hcond1
      split at h
      · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
        dsimp only at h
        obtain ⟨_, s1, h1, h⟩ := bBind_inv h; obtain ⟨_, s2, h2, h⟩ := bBind_inv h
        obtain ⟨xa, s3, ha, h⟩ := bBind_inv h; obtain ⟨xb, s4, hb, h⟩ := bBind_inv h
        obtain ⟨_, s5, hm, h⟩ := bBind_inv h; obtain ⟨fnName, s6, hp, hco⟩ := bBind_inv h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
        have hle1 := hMarkK2O h1 (fun _ => rfl); have hle2 := hMarkO2K h2 (fun _ => rfl)
        obtain ⟨hle3, hpl3⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
        obtain ⟨hle4, hpl4⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) hb
        exact hObjBinAfterArgs (hle1.trans hle2) hle3 hpl3 hle4 hpl4 hco
          ⟨(bMarkState_stateLe hm (fun _ _ => rfl) fun s => ⟨(BStateLe.refl _).base, by constructor <;> first | exact id | (intro _; rfl)⟩).2,
            by decide, by decide, by decide, by decide⟩
      · cases target with
        | bigNat => exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl))
        | base tr =>
          refine hBaseFallback rfl (fun _ _ a ha => ?_) h
          cases hba : isBigArgPub vm a
          · rfl
          · exfalso; apply hcond1
            simp only [Bool.or_eq_true, List.any_eq_true]
            exact Or.inl (Or.inl (Or.inr ⟨a, ha, hba⟩))
  | natSub =>
    dsimp only at h; split at h
    · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
      dsimp only at h
      obtain ⟨_, s1, h1, h⟩ := bBind_inv h; have hle1 := hMarkBN h1 (fun _ => rfl)
      cases b with
      | lit l =>
        cases l with
        | nat k =>
          cases k with
          | zero => exact hBinFlat _ hle1 h (by decide) (by decide) (by decide) (by decide)
          | succ k' =>
            cases k' with
            | zero =>
              obtain ⟨xa, sa, ha, h⟩ := bBind_inv h; obtain ⟨_, _, hp, hco⟩ := bBind_inv h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
              obtain ⟨hlea, hpla⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
              exact hCoLeaf (hle1.trans hlea) (fun _ h0 => by cases h0)
                (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
                  simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_mono_w hle1.base.nextLocal (le_refl _) hpla) hco
            | succ _ => exact hBinFlat _ hle1 h (by decide) (by decide) (by decide) (by decide)
        | str _ => dsimp only at h; exact hBinFlat _ hle1 h (by decide) (by decide) (by decide) (by decide)
      | var _ | erased => dsimp only at h; exact hBinFlat _ hle1 h (by decide) (by decide) (by decide) (by decide)
    · split at h
      · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
        dsimp only at h
        have hSubObjGen : ∀ {b' : Arg} {fK2O fO2K : BLowerM Unit}
            {fM : (Demand → Demand) → BLowerM Unit} {fS : (BState → BState) → BLowerM Unit},
            (do let _ ← fK2O; let _ ← fO2K
                let xa ← tArgBigE cx vm a (.base .obj); let xb ← tArgBigE cx vm b' (.base .obj)
                let _ ← fM fun d => { d with needSubBorrow56 := true }
                let _ ← fS fun s => { s with needObjNatSub := true }
                let fnName ← (pure "obj_nat_sub" : BLowerM String)
                coerceBigE cx (.base .obj) target (callE fnName [xa, xb])) st = .ok (res, st') →
            (∀ s, fK2O s = .ok ((), { s with needBigNat := true, needKlimbsToObj := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
            (∀ s, fO2K s = .ok ((), { s with needBigNat := true, needObjToKlimbs := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
            (∀ u s, fM u s = bMarkPub u s) → (∀ u s, fS u s = bMarkStatePub u s) →
            PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (isTakesU32PrimOp .natSub = false → noTakesU32Args res = true) := by
          intro b' fK2O fO2K fM fS h0 hfk hfo hfm hfs
          obtain ⟨_, s1, h1, h0⟩ := bBind_inv h0; obtain ⟨_, s2, h2, h0⟩ := bBind_inv h0
          obtain ⟨xa, s3, ha, h0⟩ := bBind_inv h0; obtain ⟨xb, s4, hb, h0⟩ := bBind_inv h0
          obtain ⟨_, sm1, hm1, h0⟩ := bBind_inv h0; obtain ⟨_, sm2, hm2, h0⟩ := bBind_inv h0
          obtain ⟨fnName, s5, hp, hco⟩ := bBind_inv h0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
          have hle1 := hMarkK2O h1 hfk; have hle2 := hMarkO2K h2 hfo
          obtain ⟨hle3, hpl3⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
          obtain ⟨hle4, hpl4⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) hb
          have hle5 := (bMark_stateLe hm1 hfm (fun _ => by constructor <;> first | exact id | (intro _; rfl))).2.trans
            (bMarkState_stateLe hm2 hfs fun s => ⟨(BStateLe.refl _).base, by constructor <;> first | exact id | (intro _; rfl)⟩).2
          exact hObjBinAfterArgs (hle1.trans hle2) hle3 hpl3 hle4 hpl4 hco
            ⟨hle5, by decide, by decide, by decide, by decide⟩
        cases b with
        | lit l =>
          cases l with
          | nat k =>
            cases k with
            | zero => exact hSubObjGen h (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            | succ k' =>
              cases k' with
              | zero =>
                obtain ⟨_, s1, h1, h⟩ := bBind_inv h; obtain ⟨_, s2, h2, h⟩ := bBind_inv h
                obtain ⟨xa, s3, ha, hco⟩ := bBind_inv h
                have hle1 := hMarkK2O h1 (fun _ => rfl)
                have hle2 : BStateLe s1 s2 := (bMarkState_stateLe h2 (fun _ _ => rfl) fun s =>
                  ⟨(BStateLe.refl _).base, by constructor <;> first | exact id | (intro _; rfl)⟩).2
                obtain ⟨hle3, hpl3⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
                exact hCoLeaf ((hle1.trans hle2).trans hle3) (fun _ h0 => by cases h0)
                  (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
                    simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_mono_w (hle1.trans hle2).base.nextLocal (le_refl _) hpl3) hco
              | succ _ => exact hSubObjGen h (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          | str _ => exact hSubObjGen h (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        | var _ | erased => exact hSubObjGen h (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      · cases target with
        | bigNat => exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl))
        | base tr => exact hBaseFallback rfl (fun h0 => by cases h0) h
  | natLand | natLor | natXor =>
    dsimp only at h; split at h
    · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
      dsimp only at h
      obtain ⟨_, s1, h1, h⟩ := bBind_inv h; have hle1 := hMarkBN h1 (fun _ => rfl)
      exact hBinFlat _ hle1 h (by decide) (by decide) (by decide) (by decide)
    · split at h
      · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
        dsimp only at h
        obtain ⟨_, s1, h1, h⟩ := bBind_inv h; obtain ⟨_, s2, h2, h⟩ := bBind_inv h
        obtain ⟨xa, s3, ha, h⟩ := bBind_inv h; obtain ⟨xb, s4, hb, h⟩ := bBind_inv h
        obtain ⟨_, s5, hm, h⟩ := bBind_inv h; obtain ⟨fnName, s6, hp, hco⟩ := bBind_inv h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
        have hle1 := hMarkK2O h1 (fun _ => rfl); have hle2 := hMarkO2K h2 (fun _ => rfl)
        obtain ⟨hle3, hpl3⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
        obtain ⟨hle4, hpl4⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) hb
        exact hObjBinAfterArgs (hle1.trans hle2) hle3 hpl3 hle4 hpl4 hco
          ⟨(bMarkState_stateLe hm (fun _ _ => rfl) fun s => ⟨(BStateLe.refl _).base, by constructor <;> first | exact id | (intro _; rfl)⟩).2,
            by decide, by decide, by decide, by decide⟩
      · cases target with
        | bigNat => exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl))
        | base tr => exact hBaseFallback rfl (fun h0 => by cases h0) h
  | natMul | natDiv | natMod | natPow | natGcd | natShl | natShr =>
    dsimp only at h; split at h
    · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
      dsimp only at h
      obtain ⟨_, s1, h1, h⟩ := bBind_inv h; have hle1 := hMarkBN h1 (fun _ => rfl)
      exact hBinFlat _ hle1 h (by decide) (by decide) (by decide) (by decide)
    · split at h
      · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
        dsimp only at h
        obtain ⟨_, s1, h1, h⟩ := bBind_inv h; obtain ⟨_, s2, h2, h⟩ := bBind_inv h
        obtain ⟨xa, s3, ha, h⟩ := bBind_inv h; obtain ⟨xb, s4, hb, h⟩ := bBind_inv h
        obtain ⟨_, sm1, hm1, h⟩ := bBind_inv h; obtain ⟨_, sm2, hm2, h⟩ := bBind_inv h
        obtain ⟨fnName, s5, hp, hco⟩ := bBind_inv h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
        have hle1 := hMarkK2O h1 (fun _ => rfl); have hle2 := hMarkO2K h2 (fun _ => rfl)
        obtain ⟨hle3, hpl3⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
        obtain ⟨hle4, hpl4⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) hb
        have hle5 := (bMark_stateLe hm1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))).2.trans
          (bMarkState_stateLe hm2 (fun _ _ => rfl) fun s => ⟨(BStateLe.refl _).base, by constructor <;> first | exact id | (intro _; rfl)⟩).2
        exact hObjBinAfterArgs (hle1.trans hle2) hle3 hpl3 hle4 hpl4 hco
          ⟨hle5, by decide, by decide, by decide, by decide⟩
      · cases target with
        | bigNat => exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl))
        | base tr => exact hBaseFallback rfl (fun h0 => by cases h0) h
  | natBeq =>
    dsimp only at h; split at h
    · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
      dsimp only at h
      obtain ⟨_, s1, h1, h⟩ := bBind_inv h; have hle1 := hMarkBN h1 (fun _ => rfl)
      obtain ⟨xa, s2, ha, h⟩ := bBind_inv h; obtain ⟨xb, s3, hb, hw⟩ := bBind_inv h
      obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
      obtain ⟨hle3, hpl3⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) hb
      obtain ⟨_, hplW⟩ := peepLeaf_wrapBigBool_w hw
        (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_mono_w hle1.base.nextLocal hle3.base.nextLocal hpl2
          · exact PeepLeaf_mono_w (hle1.trans hle2).base.nextLocal (le_refl _) hpl3)
        (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      exact hFromLeaf rfl hplW
    · split at h
      · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
        dsimp only at h
        obtain ⟨_, s1, h1, h⟩ := bBind_inv h; have hle1 := hMarkO2K h1 (fun _ => rfl)
        obtain ⟨xa, s2, ha, h⟩ := bBind_inv h; obtain ⟨xb, s3, hb, h⟩ := bBind_inv h
        obtain ⟨_, s4, hm, h⟩ := bBind_inv h; obtain ⟨fnName, s5, hp, hw⟩ := bBind_inv h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
        obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
        obtain ⟨hle3, hpl3⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) hb
        have hle4 := (bMarkState_stateLe hm (fun _ _ => rfl) fun s => ⟨(BStateLe.refl _).base, by constructor <;> first | exact id | (intro _; rfl)⟩).2
        have hc : PeepLeaf noW32 st.base.nextLocal s4.base.nextLocal (callE "obj_nat_beq" [xa, xb]) :=
          PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact PeepLeaf_mono_w hle1.base.nextLocal (hle3.trans hle4).base.nextLocal hpl2
            · exact PeepLeaf_mono_w (hle1.trans hle2).base.nextLocal hle4.base.nextLocal hpl3
        obtain ⟨_, hplW⟩ := peepLeaf_wrapBigBool_w hw hc (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        exact hFromLeaf rfl hplW
      · cases target with
        | bigNat => exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl))
        | base tr => exact hBaseFallback rfl (fun h0 => by cases h0) h
  | natBle =>
    dsimp only at h; split at h
    · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
      dsimp only at h
      obtain ⟨_, s1, h1, h⟩ := bBind_inv h; have hle1 := hMarkBN h1 (fun _ => rfl)
      obtain ⟨xa, s2, ha, h⟩ := bBind_inv h; obtain ⟨xb, s3, hb, hw⟩ := bBind_inv h
      obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
      obtain ⟨hle3, hpl3⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) hb
      obtain ⟨_, hplW⟩ := peepLeaf_wrapBigBool_w hw
        (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_mono_w hle1.base.nextLocal hle3.base.nextLocal hpl2
          · exact PeepLeaf_mono_w (hle1.trans hle2).base.nextLocal (le_refl _) hpl3)
        (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      exact hFromLeaf rfl hplW
    · split at h
      · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
        dsimp only at h
        obtain ⟨_, s1, h1, h⟩ := bBind_inv h; have hle1 := hMarkO2K h1 (fun _ => rfl)
        obtain ⟨xa, s2, ha, h⟩ := bBind_inv h; obtain ⟨xb, s3, hb, h⟩ := bBind_inv h
        obtain ⟨_, sm1, hm1, h⟩ := bBind_inv h; obtain ⟨_, sm2, hm2, h⟩ := bBind_inv h
        obtain ⟨fnName, s4, hp, hw⟩ := bBind_inv h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
        obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
        obtain ⟨hle3, hpl3⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) hb
        have hle4 := (bMark_stateLe hm1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))).2.trans
          (bMarkState_stateLe hm2 (fun _ _ => rfl) fun s => ⟨(BStateLe.refl _).base, by constructor <;> first | exact id | (intro _; rfl)⟩).2
        have hc : PeepLeaf noW32 st.base.nextLocal sm2.base.nextLocal (callE "obj_nat_ble" [xa, xb]) :=
          PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact PeepLeaf_mono_w hle1.base.nextLocal (hle3.trans hle4).base.nextLocal hpl2
            · exact PeepLeaf_mono_w (hle1.trans hle2).base.nextLocal hle4.base.nextLocal hpl3
        obtain ⟨_, hplW⟩ := peepLeaf_wrapBigBool_w hw hc (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        exact hFromLeaf rfl hplW
      · cases target with
        | bigNat => exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl))
        | base tr => exact hBaseFallback rfl (fun h0 => by cases h0) h
  | natBlt =>
    dsimp only at h; split at h
    · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
      dsimp only at h
      obtain ⟨_, s1, h1, h⟩ := bBind_inv h; have hle1 := hMarkBN h1 (fun _ => rfl)
      obtain ⟨xa, s2, ha, h⟩ := bBind_inv h; obtain ⟨xb, s3, hb, hw⟩ := bBind_inv h
      obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
      obtain ⟨hle3, hpl3⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) hb
      obtain ⟨_, hplW⟩ := peepLeaf_wrapBigBool_w hw
        (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact PeepLeaf_mono_w hle1.base.nextLocal hle3.base.nextLocal hpl2
          · exact PeepLeaf_mono_w (hle1.trans hle2).base.nextLocal (le_refl _) hpl3)
        (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      exact hFromLeaf rfl hplW
    · split at h
      · rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        all_goals try (dsimp only at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl)))
        dsimp only at h
        obtain ⟨_, s1, h1, h⟩ := bBind_inv h; have hle1 := hMarkO2K h1 (fun _ => rfl)
        obtain ⟨xa, s2, ha, h⟩ := bBind_inv h; obtain ⟨xb, s3, hb, h⟩ := bBind_inv h
        obtain ⟨_, sm1, hm1, h⟩ := bBind_inv h; obtain ⟨_, sm2, hm2, h⟩ := bBind_inv h
        obtain ⟨fnName, s4, hp, hw⟩ := bBind_inv h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
        obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
        obtain ⟨hle3, hpl3⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) hb
        have hle4 := (bMark_stateLe hm1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))).2.trans
          (bMarkState_stateLe hm2 (fun _ _ => rfl) fun s => ⟨(BStateLe.refl _).base, by constructor <;> first | exact id | (intro _; rfl)⟩).2
        have hc : PeepLeaf noW32 st.base.nextLocal sm2.base.nextLocal (callE "obj_nat_blt" [xa, xb]) :=
          PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact PeepLeaf_mono_w hle1.base.nextLocal (hle3.trans hle4).base.nextLocal hpl2
            · exact PeepLeaf_mono_w (hle1.trans hle2).base.nextLocal hle4.base.nextLocal hpl3
        obtain ⟨_, hplW⟩ := peepLeaf_wrapBigBool_w hw hc (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        exact hFromLeaf rfl hplW
      · cases target with
        | bigNat => exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl))
        | base tr => exact hBaseFallback rfl (fun h0 => by cases h0) h
  | arr _ => exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl))
  | word w wop =>
    have hnwW : noW32 = true → w ≠ .w32 := fun ht => (hnwOp ht w wop rfl).1
    have hnwWordRep : noW32 = true → BigRep.base (wordRepOfW w) ≠ .base .w32 := fun ht h32 => by
      cases w <;> simp [wordRepOfW] at h32; exact hnwW ht rfl
    have hUnboxPeep : ∀ (vm' : BVarMap) (as' : List Arg) (k' : BVarMap → List Arg → BLowerM Lower.Expr)
        (s0 s1 : BState) (e1 : Lower.Expr),
        (noW32 = true → ∀ p ∈ vm', p.2.2 ≠ .base .w32) →
        (∀ vm1 as1 sA sB eB, (noW32 = true → ∀ p ∈ vm1, p.2.2 ≠ .base .w32) →
          k' vm1 as1 sA = .ok (eB, sB) →
          BStateLe sA sB ∧ PeepInv noW32 sA.base.nextLocal sB.base.nextLocal eB ∧
          (isTakesU32PrimOp (.word w wop) = false → noTakesU32Args eB = true)) →
        withUnboxedWordArgsPub cx vm' w as' k' s0 = .ok (e1, s1) →
        PeepInv noW32 s0.base.nextLocal s1.base.nextLocal e1 ∧
        (isTakesU32PrimOp (.word w wop) = false → noTakesU32Args e1 = true) := by
      intro vm' as' k' s0 s1 e1 hvm' hk h0
      have hGo : ∀ (rem : List Arg) (v1 : BVarMap) (rev : List Arg) (sA sB : BState) (eB : Lower.Expr),
          (noW32 = true → ∀ p ∈ v1, p.2.2 ≠ .base .w32) →
          withUnboxedWordArgsPub.go cx w k' v1 rev rem sA = .ok (eB, sB) →
          BStateLe sA sB ∧ PeepInv noW32 sA.base.nextLocal sB.base.nextLocal eB ∧
          (isTakesU32PrimOp (.word w wop) = false → noTakesU32Args eB = true) := by
        intro rem; induction rem with
        | nil => intro v1 rev sA sB eB hv1 hg; unfold withUnboxedWordArgsPub.go at hg; exact hk v1 rev.reverse sA sB eB hv1 hg
        | cons a rest ih =>
          intro v1 rev sA sB eB hv1 hg; unfold withUnboxedWordArgsPub.go at hg
          cases a with
          | lit _ | erased => exact ih v1 _ sA sB eB hv1 hg
          | var x =>
            cases hlu : v1.lookup x with
            | none => simp only [hlu] at hg; exact ih v1 _ sA sB eB hv1 hg
            | some p =>
              rcases p with ⟨nx, rx⟩; simp only [hlu] at hg
              cases rx with
              | bigNat =>
                obtain ⟨ux, sF, hf, hg⟩ := bBind_inv hg; obtain ⟨rfl, rfl, hleF⟩ := bFreshLocal_stateLe hf (fun _ => rfl)
                obtain ⟨unb, sU, hu, hg⟩ := bBind_inv hg; obtain ⟨bd, sBd, hbd, hg⟩ := bBind_inv hg
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hg)
                obtain ⟨hleU, hplU⟩ := peepLeaf_coerceBigE_w (le_refl _) (fun _ h0 => by cases h0) hnwWordRep (PeepLeaf_var_w nx) hu
                have hv2 : noW32 = true → ∀ q ∈ ((x, localName sA.base.nextLocal, BigRep.base (wordRepOfW w)) :: v1), q.2.2 ≠ .base .w32 := by
                  intro ht q hq
                  rcases List.mem_cons.mp hq with rfl | htl
                  · exact hnwWordRep ht
                  · exact hv1 ht q htl
                obtain ⟨hleBd, hpiBd, hntBd⟩ := ih _ _ sU sBd bd hv2 hbd
                refine ⟨(hleF.trans hleU).trans hleBd,
                  PeepInv_letLocal_w (le_refl _) (by have := (hleU.trans hleBd).base.nextLocal; simp at this; omega)
                    (PeepInv_mono_w (Nat.le_succ _) hleBd.base.nextLocal (PeepLeaf_toPeepInv_w hplU))
                    (PeepInv_mono_w hleU.base.nextLocal (le_refl _) hpiBd),
                  fun ho => by simp [letE, noTakesU32Args, hplU.noTakes, hntBd ho]⟩
              | base rb =>
                cases rb with
                | obj =>
                  obtain ⟨ux, sF, hf, hg⟩ := bBind_inv hg; obtain ⟨rfl, rfl, hleF⟩ := bFreshLocal_stateLe hf (fun _ => rfl)
                  obtain ⟨unb, sU, hu, hg⟩ := bBind_inv hg; obtain ⟨bd, sBd, hbd, hg⟩ := bBind_inv hg
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hg)
                  obtain ⟨hleU, hplU⟩ := peepLeaf_coerceBigE_w (le_refl _) (fun _ h0 => by cases h0) hnwWordRep (PeepLeaf_var_w nx) hu
                  have hv2 : noW32 = true → ∀ q ∈ ((x, localName sA.base.nextLocal, BigRep.base (wordRepOfW w)) :: v1), q.2.2 ≠ .base .w32 := by
                    intro ht q hq
                    rcases List.mem_cons.mp hq with rfl | htl
                    · exact hnwWordRep ht
                    · exact hv1 ht q htl
                  obtain ⟨hleBd, hpiBd, hntBd⟩ := ih _ _ sU sBd bd hv2 hbd
                  refine ⟨(hleF.trans hleU).trans hleBd,
                    PeepInv_letLocal_w (le_refl _) (by have := (hleU.trans hleBd).base.nextLocal; simp at this; omega)
                      (PeepInv_mono_w (Nat.le_succ _) hleBd.base.nextLocal (PeepLeaf_toPeepInv_w hplU))
                      (PeepInv_mono_w hleU.base.nextLocal (le_refl _) hpiBd),
                    fun ho => by simp [letE, noTakesU32Args, hplU.noTakes, hntBd ho]⟩
                | _ => exact ih v1 _ sA sB eB hv1 hg
      exact (hGo as' vm' [] s0 s1 e1 hvm' h0).2
    have hOutNo32 : ∀ (w' : IxCC.Src.Width) (o' : IxCC.Src.WordOp) (r0 : Rep),
        wordOutRepPubW w' o' = some r0 → (noW32 = true → w' ≠ .w32 ∧ o'.resultWidth w' ≠ .w32) → noW32 = true → r0 ≠ .w32 := by
      intro w' o' r0 ho hno ht h32; subst h32
      have ⟨h1, h2⟩ := hno ht
      cases o' with
      | convert w2 =>
        cases w2 <;> cases w' <;> simp [wordOutRepPubW, wordRepOfW, Src.WordOp.resultWidth] at ho h1 h2
      | _ =>
        cases w' <;> simp [wordOutRepPubW, wordRepOfW] at ho h1 h2
    have hGenWord :
        ∀ {fUnbox : BigCx → BVarMap → IxCC.Src.Width → List Arg → (BVarMap → List Arg → BLowerM Lower.Expr) → BLowerM Lower.Expr}
          {fWO : IxCC.Src.Width → IxCC.Src.WordOp → Option Rep}
          {fLBw : {α : Type} → TLowerM α → BLowerM α}
          {fErr : {α : Type} → Except String α → BLowerM α}
          {fObj fBig : BVarMap → Arg → Bool},
          (let lowerWord (vm' : BVarMap) (as' : List Arg) : BLowerM Lower.Expr :=
             match fWO w wop with
             | some outR => do
               let e ← fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word w wop) as' outR)
               coerceBigE cx (.base outR) target e
             | none =>
               match target with
               | .base tr => fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm') (.word w wop) as' tr)
               | .bigNat => fErr (throw "bool word prim targeting bigNat")
           (if as.any (fun a => fObj vm a || fBig vm a) then
             fUnbox cx vm w as lowerWord
           else lowerWord vm as) st = .ok (res, st')) →
          (∀ cx' vm' w' as' k', fUnbox cx' vm' w' as' k' = withUnboxedWordArgsPub cx' vm' w' as' k') →
          (∀ w' o', fWO w' o' = wordOutRepPubW w' o') →
          (∀ {α} (m : TLowerM α) s0, fLBw m s0 = match m s0.base with | .ok (a, sb') => .ok (a, { s0 with base := sb' }) | .error err => .error err) →
          (∀ {α} (x : Except String α) s0, fErr x s0 = match x with | .ok a => .ok (a, s0) | .error err => .error err) →
          (∀ vm' a, fObj vm' a = isObjArgPub vm' a) →
          (∀ vm' a, fBig vm' a = isBigArgPub vm' a) →
          PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧
          (isTakesU32PrimOp (.word w wop) = false → noTakesU32Args res = true) := by
      intro fUnbox fWO fLBw fErr fObj fBig h0 hfU hfWO hfLBw hfErr hfObj hfBig
      have hLW : ∀ vm1 as1 sA sB eB,
          (noW32 = true → ∀ p ∈ vm1, p.2.2 ≠ .base .w32) →
          (match fWO w wop with
           | some outR => do
             let e ← fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm1) (.word w wop) as1 outR)
             coerceBigE cx (.base outR) target e
           | none =>
             match target with
             | .base tr => fLBw (TypedLower.tPrimE cx.base (bvmToTvmPub vm1) (.word w wop) as1 tr)
             | .bigNat => fErr (throw "bool word prim targeting bigNat")) sA = .ok (eB, sB) →
          BStateLe sA sB ∧ PeepInv noW32 sA.base.nextLocal sB.base.nextLocal eB ∧
          (isTakesU32PrimOp (.word w wop) = false → noTakesU32Args eB = true) := by
        intro vm1 as1 sA sB eB hvm1 hlw
        rw [hfWO] at hlw
        cases ho : wordOutRepPubW w wop with
        | some outR =>
          simp only [ho] at hlw; obtain ⟨e1, s1, h1, hco⟩ := bBind_inv hlw
          obtain ⟨b1, hp1, rfl⟩ := liftBase_inv_w (fL := fLBw) h1 hfLBw
          have houtNo := hOutNo32 w wop outR ho (fun ht' => hnwOp ht' w wop rfl)
          obtain ⟨hle1, hpi1, hnt1, hl56_1⟩ := peepInv_tPrimE_w (fsh := fsh) (bvmToTvmPub_noW32_w hvm1) houtNo hnwOp
            (fun h0 => by cases h0) hp1
          have hle1B : BStateLe sA { sA with base := b1 } := ⟨hle1, BFlagsLe.withBase _ _⟩
          obtain ⟨hle2, hpi2, hnt2⟩ := peepInv_coerceBigE_w hle1B.base.nextLocal
            (fun ht h32 => houtNo ht (BigRep.base.inj h32)) hnwT hpi1 (fun _ _ => hl56_1 (fun h0 => by cases h0)) hco
          exact ⟨hle1B.trans hle2, hpi2, fun ho' => hnt2 (hnt1 ho')⟩
        | none =>
          simp only [ho] at hlw
          cases target with
          | bigNat => exact False.elim (bLift_throw_false hlw hfErr)
          | base tr =>
            obtain ⟨b1, hp1, rfl⟩ := liftBase_inv_w (fL := fLBw) hlw hfLBw
            obtain ⟨hle1, hpi1, hnt1, _⟩ := peepInv_tPrimE_w (fsh := fsh) (bvmToTvmPub_noW32_w hvm1)
              (fun ht h32 => hnwT ht (congrArg BigRep.base h32)) hnwOp (fun h0 => by cases h0) hp1
            exact ⟨⟨hle1, BFlagsLe.withBase _ _⟩, hpi1, hnt1⟩
      dsimp only at h0; split at h0
      · rw [hfU] at h0; exact hUnboxPeep vm as _ st st' res hvm hLW h0
      · exact (hLW vm as st st' res hvm h0).2
    dsimp only at h
    split at h
    · rename_i n
      cases w with
      | w8 =>
        obtain ⟨⟨raw, outR⟩, s1, hraw, hco⟩ := bBind_inv h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
        exact hCoLeaf (BStateLe.refl _) (fun _ h0 => by cases h0) (PeepLeaf_lit_w (lt_trans (Nat.mod_lt n (by decide)) (by decide))) hco
      | w16 =>
        obtain ⟨⟨raw, outR⟩, s1, hraw, hco⟩ := bBind_inv h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
        exact hCoLeaf (BStateLe.refl _) (fun _ h0 => by cases h0) (PeepLeaf_lit_w (lt_trans (Nat.mod_lt n (by decide)) (by decide))) hco
      | w32 =>
        obtain ⟨⟨raw, outR⟩, s1, hraw, hco⟩ := bBind_inv h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
        have hnf : noW32 = false := Bool.eq_false_iff.mpr fun ht => hnwW ht rfl
        exact hCoLeaf (BStateLe.refl _) (fun ht _ => by rw [hnf] at ht; cases ht) (PeepLeaf_u32LitExpr_w n hnf) hco
      | w64 =>
        obtain ⟨_, sM, hM, h⟩ := bBind_inv h
        obtain ⟨⟨raw, outR⟩, s1, hraw, hco⟩ := bBind_inv h
        obtain ⟨rfl, hleM⟩ := bMark_stateLe hM (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
        exact hCoLeaf hleM (fun _ h0 => by cases h0) (PeepLeaf_u64LitExpr_w n) hco
    · rename_i a _
      split at h
      · obtain ⟨_, s1, h1, h⟩ := bBind_inv h; have hle1 := hMarkBN h1 (fun _ => rfl)
        obtain ⟨xa, s2, ha, hco⟩ := bBind_inv h
        obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
        cases w <;> exact hCoLeaf (hle1.trans hle2) (fun ht h32 => hnwWordRep ht h32)
          (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_mono_w hle1.base.nextLocal (le_refl _) hpl2) hco
      · split at h
        · obtain ⟨_, s1, h1, h⟩ := bBind_inv h
          obtain ⟨rfl, hle1⟩ := bMark_stateLe h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          obtain ⟨xa, s2, ha, h⟩ := bBind_inv h; obtain ⟨hle2, hpl2⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
          cases w with
          | w8 =>
            obtain ⟨⟨raw, outR⟩, s3, hraw, hco⟩ := bBind_inv h
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
            exact hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0)
              (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
                simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_index_w _ hpl2) hco
          | w16 =>
            obtain ⟨tmp, sF, hf, h⟩ := bBind_inv h; obtain ⟨rfl, rfl, hleF⟩ := bFreshLocal_stateLe hf (fun _ => rfl)
            obtain ⟨⟨raw, outR⟩, s3, hraw, hco⟩ := bBind_inv h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
            exact hCoLeaf ((hle1.trans hle2).trans hleF) (fun _ h0 => by cases h0)
              (PeepLeaf_letLocal_w hle2.base.nextLocal (Nat.lt_succ_self _) (PeepLeaf_mono_w (le_refl _) (Nat.le_succ _) hpl2)
                (PeepLeaf_binary_w .add
                  (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
                    simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_index_w _ (PeepLeaf_var_w _))
                  (PeepLeaf_binary_w .mul (PeepLeaf_lit_w (by decide))
                    (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
                      simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_index_w _ (PeepLeaf_var_w _))))) hco
          | w32 =>
            obtain ⟨tmp, sF, hf, h⟩ := bBind_inv h; obtain ⟨rfl, rfl, hleF⟩ := bFreshLocal_stateLe hf (fun _ => rfl)
            obtain ⟨⟨raw, outR⟩, s3, hraw, hco⟩ := bBind_inv h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
            have hnf : noW32 = false := Bool.eq_false_iff.mpr fun ht => hnwW ht rfl
            exact hCoLeaf ((hle1.trans hle2).trans hleF) (fun ht _ => by rw [hnf] at ht; cases ht)
              (PeepLeaf_letLocal_w hle2.base.nextLocal (Nat.lt_succ_self _) (PeepLeaf_mono_w (le_refl _) (Nat.le_succ _) hpl2)
                (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun ht => by rw [hnf] at ht; cases ht) fun x hx => by
                  simp only [List.mem_singleton] at hx; subst hx
                  refine PeepLeaf_array_w fun y hy => ?_
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                  rcases hy with rfl | rfl | rfl | rfl <;> exact PeepLeaf_index_w _ (PeepLeaf_var_w _))) hco
          | w64 =>
            obtain ⟨⟨raw, outR⟩, s3, hraw, hco⟩ := bBind_inv h
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
            exact hCoLeaf (hle1.trans hle2) (fun _ h0 => by cases h0) hpl2 hco
        · split at h
          · obtain ⟨_, s1, h1, h⟩ := bBind_inv h; have hle1 := hMarkBN h1 (fun _ => rfl)
            obtain ⟨_, s2, h2, h⟩ := bBind_inv h
            obtain ⟨rfl, hle2⟩ := bMark_stateLe h2 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨xa, s3, ha, h⟩ := bBind_inv h; obtain ⟨hle3, hpl3⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) ha
            cases w with
            | w8 | w16 | w64 =>
              obtain ⟨_, sS, hS, h⟩ := bBind_inv h; obtain ⟨⟨fnName, outR⟩, s4, hfn, hco⟩ := bBind_inv h
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hfn)
              have hle4 := (bMarkState_stateLe hS (fun _ _ => rfl) fun s => ⟨(BStateLe.refl _).base, by constructor <;> first | exact id | (intro _; rfl)⟩).2
              exact hCoLeaf (((hle1.trans hle2).trans hle3).trans hle4) (fun _ h0 => by cases h0)
                (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
                  simp only [List.mem_singleton] at hx; subst hx
                  exact PeepLeaf_mono_w (hle1.trans hle2).base.nextLocal hle4.base.nextLocal hpl3) hco
            | w32 =>
              obtain ⟨_, sM, hM, h⟩ := bBind_inv h; obtain ⟨_, sS, hS, h⟩ := bBind_inv h
              obtain ⟨⟨fnName, outR⟩, s4, hfn, hco⟩ := bBind_inv h
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hfn)
              have hleM := (bMark_stateLe hM (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))).2
              have hleS := (bMarkState_stateLe hS (fun _ _ => rfl) fun s => ⟨(BStateLe.refl _).base, by constructor <;> first | exact id | (intro _; rfl)⟩).2
              exact hCoLeaf ((((hle1.trans hle2).trans hle3).trans hleM).trans hleS) (fun ht _ => hnwW ht rfl)
                (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
                  simp only [List.mem_singleton] at hx; subst hx
                  exact PeepLeaf_mono_w (hle1.trans hle2).base.nextLocal (hleM.trans hleS).base.nextLocal hpl3) hco
          · obtain ⟨e1, s1, h1, hco⟩ := bBind_inv h
            obtain ⟨b1, hp1, rfl⟩ := liftBase_inv_w (fL := liftBasePub) h1 (fun _ _ => rfl)
            obtain ⟨hle1, hpi1, hnt1, hl56_1⟩ := peepInv_tPrimE_w (fsh := fsh) (bvmToTvmPub_noW32_w hvm)
              (fun ht h32 => hnwWordRep ht (congrArg BigRep.base h32)) hnwOp (fun h0 => by cases h0) hp1
            have hle1B : BStateLe st { st with base := b1 } := ⟨hle1, BFlagsLe.withBase _ _⟩
            obtain ⟨_, hpi2, hnt2⟩ := peepInv_coerceBigE_w hle1B.base.nextLocal hnwWordRep hnwT hpi1 (fun _ _ => hl56_1 (fun h0 => by cases h0)) hco
            exact ⟨hpi2, fun ho => hnt2 (hnt1 ho)⟩
    · rename_i a _ _
      obtain ⟨xa, s1, ha, hco⟩ := bBind_inv h
      obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgBigE_w hvm hnwWordRep ha
      exact hCoLeaf hle1 hnwWordRep hpl1 hco
    · refine hGenWord h ?_ (fun w' o' => by cases o' <;> cases w' <;> rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      exact withUnboxedWordArgs_poly _ fun _ _ w' _ _ => by cases w' <;> exact ⟨_, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

private theorem peepInv_tRhsBigE_w {cx : BigCx} {noW32 : Bool} {fsh : FunShapes}
    {vm : BVarMap} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {rhs : Rhs} {target : BigRep} {st st' : BState} {res : Lower.Expr} {xOff? : Option (String × Nat)}
    (hfok : fastRepEnvWordOk cx.base.P cx.base.cert cx.base.feat cx.fast = true)
    (hDatas : noW32 = true → ∀ d D k fl sh, cx.base.cert.data? d = some D →
      validData cx.base.P cx.base.cert d = true → (k, fl) ∈ D.ctors → sh ∈ fl → cx.base.rep sh ≠ .w32)
    (hFunReps : noW32 = true → ∀ g gd, cx.base.P.fun? g = some gd → g < cx.base.P.size →
      cx.retRep g ≠ .base .w32 ∧ ∀ p ∈ gd.params.map Prod.fst, cx.varRep g p ≠ .base .w32)
    (hvm : noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .base .w32)
    (hvmRep : ∀ x nx rx, vm.lookup x = some (nx, .base rx) → rx = cx.base.rep (fsh.var x))
    (hvmValid : ∀ p ∈ vm, ∀ d, p.2.2 = .base (.data d) → validData cx.base.P cx.base.cert d = true)
    (hnwT : noW32 = true → target ≠ .base .w32)
    (hvdT : ∀ d, target = .base (.data d) → validData cx.base.P cx.base.cert d = true)
    (hoffs256 : ∀ p ∈ offs, p.2.2 ≤ 256)
    (hnwOp : noW32 = true → ∀ w wop as, rhs = .prim (.word w wop) as → w ≠ .w32 ∧ wop.resultWidth w ≠ .w32)
    (hNatAdd : ∀ a b, rhs = .prim .natAdd [a, b] → target = .base .w32 →
      ∃ σT τ, RhsOk cx.base.P cx.base.cert fsh (.prim .natAdd [a, b]) τ ∧ τ.le σT = true ∧ cx.base.rep σT = .w32)
    (h : tRhsBigE cx vm nz offs loaded rhs target st = .ok ((res, xOff?), st')) :
    BStateLe st st' ∧ PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧
    (∀ nm d, xOff? = some (nm, d) → d ≤ 256) ∧
    ((∀ wop as, rhs = .prim (.word .w32 wop) as → isTakesU32PrimOp (.word .w32 wop) = false) → noTakesU32Args res = true) := by
  have hle := tRhsBigE_stateLe h
  refine ⟨hle, ?_⟩
  have hFromLeaf : ∀ {s1 : BState} {off : Option (String × Nat)}, s1 = st' → off = xOff? →
      (∀ nm d, off = some (nm, d) → d ≤ 256) →
      PeepLeaf noW32 st.base.nextLocal s1.base.nextLocal res →
      PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (∀ nm d, xOff? = some (nm, d) → d ≤ 256) ∧
      ((∀ wop as, rhs = .prim (.word .w32 wop) as → isTakesU32PrimOp (.word .w32 wop) = false) → noTakesU32Args res = true) :=
    fun hs ho h256 hpl => by subst hs; subst ho; exact ⟨PeepLeaf_toPeepInv_w hpl, h256, fun _ => hpl.noTakes⟩
  have hTrapCase : ∀ {fT : BigCx → BigRep → String → BLowerM Lower.Expr} {msg : String} {r0 : BigRep}
      {s0 s1 : BState} {e0 : Lower.Expr},
      (noW32 = true → r0 ≠ .base .w32) → (∀ d, r0 = .base (.data d) → validData cx.base.P cx.base.cert d = true) →
      fT cx r0 msg s0 = .ok (e0, s1) →
      (∃ fD : Nat → BigCx → BigRep → BLowerM Lower.Expr,
        fT cx r0 msg s0 = (do let dv ← fD (cx.base.cert.datas.length + 2) cx r0; pure (seqE (.builtin (.assertEq (assertion msg)) [litE 0, litE 1]) dv)) s0 ∧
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
      BStateLe s0 s1 ∧ s1.base.nextLocal = s0.base.nextLocal ∧ ∀ lo hi, PeepLeaf noW32 lo hi e0 := by
    intro fT msg r0 s0 s1 e0 hnw0 hvd0 ht ⟨fD, hTDef, hDDef⟩
    exact peepLeaf_bTrapE_w hfok hDatas hnw0 hvd0 ht hTDef hDDef
  have hOffNat : ∀ (t : BigRep) (nm0 nm : String) (d0 d : Nat),
      (match t with | .base (.nat _) => some (nm0, d0) | _ => none) = some (nm, d) → d = d0 := by
    intro t nm0 nm d0 d ho; cases t with | bigNat => simp at ho | base rb => cases rb <;> simp at ho; exact ho.2.symm
  have hStepDown : ∀ {fS : BigCx → OffMap → Var → String → BigRep → BigRep → BLowerM (Lower.Expr × Option (String × Nat))}
      {x : Var} {nx : String} {rx : BigRep},
      fS cx offs x nx rx target st = .ok ((res, xOff?), st') →
      (∀ cx0 o0 x0 nx0 rx0 t0 s0, fS cx0 o0 x0 nx0 rx0 t0 s0 =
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
           pure (e, off?)) s0) →
      PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (∀ nm d, xOff? = some (nm, d) → d ≤ 256) ∧
      ((∀ wop as, rhs = .prim (.word .w32 wop) as → isTakesU32PrimOp (.word .w32 wop) = false) → noTakesU32Args res = true) := by
    intro fS x nx rx hs hdef; rw [hdef] at hs
    cases hlu : offs.lookup x with
    | none =>
      rw [hlu] at hs; obtain ⟨e0, s1, hco, hret⟩ := bBind_inv hs; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
      obtain ⟨_, hpl⟩ := peepLeaf_coerceBigE_w (le_refl _) (fun _ h0 => by cases h0) hnwT
        (PeepLeaf_binary_w .sub (PeepLeaf_var_w nx) (PeepLeaf_lit_w (by decide))) hco
      exact hFromLeaf rfl rfl (fun nm d ho => by have := hOffNat target _ nm _ d ho; omega) hpl
    | some bd =>
      rcases bd with ⟨baseNm, d⟩; rw [hlu] at hs
      by_cases hd : d < 256
      · simp only [hd, ↓reduceIte] at hs; obtain ⟨e0, s1, hco, hret⟩ := bBind_inv hs; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
        obtain ⟨_, hpl⟩ := peepLeaf_coerceBigE_w (le_refl _) (fun _ h0 => by cases h0) hnwT
          (PeepLeaf_binary_w .sub (PeepLeaf_var_w baseNm) (PeepLeaf_lit_w (by unfold natLimit; omega))) hco
        exact hFromLeaf rfl rfl (fun nm d' ho => by have := hOffNat target _ nm _ d' ho; omega) hpl
      · simp only [hd, ↓reduceIte] at hs; obtain ⟨e0, s1, hco, hret⟩ := bBind_inv hs; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
        obtain ⟨_, hpl⟩ := peepLeaf_coerceBigE_w (le_refl _) (fun _ h0 => by cases h0) hnwT
          (PeepLeaf_binary_w .sub (PeepLeaf_var_w nx) (PeepLeaf_lit_w (by decide))) hco
        exact hFromLeaf rfl rfl (fun nm d' ho => by have := hOffNat target _ nm _ d' ho; omega) hpl
  unfold tRhsBigE at h
  cases rhs with
  | arg a =>
    obtain ⟨e0, s1, ha, hret⟩ := bBind_inv h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
    obtain ⟨_, hpl⟩ := peepLeaf_tArgBigE_w hvm hnwT ha
    refine hFromLeaf rfl rfl (fun nm d ho => ?_) hpl
    cases a with
    | var x =>
      cases target with
      | bigNat => simp at ho
      | base rb =>
        cases rb <;> simp at ho
        exact hoffs256 (x, nm, d) (mem_of_lookup_eq_some_w ho)
    | _ => simp at ho
  | ctor c as =>
    cases hce : cx.fast.ctorEntry? cx.base.P c.key with
    | none => simp only [hce] at h; exact False.elim (bLift_throw_false h (fun _ _ => rfl))
    | some ie =>
      rcases ie with ⟨idx, entry⟩; simp only [hce] at h
      by_cases har : (as.length == entry.arity && c.arity == entry.arity) = true
      · simp only [har, ↓reduceIte] at h
        have hObjCtor :
            (do let _ ← bMarkPub fun d => { d with needObj := true }
                let argEs ← as.mapM fun a => do pure (Aiur.Generic.Expr.store (← tArgBigE cx vm a (.base .obj)))
                let e ← coerceBigE cx (.base .obj) target (mk (ctorNameOf idx entry.key) argEs)
                pure (e, (none : Option (String × Nat)))) st = .ok ((res, xOff?), st') →
            PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (∀ nm d, xOff? = some (nm, d) → d ≤ 256) ∧
            ((∀ wop as', Rhs.ctor c as = .prim (.word .w32 wop) as' → isTakesU32PrimOp (.word .w32 wop) = false) → noTakesU32Args res = true) := fun ho => by
          obtain ⟨_, sM, hM, ho⟩ := bBind_inv ho
          obtain ⟨rfl, hleM⟩ := bMark_stateLe hM (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          obtain ⟨argEs, sA, hmap, ho⟩ := bBind_inv ho
          obtain ⟨e0, sC, hco, hret⟩ := bBind_inv ho; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
          have hMapObj : ∀ (xs : List Arg) (s0 s2 : BState) (es : List Lower.Expr),
              (xs.mapM (m := BLowerM) fun a => do pure (Aiur.Generic.Expr.store (← tArgBigE cx vm a (.base .obj)))) s0 = .ok (es, s2) →
              BStateLe s0 s2 ∧ ∀ e ∈ es, PeepLeaf noW32 s0.base.nextLocal s2.base.nextLocal e := by
            intro xs; induction xs with
            | nil => intro s0 s2 es hm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact ⟨BStateLe.refl _, fun _ h => by cases h⟩
            | cons a tl ihM =>
              intro s0 s2 es hm; rw [List.mapM_cons] at hm
              obtain ⟨ea, sm, hhd, hm⟩ := bBind_inv hm; obtain ⟨etl, s3, htl, hm⟩ := bBind_inv hm
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
              obtain ⟨ae, sm', hae, hret'⟩ := bBind_inv hhd; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret')
              obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgBigE_w hvm (fun _ h0 => by cases h0) hae
              obtain ⟨hle2, hpl2⟩ := ihM sm' s3 etl htl
              refine ⟨hle1.trans hle2, fun e he => ?_⟩
              rcases List.mem_cons.mp he with rfl | hmem
              · exact PeepLeaf_store_w (PeepLeaf_mono_w (le_refl _) hle2.base.nextLocal hpl1)
              · exact PeepLeaf_mono_w hle1.base.nextLocal (le_refl _) (hpl2 e hmem)
          obtain ⟨hleA, hplA⟩ := hMapObj as _ sA argEs hmap
          exact hFromLeaf rfl rfl (fun _ _ ho' => by cases ho')
            (peepLeaf_coerceBigE_w (hleM.trans hleA).base.nextLocal (fun _ h0 => by cases h0) hnwT (PeepLeaf_construct_w hplA) hco).2
        cases target with
        | bigNat => exact hObjCtor h
        | base rb =>
          cases rb with
          | «enum» _ =>
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
            exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho) (PeepLeaf_construct_w fun _ hm => by cases hm)
          | data d =>
            cases hD : cx.fast.datasArr[d]? with
            | none => simp only [hD] at h; exact False.elim (bLift_throw_false (st := st) h (fun _ _ => rfl))
            | some D =>
              simp only [hD] at h
              have hvdD := hvdT d rfl
              obtain ⟨D2, hD2, hctEq⟩ := fastRepEnvWordOk_datasArr_some_inv hfok hD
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
              obtain ⟨ci, fl, fEs, hci, hmap, rfl, rfl⟩ := hStepData h
                (dataCtorIdx_poly _ fun _ _ => ⟨_, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩) ⟨_, rfl⟩ (fun _ _ => rfl)
              have hctMem : (c.key, fl) ∈ D2.ctors := List.mem_of_getElem? (hctEq ▸ dataCtorIdxPub_sound hci)
              have hMapF : ∀ (xs : List ((Arg × Shape) × Nat)) (s0 s2 : BState) (es : List Lower.Expr),
                  (∀ p ∈ xs, p.1.2 ∈ fl) →
                  (xs.mapM (m := BLowerM) fun ((a, sh), fi) => do
                    let fr := cx.dataFieldRep d ci fi sh
                    let ae ← tArgBigE cx vm a fr
                    pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae else ae)) s0 = .ok (es, s2) →
                  BStateLe s0 s2 ∧ ∀ e ∈ es, PeepLeaf noW32 s0.base.nextLocal s2.base.nextLocal e := by
                intro xs; induction xs with
                | nil => intro s0 s2 es _ hm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm); exact ⟨BStateLe.refl _, fun _ h => by cases h⟩
                | cons p tl ihM =>
                  intro s0 s2 es hsub hm; rw [List.mapM_cons] at hm
                  obtain ⟨ea, sm, hhd, hm⟩ := bBind_inv hm; obtain ⟨etl, s3, htl, hm⟩ := bBind_inv hm
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
                  obtain ⟨ae, sm', hae, hret''⟩ := bBind_inv hhd; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret'')
                  have hshMem := hsub p List.mem_cons_self
                  have hrepEq := (fastRepEnvWordOk_dataField hfok hD2 hctMem).2 p.1.2 hshMem
                  have hnwF : noW32 = true → cx.dataFieldRep d ci p.2 p.1.2 ≠ .base .w32 := fun ht h32 => by
                    unfold BigCx.dataFieldRep at h32; rw [hrepEq] at h32
                    cases hr : repOf cx.base.P cx.base.cert cx.base.feat p.1.2 with
                    | w32 => exact hDatas ht d D2 c.key fl p.1.2 hD2 hvdD hctMem hshMem hr
                    | nat _ => rw [hr] at h32; split at h32 <;> cases h32
                    | _ => rw [hr] at h32; cases h32
                  obtain ⟨hle1, hpl1⟩ := peepLeaf_tArgBigE_w hvm hnwF hae
                  obtain ⟨hle2, hpl2⟩ := ihM sm' s3 etl (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) htl
                  refine ⟨hle1.trans hle2, fun e he => ?_⟩
                  rcases List.mem_cons.mp he with rfl | hmem
                  · split
                    · exact PeepLeaf_store_w (PeepLeaf_mono_w (le_refl _) hle2.base.nextLocal hpl1)
                    · exact PeepLeaf_mono_w (le_refl _) hle2.base.nextLocal hpl1
                  · exact PeepLeaf_mono_w hle1.base.nextLocal (le_refl _) (hpl2 e hmem)
              have hsubFl : ∀ p ∈ (as.zip fl).zipIdx, p.1.2 ∈ fl := fun p hp => by
                obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp; rw [List.getElem?_zipIdx] at hj
                cases hzj : (as.zip fl)[j]? with
                | none => simp [hzj] at hj
                | some q => simp only [hzj, Option.map_some, Option.some.injEq] at hj; rw [← hj]; exact (List.of_mem_zip (List.mem_of_getElem? hzj)).2
              obtain ⟨_, hplA⟩ := hMapF (as.zip fl).zipIdx st st' fEs hsubFl hmap
              refine hFromLeaf rfl rfl (fun _ _ ho => by cases ho) ?_
              split
              · exact PeepLeaf_store_w (PeepLeaf_construct_w hplA)
              · exact PeepLeaf_construct_w hplA
          | irr | nat _ | w8 | w16 | w32 | w64 | obj => exact hObjCtor h
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h1, _⟩ := bBind_inv h; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
  | proj x c i =>
    cases hlu : vm.lookup x with
    | none => simp only [hlu] at h; exact False.elim (bLift_throw_false h (fun _ _ => rfl))
    | some p =>
      rcases p with ⟨nx, rx⟩; simp only [hlu] at h
      cases rx with
      | bigNat =>
        dsimp only at h; split at h
        · obtain ⟨_, s1, h1, h⟩ := bBind_inv h
          have hle1 : BStateLe st s1 := by
            have aux : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) → (∀ s, fM s = bMarkBigNatPub s) → BStateLe st s1 :=
              fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); exact ⟨⟨le_refl _, le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩, by constructor <;> first | exact id | (intro _; rfl)⟩
            exact aux _ h1 (fun _ => rfl)
          split at h
          · obtain ⟨e0, s2, hco, hret⟩ := bBind_inv h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
            obtain ⟨_, hpl⟩ := peepLeaf_coerceBigE_w hle1.base.nextLocal (fun _ h0 => by cases h0) hnwT
              (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun y hy => by
                simp only [List.mem_singleton] at hy; subst hy; exact PeepLeaf_var_w nx) hco
            exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho) hpl
          · obtain ⟨tr, s2, htr, h⟩ := bBind_inv h; obtain ⟨e0, s3, hco, hret⟩ := bBind_inv h
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
            obtain ⟨hle2, _, hplTr⟩ := hTrapCase (fun _ h0 => by cases h0) (fun _ h0 => by cases h0) htr
              ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
            obtain ⟨_, hpl⟩ := peepLeaf_coerceBigE_w (hle1.trans hle2).base.nextLocal (fun _ h0 => by cases h0) hnwT
              (PeepLeaf_matchArms_w (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun y hy => by
                simp only [List.mem_singleton] at hy; subst hy; exact PeepLeaf_var_w nx) fun arm harm => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
                rcases harm with rfl | rfl
                · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm),
                    PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun y hy => by
                      simp only [List.mem_singleton] at hy; subst hy; exact PeepLeaf_var_w nx⟩
                · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), hplTr _ _⟩) hco
            exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho) hpl
        · obtain ⟨tr, s1, htr, hret⟩ := bBind_inv h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
          obtain ⟨_, _, hplTr⟩ := hTrapCase hnwT hvdT htr
            ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
          exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho) (hplTr _ _)
      | base rb =>
        cases rb with
        | nat _ | w8 | w16 =>
          dsimp only at h; split at h
          · split at h
            · exact hStepDown h (fun _ _ _ _ _ _ _ => rfl)
            · obtain ⟨tr, s1, htr, h⟩ := bBind_inv h; obtain ⟨e0, s2, hco, hret⟩ := bBind_inv h
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
              obtain ⟨hle1, _, hplTr⟩ := hTrapCase (fun _ h0 => by cases h0) (fun _ h0 => by cases h0) htr
                ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
              obtain ⟨_, hpl⟩ := peepLeaf_coerceBigE_w hle1.base.nextLocal (fun _ h0 => by cases h0) hnwT
                (PeepLeaf_matchArms_w (PeepLeaf_var_w nx) fun arm harm => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
                  rcases harm with rfl | rfl
                  · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), hplTr _ _⟩
                  · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_binary_w .sub (PeepLeaf_var_w nx) (PeepLeaf_lit_w (by decide))⟩) hco
              exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho) hpl
          · obtain ⟨tr, s1, htr, hret⟩ := bBind_inv h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
            obtain ⟨_, _, hplTr⟩ := hTrapCase hnwT hvdT htr
              ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
            exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho) (hplTr _ _)
        | data d =>
          cases hD : cx.fast.datasArr[d]? with
          | none => simp only [hD] at h; exact False.elim (bLift_throw_false h (fun _ _ => rfl))
          | some D =>
            simp only [hD] at h
            have hvdD := hvmValid (x, nx, .base (.data d)) (mem_of_lookup_eq_some_w hlu) d rfl
            obtain ⟨D2, hD2, hctEq⟩ := fastRepEnvWordOk_datasArr_some_inv hfok hD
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
                (∀ m' s0 e0 s1, fT cx target m' s0 = .ok (e0, s1) → ∀ lo hi, PeepLeaf noW32 lo hi e0) →
                PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (∀ nm d', xOff? = some (nm, d') → d' ≤ 256) ∧
                ((∀ wop as', Rhs.proj x c i = .prim (.word .w32 wop) as' → isTakesU32PrimOp (.word .w32 wop) = false) → noTakesU32Args res = true) := by
              intro fD fF fT h0 hfD hfF hfT; rw [hfD] at h0
              cases hci : dataCtorIdxPub D c with
              | none =>
                simp only [hci] at h0; obtain ⟨tr, s1, htr, hret⟩ := bBind_inv h0; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho) (hfT _ _ _ _ htr _ _)
              | some cf =>
                rcases cf with ⟨ci, fl⟩; simp only [hci] at h0
                cases hce : cx.fast.ctorEntry? cx.base.P c with
                | none =>
                  simp only [hce] at h0; obtain ⟨tr, s1, htr, hret⟩ := bBind_inv h0; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                  exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho) (hfT _ _ _ _ htr _ _)
                | some ie =>
                  rcases ie with ⟨idx, entry⟩; simp only [hce] at h0
                  cases hfl : fl[i]? with
                  | none =>
                    simp only [hfl] at h0; obtain ⟨tr, s1, htr, hret⟩ := bBind_inv h0; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                    exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho) (hfT _ _ _ _ htr _ _)
                  | some sh =>
                    simp only [hfl] at h0
                    obtain ⟨q, sQ, hq, h0⟩ := bBind_inv h0; obtain ⟨rfl, rfl, hleQ⟩ := bFreshLocal_stateLe hq hfF
                    obtain ⟨body, sB, hco, hret⟩ := bBind_inv h0; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                    have hctMem : (c, fl) ∈ D2.ctors := List.mem_of_getElem? (hctEq ▸ dataCtorIdxPub_sound hci)
                    have hshMem : sh ∈ fl := List.mem_of_getElem? hfl
                    have hrepEq := (fastRepEnvWordOk_dataField hfok hD2 hctMem).2 sh hshMem
                    have hnwF : noW32 = true → cx.dataFieldRep d ci i sh ≠ .base .w32 := fun ht h32 => by
                      unfold BigCx.dataFieldRep at h32; rw [hrepEq] at h32
                      cases hr : repOf cx.base.P cx.base.cert cx.base.feat sh with
                      | w32 => exact hDatas ht d D2 c fl sh hD2 hvdD hctMem hshMem hr
                      | nat _ => rw [hr] at h32; split at h32 <;> cases h32
                      | _ => rw [hr] at h32; cases h32
                    have hbody0 : PeepLeaf noW32 (st.base.nextLocal + 1) (st.base.nextLocal + 1)
                        (if cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci i sh) then Aiur.Generic.Expr.load (vE (localName st.base.nextLocal)) else vE (localName st.base.nextLocal)) := by
                      split
                      · exact PeepLeaf_load_w (PeepLeaf_var_w _)
                      · exact PeepLeaf_var_w _
                    obtain ⟨hleB, hplB⟩ := peepLeaf_coerceBigE_w (le_refl _) hnwF hnwT hbody0 hco
                    have hScrut : PeepLeaf noW32 st.base.nextLocal sB.base.nextLocal
                        (if cx.isPtrData d then match lookupLoaded loaded x d with | some vx => vE vx | none => Aiur.Generic.Expr.load (vE nx) else vE nx) := by
                      split
                      · split
                        · exact PeepLeaf_var_w _
                        · exact PeepLeaf_load_w (PeepLeaf_var_w nx)
                      · exact PeepLeaf_var_w nx
                    have hPats : ∀ (ls : List Nat),
                        let ps := ls.map fun j => if j = i then Aiur.Generic.Pattern.bind (localName st.base.nextLocal) else .wildcard
                        Peephole.isSimplePatList ps = true ∧ isSimplePatList ps = true ∧
                        ∀ k, st.base.nextLocal + 1 ≤ k → localName k ∉ Peephole.patBoundNamesList ps := by
                      intro ls; induction ls with
                      | nil => exact ⟨rfl, rfl, fun _ _ hm => by cases hm⟩
                      | cons j tl ihP =>
                        simp only [List.map_cons]; by_cases hj : j = i
                        · simp only [hj, ↓reduceIte, Peephole.isSimplePatList, Peephole.isSimplePat,
                            isSimplePatList, isSimplePat, Peephole.patBoundNamesList, Peephole.patBoundNames,
                            List.cons_append, List.nil_append, Bool.true_and, ihP.1, ihP.2.1, true_and]
                          intro k hk hm; rcases List.mem_cons.mp hm with heq | htl
                          · have := localName_inj heq; omega
                          · exact ihP.2.2 k hk htl
                        · simp only [hj, ↓reduceIte, Peephole.isSimplePatList, Peephole.isSimplePat,
                            isSimplePatList, isSimplePat, Peephole.patBoundNamesList, Peephole.patBoundNames,
                            List.nil_append, Bool.true_and, ihP.1, ihP.2.1, true_and]; exact ihP.2.2
                    have hp := hPats (List.range entry.arity)
                    refine hFromLeaf rfl rfl (fun _ _ ho => by cases ho) (PeepLeaf_matchArms_w hScrut fun arm harm => ?_)
                    simp only [List.mem_singleton] at harm; subst harm
                    exact ⟨by simp [Peephole.isSimplePat, hp.1], by simp [isSimplePat, hp.2.1],
                      st.base.nextLocal + 1, sB.base.nextLocal, Nat.le_succ _, le_refl _,
                      (fun k hk _ hm => hp.2.2 k hk (by simpa [Peephole.patBoundNames] using hm)), hplB⟩
            exact hStepProj h (dataCtorIdx_poly _ fun _ _ => ⟨_, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩) (fun _ => rfl)
              (fun _ _ _ _ htr => (hTrapCase hnwT hvdT htr ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2.2)
        | obj =>
          obtain ⟨_, s1, h1, h⟩ := bBind_inv h
          obtain ⟨rfl, hle1⟩ := bMark_stateLe h1 (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          split at h
          · obtain ⟨_, s2, h2, h⟩ := bBind_inv h
            have hle2 : BStateLe { st with base := { st.base with demand := { st.base.demand with needObj := true } } } s2 := by
              have aux : ∀ (fM : BLowerM Unit), fM { st with base := { st.base with demand := { st.base.demand with needObj := true } } } = .ok ((), s2) →
                  (∀ s, fM s = .ok ((), { s with needBigNat := true, needKlimbsToObj := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  BStateLe { st with base := { st.base with demand := { st.base.demand with needObj := true } } } s2 :=
                fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                                   exact ⟨⟨le_refl _, le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩, by constructor <;> first | exact id | (intro _; rfl)⟩
              exact aux _ h2 (fun _ => rfl)
            have hnl2 : s2.base.nextLocal = st.base.nextLocal := by
              have aux : ∀ (fM : BLowerM Unit), fM { st with base := { st.base with demand := { st.base.demand with needObj := true } } } = .ok ((), s2) →
                  (∀ s, fM s = .ok ((), { s with needBigNat := true, needKlimbsToObj := true, base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  s2.base.nextLocal = st.base.nextLocal := fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
              exact aux _ h2 (fun _ => rfl)
            obtain ⟨qn, sQ, hq, h⟩ := bBind_inv h; obtain ⟨rfl, rfl, hleQ⟩ := bFreshLocal_stateLe hq (fun _ => rfl)
            obtain ⟨qbn, sQbn, hqbn, h⟩ := bBind_inv h; obtain ⟨rfl, rfl, hleQbn⟩ := bFreshLocal_stateLe hqbn (fun _ => rfl)
            obtain ⟨tr, sTr, htr, h⟩ := bBind_inv h; obtain ⟨e0, sCo, hco, hret⟩ := bBind_inv h
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
            obtain ⟨hleTr, _, hplTr⟩ := hTrapCase (fun _ h0 => by cases h0) (fun _ h0 => by cases h0) htr
              ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
            obtain ⟨_, hpl⟩ := peepLeaf_coerceBigE_w ((((hle1.trans hle2).trans hleQ).trans hleQbn).trans hleTr).base.nextLocal
              (fun _ h0 => by cases h0) hnwT
              (PeepLeaf_matchArms_w (PeepLeaf_var_w nx) fun arm harm => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
                rcases harm with rfl | rfl | rfl
                · refine ⟨rfl, rfl, sTr.base.nextLocal, sTr.base.nextLocal, by have := (((hle1.trans hle2).trans hleQ).trans hleQbn).trans hleTr; exact this.base.nextLocal, le_refl _,
                    (fun _ hk1 hk2 _ => by omega), PeepLeaf_matchArms_w (PeepLeaf_var_w _) fun a2 ha2 => ?_⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2
                  rcases ha2 with rfl | rfl
                  · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), hplTr _ _⟩
                  · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm),
                      PeepLeaf_construct_w fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_binary_w .sub (PeepLeaf_var_w _) (PeepLeaf_lit_w (by decide))⟩
                · refine ⟨rfl, rfl, sTr.base.nextLocal, sTr.base.nextLocal, by have := (((hle1.trans hle2).trans hleQ).trans hleQbn).trans hleTr; exact this.base.nextLocal, le_refl _,
                    (fun _ hk1 hk2 _ => by omega), PeepLeaf_matchArms_w (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
                      simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_var_w _) fun a2 ha2 => ?_⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2
                  rcases ha2 with rfl | rfl
                  · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm),
                      PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
                        simp only [List.mem_singleton] at hx; subst hx
                        exact PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun y hy => by
                          simp only [List.mem_singleton] at hy; subst hy; exact PeepLeaf_var_w _⟩
                  · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), hplTr _ _⟩
                · exact ⟨rfl, rfl, _, _, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), hplTr _ _⟩) hco
            exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho) hpl
          · obtain ⟨e0, sCo, hco, hret⟩ := bBind_inv h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
            obtain ⟨_, hpl⟩ := peepLeaf_coerceBigE_w hle1.base.nextLocal (fun _ h0 => by cases h0) hnwT (PeepLeaf_projE_w _ nx c i) hco
            exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho) hpl
        | irr | w32 | w64 | «enum» _ =>
          obtain ⟨tr, s1, htr, hret⟩ := bBind_inv h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
          obtain ⟨_, _, hplTr⟩ := hTrapCase hnwT hvdT htr
            ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
          exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho) (hplTr _ _)
  | prim op as =>
    have hFall : (do let e0 ← tPrimBigE cx vm op as target; pure (e0, none)) st = .ok ((res, xOff?), st') →
        PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (∀ nm d, xOff? = some (nm, d) → d ≤ 256) ∧
        ((∀ wop as', Rhs.prim op as = .prim (.word .w32 wop) as' → isTakesU32PrimOp (.word .w32 wop) = false) → noTakesU32Args res = true) := fun h0 => by
      obtain ⟨e0, s1, hp, hret⟩ := bBind_inv h0; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
      obtain ⟨_, hpi, hnt⟩ := peepInv_tPrimBigE_w (fsh := fsh) hvm hnwT (fun ht w wop hop => hnwOp ht w wop as (congrArg (Rhs.prim · as) hop))
        (fun hop ht a b has => by
          subst hop; subst has
          exact ⟨fun x nm rx _ hlu => hvmRep x nm rx hlu, fun x nm rx _ hlu => hvmRep x nm rx hlu, hNatAdd a b rfl ht⟩) hp
      refine ⟨hpi, (fun _ _ ho => by cases ho), fun hnot7 => hnt ?_⟩
      cases op with
      | word w wop =>
        cases w with
        | w32 => exact hnot7 wop as rfl
        | w8 | w16 | w64 => rfl
      | _ => rfl
    have hAddOff : ∀ (x : Var) (k : Nat),
        (match offs.lookup x with
         | some (baseNm, d) =>
           if k ≤ d then
             if k == d then pure (vE baseNm, some (baseNm, 0))
             else pure (subE (vE baseNm) (litE (d - k)), some (baseNm, d - k))
           else do let e0 ← tPrimBigE cx vm op as target; pure (e0, none)
         | none => do let e0 ← tPrimBigE cx vm op as target; pure (e0, none)) st = .ok ((res, xOff?), st') →
        PeepInv noW32 st.base.nextLocal st'.base.nextLocal res ∧ (∀ nm d, xOff? = some (nm, d) → d ≤ 256) ∧
        ((∀ wop as', Rhs.prim op as = .prim (.word .w32 wop) as' → isTakesU32PrimOp (.word .w32 wop) = false) → noTakesU32Args res = true) := fun x k h0 => by
      cases hlu : offs.lookup x with
      | none => rw [hlu] at h0; exact hFall h0
      | some bd =>
        rcases bd with ⟨baseNm, d⟩; rw [hlu] at h0
        have hd256 : d ≤ 256 := hoffs256 (x, baseNm, d) (mem_of_lookup_eq_some_w hlu)
        dsimp only at h0; split at h0
        · split at h0
          · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
            exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho; omega) (PeepLeaf_var_w baseNm)
          · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
            exact hFromLeaf rfl rfl (fun _ _ ho => by cases ho; omega)
              (PeepLeaf_binary_w .sub (PeepLeaf_var_w baseNm) (PeepLeaf_lit_w (by unfold natLimit; omega)))
        · exact hFall h0
    dsimp only at h
    split at h
    · rename_i x _
      split at h
      · cases hlu : vm.lookup x with
        | none => simp only [hlu] at h; exact hFall h
        | some p =>
          rcases p with ⟨nx, rx⟩; simp only [hlu] at h; split at h
          · exact hStepDown h (fun _ _ _ _ _ _ _ => rfl)
          · exact hFall h
      · exact hFall h
    · rename_i x _
      split at h
      · cases hlu : vm.lookup x with
        | none => simp only [hlu] at h; exact hFall h
        | some p =>
          rcases p with ⟨nx, rx⟩; simp only [hlu] at h; split at h
          · exact hStepDown h (fun _ _ _ _ _ _ _ => rfl)
          · exact hFall h
      · exact hFall h
    · exact hAddOff _ _ h
    · exact hAddOff _ _ h
    · exact hFall h
  | call f as =>
    cases hfun : cx.base.P.fun? f with
    | none => simp only [hfun] at h; exact False.elim (bLift_throw_false h (fun _ _ => rfl))
    | some fd =>
      simp only [hfun] at h
      by_cases hsz : f < cx.base.P.size
      · simp only [hsz, ↓reduceIte] at h
        by_cases har : (as.length == fd.params.length) = true
        · simp only [har, ↓reduceIte] at h
          obtain ⟨argEs, sA, hmap, h⟩ := bBind_inv h; obtain ⟨e0, sC, hco, hret⟩ := bBind_inv h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
          obtain ⟨hleA, hplA⟩ := peepLeaf_mapM_tArgBigE_w hvm (fun ht p hp => by
            obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
            rw [← hqEq]; exact (hFunReps ht f fd hfun hsz).2 q hq) hmap
          have hhd := takesU32Args_of_head_w (funName_head_w f) (by decide) (by decide) (by decide)
          have hCallInv : PeepInv noW32 st.base.nextLocal sA.base.nextLocal (callE (funName f) argEs) :=
            PeepInv_callNonTakes_w hhd.1 hhd.2.2.1 hhd.2.2.2.1 hhd.2.2.2.2 (fun _ => hhd.2.1)
              (fun x hx => PeepLeaf_toPeepInv_w (hplA x hx))
          have hCallL56 : Peephole.allLitsLt natLimit (callE (funName f) argEs) = true :=
            allLitsLtList_iff_w.mpr fun x hx => (hplA x hx).lits56
          have hCallNT : noTakesU32Args (callE (funName f) argEs) = true := by
            simp only [callE, noTakesU32Args, hhd.1, Bool.not_false, Bool.true_and]
            exact noTakesU32ArgsList_iff.mpr fun x hx => (hplA x hx).noTakes
          obtain ⟨_, hpi, hnt⟩ := peepInv_coerceBigE_w hleA.base.nextLocal (fun ht => (hFunReps ht f fd hfun hsz).1) hnwT
            hCallInv (fun _ _ => hCallL56) hco
          exact ⟨hpi, (fun _ _ ho => by cases ho), fun _ => hnt hCallNT⟩
        · simp only [har, Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨_, _, h1, _⟩ := bBind_inv h; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
      · simp only [hsz, ↓reduceIte] at h; obtain ⟨_, _, h1, _⟩ := bBind_inv h; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))

private theorem peepInv_tCaseBigE_w {cx : BigCx} {noW32 : Bool} {lo : Nat}
    {nx : String} {rx retR : BigRep} {altEs : List (CtorKey × Lower.Expr)} {dE : Option Lower.Expr}
    {st st' : BState} {res : Lower.Expr}
    (hfok : fastRepEnvWordOk cx.base.P cx.base.cert cx.base.feat cx.fast = true)
    (hDatas : noW32 = true → ∀ d D k fl sh, cx.base.cert.data? d = some D →
      validData cx.base.P cx.base.cert d = true → (k, fl) ∈ D.ctors → sh ∈ fl → cx.base.rep sh ≠ .w32)
    (_hlo : lo ≤ st.base.nextLocal)
    (hnwRx : noW32 = true → rx ≠ .base .w32)
    (hnwRet : noW32 = true → retR ≠ .base .w32)
    (hvdRet : ∀ d, retR = .base (.data d) → validData cx.base.P cx.base.cert d = true)
    (hAlts : ∀ p ∈ altEs, PeepInv noW32 lo st.base.nextLocal p.2)
    (hD : ∀ de, dE = some de → PeepInv noW32 lo st.base.nextLocal de)
    (h : tCaseBigE cx nx rx retR altEs dE st = .ok (res, st')) :
    BStateLe st st' ∧ PeepInv noW32 lo st'.base.nextLocal res := by
  have hle := (tCaseBigE_spec h).1
  refine ⟨hle, ?_⟩
  set firsts := Lower.firstPerKey [] altEs
  have hFirstSub : ∀ p ∈ firsts, p ∈ altEs := by
    have aux : ∀ (acc xs : List (CtorKey × Lower.Expr)) (p : CtorKey × Lower.Expr),
        p ∈ Lower.firstPerKey acc xs → p ∈ acc ∨ p ∈ xs := by
      intro acc xs; induction xs generalizing acc with
      | nil => intro p hm; unfold Lower.firstPerKey at hm; exact Or.inl (List.mem_reverse.mp hm)
      | cons hd tl ih =>
        intro p hm; unfold Lower.firstPerKey at hm; split at hm
        · rcases ih acc p hm with ha | ht
          · exact Or.inl ha
          · exact Or.inr (List.mem_cons_of_mem _ ht)
        · rcases ih (hd :: acc) p hm with ha | ht
          · rcases List.mem_cons.mp ha with rfl | ha'
            · exact Or.inr List.mem_cons_self
            · exact Or.inl ha'
          · exact Or.inr (List.mem_cons_of_mem _ ht)
    intro p hp
    rcases aux [] altEs p hp with h0 | h1
    · cases h0
    · exact h1
  have hTrap : ∀ {fT : BigCx → BigRep → String → BLowerM Lower.Expr} {msg : String} {s0 s1 : BState} {e0 : Lower.Expr},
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
      BStateLe s0 s1 ∧ s1.base.nextLocal = s0.base.nextLocal ∧ ∀ lo' hi', PeepLeaf noW32 lo' hi' e0 := by
    intro fT msg s0 s1 e0 ht ⟨fD, hTDef, hDDef⟩
    exact peepLeaf_bTrapE_w hfok hDatas hnwRet hvdRet ht hTDef hDDef
  unfold tCaseBigE at h
  have hFb : ∀ {fK : Lower.Expr → BLowerM Lower.Expr} {fT : BigCx → BigRep → String → BLowerM Lower.Expr},
      (match dE with | some e => (pure e : BLowerM Lower.Expr) >>= fK | none => fT cx retR "no alternative" >>= fK) st = .ok (res, st') →
      (∀ s0 s1 e0, fT cx retR "no alternative" s0 = .ok (e0, s1) → BStateLe s0 s1 ∧ s1.base.nextLocal = s0.base.nextLocal ∧ ∀ lo' hi', PeepLeaf noW32 lo' hi' e0) →
      ∃ fb s1, BStateLe st s1 ∧ s1.base.nextLocal = st.base.nextLocal ∧ PeepInv noW32 lo st.base.nextLocal fb ∧ fK fb s1 = .ok (res, st') := by
    intro fK fT h0 hTr
    cases dE with
    | some de =>
      obtain ⟨fb, s1, h1, hk⟩ := bBind_inv h0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
      exact ⟨de, st, BStateLe.refl _, rfl, hD de rfl, hk⟩
    | none =>
      obtain ⟨fb, s1, h1, hk⟩ := bBind_inv h0; obtain ⟨hle1, hnl1, hpl1⟩ := hTr st s1 fb h1
      exact ⟨fb, s1, hle1, hnl1, PeepLeaf_toPeepInv_w (hpl1 lo st.base.nextLocal), hk⟩
  obtain ⟨fb, sFb, hleFb, hnlFb, hpiFb, h⟩ := hFb h fun _ _ _ ht => hTrap ht
    ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
  dsimp +zetaHave only at h
  have hPick : ∀ {fT : BigCx → BigRep → String → BLowerM Lower.Expr} {ok : Option CtorKey} {sA sB : BState} {eP : Lower.Expr},
      (match ok with
       | some k => pure (((firsts.find? (fun p : CtorKey × Lower.Expr => p.1 == k)).map (fun p : CtorKey × Lower.Expr => p.2)).getD fb)
       | none => fT cx retR "unpinned Nat literal under case") sA = .ok (eP, sB) →
      (∀ s0 s1 e0, fT cx retR "unpinned Nat literal under case" s0 = .ok (e0, s1) → BStateLe s0 s1 ∧ s1.base.nextLocal = s0.base.nextLocal ∧ ∀ lo' hi', PeepLeaf noW32 lo' hi' e0) →
      sB.base.nextLocal = sA.base.nextLocal ∧ PeepInv noW32 lo st.base.nextLocal eP := by
    intro fT ok sA sB eP hp hTr
    cases ok with
    | none => obtain ⟨_, hnl, hpl⟩ := hTr sA sB eP hp; exact ⟨hnl, PeepLeaf_toPeepInv_w (hpl lo st.base.nextLocal)⟩
    | some k =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp)
      refine ⟨rfl, ?_⟩
      cases hf : firsts.find? (fun p : CtorKey × Lower.Expr => p.1 == k) with
      | none => exact hpiFb
      | some p => exact hAlts p (hFirstSub p (List.mem_of_find?_eq_some hf))
  cases rx with
  | bigNat =>
    obtain ⟨_, sB, _, h⟩ := bBind_inv h; obtain ⟨zBody, sZ, hz, h⟩ := bBind_inv h
    obtain ⟨sBody, sS, hs, h⟩ := bBind_inv h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨_, hpiZ⟩ := hPick hz fun _ _ _ ht => hTrap ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
    obtain ⟨_, hpiS⟩ := hPick hs fun _ _ _ ht => hTrap ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
    refine PeepInv_matchArms_w (PeepLeaf_toPeepInv_w (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_var_w nx)) fun arm harm => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
    rcases harm with rfl | rfl
    · exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by cases hm), hpiS⟩
    · exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by cases hm), hpiZ⟩
  | base rb =>
    cases rb with
    | irr =>
      dsimp only at h
      exact PeepLeaf_toPeepInv_w ((hTrap h ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2.2 lo st'.base.nextLocal)
    | nat _ | w8 | w16 =>
      obtain ⟨zBody, sZ, hz, h⟩ := bBind_inv h; obtain ⟨sBody, sS, hs, h⟩ := bBind_inv h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨_, hpiZ⟩ := hPick hz fun _ _ _ ht => hTrap ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
      obtain ⟨_, hpiS⟩ := hPick hs fun _ _ _ ht => hTrap ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
      refine PeepInv_matchArms_w (PeepLeaf_toPeepInv_w (PeepLeaf_var_w nx)) fun arm harm => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
      rcases harm with rfl | rfl
      · exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by cases hm), hpiZ⟩
      · exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by cases hm), hpiS⟩
    | w32 =>
      obtain ⟨zBody, sZ, hz, h⟩ := bBind_inv h; obtain ⟨sBody, sS, hs, h⟩ := bBind_inv h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨_, hpiZ⟩ := hPick hz fun _ _ _ ht => hTrap ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
      obtain ⟨_, hpiS⟩ := hPick hs fun _ _ _ ht => hTrap ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
      have hnf : noW32 = false := Bool.eq_false_iff.mpr fun ht => hnwRx ht rfl
      refine PeepInv_matchArms_w (PeepLeaf_toPeepInv_w (PeepLeaf_callPlain_w (by decide) (by decide) (by decide)
        (fun ht => by rw [hnf] at ht; cases ht) fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          exact PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun ht => by rw [hnf] at ht; cases ht) fun y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact PeepLeaf_var_w nx)) fun arm harm => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
      rcases harm with rfl | rfl
      · exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by cases hm), hpiZ⟩
      · exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by cases hm), hpiS⟩
    | w64 =>
      obtain ⟨_, sM, _, h⟩ := bBind_inv h; obtain ⟨zBody, sZ, hz, h⟩ := bBind_inv h
      obtain ⟨sBody, sS, hs, h⟩ := bBind_inv h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨_, hpiZ⟩ := hPick hz fun _ _ _ ht => hTrap ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
      obtain ⟨_, hpiS⟩ := hPick hs fun _ _ _ ht => hTrap ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
      refine PeepInv_matchArms_w (PeepLeaf_toPeepInv_w (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_var_w nx)) fun arm harm => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at harm
      rcases harm with rfl | rfl
      · exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by cases hm), hpiZ⟩
      · exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by cases hm), hpiS⟩
    | «enum» ind =>
      cases hE : cx.base.cert.enum? ind with
      | none => simp only [hE] at h; exact False.elim (bLift_throw_false h (fun _ _ => rfl))
      | some ks =>
        simp only [hE] at h; obtain ⟨arms, sA, hmap, h⟩ := bBind_inv h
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
        change ((if (firsts.filterMap g ++ dfltArm).isEmpty = true then _ else pure (matchE (vE nx) (firsts.filterMap g ++ dfltArm))) : BLowerM Lower.Expr) sFb = .ok (res, st') at h
        by_cases hemp : (firsts.filterMap g ++ dfltArm).isEmpty = true
        · simp only [hemp, ↓reduceIte] at h
          exact PeepLeaf_toPeepInv_w ((hTrap h ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2.2 lo st'.base.nextLocal)
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          refine PeepInv_matchArms_w (PeepLeaf_toPeepInv_w (PeepLeaf_var_w nx)) fun arm harm => ?_
          rcases List.mem_append.mp harm with h1 | h2
          · obtain ⟨p, hpMem, hgp⟩ := List.mem_filterMap.mp h1; dsimp only [g] at hgp
            split at hgp
            · cases hce : cx.fast.ctorEntry? cx.base.P p.1 with
              | none => simp [hce] at hgp
              | some ie =>
                rcases ie with ⟨idx, entry⟩; simp only [hce, Option.some.injEq] at hgp; subst hgp
                exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by cases hm), hAlts p (hFirstSub p hpMem)⟩
            · cases hgp
          · cases hd : dE with
            | none => simp [dfltArm, hd] at h2
            | some de =>
              simp only [dfltArm, hd, List.mem_singleton] at h2; subst h2
              exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by cases hm), hD de hd⟩
    | data did =>
      cases hD0 : cx.fast.datasArr[did]? with
      | none => simp only [hD0] at h; exact False.elim (bLift_throw_false h (fun _ _ => rfl))
      | some D =>
        simp only [hD0] at h; obtain ⟨arms, sA, hmap, h⟩ := bBind_inv h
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
        change ((if (firsts.filterMap g ++ dfltArm).isEmpty = true then _ else pure (matchE (vE nx) (firsts.filterMap g ++ dfltArm))) : BLowerM Lower.Expr) sFb = .ok (res, st') at h
        by_cases hemp : (firsts.filterMap g ++ dfltArm).isEmpty = true
        · simp only [hemp, ↓reduceIte] at h
          exact PeepLeaf_toPeepInv_w ((hTrap h ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩).2.2 lo st'.base.nextLocal)
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          refine PeepInv_matchArms_w (PeepLeaf_toPeepInv_w (PeepLeaf_var_w nx)) fun arm harm => ?_
          rcases List.mem_append.mp harm with h1 | h2
          · obtain ⟨p, hpMem, hgp⟩ := List.mem_filterMap.mp h1; dsimp only [g] at hgp
            split at hgp
            · cases hce : cx.fast.ctorEntry? cx.base.P p.1 with
              | none => simp [hce] at hgp
              | some ie =>
                rcases ie with ⟨idx, entry⟩; simp only [hce, Option.some.injEq] at hgp; subst hgp
                have hrw := isSimplePat_replicate_wild_w entry.arity
                exact ⟨by simp [Peephole.isSimplePat, hrw.1], by simp [isSimplePat, hrw.2.1],
                  lo, st.base.nextLocal, le_refl _, hle.base.nextLocal,
                  (fun _ _ _ hm => by simp [Peephole.patBoundNames, hrw.2.2] at hm), hAlts p (hFirstSub p hpMem)⟩
            · cases hgp
          · cases hd : dE with
            | none => simp [dfltArm, hd] at h2
            | some de =>
              simp only [dfltArm, hd, List.mem_singleton] at h2; subst h2
              exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by cases hm), hD de hd⟩
    | obj =>
      obtain ⟨_, sM, hM, h⟩ := bBind_inv h
      obtain ⟨rfl, _⟩ := bMark_stateLe hM (fun _ _ => rfl) (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨erTr, sE, her, h⟩ := bBind_inv h; obtain ⟨stTr, sSt, hst, h⟩ := bBind_inv h
      obtain ⟨_, hnlE, hplEr⟩ := hTrap her ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
      obtain ⟨_, hnlSt, hplSt⟩ := hTrap hst ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
      have hCtorArms : ∀ arm ∈ Lower.ctorArms ⟨cx.base.P⟩ firsts,
          Peephole.isSimplePat arm.1 = true ∧ isSimplePat arm.1 = true ∧ Peephole.patBoundNames arm.1 = [] ∧ PeepInv noW32 lo st.base.nextLocal arm.2 := by
        have aux : ∀ xs : List (CtorKey × Lower.Expr), (∀ p ∈ xs, PeepInv noW32 lo st.base.nextLocal p.2) →
            ∀ arm ∈ Lower.ctorArms ⟨cx.base.P⟩ xs,
              Peephole.isSimplePat arm.1 = true ∧ isSimplePat arm.1 = true ∧ Peephole.patBoundNames arm.1 = [] ∧ PeepInv noW32 lo st.base.nextLocal arm.2 := by
          intro xs; induction xs with
          | nil => intro _ _ hm; cases hm
          | cons hd tl ihC =>
            intro hall arm harm; unfold Lower.ctorArms at harm
            cases hce : Lower.Cx.ctorEntry? ⟨cx.base.P⟩ hd.1 with
            | none => simp only [hce] at harm; exact ihC (fun p hp => hall p (List.mem_cons_of_mem _ hp)) arm harm
            | some ie =>
              rcases ie with ⟨idx, entry⟩; simp only [hce, List.mem_cons] at harm
              rcases harm with rfl | htl
              · have hrw := isSimplePat_replicate_wild_w entry.arity
                exact ⟨by simp [pC, Peephole.isSimplePat, hrw.1], by simp [pC, isSimplePat, hrw.2.1],
                  by simp [pC, Peephole.patBoundNames, hrw.2.2], hall hd List.mem_cons_self⟩
              · exact ihC (fun p hp => hall p (List.mem_cons_of_mem _ hp)) arm htl
        exact aux firsts fun p hp => hAlts p (hFirstSub p hp)
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        refine PeepInv_matchArms_w (PeepLeaf_toPeepInv_w (PeepLeaf_var_w nx)) fun arm harm => ?_
        rcases List.mem_append.mp harm with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨hs1, hs2, hbn, hpi⟩ := hCtorArms arm h1
            exact ⟨hs1, hs2, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by rw [hbn] at hm; cases hm), hpi⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl
            · exact ⟨rfl, rfl, lo, sSt.base.nextLocal, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_toPeepInv_w (hplEr _ _)⟩
            · exact ⟨rfl, rfl, lo, sSt.base.nextLocal, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_toPeepInv_w (hplSt _ _)⟩
        · cases hd : dE with
          | none => simp [hd] at h3
          | some de =>
            simp only [hd, List.mem_singleton] at h3; subst h3
            exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by cases hm), hD de hd⟩
      · obtain ⟨_, sB, hB, h⟩ := bBind_inv h
        have hnlB : sB.base.nextLocal = st.base.nextLocal := by
          have aux : ∀ (fM : BLowerM Unit), fM sSt = .ok ((), sB) → (∀ s, fM s = bMarkBigNatPub s) → sB.base.nextLocal = sSt.base.nextLocal :=
            fun fM hf hd => by rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
          rw [aux _ hB (fun _ => rfl), hnlSt, hnlE, hnlFb]
        obtain ⟨q, sQ, hq, h⟩ := bBind_inv h; obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe hq (fun _ => rfl)
        obtain ⟨qbn, sQbn, hqbn, h⟩ := bBind_inv h; obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe hqbn (fun _ => rfl)
        obtain ⟨zBody, sZ, hz, h⟩ := bBind_inv h; obtain ⟨sBody, sS, hs, h⟩ := bBind_inv h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        obtain ⟨_, hpiZ⟩ := hPick hz fun _ _ _ ht => hTrap ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
        obtain ⟨_, hpiS⟩ := hPick hs fun _ _ _ ht => hTrap ht ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
        refine PeepInv_matchArms_w (PeepLeaf_toPeepInv_w (PeepLeaf_var_w nx)) fun arm harm => ?_
        rcases List.mem_append.mp harm with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨hs1, hs2, hbn, hpi⟩ := hCtorArms arm h1
            exact ⟨hs1, hs2, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by rw [hbn] at hm; cases hm), hpi⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl | rfl | rfl
            · refine ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun k _ hk2 hm => ?_),
                PeepInv_matchArms_w (PeepLeaf_toPeepInv_w (PeepLeaf_var_w _)) fun a2 ha2 => ?_⟩
              · simp only [pN, Peephole.patBoundNames, Peephole.patBoundNamesList, List.append_nil, List.mem_singleton] at hm
                have := localName_inj hm; omega
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2
                rcases ha2 with rfl | rfl
                · exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), hpiZ⟩
                · exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), hpiS⟩
            · refine ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun k _ hk2 hm => ?_),
                PeepInv_matchArms_w (PeepLeaf_toPeepInv_w (PeepLeaf_callPlain_w (by decide) (by decide) (by decide) (fun _ => by decide) fun x hx => by
                  simp only [List.mem_singleton] at hx; subst hx; exact PeepLeaf_var_w _)) fun a2 ha2 => ?_⟩
              · simp only [pC, Peephole.patBoundNames, Peephole.patBoundNamesList, List.append_nil, List.mem_singleton] at hm
                have := localName_inj hm; omega
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2
                rcases ha2 with rfl | rfl
                · exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), hpiS⟩
                · exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), hpiZ⟩
            · exact ⟨rfl, rfl, lo, sS.base.nextLocal, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_toPeepInv_w (hplEr _ _)⟩
            · exact ⟨rfl, rfl, lo, sS.base.nextLocal, le_refl _, le_refl _, (fun _ _ _ hm => by cases hm), PeepLeaf_toPeepInv_w (hplSt _ _)⟩
        · cases hd : dE with
          | none => simp [hd] at h3
          | some de =>
            simp only [hd, List.mem_singleton] at h3; subst h3
            exact ⟨rfl, rfl, lo, st.base.nextLocal, le_refl _, hle.base.nextLocal, (fun _ _ _ hm => by cases hm), hD de hd⟩

private theorem collectBigJpCaptures_sub_w
    (fCap : BVarMap → List BJEntry → List Var → JoinId → Bool → Code → Bool → List (String × BigRep))
    (hSub : ∀ vm jenv ps j isRec body fc, ∃ pred : (String × BigRep) → Bool,
      let allScope := ((vm.map fun ((_ : Var), (nm : String), (r : BigRep)) => (nm, r)) ++ jenv.flatMap fun (je : BJEntry) => je.capVars).foldl (init := ([] : List (String × BigRep)))
        fun (acc : List (String × BigRep)) (p : String × BigRep) => if acc.any (·.1 == p.1) then acc else acc ++ [p]
      fCap vm jenv ps j isRec body fc = if !fc then allScope else allScope.filter pred) :
    ∀ vm jenv ps j isRec body fc,
      ((fCap vm jenv ps j isRec body fc).map Prod.fst).Nodup ∧
      ∀ p ∈ fCap vm jenv ps j isRec body fc,
        p ∈ (vm.map fun q : Var × String × BigRep => q.2) ++ jenv.flatMap BJEntry.capVars := by
  intro vm jenv ps j isRec body fc
  obtain ⟨pred, hEq⟩ := hSub vm jenv ps j isRec body fc
  have hFold : ∀ (xs acc : List (String × BigRep)),
      (acc.map Prod.fst).Nodup →
      let res := xs.foldl (init := acc) fun a p => if a.any (·.1 == p.1) then a else a ++ [p]
      (res.map Prod.fst).Nodup ∧ ∀ p ∈ res, p ∈ acc ∨ p ∈ xs := by
    intro xs; induction xs with
    | nil => intro acc hnd; exact ⟨hnd, fun _ hm => Or.inl hm⟩
    | cons x tl ih =>
      intro acc hnd; simp only [List.foldl_cons]
      split
      · obtain ⟨h1, h2⟩ := ih acc hnd
        exact ⟨h1, fun p hp => (h2 p hp).elim Or.inl (fun hm => Or.inr (List.mem_cons_of_mem _ hm))⟩
      · rename_i hnot
        have hnd' : ((acc ++ [x]).map Prod.fst).Nodup := by
          rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, fun s hs s' hs' heq => ?_⟩
          simp only [List.mem_singleton] at hs'; subst hs'; subst heq
          obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hs
          exact hnot (List.any_eq_true.mpr ⟨q, hq, by simp [hqEq]⟩)
        obtain ⟨h1, h2⟩ := ih (acc ++ [x]) hnd'
        refine ⟨h1, fun p hp => ?_⟩
        rcases h2 p hp with hacc | htl
        · rcases List.mem_append.mp hacc with ha | hx
          · exact Or.inl ha
          · simp only [List.mem_singleton] at hx; subst hx; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ htl)
  obtain ⟨hndAll, hmemAll⟩ := hFold ((vm.map fun (_, nm, r) => (nm, r)) ++ jenv.flatMap fun (je : BJEntry) => je.capVars) [] List.nodup_nil
  rw [hEq]; split
  · exact ⟨hndAll, fun p hp => (hmemAll p hp).elim (fun h0 => by cases h0) id⟩
  · refine ⟨?_, fun p hp => (hmemAll p (List.mem_filter.mp hp).1).elim (fun h0 => by cases h0) id⟩
    have hndF : ∀ (l : List (String × BigRep)), (l.map Prod.fst).Nodup → ((l.filter pred).map Prod.fst).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a tl ih =>
        intro hnd; simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [List.filter_cons]; split
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => hnd.1 ?_, ih hnd.2⟩
          obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hm
          exact List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hqEq⟩
        · exact ih hnd.2
    exact hndF _ hndAll

private theorem bFreshLocals_inv_w {fFL : Nat → BLowerM (List String)} {n : Nat} {s0 s1 : BState} {ls : List String}
    (h : fFL n s0 = .ok (ls, s1))
    (h0 : ∀ s, fFL 0 s = .ok ([], s))
    (hS : ∀ k s, fFL (k + 1) s =
      (fFL k { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } }).bind
        fun (t, s') => .ok (localName s.base.nextLocal :: t, s')) :
    ls = (List.range n).map (fun i => localName (s0.base.nextLocal + i)) ∧
    s1 = { s0 with base := { s0.base with nextLocal := s0.base.nextLocal + n } } := by
  induction n generalizing s0 ls with
  | zero => rw [h0] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact ⟨rfl, by cases s0; rfl⟩
  | succ k ih =>
    rw [hS] at h
    cases hr : fFL k { s0 with base := { s0.base with nextLocal := s0.base.nextLocal + 1 } } with
    | error _ => rw [hr] at h; cases h
    | ok p =>
      rcases p with ⟨tl, s'⟩; rw [hr] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨htl, hs'⟩ := ih hr
      refine ⟨?_, ?_⟩
      · rw [htl, List.range_succ_eq_map, List.map_cons, List.map_map]; simp only [Nat.add_zero]
        congr 1; apply List.map_congr_left; intro i _; dsimp only [Function.comp]; congr 1; omega
      · rw [hs']; simp only [Nat.add_assoc, Nat.add_comm 1 k]

private theorem bBindVm_poly_w (f : BVarMap → List Var → List (String × BigRep) → BVarMap)
    (h1 : ∀ vm v vs nr nrs, f vm (v :: vs) (nr :: nrs) = f ((v, nr) :: vm) vs nrs)
    (h2 : ∀ vm nrs, f vm [] nrs = vm)
    (h3 : ∀ vm v vs, f vm (v :: vs) [] = vm) :
    ∀ vm ps nrs, f vm ps nrs = bBindVmPub vm ps nrs
  | vm, [], nrs => h2 vm nrs
  | vm, v :: vs, [] => h3 vm v vs
  | vm, v :: vs, nr :: nrs => (h1 vm v vs nr nrs).trans (bBindVm_poly_w f h1 h2 h3 ((v, nr) :: vm) vs nrs)

private theorem bBindVmPub_mem_w : ∀ {vm : BVarMap} {ps : List Var} {nrs : List (String × BigRep)} {p},
    p ∈ bBindVmPub vm ps nrs →
    p ∈ vm ∨ ∃ v nr, (v, nr) ∈ ps.zip nrs ∧ p = (v, nr)
  | vm, [], _, p, hp => Or.inl hp
  | vm, _ :: _, [], p, hp => Or.inl hp
  | vm, v :: vs, nr :: nrs, p, hp => by
    unfold bBindVmPub at hp
    rcases bBindVmPub_mem_w hp with h1 | ⟨v', nr', hm, hEq⟩
    · rcases List.mem_cons.mp h1 with rfl | hvm
      · exact Or.inr ⟨v, nr, List.mem_cons_self, rfl⟩
      · exact Or.inl hvm
    · exact Or.inr ⟨v', nr', List.mem_cons_of_mem _ hm, hEq⟩

private theorem retBigRep_eq_base_inv_w {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {fid : FunId} {rb : Rep}
    (h : retBigRep cert plan fast fid = .base rb) :
    fast.repOf (cert.fn fid).ret = rb := by
  unfold BigNatWholeProof.retBigRep at h
  cases hr : fast.repOf (cert.fn fid).ret with
  | nat _ =>
    rw [hr] at h
    by_cases hb : plan.isBigRet fid = true
    · simp [hb] at h
    · simp [hb] at h; exact h
  | _ => rw [hr] at h; exact BigRep.base.inj h

private theorem peepInv_tCodeBigE_w {cx : BigCx} {noW32 : Bool}
    (hfok : fastRepEnvWordOk cx.base.P cx.base.cert cx.base.feat cx.fast = true)
    (hDatas : noW32 = true → ∀ d D k fl sh, cx.base.cert.data? d = some D →
      validData cx.base.P cx.base.cert d = true → (k, fl) ∈ D.ctors → sh ∈ fl → cx.base.rep sh ≠ .w32)
    (hFunReps : noW32 = true → ∀ g gd, cx.base.P.fun? g = some gd → g < cx.base.P.size →
      cx.retRep g ≠ .base .w32 ∧ ∀ p ∈ gd.params.map Prod.fst, cx.varRep g p ≠ .base .w32) :
    ∀ (n : Nat) (c : Code), c.size = n →
    ∀ {fid : FunId} {retR : BigRep} {vm : BVarMap} {jenv : List BJEntry} {nz : List Var}
      {offs : OffMap} {loaded : LoadedMap} {st st' : BState} {e : Lower.Expr},
      CodeOk cx.base.P cx.base.cert (cx.base.cert.fn fid) c →
      codeNarrowFree cx.base.P cx.base.cert (cx.base.cert.fn fid) c = true →
      codeBigWordOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.cert.fn fid) c = true →
      (noW32 = true → retR ≠ .base .w32) →
      (∀ d, retR = .base (.data d) → validData cx.base.P cx.base.cert d = true) →
      (noW32 = true → codeUsesW32 cx.base.P cx.base.cert cx.base.feat (cx.base.cert.fn fid) c = false) →
      (noW32 = true → ∀ p ∈ vm, p.2.2 ≠ .base .w32) →
      (∀ x nx rx, vm.lookup x = some (nx, .base rx) → rx = cx.base.rep ((cx.base.cert.fn fid).var x)) →
      (∀ p ∈ vm, ∀ d, p.2.2 = .base (.data d) → validData cx.base.P cx.base.cert d = true) →
      (noW32 = true → ∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, pr ≠ .base .w32) →
      (∀ ji ∈ jenv, ji.fnName.toList.head? = some 'j') →
      AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1) →
      AllLocalLt st.base.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
      (∀ p ∈ offs, p.2.2 ≤ 256) →
      tCodeBigE cx fid retR vm jenv nz offs loaded c st = .ok (e, st') →
      BCodeStateLe st st' ∧ PeepInv noW32 st.base.nextLocal st'.base.nextLocal e ∧
      ∀ g ∈ st'.base.lifted, g ∈ st.base.lifted ∨
        (FnPeepInv noW32 (g.params.map Prod.fst) g.body ∧ g.name.toList.head? = some 'j') := by
  intro n; induction n using Nat.strongRecOn with
  | _ n ihS =>
    intro c hcsz fid retR vm jenv nz offs loaded st st' e
      hCodeOk hnf hWord hnwRet hvdRet hCode32 hvm hvmRep hvmVal hj32 hjNm hlocVm hlocJ hoffs256 hcode
    have hle := tCodeBigE_stateLe hcode
    refine ⟨hle, ?_⟩
    cases c with
    | ret a =>
      unfold tCodeBigE at hcode
      obtain ⟨hleA, hplA⟩ := peepLeaf_tArgBigE_w hvm hnwRet hcode
      exact ⟨PeepLeaf_toPeepInv_w hplA, fun g hg => Or.inl (hleA.base.lifted ▸ hg)⟩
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
          PeepInv noW32 st.base.nextLocal st'.base.nextLocal e ∧ ∀ g ∈ st'.base.lifted, g ∈ st.base.lifted ∨
            (FnPeepInv noW32 (g.params.map Prod.fst) g.body ∧ g.name.toList.head? = some 'j') := fun ht ⟨fD, hTD, hDD⟩ => by
        obtain ⟨hleT, _, hpl⟩ := peepLeaf_bTrapE_w hfok hDatas hnwRet hvdRet ht hTD hDD
        exact ⟨PeepLeaf_toPeepInv_w (hpl _ _), fun g hg => Or.inl (hleT.base.lifted ▸ hg)⟩
      exact hT hcode ⟨_, rfl, fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl⟩
    | jmp j as =>
      unfold tCodeBigE at hcode
      cases hf : jenv.find? (·.id == j) with
      | none => simp only [hf] at hcode; exact False.elim (bLift_throw_false hcode (fun _ _ => rfl))
      | some ji =>
        simp only [hf] at hcode
        by_cases har : (as.length == ji.paramReps.length) = true
        · simp only [har, ↓reduceIte] at hcode
          obtain ⟨argEs, s1, hmap, hret⟩ := bBind_inv hcode; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
          obtain ⟨hle1, hplArgs⟩ := peepLeaf_mapM_tArgBigE_w hvm (fun ht p hp => hj32 ht ji (List.mem_of_find?_eq_some hf) p.2 (List.of_mem_zip hp).2) hmap
          have hhd := takesU32Args_of_head_w (hjNm ji (List.mem_of_find?_eq_some hf)) (by decide) (by decide) (by decide)
          refine ⟨PeepInv_callNonTakes_w hhd.1 hhd.2.2.1 hhd.2.2.2.1 hhd.2.2.2.2 (fun _ => hhd.2.1) fun x hx => ?_,
            fun g hg => Or.inl (hle1.base.lifted ▸ hg)⟩
          rcases List.mem_append.mp hx with h1 | h2
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; exact PeepLeaf_toPeepInv_w (PeepLeaf_var_w _)
          · exact PeepLeaf_toPeepInv_w (hplArgs x h2)
        · simp only [har, Bool.false_eq_true, ↓reduceIte] at hcode; obtain ⟨_, _, h1, _⟩ := bBind_inv hcode; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
    | tcall f as =>
      unfold tCodeBigE at hcode
      cases hfun : cx.base.P.fun? f with
      | none => simp only [hfun] at hcode; exact False.elim (bLift_throw_false hcode (fun _ _ => rfl))
      | some fd =>
        simp only [hfun] at hcode
        by_cases hsz : f < cx.base.P.size
        · simp only [hsz, ↓reduceIte] at hcode
          by_cases har : (as.length == fd.params.length) = true
          · simp only [har, ↓reduceIte] at hcode
            obtain ⟨argEs, s1, hmap, hco⟩ := bBind_inv hcode
            obtain ⟨hle1, hplArgs⟩ := peepLeaf_mapM_tArgBigE_w hvm (fun ht p hp => by
              obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
              rw [← hqEq]; exact (hFunReps ht f fd hfun hsz).2 q hq) hmap
            have hhd := takesU32Args_of_head_w (funName_head_w f) (by decide) (by decide) (by decide)
            have hCallInv : PeepInv noW32 st.base.nextLocal s1.base.nextLocal (callE (funName f) argEs) :=
              PeepInv_callNonTakes_w hhd.1 hhd.2.2.1 hhd.2.2.2.1 hhd.2.2.2.2 (fun _ => hhd.2.1)
                fun x hx => PeepLeaf_toPeepInv_w (hplArgs x hx)
            have hCallL56 : Peephole.allLitsLt natLimit (callE (funName f) argEs) = true :=
              allLitsLtList_iff_w.mpr fun x hx => (hplArgs x hx).lits56
            obtain ⟨hle2, hpi2, _⟩ := peepInv_coerceBigE_w hle1.base.nextLocal (fun ht => (hFunReps ht f fd hfun hsz).1) hnwRet
              hCallInv (fun _ _ => hCallL56) hco
            exact ⟨hpi2, fun g hg => Or.inl ((hle1.trans hle2).base.lifted ▸ hg)⟩
          · simp only [har, Bool.false_eq_true, ↓reduceIte] at hcode; obtain ⟨_, _, h1, _⟩ := bBind_inv hcode; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
        · simp only [hsz, ↓reduceIte] at hcode; obtain ⟨_, _, h1, _⟩ := bBind_inv hcode; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
    | bind x rhs k =>
      cases codeOk_bind_inv_of_narrowFree hCodeOk hnf with
      | intro hRhsOk hkOk =>
        simp only [codeBigWordOk, Bool.and_eq_true, beq_iff_eq] at hWord
        obtain ⟨⟨_, hrepBind⟩, hkWord⟩ := hWord
        have hrxNo32 : noW32 = true → cx.varRep fid x ≠ .base .w32 := fun ht h32 => by
          have hc := hCode32 ht; simp only [codeUsesW32, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
          have hrEq := varBigRep_eq_base_inv_w (cert := cx.base.cert) (plan := cx.bigPlan) (fast := cx.fast) h32
          exact hc.1.1 (hrepBind.symm.trans hrEq)
        have hrxRep : ∀ rb, cx.varRep fid x = .base rb → rb = cx.base.rep ((cx.base.cert.fn fid).var x) := fun rb hrb => by
          have := varBigRep_eq_base_inv_w (cert := cx.base.cert) (plan := cx.bigPlan) (fast := cx.fast) hrb
          exact this.symm.trans hrepBind
        have hrxVal : ∀ d, cx.varRep fid x = .base (.data d) → validData cx.base.P cx.base.cert d = true := fun d hd =>
          (repOf_eq_data_inv_w (hrxRep (.data d) hd).symm).2
        have hnwOpR : noW32 = true → ∀ w wop as, rhs = .prim (.word w wop) as → w ≠ .w32 ∧ wop.resultWidth w ≠ .w32 := fun ht w wop as hrEq => by
          have hc := hCode32 ht; simp only [codeUsesW32, hrEq, Bool.or_eq_false_iff] at hc
          cases w with
          | w32 => simp at hc
          | w8 | w16 | w64 =>
            refine ⟨by decide, ?_⟩
            cases wop <;> simp [Src.WordOp.resultWidth] at hc ⊢
            rename_i w'; cases w' <;> simp at hc ⊢
        have hk32 : noW32 = true → codeUsesW32 cx.base.P cx.base.cert cx.base.feat (cx.base.cert.fn fid) k = false := fun ht => by
          have hc := hCode32 ht; simp only [codeUsesW32, Bool.or_eq_false_iff] at hc; exact hc.2
        have hNatAddR : ∀ a b, rhs = .prim .natAdd [a, b] → cx.varRep fid x = .base .w32 →
            ∃ σT τ, RhsOk cx.base.P cx.base.cert (cx.base.cert.fn fid) (.prim .natAdd [a, b]) τ ∧ τ.le σT = true ∧ cx.base.rep σT = .w32 := by
          intro a b hrEq hx32; subst hrEq
          exact ⟨(cx.base.cert.fn fid).var x, (cx.base.cert.fn fid).var x, hRhsOk, Shape.le_refl _, (hrxRep .w32 hx32).symm⟩
        have hBindTail : ∀ (sPre : BState) (ld0 : LoadedMap) (re : Lower.Expr) (xOff? : Option (String × Nat))
            (s2 s3 s4 : BState) (nx : String) (ke : Lower.Expr),
            BStateLe st sPre →
            tRhsBigE cx vm nz offs ld0 rhs (cx.varRep fid x) sPre = .ok ((re, xOff?), s2) →
            nx = localName s2.base.nextLocal →
            s3 = { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + 1 } } →
            tCodeBigE cx fid retR ((x, nx, cx.varRep fid x) :: vm) jenv (nz.filter (· != x))
              (match xOff? with | some off => (x, off) :: offs.filter (·.1 != x) | none => offs.filter (·.1 != x))
              (ld0.filter (·.1 != x)) k s3 = .ok (ke, s4) →
            BStateLe sPre s2 ∧ s2.base.nextLocal < s4.base.nextLocal ∧ PeepInv noW32 sPre.base.nextLocal s4.base.nextLocal (letE nx re ke) ∧
            ∀ g ∈ s4.base.lifted, g ∈ sPre.base.lifted ∨
              (FnPeepInv noW32 (g.params.map Prod.fst) g.body ∧ g.name.toList.head? = some 'j') := by
          intro sPre ld0 re xOff? s2 s3 s4 nx ke hlePre hrhs hnx hs3 hk
          obtain ⟨hle2, hpiR, h256, _⟩ := peepInv_tRhsBigE_w hfok hDatas hFunReps hvm hvmRep hvmVal hrxNo32 hrxVal
            hoffs256 hnwOpR hNatAddR hrhs
          have hvm' : noW32 = true → ∀ p ∈ ((x, nx, cx.varRep fid x) :: vm), p.2.2 ≠ .base .w32 := fun ht p hp => by
            rcases List.mem_cons.mp hp with rfl | htl
            · exact hrxNo32 ht
            · exact hvm ht p htl
          have hvmRep' : ∀ y ny ry, ((x, nx, cx.varRep fid x) :: vm).lookup y = some (ny, .base ry) → ry = cx.base.rep ((cx.base.cert.fn fid).var y) := by
            intro y ny ry hl; by_cases hyx : y = x
            · subst hyx; simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl; exact hrxRep ry hl.2
            · simp only [List.lookup, beq_false_of_ne hyx] at hl; exact hvmRep y ny ry hl
          have hvmVal' : ∀ p ∈ ((x, nx, cx.varRep fid x) :: vm), ∀ d, p.2.2 = .base (.data d) → validData cx.base.P cx.base.cert d = true := by
            intro p hp d hd
            rcases List.mem_cons.mp hp with rfl | htl
            · exact hrxVal d hd
            · exact hvmVal p htl d hd
          have hlocVm' : AllLocalLt s3.base.nextLocal (((x, nx, cx.varRep fid x) :: vm).map fun p => p.2.1) := by
            intro s hs'; simp only [List.map_cons, List.mem_cons] at hs'
            rcases hs' with rfl | htl
            · exact ⟨s2.base.nextLocal, by rw [hs3]; dsimp only; omega, hnx⟩
            · exact hlocVm.mono (by have := (hlePre.trans hle2).base.nextLocal; rw [hs3]; simp; omega) s htl
          have hlocJ' : AllLocalLt s3.base.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) :=
            hlocJ.mono (by have := (hlePre.trans hle2).base.nextLocal; rw [hs3]; simp; omega)
          have hoffs' : ∀ p ∈ (match xOff? with | some off => (x, off) :: offs.filter (·.1 != x) | none => offs.filter (·.1 != x)), p.2.2 ≤ 256 := by
            intro p hp; cases ho : xOff? with
            | none => rw [ho] at hp; exact hoffs256 p (List.mem_filter.mp hp).1
            | some off =>
              rw [ho] at hp; rcases List.mem_cons.mp hp with rfl | htl
              · exact h256 off.1 off.2 ho
              · exact hoffs256 p (List.mem_filter.mp htl).1
          have hkSize : k.size < n := by rw [← hcsz]; simp [Code.size]
          obtain ⟨hleK, hpiK, hLiftK⟩ := ihS k.size hkSize k rfl hkOk (codeNarrowFree_bind hnf) hkWord hnwRet hvdRet hk32 hvm' hvmRep' hvmVal' hj32 hjNm hlocVm' hlocJ' hoffs' hk
          have hlt24 : s2.base.nextLocal < s4.base.nextLocal := by have := hleK.base.nextLocal; rw [hs3] at this; dsimp only at this; omega
          refine ⟨hle2, hlt24, ?_, fun g hg => ?_⟩
          · subst hnx; rw [hs3] at hpiK
            exact PeepInv_letLocal_w hle2.base.nextLocal hlt24 (PeepInv_mono_w (le_refl _) (by omega) hpiR) hpiK
          · rcases hLiftK g hg with hIn3 | hNew
            · left; rw [hs3] at hIn3; exact hle2.base.lifted ▸ hIn3
            · right; exact hNew
        unfold tCodeBigE at hcode
        obtain ⟨_, s1, h1, hcode⟩ := bBind_inv hcode
        obtain ⟨_, _, hle1⟩ := markBigRep_stateLe h1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)
        cases hp : preloadBigProj? cx vm loaded x rhs k with
        | none =>
          simp only [hp] at hcode
          obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := bBind_inv hcode
          obtain ⟨nx, s3, hnx, hcode⟩ := bBind_inv hcode; obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe hnx (fun _ => rfl)
          obtain ⟨ke, s4, hk, hret⟩ := bBind_inv hcode; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
          obtain ⟨_, _, hpiLet, hLift⟩ := hBindTail s1 loaded re xOff? s2 _ s4 _ ke hle1 hrhs rfl rfl hk
          exact ⟨PeepInv_mono_w hle1.base.nextLocal (le_refl _) hpiLet,
            fun g hg => (hLift g hg).elim (fun hm => Or.inl (hle1.base.lifted ▸ hm)) Or.inr⟩
        | some pr =>
          rcases pr with ⟨z, nzNm, d⟩; simp only [hp] at hcode
          obtain ⟨vx, sV, hvx, hcode⟩ := bBind_inv hcode; obtain ⟨rfl, rfl, hleV⟩ := bFreshLocal_stateLe hvx (fun _ => rfl)
          obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := bBind_inv hcode
          obtain ⟨nx, s3, hnx, hcode⟩ := bBind_inv hcode; obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe hnx (fun _ => rfl)
          obtain ⟨ke, s4, hk, hret⟩ := bBind_inv hcode; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
          obtain ⟨hle2, hlt24, hpiLet, hLift⟩ := hBindTail _ _ re xOff? s2 _ s4 _ ke (hle1.trans hleV) hrhs rfl rfl hk
          refine ⟨PeepInv_letLocal_w hle1.base.nextLocal (by have := hle2.base.nextLocal; dsimp only at this; omega)
            (PeepLeaf_toPeepInv_w (PeepLeaf_load_w (PeepLeaf_var_w nzNm))) hpiLet,
            fun g hg => (hLift g hg).elim (fun hm => Or.inl ((hle1.trans hleV).base.lifted ▸ hm)) Or.inr⟩
    | jp j ps isRec body k =>
      cases hCodeOk with
      | jp _ hbodyOk hkOk =>
        simp only [codeBigWordOk, Bool.and_eq_true] at hWord
        obtain ⟨⟨hpsRep, hbodyWord⟩, hkWord⟩ := hWord
        unfold tCodeBigE at hcode
        obtain ⟨uid, s1, h1, hcode⟩ := bBind_inv hcode
        have hle1 : uid = st.base.nextJp ∧ s1 = { st with base := { st.base with nextJp := st.base.nextJp + 1 } } ∧ BStateLe st s1 := by
          have aux : ∀ (fJ : BLowerM Nat), fJ st = .ok (uid, s1) →
              (∀ s, fJ s = .ok (s.base.nextJp, { s with base := { s.base with nextJp := s.base.nextJp + 1 } })) →
              uid = st.base.nextJp ∧ s1 = { st with base := { st.base with nextJp := st.base.nextJp + 1 } } ∧ BStateLe st s1 :=
            fun fJ hf hd => by rw [hd] at hf; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); exact ⟨rfl, rfl, ⟨⟨le_refl _, Nat.le_succ _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩⟩
          exact aux _ h1 (fun _ => rfl)
        obtain ⟨_, s2, h2, hcode⟩ := bBind_inv hcode
        obtain ⟨_, s3, h3, hcode⟩ := bBind_inv hcode
        obtain ⟨_, s4, h4, hcode⟩ := bBind_inv hcode
        obtain ⟨pns, s5, h5, hcode⟩ := bBind_inv hcode
        obtain ⟨bodyE, s6, hbody, hcode⟩ := bBind_inv hcode
        obtain ⟨_, s7, h7, hk⟩ := bBind_inv hcode
        have hle2 := (forIn_markBigRep_stateLe Prod.snd _ h2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)).2.2
        have hle3 := (forIn_markBigRep_stateLe id _ h3 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)).2.2
        obtain ⟨_, _, hle4⟩ := markBigRep_stateLe h4 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)
        obtain ⟨hpnsEq, hs5Eq⟩ := bFreshLocals_inv_w h5 (fun _ => rfl) (fun _ _ => rfl)
        have hlePre : BStateLe st s4 := ((hle1.2.2.trans hle2).trans hle3).trans hle4
        have hStep : ∀ (fCap : BVarMap → List BJEntry → List Var → JoinId → Bool → Code → Bool → List (String × BigRep))
            (fBV : BVarMap → List Var → List (String × BigRep) → BVarMap)
            (fE : Lower.Fn → BLowerM Unit),
            let capVars := fCap vm jenv ps j isRec body cx.base.sched.filterJpCaptures
            let jpName := jpFunName fid uid
            let paramReps := ps.map fun p => cx.varRep fid p
            let ji : BJEntry := ⟨j, jpName, capVars, paramReps, retR⟩
            let liftedFn : Lower.Fn := {
              name := jpName
              params := capVars.map (fun (nm, r) => (nm, cx.aiurTy r)) ++ (pns.zip paramReps).map (fun (nm, r) => (nm, cx.aiurTy r))
              result := cx.aiurTy retR
              body := bodyE
              isInline := shouldInlineJp cx.base.sched j isRec body k (cx.base.sched.forFun fid).splitFastpath
            }
            tCodeBigE cx fid retR (fBV vm ps (pns.zip paramReps)) (if isRec then ji :: jenv else jenv)
              (nz.filter fun v => !ps.contains v)
              ((ps.zip (pns.zip paramReps)).filterMap fun (p, nm, r) => match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none)
              [] body s5 = .ok (bodyE, s6) →
            fE liftedFn s6 = .ok ((), s7) →
            tCodeBigE cx fid retR vm (ji :: jenv) nz offs loaded k s7 = .ok (e, st') →
            (∀ vm' jenv' ps' j' isRec' body' fc',
              ((fCap vm' jenv' ps' j' isRec' body' fc').map Prod.fst).Nodup ∧
              ∀ p ∈ fCap vm' jenv' ps' j' isRec' body' fc',
                p ∈ (vm'.map fun q : Var × String × BigRep => q.2) ++ jenv'.flatMap BJEntry.capVars) →
            (∀ vm' ps' nrs', fBV vm' ps' nrs' = bBindVmPub vm' ps' nrs') →
            (∀ g' s, fE g' s = .ok ((), { s with base := { s.base with lifted := s.base.lifted ++ [g'] } })) →
            PeepInv noW32 st.base.nextLocal st'.base.nextLocal e ∧
            ∀ g ∈ st'.base.lifted, g ∈ st.base.lifted ∨
              (FnPeepInv noW32 (g.params.map Prod.fst) g.body ∧ g.name.toList.head? = some 'j') := by
          intro fCap fBV fE capVars jpName paramReps ji liftedFn hbody' hemit' hk' hCap hfBV hfE
          rw [hfBV] at hbody'
          have hs7Eq : s7 = { s6 with base := { s6.base with lifted := s6.base.lifted ++ [liftedFn] } } := by
            rw [hfE] at hemit'; exact (Prod.mk.inj (Except.ok.inj hemit')).2.symm
          rw [hs7Eq] at hk'
          obtain ⟨_, hcapMem⟩ := hCap vm jenv ps j isRec body cx.base.sched.filterJpCaptures
          have hpsNo32' : noW32 = true → ∀ p ∈ ps, cx.varRep fid p ≠ .base .w32 := fun ht p hp h32 => by
            have hc := hCode32 ht; simp only [codeUsesW32, Bool.or_eq_false_iff] at hc
            have hne : repOf cx.base.P cx.base.cert cx.base.feat ((cx.base.cert.fn fid).var p) ≠ .w32 := fun h0 => by
              have htrue : ps.any (fun q => repOf cx.base.P cx.base.cert cx.base.feat ((cx.base.cert.fn fid).var q) == .w32) = true :=
                List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr h0⟩
              rw [htrue] at hc; cases hc.1.1
            have hrp := beq_iff_eq.mp (List.all_eq_true.mp hpsRep p hp)
            exact hne (hrp.symm.trans (varBigRep_eq_base_inv_w (cert := cx.base.cert) (plan := cx.bigPlan) (fast := cx.fast) h32))
          have hbody32 : noW32 = true → codeUsesW32 cx.base.P cx.base.cert cx.base.feat (cx.base.cert.fn fid) body = false := fun ht => by
            have hc := hCode32 ht; simp only [codeUsesW32, Bool.or_eq_false_iff] at hc; exact hc.1.2
          have hk32 : noW32 = true → codeUsesW32 cx.base.P cx.base.cert cx.base.feat (cx.base.cert.fn fid) k = false := fun ht => by
            have hc := hCode32 ht; simp only [codeUsesW32, Bool.or_eq_false_iff] at hc; exact hc.2
          have hvmB32 : noW32 = true → ∀ p ∈ bBindVmPub vm ps (pns.zip paramReps), p.2.2 ≠ .base .w32 := fun ht p hp => by
            rcases bBindVmPub_mem_w hp with h1 | ⟨_, ⟨nm, pr⟩, hnr, rfl⟩
            · exact hvm ht p h1
            · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip (List.of_mem_zip hnr).2).2
              rw [← hqEq]; exact hpsNo32' ht q hq
          have hvmBRep : ∀ y ny ry, (bBindVmPub vm ps (pns.zip paramReps)).lookup y = some (ny, .base ry) → ry = cx.base.rep ((cx.base.cert.fn fid).var y) := by
            have hAux : ∀ (v0 : BVarMap) (qs : List Var) (ns : List String),
                qs.length = ns.length →
                (∀ q ∈ qs, cx.fast.repOf ((cx.base.cert.fn fid).var q) = cx.base.rep ((cx.base.cert.fn fid).var q)) →
                (∀ y ny ry, v0.lookup y = some (ny, .base ry) → ry = cx.base.rep ((cx.base.cert.fn fid).var y)) →
                ∀ y ny ry, (bBindVmPub v0 qs (ns.zip (qs.map fun q => cx.varRep fid q))).lookup y = some (ny, .base ry) →
                  ry = cx.base.rep ((cx.base.cert.fn fid).var y) := by
              intro v0 qs; induction qs generalizing v0 with
              | nil => intro ns _ _ hv0 y ny ry hlu; exact hv0 y ny ry hlu
              | cons q qt ih =>
                intro ns hlen hrepQ hv0 y ny ry hlu
                cases ns with
                | nil => simp at hlen
                | cons n0 nt =>
                  simp only [List.map_cons, List.zip_cons_cons, bBindVmPub] at hlu
                  refine ih ((q, n0, cx.varRep fid q) :: v0) nt (by simp at hlen; omega)
                    (fun p hp => hrepQ p (List.mem_cons_of_mem _ hp)) (fun z nz rz hl => ?_) y ny ry hlu
                  by_cases hzq : z = q
                  · subst hzq; simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
                    exact (varBigRep_eq_base_inv_w (cert := cx.base.cert) (plan := cx.bigPlan) (fast := cx.fast) hl.2).symm.trans (hrepQ z List.mem_cons_self)
                  · simp only [List.lookup, beq_false_of_ne hzq] at hl; exact hv0 z nz rz hl
            exact hAux vm ps pns (by rw [hpnsEq]; simp) (fun q hq => beq_iff_eq.mp (List.all_eq_true.mp hpsRep q hq)) hvmRep
          have hvmBVal : ∀ p ∈ bBindVmPub vm ps (pns.zip paramReps), ∀ d, p.2.2 = .base (.data d) → validData cx.base.P cx.base.cert d = true := by
            intro p hp d hd
            rcases bBindVmPub_mem_w hp with h1 | ⟨_, ⟨nm, pr⟩, hnr, rfl⟩
            · exact hvmVal p h1 d hd
            · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip (List.of_mem_zip hnr).2).2
              have hrp := beq_iff_eq.mp (List.all_eq_true.mp hpsRep q hq)
              exact (repOf_eq_data_inv_w (hrp.symm.trans (varBigRep_eq_base_inv_w (cert := cx.base.cert) (plan := cx.bigPlan) (fast := cx.fast) (hqEq.trans hd)))).2
          have hji32 : noW32 = true → ∀ pr ∈ ji.paramReps, pr ≠ .base .w32 := fun ht pr hpr => by
            obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hpr; rw [← hqEq]; exact hpsNo32' ht q hq
          have hjB32 : noW32 = true → ∀ ji' ∈ (if isRec then ji :: jenv else jenv), ∀ pr ∈ ji'.paramReps, pr ≠ .base .w32 := by
            intro ht ji' hji' pr hpr; split at hji'
            · rcases List.mem_cons.mp hji' with rfl | htl
              · exact hji32 ht pr hpr
              · exact hj32 ht ji' htl pr hpr
            · exact hj32 ht ji' hji' pr hpr
          have hjBNm : ∀ ji' ∈ (if isRec then ji :: jenv else jenv), ji'.fnName.toList.head? = some 'j' := by
            intro ji' hji'; split at hji'
            · rcases List.mem_cons.mp hji' with rfl | htl
              · exact jpFunName_head_w fid uid
              · exact hjNm ji' htl
            · exact hjNm ji' hji'
          have hpnsLt : AllLocalLt s5.base.nextLocal pns := by
            intro s hs'; rw [hpnsEq] at hs'; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs'
            rw [List.mem_range] at hi; exact ⟨s4.base.nextLocal + i, by rw [hs5Eq]; simp; omega, rfl⟩
          have hlocCap : AllLocalLt st.base.nextLocal (capVars.map Prod.fst) := by
            intro s hs'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs'
            rcases List.mem_append.mp (hcapMem p hp) with h1 | h2
            · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp h1; exact hlocVm _ (List.mem_map.mpr ⟨q, hq, congrArg Prod.fst hqEq⟩)
            · obtain ⟨je, hje, hpe⟩ := List.mem_flatMap.mp h2; exact hlocJ _ (List.mem_flatMap.mpr ⟨je, hje, List.mem_map.mpr ⟨p, hpe, rfl⟩⟩)
          have hlocVmB : AllLocalLt s5.base.nextLocal ((bBindVmPub vm ps (pns.zip paramReps)).map fun p => p.2.1) := by
            intro s hs'; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs'
            rcases bBindVmPub_mem_w hq with h1 | ⟨_, ⟨nm, pr⟩, hnr, rfl⟩
            · exact hlocVm.mono (by have := hlePre.base.nextLocal; rw [hs5Eq]; simp; omega) _ (List.mem_map.mpr ⟨q, h1, rfl⟩)
            · exact hpnsLt _ (List.of_mem_zip (List.of_mem_zip hnr).2).1
          have hlocJB : AllLocalLt s5.base.nextLocal ((if isRec then ji :: jenv else jenv).flatMap fun je => je.capVars.map Prod.fst) := by
            have hge : st.base.nextLocal ≤ s5.base.nextLocal := by have := hlePre.base.nextLocal; rw [hs5Eq]; simp; omega
            split
            · intro s hs'; simp only [List.flatMap_cons, List.mem_append] at hs'
              rcases hs' with h1 | h2
              · exact hlocCap.mono hge s h1
              · exact hlocJ.mono hge s h2
            · exact hlocJ.mono hge
          have hoffsB : ∀ p ∈ ((ps.zip (pns.zip paramReps)).filterMap fun (p, nm, r) => match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none), p.2.2 ≤ 256 := by
            intro p hp; obtain ⟨⟨q, nm, rp⟩, _, hfm⟩ := List.mem_filterMap.mp hp
            cases rp with | bigNat => simp at hfm | base rb => cases rb <;> simp at hfm; subst hfm; exact Nat.zero_le _
          have hbodySize : body.size < n := by rw [← hcsz]; simp [Code.size]
          obtain ⟨hleBody, hpiBody, hLiftBody⟩ := ihS body.size hbodySize body rfl hbodyOk (codeNarrowFree_jp hnf).1 hbodyWord hnwRet hvdRet hbody32
            hvmB32 hvmBRep hvmBVal hjB32 hjBNm hlocVmB hlocJB hoffsB hbody'
          have hFnLifted : FnPeepInv noW32 (liftedFn.params.map Prod.fst) liftedFn.body := by
            refine PeepInv_toFnPeepInv_w ?_ hpiBody
            intro s hs'; simp only [liftedFn, List.map_append, List.map_map, List.mem_append] at hs'
            rcases hs' with h1 | h2
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
              exact hlocCap.mono (by have := hlePre.base.nextLocal; rw [hs5Eq]; simp; omega) _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
            · obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp h2; exact hpnsLt _ (List.of_mem_zip hnr).1
          have hge6 : st.base.nextLocal ≤ s6.base.nextLocal := by
            have := hlePre.base.nextLocal; have := hleBody.base.nextLocal; rw [hs5Eq] at this; simp at this; omega
          have hlocJK : AllLocalLt s6.base.nextLocal ((ji :: jenv).flatMap fun je => je.capVars.map Prod.fst) := by
            intro s hs'; simp only [List.flatMap_cons, List.mem_append] at hs'
            rcases hs' with h1 | h2
            · exact hlocCap.mono hge6 s h1
            · exact hlocJ.mono hge6 s h2
          have hjK32 : noW32 = true → ∀ ji' ∈ (ji :: jenv), ∀ pr ∈ ji'.paramReps, pr ≠ .base .w32 := fun ht ji' hji' pr hpr => by
            rcases List.mem_cons.mp hji' with rfl | htl
            · exact hji32 ht pr hpr
            · exact hj32 ht ji' htl pr hpr
          have hjKNm : ∀ ji' ∈ (ji :: jenv), ji'.fnName.toList.head? = some 'j' := fun ji' hji' => by
            rcases List.mem_cons.mp hji' with rfl | htl
            · exact jpFunName_head_w fid uid
            · exact hjNm ji' htl
          have hkSize : k.size < n := by rw [← hcsz]; simp [Code.size]
          obtain ⟨_, hpiK, hLiftK⟩ := ihS k.size hkSize k rfl hkOk (codeNarrowFree_jp hnf).2 hkWord hnwRet hvdRet hk32
            hvm hvmRep hvmVal hjK32 hjKNm
            (st := { s6 with base := { s6.base with lifted := s6.base.lifted ++ [liftedFn] } })
            (hlocVm.mono hge6) hlocJK hoffs256 hk'
          refine ⟨PeepInv_mono_w hge6 (le_refl _) hpiK, fun g hg => ?_⟩
          rcases hLiftK g hg with hIn7 | hNewK
          · simp only [List.mem_append, List.mem_singleton] at hIn7
            rcases hIn7 with hIn6 | rfl
            · rcases hLiftBody g hIn6 with hIn5 | hNewB
              · left; rw [hs5Eq] at hIn5; exact hlePre.base.lifted ▸ hIn5
              · right; exact hNewB
            · right; exact ⟨hFnLifted, jpFunName_head_w fid uid⟩
          · right; exact hNewK
        refine hStep _ _ _ hbody h7 hk ?_ ?_ (fun _ _ => rfl)
        · exact collectBigJpCaptures_sub_w _ fun _ _ _ _ _ _ _ => ⟨_, rfl⟩
        · exact bBindVm_poly_w _ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    | case x alts d =>
      cases hCodeOk with
      | case hAltsOk hdOk =>
        simp only [codeBigWordOk, Bool.and_eq_true] at hWord
        unfold tCodeBigE at hcode
        cases hlu : vm.lookup x with
        | none => simp only [hlu] at hcode; exact False.elim (bLift_throw_false hcode (fun _ _ => rfl))
        | some p =>
          rcases p with ⟨nx, rx⟩; simp only [hlu] at hcode
          have hrxNo32 : noW32 = true → rx ≠ .base .w32 := fun ht => hvm ht (x, nx, rx) (mem_of_lookup_eq_some_w hlu)
          have hAltsOpt : ∀ (s0 : BState) (ld0 : LoadedMap) (nx' : String) (sA sO sC : BState)
              (altEs : List (CtorKey × Lower.Expr)) (dE : Option Lower.Expr) (ce : Lower.Expr),
              st.base.nextLocal ≤ s0.base.nextLocal →
              tAltsBigE cx fid retR vm jenv nz offs ld0 x rx alts s0 = .ok (altEs, sA) →
              tOptBigE cx fid retR vm jenv nz offs ld0 d sA = .ok (dE, sO) →
              tCaseBigE cx nx' rx retR altEs dE sO = .ok (ce, sC) →
              PeepInv noW32 s0.base.nextLocal sC.base.nextLocal ce ∧
              ∀ g ∈ sC.base.lifted, g ∈ s0.base.lifted ∨
                (FnPeepInv noW32 (g.params.map Prod.fst) g.body ∧ g.name.toList.head? = some 'j') := by
            intro s0 ld0 nx' sA sO sC altEs dE ce hge0 halts hopt hcase
            have hAltsRec : ∀ (as0 : List Alt) (s1 s2 : BState) (es0 : List (CtorKey × Lower.Expr)),
                Code.altsSize as0 < n → st.base.nextLocal ≤ s1.base.nextLocal →
                AltsOk cx.base.P cx.base.cert (cx.base.cert.fn fid) as0 →
                altsNarrowFree cx.base.P cx.base.cert (cx.base.cert.fn fid) as0 = true →
                altsBigWordOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.cert.fn fid) as0 = true →
                (noW32 = true → altsUsesW32 cx.base.P cx.base.cert cx.base.feat (cx.base.cert.fn fid) as0 = false) →
                tAltsBigE cx fid retR vm jenv nz offs ld0 x rx as0 s1 = .ok (es0, s2) →
                BCodeStateLe s1 s2 ∧ (∀ p ∈ es0, PeepInv noW32 s1.base.nextLocal s2.base.nextLocal p.2) ∧
                ∀ g ∈ s2.base.lifted, g ∈ s1.base.lifted ∨
                  (FnPeepInv noW32 (g.params.map Prod.fst) g.body ∧ g.name.toList.head? = some 'j') := by
              intro as0; induction as0 with
              | nil =>
                intro s1 s2 es0 _ _ _ _ _ _ h0; unfold tAltsBigE at h0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h0)
                exact ⟨BCodeStateLe.refl _, (fun _ hm => by cases hm), fun _ hm => Or.inl hm⟩
              | cons alt rest ihA =>
                intro s1 s2 es0 hszA hge1 hAOk hANf hAW hA32 h0
                cases alt with
                | mk k b =>
                  cases hAOk with
                  | cons hbOk hrOk =>
                    simp only [altsNarrowFree, Bool.and_eq_true] at hANf
                    simp only [altsBigWordOk, Bool.and_eq_true] at hAW
                    unfold tAltsBigE at h0
                    obtain ⟨be, sm, hb, h0⟩ := bBind_inv h0; obtain ⟨re, s2', hr, hret⟩ := bBind_inv h0
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                    have hbSz : b.size < n := by simp [Code.altsSize] at hszA; omega
                    have hrSz : Code.altsSize rest < n := by simp [Code.altsSize] at hszA; omega
                    have hb32 : noW32 = true → codeUsesW32 cx.base.P cx.base.cert cx.base.feat (cx.base.cert.fn fid) b = false := fun ht => by
                      have := hA32 ht; simp only [altsUsesW32, Bool.or_eq_false_iff] at this; exact this.1
                    have hr32 : noW32 = true → altsUsesW32 cx.base.P cx.base.cert cx.base.feat (cx.base.cert.fn fid) rest = false := fun ht => by
                      have := hA32 ht; simp only [altsUsesW32, Bool.or_eq_false_iff] at this; exact this.2
                    obtain ⟨hleB, hpiB, hLB⟩ := ihS b.size hbSz b rfl hbOk hANf.1 hAW.1.2 hnwRet hvdRet hb32
                      hvm hvmRep hvmVal hj32 hjNm (hlocVm.mono hge1) (hlocJ.mono hge1) hoffs256 hb
                    obtain ⟨hleR, hpiR, hLR⟩ := ihA sm s2' re hrSz (Nat.le_trans hge1 hleB.base.nextLocal) hrOk hANf.2 hAW.2 hr32 hr
                    refine ⟨hleB.trans hleR, fun p hp => ?_, fun g hg => ?_⟩
                    · rcases List.mem_cons.mp hp with rfl | htl
                      · exact PeepInv_mono_w (le_refl _) hleR.base.nextLocal hpiB
                      · exact PeepInv_mono_w hleB.base.nextLocal (le_refl _) (hpiR p htl)
                    · rcases hLR g hg with hInM | hNewR
                      · exact hLB g hInM
                      · exact Or.inr hNewR
            have hAltsSz : Code.altsSize alts < n := by rw [← hcsz]; simp [Code.size]; omega
            have hA32 : noW32 = true → altsUsesW32 cx.base.P cx.base.cert cx.base.feat (cx.base.cert.fn fid) alts = false := fun ht => by
              have := hCode32 ht; simp only [codeUsesW32, Bool.or_eq_false_iff] at this; exact this.1
            have hD32 : noW32 = true → optUsesW32 cx.base.P cx.base.cert cx.base.feat (cx.base.cert.fn fid) d = false := fun ht => by
              have := hCode32 ht; simp only [codeUsesW32, Bool.or_eq_false_iff] at this; exact this.2
            obtain ⟨hleA, hpiA, hLA⟩ := hAltsRec alts s0 sA altEs hAltsSz hge0 hAltsOk (codeNarrowFree_case hnf).1 hWord.1 hA32 halts
            have hOptRes : BCodeStateLe sA sO ∧ (∀ de, dE = some de → PeepInv noW32 s0.base.nextLocal sO.base.nextLocal de) ∧
                ∀ g ∈ sO.base.lifted, g ∈ sA.base.lifted ∨
                  (FnPeepInv noW32 (g.params.map Prod.fst) g.body ∧ g.name.toList.head? = some 'j') := by
              cases d with
              | none =>
                unfold tOptBigE at hopt; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hopt)
                exact ⟨BCodeStateLe.refl _, (fun _ h0 => by cases h0), fun _ hm => Or.inl hm⟩
              | some dc =>
                cases hdOk with
                | present hdcOk =>
                  unfold tOptBigE at hopt; obtain ⟨de, sO', hdc, hret⟩ := bBind_inv hopt; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                  have hdcSz : dc.size < n := by rw [← hcsz]; simp [Code.size, Code.optSize]; omega
                  obtain ⟨hleD, hpiD, hLD⟩ := ihS dc.size hdcSz dc rfl hdcOk (codeNarrowFree_case hnf).2 hWord.2 hnwRet hvdRet hD32
                    hvm hvmRep hvmVal hj32 hjNm (hlocVm.mono (Nat.le_trans hge0 hleA.base.nextLocal))
                    (hlocJ.mono (Nat.le_trans hge0 hleA.base.nextLocal)) hoffs256 hdc
                  exact ⟨hleD, fun de' hEq => by cases hEq; exact PeepInv_mono_w hleA.base.nextLocal (le_refl _) hpiD, hLD⟩
            obtain ⟨hleO, hpiO, hLO⟩ := hOptRes
            obtain ⟨hleC, hpiC⟩ := peepInv_tCaseBigE_w hfok hDatas (hleA.trans hleO).base.nextLocal hrxNo32 hnwRet hvdRet
              (fun p hp => PeepInv_mono_w (le_refl _) hleO.base.nextLocal (hpiA p hp)) hpiO hcase
            refine ⟨hpiC, fun g hg => ?_⟩
            have hInO : g ∈ sO.base.lifted := hleC.base.lifted ▸ hg
            rcases hLO g hInO with hInA | hNewO
            · exact hLA g hInA
            · exact Or.inr hNewO
          have hPlainCase :
              (do let altEs ← tAltsBigE cx fid retR vm jenv nz offs loaded x rx alts
                  let dE ← tOptBigE cx fid retR vm jenv nz offs loaded d
                  tCaseBigE cx nx rx retR altEs dE) st = .ok (e, st') →
              PeepInv noW32 st.base.nextLocal st'.base.nextLocal e ∧
              ∀ g ∈ st'.base.lifted, g ∈ st.base.lifted ∨
                (FnPeepInv noW32 (g.params.map Prod.fst) g.body ∧ g.name.toList.head? = some 'j') := fun h0 => by
            obtain ⟨altEs, sA, halts, h0⟩ := bBind_inv h0; obtain ⟨dE, sO, hopt, hcase⟩ := bBind_inv h0
            exact hAltsOpt st loaded nx sA sO st' altEs dE e (le_refl _) halts hopt hcase
          cases rx with
          | bigNat => exact hPlainCase hcode
          | base rb =>
            cases rb with
            | data did =>
              dsimp only at hcode; split at hcode
              · cases hld : lookupLoaded loaded x did with
                | some vx =>
                  simp only [hld] at hcode
                  obtain ⟨altEs, sA, halts, hcode⟩ := bBind_inv hcode; obtain ⟨dE, sO, hopt, hcase⟩ := bBind_inv hcode
                  exact hAltsOpt st loaded vx sA sO st' altEs dE e (le_refl _) halts hopt hcase
                | none =>
                  simp only [hld] at hcode
                  obtain ⟨vx, sV, hvx, hcode⟩ := bBind_inv hcode; obtain ⟨rfl, rfl, hleV⟩ := bFreshLocal_stateLe hvx (fun _ => rfl)
                  obtain ⟨altEs, sA, halts, hcode⟩ := bBind_inv hcode; obtain ⟨dE, sO, hopt, hcode⟩ := bBind_inv hcode
                  obtain ⟨ce, sC, hce, hret⟩ := bBind_inv hcode; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                  obtain ⟨hpiC, hLiftC⟩ := hAltsOpt _ _ _ sA sO sC altEs dE ce hleV.base.nextLocal halts hopt hce
                  refine ⟨PeepInv_letLocal_w (le_refl _) (by have h1 := (tAltsBigE_stateLe halts).base.nextLocal; have h2 := (tOptBigE_stateLe hopt).base.nextLocal; have h3 := (tCaseBigE_spec hce).1.base.nextLocal; dsimp only at h1; omega)
                    (PeepLeaf_toPeepInv_w (PeepLeaf_load_w (PeepLeaf_var_w nx))) hpiC,
                    fun g hg => (hLiftC g hg).elim (fun hm => Or.inl (hleV.base.lifted ▸ hm)) Or.inr⟩
              · exact hPlainCase hcode
            | _ => exact hPlainCase hcode

/-! ### Section 7B: `fnPeepInv_tFunBigE_w` & `BigProgramState.hasFun_word` -/

private theorem fnPeepInv_tFunBigE_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} (hbw : bigWordCoreProgram P cert plan = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {baseIdx : Nat} {stIn stOut : BState} {body : Lower.Expr}
    (hnl : stIn.base.nextLocal = baseIdx + fd.params.length)
    (hlf : stIn.base.lifted = [])
    (hcode :
      let feat := scanFeatures P
      let fast := bigFast P cert
      let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
      let paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
      let retR := cx.retRep f
      let pns := (List.range fd.params.length).map (fun k => localName (baseIdx + k))
      let initOffs : OffMap :=
        ((fd.params.map Prod.fst).zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
          match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
      tCodeBigE cx f retR (bBindVmPub [] (fd.params.map Prod.fst) (pns.zip paramReps))
        [] [] initOffs [] fd.body stIn = .ok (body, stOut)) :
    let noW32 := !programUsesW32Any P cert
    let pns := (List.range fd.params.length).map (fun k => localName (baseIdx + k))
    FnPeepInv noW32 pns body ∧
    ∀ g ∈ stOut.base.lifted, FnPeepInv noW32 (g.params.map Prod.fst) g.body ∧ g.name.toList.head? = some 'j' := by
  have hchk := bigWordCoreProgram_checked hbw
  have hfok := bigWordCoreProgram_fastOk hbw
  obtain ⟨_, hbodyOk⟩ := hchk.funs f fd hfun
  obtain ⟨_, _, hparamInfo, hrepRet, hcodeWord⟩ := bigWordCoreProgram_funInfo hbw hfun hsz
  set feat := scanFeatures P
  set fast := bigFast P cert
  set cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  set noW32 := !programUsesW32Any P cert
  have hNoFalse : noW32 = true → programUsesW32Any P cert = false := fun h => by simp only [noW32, Bool.not_eq_true'] at h; exact h
  have hDatas : noW32 = true → ∀ d D k fl sh, cx.base.cert.data? d = some D →
      validData cx.base.P cx.base.cert d = true → (k, fl) ∈ D.ctors → sh ∈ fl → cx.base.rep sh ≠ .w32 := by
    intro ht d D k fl sh hD hvd hc hsh hw
    have := programUsesW32Any_of_validData_field hD hvd hc hsh hw
    rw [hNoFalse ht] at this; cases this
  have hFunReps : noW32 = true → ∀ g gd, cx.base.P.fun? g = some gd → g < cx.base.P.size →
      cx.retRep g ≠ .base .w32 ∧ ∀ p ∈ gd.params.map Prod.fst, cx.varRep g p ≠ .base .w32 := by
    intro ht g gd hgf hgsz
    obtain ⟨_, _, hgpInfo, hgrRet, _⟩ := bigWordCoreProgram_funInfo hbw hgf hgsz
    refine ⟨fun hw => ?_, fun p hp hw => ?_⟩
    · have hbase : cx.base.rep (cert.fn g).ret = .w32 :=
        hgrRet.symm.trans (retBigRep_eq_base_inv_w (cert := cert) (plan := plan) (fast := fast) hw)
      have := programUsesW32Any_of_fun hgf hgsz (Or.inl hbase); rw [hNoFalse ht] at this; cases this
    · have hbase : cx.base.rep ((cert.fn g).var p) = .w32 :=
        (hgpInfo p hp).symm.trans (varBigRep_eq_base_inv_w (cert := cert) (plan := plan) (fast := fast) hw)
      have := programUsesW32Any_of_fun hgf hgsz (Or.inr (Or.inl ⟨p, hp, hbase⟩)); rw [hNoFalse ht] at this; cases this
  have hnwRet : noW32 = true → cx.retRep f ≠ .base .w32 := fun ht => (hFunReps ht f fd hfun hsz).1
  have hvdRet : ∀ d, cx.retRep f = .base (.data d) → validData P cert d = true := fun d hd =>
    (repOf_eq_data_inv_w (hrepRet.symm.trans (retBigRep_eq_base_inv_w (cert := cert) (plan := plan) (fast := fast) hd))).2
  have hCode32 : noW32 = true → codeUsesW32 P cert feat (cert.fn f) fd.body = false := fun ht => by
    cases hc : codeUsesW32 P cert feat (cert.fn f) fd.body
    · rfl
    · have := programUsesW32Any_of_fun hfun hsz (Or.inr (Or.inr hc)); rw [hNoFalse ht] at this; cases this
  set psNames := fd.params.map Prod.fst
  set paramReps := psNames.map fun p => cx.varRep f p
  set pns := (List.range fd.params.length).map (fun k => localName (baseIdx + k))
  have hpnsLt : AllLocalLt stIn.base.nextLocal pns := by
    intro s hs; simp only [pns, List.mem_map, List.mem_range] at hs
    obtain ⟨k, hk, rfl⟩ := hs; exact ⟨baseIdx + k, by omega, rfl⟩
  have hvm32 : noW32 = true → ∀ p ∈ bBindVmPub [] psNames (pns.zip paramReps), p.2.2 ≠ .base .w32 := fun ht p hp => by
    rcases bBindVmPub_mem_w hp with h1 | ⟨_, ⟨nm, pr⟩, hnr, rfl⟩
    · cases h1
    · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip (List.of_mem_zip hnr).2).2
      rw [← hqEq]; exact (hFunReps ht f fd hfun hsz).2 q hq
  have hvmRep : ∀ x nx rx, (bBindVmPub [] psNames (pns.zip paramReps)).lookup x = some (nx, .base rx) → rx = cx.base.rep ((cert.fn f).var x) := by
    intro x nx rx hlu
    have hmem := mem_of_lookup_eq_some_w hlu
    rcases bBindVmPub_mem_w hmem with h1 | ⟨q, ⟨nm, pr⟩, hnr, hEq⟩
    · cases h1
    · simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl, hprEq⟩ := hEq
      have hpx : x ∈ psNames := (List.of_mem_zip hnr).1
      have hprDef : pr = cx.varRep f x := by
        have hAux : ∀ (qs : List Var) (ns : List String), qs.length = ns.length →
            ∀ y nm' r', (y, nm', r') ∈ qs.zip (ns.zip (qs.map fun p => cx.varRep f p)) → r' = cx.varRep f y := by
          intro qs; induction qs with
          | nil => intro ns _ _ _ _ hm; cases hm
          | cons hd tl ih =>
            intro ns hlen y nm' r' hm; cases ns with
            | nil => simp at hlen
            | cons nh nt =>
              simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
              rcases hm with ⟨rfl, rfl, rfl⟩ | htl
              · rfl
              · exact ih nt (by simp at hlen; omega) y nm' r' htl
        exact hAux psNames pns (by simp [psNames, pns]) x nx pr hnr
      exact (varBigRep_eq_base_inv_w (cert := cert) (plan := plan) (fast := fast) (hprDef.symm.trans hprEq.symm)).symm.trans (hparamInfo x hpx)
  have hvmVal : ∀ p ∈ bBindVmPub [] psNames (pns.zip paramReps), ∀ d, p.2.2 = .base (.data d) → validData P cert d = true := by
    intro p hp d hd
    rcases bBindVmPub_mem_w hp with h1 | ⟨q, ⟨nm, pr⟩, hnr, rfl⟩
    · cases h1
    · obtain ⟨q', hq', hq'Eq⟩ := List.mem_map.mp (List.of_mem_zip (List.of_mem_zip hnr).2).2
      exact (repOf_eq_data_inv_w ((hparamInfo q' hq').symm.trans (varBigRep_eq_base_inv_w (cert := cert) (plan := plan) (fast := fast) (hq'Eq.trans hd)))).2
  have hlocVm : AllLocalLt stIn.base.nextLocal ((bBindVmPub [] psNames (pns.zip paramReps)).map fun p => p.2.1) := by
    intro s hs; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
    rcases bBindVmPub_mem_w hq with h1 | ⟨_, ⟨nm, pr⟩, hnr, rfl⟩
    · cases h1
    · exact hpnsLt _ (List.of_mem_zip (List.of_mem_zip hnr).2).1
  have hoffs : ∀ p ∈ (((psNames.zip (pns.zip paramReps)).filterMap fun (p, nm, r) => match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none)), p.2.2 ≤ 256 := by
    intro p hp; obtain ⟨⟨q, nm, rp⟩, _, hfm⟩ := List.mem_filterMap.mp hp
    cases rp with | bigNat => simp at hfm | base rb => cases rb <;> simp at hfm; subst hfm; exact Nat.zero_le _
  obtain ⟨_, hpiBody, hLift⟩ := peepInv_tCodeBigE_w (cx := cx) (noW32 := noW32) hfok hDatas hFunReps
    fd.body.size fd.body rfl hbodyOk (bigWordCoreProgram_codeNarrowFree hbw hfun hsz) hcodeWord hnwRet hvdRet hCode32 hvm32 hvmRep hvmVal
    (fun _ _ hm => by cases hm) (fun _ hm => by cases hm) hlocVm (fun _ hm => by cases hm) hoffs hcode
  refine ⟨PeepInv_toFnPeepInv_w hpnsLt hpiBody, fun g hg => ?_⟩
  rcases hLift g hg with hIn | hNew
  · rw [hlf] at hIn; cases hIn
  · exact hNew

private theorem mem_mapM_stateT_B_w {α β : Type} {f : α → BLowerM β} :
    ∀ {xs : List α} {st st' : BState} {ys : List β},
      (∀ x ∈ xs, ∀ s0 s1 y, f x s0 = .ok (y, s1) → BStateLe s0 s1) →
      xs.mapM (m := BLowerM) f st = .ok (ys, st') →
      BStateLe st st' ∧ ys.length = xs.length ∧
      ∀ x ∈ xs, ∃ y s1 s2, y ∈ ys ∧ f x s1 = .ok (y, s2) ∧ BStateLe st s1 ∧ BStateLe s2 st'
  | [], _, _, _, _, hm => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
    exact ⟨BStateLe.refl _, rfl, fun _ h => by cases h⟩
  | x :: tl, st, st', ys, hle, hm => by
    rw [List.mapM_cons] at hm
    obtain ⟨y, sm, h1, hm⟩ := bBind_inv hm; obtain ⟨ytl, s2, h2, hret⟩ := bBind_inv hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
    have hle1 := hle x List.mem_cons_self st sm y h1
    obtain ⟨hle2, hlen2, hall2⟩ := mem_mapM_stateT_B_w (fun z hz => hle z (List.mem_cons_of_mem _ hz)) h2
    refine ⟨hle1.trans hle2, by simp [hlen2], fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | htl
    · exact ⟨y, st, sm, List.mem_cons_self, h1, BStateLe.refl _, hle2⟩
    · obtain ⟨yz, s1, s2', hyMem, hfz, hleS1, hleS2⟩ := hall2 z htl
      exact ⟨yz, s1, s2', List.mem_cons_of_mem _ hyMem, hfz, hle1.trans hleS1, hleS2⟩

private theorem tFunBigE_extract_w {cx : BigCx} {f : FunId} {fd : Fun}
    {w? : Option PtrEqReflect.PtrEqWrapSpec} {st1 st2 : BState} {fns : List Lower.Fn}
    (hfunE : tFunBigE cx f fd w? st1 = .ok (fns, st2)) :
    let paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
    let retR := cx.retRep f
    let pns := (List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))
    let initOffs : OffMap :=
      ((fd.params.map Prod.fst).zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
        match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
    ∃ stIn stOut body,
      stIn.base.nextLocal = st1.base.nextLocal + fd.params.length ∧
      stIn.base.lifted = [] ∧
      tCodeBigE cx f retR (bBindVmPub [] (fd.params.map Prod.fst) (pns.zip paramReps))
        [] [] initOffs [] fd.body stIn = .ok (body, stOut) ∧
      DemandLe stOut.base.demand st2.base.demand ∧
      BFlagsLe stOut st2 ∧
      (({ name := funName f, params := (pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r),
          result := cx.aiurTy retR, body := body, isInline := shouldInlineFun cx.base.P cx.base.sched f fd } : Lower.Fn) ∈ fns ∨
       ∃ w p0 p1, w? = some w ∧ pns.length = w.prefixLen + 2 ∧ pns.drop w.prefixLen = [p0, p1] ∧
         ({ name := funName f, params := (pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r),
            result := cx.aiurTy retR, body := TypedLower.ptrEqWrapperBody w pns p0 p1, isInline := false } : Lower.Fn) ∈ fns ∧
         ({ name := PtrEqReflect.slowFunName f, params := (pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r),
            result := cx.aiurTy retR, body := body, isInline := false } : Lower.Fn) ∈ fns) ∧
      ∀ g ∈ stOut.base.lifted, g ∈ fns := by
  set paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
  set retR := cx.retRep f
  unfold tFunBigE at hfunE
  obtain ⟨_, s1, h1, hfunE⟩ := bBind_inv hfunE
  obtain ⟨_, s2, h2, hfunE⟩ := bBind_inv hfunE
  obtain ⟨pns, s3, h3, hfunE⟩ := bBind_inv hfunE
  obtain ⟨prevL, s4, h4, hfunE⟩ := bBind_inv hfunE
  obtain ⟨_, s5, h5, hfunE⟩ := bBind_inv hfunE
  obtain ⟨body, stOut, hcode, hfunE⟩ := bBind_inv hfunE
  obtain ⟨liftedHere, s6, h6, hfunE⟩ := bBind_inv hfunE
  obtain ⟨_, s7, h7, hret⟩ := bBind_inv hfunE
  have hnl1 := (forIn_markBigRep_stateLe id _ h1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)).1
  obtain ⟨hnl2, _, _⟩ := markBigRep_stateLe h2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)
  obtain ⟨hpnsEq, hs3Eq⟩ := bFreshLocals_inv_w h3 (fun _ => rfl) (fun _ _ => rfl)
  have hs4Eq : s4 = s3 ∧ prevL = s3 := by simp [get, MonadState.get, getThe, MonadStateOf.get, StateT.get] at h4; exact ⟨h4.2.symm, h4.1.symm⟩
  have hs5Eq : s5 = { s3 with base := { s3.base with lifted := [] } } := by
    rw [hs4Eq.1] at h5; simp [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at h5; exact h5.symm
  have hlH : liftedHere = stOut ∧ s6 = stOut := by
    simp [get, MonadState.get, getThe, MonadStateOf.get, StateT.get] at h6; exact ⟨h6.1.symm, h6.2.symm⟩
  have hs7Eq : s7 = { stOut with base := { stOut.base with lifted := prevL.base.lifted } } := by
    rw [hlH.2] at h7; simp [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at h7; exact h7.symm
  have hnl5 : s5.base.nextLocal = st1.base.nextLocal + fd.params.length := by rw [hs5Eq, hs3Eq, hnl2, hnl1]
  have hlf5 : s5.base.lifted = [] := by rw [hs5Eq]
  have hpnsDef : pns = (List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k)) := by
    rw [hpnsEq, hnl2, hnl1]
  have hcode' : tCodeBigE cx f retR (bBindVmPub [] (fd.params.map Prod.fst)
      (((List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))).zip paramReps))
      [] [] (((fd.params.map Prod.fst).zip (((List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))).zip paramReps)).filterMap fun (p, nm, r) =>
        match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none) [] fd.body s5 = .ok (body, stOut) := by
    have hBV : ∀ (fBV : BVarMap → List Var → List (String × BigRep) → BVarMap),
        tCodeBigE cx f retR (fBV [] (fd.params.map Prod.fst) (pns.zip paramReps))
          [] [] (((fd.params.map Prod.fst).zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
            match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none) [] fd.body s5 = .ok (body, stOut) →
        (∀ vm' ps' nrs', fBV vm' ps' nrs' = bBindVmPub vm' ps' nrs') →
        tCodeBigE cx f retR (bBindVmPub [] (fd.params.map Prod.fst) (pns.zip paramReps))
          [] [] (((fd.params.map Prod.fst).zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
            match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none) [] fd.body s5 = .ok (body, stOut) :=
      fun _ hc hEq => by rw [hEq] at hc; exact hc
    have h1 := hBV _ hcode (bBindVm_poly_w _ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))
    rw [← hpnsDef]; exact h1
  rw [hlH.1, hpnsDef] at hret
  have hretRes : s7 = st2 ∧
      (({ name := funName f, params := (((List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))).zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r),
          result := cx.aiurTy retR, body := body, isInline := shouldInlineFun cx.base.P cx.base.sched f fd } : Lower.Fn) ∈ fns ∨
       ∃ w p0 p1, w? = some w ∧ ((List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))).length = w.prefixLen + 2 ∧
         ((List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))).drop w.prefixLen = [p0, p1] ∧
         ({ name := funName f, params := (((List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))).zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r),
            result := cx.aiurTy retR, body := TypedLower.ptrEqWrapperBody w ((List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))) p0 p1, isInline := false } : Lower.Fn) ∈ fns ∧
         ({ name := PtrEqReflect.slowFunName f, params := (((List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))).zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r),
            result := cx.aiurTy retR, body := body, isInline := false } : Lower.Fn) ∈ fns) ∧
      ∀ g ∈ stOut.base.lifted, g ∈ fns := by
    cases w? with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
      exact ⟨rfl, Or.inl List.mem_cons_self, fun g hg => List.mem_cons_of_mem _ hg⟩
    | some w =>
      dsimp only at hret
      by_cases hlen : (((List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))).length == w.prefixLen + 2) = true
      · simp only [hlen, ↓reduceIte] at hret
        cases hdrop : ((List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))).drop w.prefixLen with
        | nil =>
          rw [hdrop] at hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
          exact ⟨rfl, Or.inl List.mem_cons_self, fun g hg => List.mem_cons_of_mem _ hg⟩
        | cons p0 r0 =>
          cases r0 with
          | nil =>
            rw [hdrop] at hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
            exact ⟨rfl, Or.inl List.mem_cons_self, fun g hg => List.mem_cons_of_mem _ hg⟩
          | cons p1 r1 =>
            cases r1 with
            | nil =>
              rw [hdrop] at hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
              exact ⟨rfl, Or.inr ⟨w, p0, p1, rfl, beq_iff_eq.mp hlen, hdrop, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩,
                fun g hg => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)⟩
            | cons _ _ =>
              rw [hdrop] at hret; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
              exact ⟨rfl, Or.inl List.mem_cons_self, fun g hg => List.mem_cons_of_mem _ hg⟩
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hret
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
        exact ⟨rfl, Or.inl List.mem_cons_self, fun g hg => List.mem_cons_of_mem _ hg⟩
  obtain ⟨hst2Eq, hMainOrWrap, hLiftInFns⟩ := hretRes
  exact ⟨s5, stOut, body, hnl5, hlf5, hcode',
    by rw [← hst2Eq, hs7Eq]; exact DemandLe.refl _,
    by rw [← hst2Eq, hs7Eq]; exact BFlagsLe.withBase _ _,
    hMainOrWrap, hLiftInFns⟩

/-- Word-capable, active-peephole function extraction from `BigProgramState` (ZERO `isCleanNoU32`
restriction; returns `FnPeepInv (!programUsesW32Any P cert)` for both `body` and lifted jps). -/
theorem BigProgramState.hasFun_word {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    (hfNotBound : f ∉ boundFids := by simp) :
    let feat := scanFeatures P
    let fast := bigFast P cert
    let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    let ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
    let repDataId : Shape → Option Nat := fun s => match fast.repOf s with | .data d => some d | _ => none
    let repEnumId : Shape → Option Src.CId := fun s => match fast.repOf s with | .enum ind => some ind | _ => none
    let ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands
    let paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
    let retR := cx.retRep f
    ∃ baseIdx stIn stOut body,
      let pns := (List.range fd.params.length).map (fun k => localName (baseIdx + k))
      let initOffs : OffMap :=
        ((fd.params.map Prod.fst).zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
          match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
      stIn.base.nextLocal = baseIdx + fd.params.length ∧
      stIn.base.lifted = [] ∧
      tCodeBigE cx f retR (bBindVmPub [] (fd.params.map Prod.fst) (pns.zip paramReps))
        [] [] initOffs [] fd.body stIn = .ok (body, stOut) ∧
      DemandLe stOut.base.demand lp.demand ∧
      BFlagsLe stOut ps.stFinal ∧
      FnPeepInv (!programUsesW32Any P cert) pns body ∧
      (WorldHasFn world (qualified (funName f)) pns
          (qualifyExprF F (Peephole.rewriteExpr body)) ∨
        ∃ w p0 p1,
          pns.length = w.prefixLen + 2 ∧
          pns.drop w.prefixLen = [p0, p1] ∧
          w ∈ ptrEqWraps ∧
          w.fid = f ∧
          WorldHasFn world (qualified (funName f)) pns
            (qualifyExprF F (Peephole.rewriteExpr (ptrEqWrapperBody w pns p0 p1))) ∧
          WorldHasFn world (qualified (slowFunName f)) pns
            (qualifyExprF F (Peephole.rewriteExpr body))) ∧
      (∀ g ∈ stOut.base.lifted,
        FnPeepInv (!programUsesW32Any P cert) (g.params.map Prod.fst) g.body ∧
        WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
          (qualifyExprF F (Peephole.rewriteExpr g.body))) := by
  have hmemFL := funList_mem_of_fun? hfun hsz
  obtain ⟨_, _, hallFuns⟩ := mem_mapM_stateT_B_w (fun _ _ _ _ _ hf => tFunBigE_stateLe hf) ps.hFuns
  obtain ⟨hleEnt, _, _⟩ := mem_mapM_stateT_B_w (fun _ _ _ _ _ he => (tEntryBigE_spec he).1) ps.hEntries
  obtain ⟨fns, st1, st2, hfnsMem, hfunE, _, hle2Funs⟩ := hallFuns (f, fd) hmemFL
  obtain ⟨stIn, stOut, body, hnl5, hlf5, hcode', hdemOut2, hflOut2, hMainOrWrap, hLiftInFns⟩ :=
    tFunBigE_extract_w hfunE
  obtain ⟨hBodyPeep, hLiftPeep⟩ := fnPeepInv_tFunBigE_w hbw hfun hsz hnl5 hlf5 hcode'
  set feat := scanFeatures P
  set fast := bigFast P cert
  set cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  set ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
  set repDataId : Shape → Option Nat := fun s => match fast.repOf s with | .data d => some d | _ => none
  set repEnumId : Shape → Option Src.CId := fun s => match fast.repOf s with | .enum ind => some ind | _ => none
  set ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands ps.profileRows
  set paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
  set pns := (List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))
  have hdemLp : DemandLe stOut.base.demand lp.demand := by
    rw [ps.hDemand]; exact (hdemOut2.trans hle2Funs.base.demand).trans hleEnt.base.demand
  have hflLp : BFlagsLe stOut ps.stFinal := (hflOut2.trans hle2Funs.flags).trans hleEnt.flags
  have hlenPns : pns.length = paramReps.length := by simp [pns, paramReps]
  have hparamsFst : ((pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r)).map Prod.fst = pns := by
    rw [List.map_map]; change (pns.zip paramReps).map Prod.fst = pns; exact List.map_fst_zip (Nat.le_of_eq hlenPns)
  have hInProg : ∀ g : Lower.Fn, g ∈ fns → Peephole.rewriteFn g ∈ lp.program.functions := fun g hg => by
    rw [ps.hFuncs]; apply List.mem_append_left; apply List.mem_append_right; apply List.mem_map_of_mem
    rw [List.mem_flatten]; exact ⟨fns, hfnsMem, hg⟩
  refine ⟨st1.base.nextLocal, stIn, stOut, body, hnl5, hlf5, hcode', hdemLp, hflLp, hBodyPeep, ?_, ?_⟩
  · rcases hMainOrWrap with hMain | ⟨w, p0, p1, hfind, hpnsLen, hpnsDrop, hWrap, hSlow⟩
    · left
      have hIn := hInProg _ hMain
      simpa only [Peephole.rewriteFn, hparamsFst] using lw.hasFn _ hIn (isUnboundFnName_funName_of_not_mem hfNotBound)
    · right
      have hwMem : w ∈ PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId
          ptrEqCands :=
        PtrEqReflect.buildPtrEqWraps_mem_of_profileRows (List.mem_of_find?_eq_some hfind)
      have hwFid : w.fid = f := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      have hInW := hInProg _ hWrap
      have hInS := hInProg _ hSlow
      exact ⟨w, p0, p1, hpnsLen, hpnsDrop, hwMem, hwFid,
        by simpa only [Peephole.rewriteFn, hparamsFst] using lw.hasFn _ hInW (isUnboundFnName_funName_of_not_mem hfNotBound),
        by simpa only [Peephole.rewriteFn, hparamsFst] using lw.hasFn _ hInS (isUnboundFnName_slowFunName_of_not_mem hfNotBound)⟩
  · intro g hg
    have hUnb : isUnboundFnName boundFids (Peephole.rewriteFn g).name :=
      isUnboundFnName_of_head?_ne_f (by change g.name.toList.head? ≠ some 'f'; rw [(hLiftPeep g hg).2]; decide)
    exact ⟨(hLiftPeep g hg).1, lw.hasFn (Peephole.rewriteFn g) (hInProg g (hLiftInFns g hg)) hUnb⟩

end BigPeepAndSafe


end IxCC.AiurBackend.BigNatWordBackward
