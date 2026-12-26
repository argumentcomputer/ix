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

open private evalExprN_tuple0_inv_w selectArm_obj_bind1_ne_w selectArm_nil_ne_some_w tBind_step_inv tLift_err_false tMark_inv tFreshLocal_inv wordRepOfW mem_of_lookup_eq_some_w from IxCCAiur.BigNatWordCore

/-! ## Section 6: Word-Capable `TypedLower.tPrimE` Base Soundness over `BTVR` -/

section BaseTypedPrimWord

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Micro-Inversions, `CoerceTargetOk` Word Constructors, and `Fir.evalRhs` Helpers -/

private theorem evalExprN_index_w {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {i : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.index e i) h r h') :
    ∃ vs, EvalExprN world d types locals e h (.tuple vs) h' ∧ vs[i]? = some r := by
  cases ev with
  | index he hget =>
    rename_i v
    cases v with
    | tuple vs =>
      simp only [Aiur.projectValue] at hget
      cases hg : vs[i]? with
      | none => simp [hg] at hget
      | some x =>
        rw [hg] at hget
        simp only [pure, Except.pure, Except.ok.injEq] at hget
        subst hget; exact ⟨vs, he, hg⟩
    | field _ | construct _ _ _ | ptr _ _ => simp [Aiur.projectValue] at hget

private theorem evalExprN_project_raw_w {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {i : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.project e i) h r h') :
    ∃ vs, EvalExprN world d types locals e h (.tuple vs) h' ∧ vs[i]? = some r := by
  cases ev with
  | project he hget =>
    rename_i v
    cases v with
    | tuple vs =>
      simp only [Aiur.projectValue] at hget
      cases hg : vs[i]? with
      | none => simp [hg] at hget
      | some x =>
        rw [hg] at hget
        simp only [pure, Except.pure, Except.ok.injEq] at hget
        subst hget; exact ⟨vs, he, hg⟩
    | field _ | construct _ _ _ | ptr _ _ => simp [Aiur.projectValue] at hget

private theorem evalExprN_project_w {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Lower.Expr} {i : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (qualifyExprF F (.project e i)) h r h') :
    ∃ vs, EvalExprN world d types locals (qualifyExprF F e) h (.tuple vs) h' ∧ vs[i]? = some r := by
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
  exact evalExprN_project_raw_w ev

private theorem evalExprN_let_wild_tuple2_w {world : World F} {d : Nat}
    {locals : Environment F Nat} {nm : String} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.letValue (.tuple [.wildcard, .bind nm]) e1 e2) h r h') :
    ∃ v1 v2 hm, EvalExprN world d [] locals e1 h (.tuple [v1, v2]) hm ∧
      EvalExprN world d [] ((nm, v2) :: locals) e2 hm r h' := by
  cases ev with
  | letValue ev1 hmp ev2 =>
    rename_i v _ _
    cases v with
    | tuple vs =>
      rcases vs with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hmp
      subst hmp; exact ⟨v1, v2, _, ev1, ev2⟩
    | field _ | construct _ _ _ | ptr _ _ => simp [World.matchPattern, matchPatternWith] at hmp

private theorem evalExprN_let_tuple2_wild_w {world : World F} {d : Nat}
    {locals : Environment F Nat} {nm : String} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.letValue (.tuple [.bind nm, .wildcard]) e1 e2) h r h') :
    ∃ v1 v2 hm, EvalExprN world d [] locals e1 h (.tuple [v1, v2]) hm ∧
      EvalExprN world d [] ((nm, v1) :: locals) e2 hm r h' := by
  cases ev with
  | letValue ev1 hmp ev2 =>
    rename_i v _ _
    cases v with
    | tuple vs =>
      rcases vs with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hmp
      subst hmp; exact ⟨v1, v2, _, ev1, ev2⟩
    | field _ | construct _ _ _ | ptr _ _ => simp [World.matchPattern, matchPatternWith] at hmp

private theorem evalExprN_let_tuple2_w {world : World F} {d : Nat}
    {locals : Environment F Nat} {n1 n2 : String} {e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.letValue (.tuple [.bind n1, .bind n2]) e1 e2) h r h') :
    ∃ v1 v2 hm, EvalExprN world d [] locals e1 h (.tuple [v1, v2]) hm ∧
      EvalExprN world d [] ((n1, v1) :: (n2, v2) :: locals) e2 hm r h' := by
  cases ev with
  | letValue ev1 hmp ev2 =>
    rename_i v _ _
    cases v with
    | tuple vs =>
      rcases vs with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hmp
      subst hmp; exact ⟨v1, v2, _, ev1, ev2⟩
    | field _ | construct _ _ _ | ptr _ _ => simp [World.matchPattern, matchPatternWith] at hmp

private theorem evalExprN_array8_w {world : World F} {d : Nat}
    {locals : Environment F Nat} {e0 e1 e2 e3 e4 e5 e6 e7 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.array [e0, e1, e2, e3, e4, e5, e6, e7]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 h1 h2 h3 h4 h5 h6 h7,
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 h3 ∧
      EvalExprN world d [] locals e3 h3 v3 h4 ∧
      EvalExprN world d [] locals e4 h4 v4 h5 ∧
      EvalExprN world d [] locals e5 h5 v5 h6 ∧
      EvalExprN world d [] locals e6 h6 v6 h7 ∧
      EvalExprN world d [] locals e7 h7 v7 h' ∧
      r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] := by
  cases ev with
  | array hs =>
    cases hs with | cons ev0 hs1 =>
    cases hs1 with | cons ev1 hs2 =>
    cases hs2 with | cons ev2 hs3 =>
    cases hs3 with | cons ev3 hs4 =>
    cases hs4 with | cons ev4 hs5 =>
    cases hs5 with | cons ev5 hs6 =>
    cases hs6 with | cons ev6 hs7 =>
    cases hs7 with | cons ev7 hs8 =>
    cases hs8
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, rfl⟩


omit [Field F] [DecidableEq F] in
private theorem coerceTargetOk_word_w {P : Program} {cert : ShapeCert} {feat : Features}
    {w : IxCC.Src.Width} {n : Nat} (hn : n < w.size) :
    CoerceTargetOk P cert feat (wordRepOfW w) (.lit (.nat n)) := by
  refine Or.inr (Or.inr ⟨.word w, ?_, .word hn⟩)
  cases w <;> rfl

omit [Field F] [DecidableEq F] in
private theorem evalRhs_word1_w {P : Program} {ρ : Env} {w : IxCC.Src.Width}
    {wop : IxCC.Src.WordOp} {a : Arg} {n : Nat}
    (ha : a.eval ρ = some (.lit (.nat n)))
    (har : wop.arity = 1) (hndec : wop.isDecision = false)
    (hrng : wop = .ofNat ∨ n < w.size) :
    IxCC.Fir.evalRhs P ρ (.prim (.word w wop) [a]) = .ok (.lit (.nat (wop.eval w n 0).val)) := by
  simp only [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, Option.map,
    IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.wordSem,
    har, hndec, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hcond : ((wop == .ofNat) || decide (n < w.size)) = true := by
    rcases hrng with rfl | hlt <;> simp [*]
  simp [hcond]

omit [Field F] [DecidableEq F] in
private theorem evalRhs_word2_w {P : Program} {ρ : Env} {w : IxCC.Src.Width}
    {wop : IxCC.Src.WordOp} {a b : Arg} {na nb : Nat}
    (ha : a.eval ρ = some (.lit (.nat na))) (hb : b.eval ρ = some (.lit (.nat nb)))
    (har : wop.arity = 2) (hndec : wop.isDecision = false)
    (hna : na < w.size) (hnb : nb < w.size) :
    IxCC.Fir.evalRhs P ρ (.prim (.word w wop) [a, b]) = .ok (.lit (.nat (wop.eval w na nb).val)) := by
  simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, hb,
    IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.wordSem,
    har, hndec, hna, hnb]

/-! ### `TypedLower.tArgRaw` & `TypedLower.tArgE` Soundness over `BTVR` (ALL Base Reps) -/

private def isBigVarArgPub (vm : BVarMap) : Arg → Bool
  | .var x => match vm.lookup x with | some (_, .bigNat) => true | _ => false
  | _ => false

private theorem isBigVarArgPub_of_isBigArgPub {vm : BVarMap} {a : Arg}
    (h : isBigArgPub vm a = false) : isBigVarArgPub vm a = false := by
  cases a <;> simp [isBigArgPub, isBigVarArgPub] at h ⊢; exact h

omit [Field F] [DecidableEq F] in
private theorem lookup_bvmToTvmPub_eq_w {vm : BVarMap} {x : Var} {nx : String} {rx : Rep}
    (hnb : isBigVarArgPub vm (.var x) = false)
    (hl : (bvmToTvmPub vm).lookup x = some (nx, rx)) :
    vm.lookup x = some (nx, .base rx) := by
  induction vm with
  | nil => simp [bvmToTvmPub] at hl
  | cons p tl ih =>
    rcases p with ⟨y, ny, ry⟩
    unfold isBigVarArgPub at hnb
    simp only [bvmToTvmPub, List.map_cons, List.lookup_cons] at hl hnb ⊢
    by_cases hxy : (x == y) = true
    · simp only [hxy, Option.some.injEq, Prod.mk.injEq] at hl hnb ⊢
      obtain ⟨rfl, hrx⟩ := hl
      cases ry with
      | bigNat => simp at hnb
      | base rb =>
        simp only [BigRep.toBaseRep] at hrx
        subst hrx; exact ⟨rfl, rfl⟩
    · have hxyf : (x == y) = false := Bool.eq_false_iff.mpr hxy
      simp only [hxyf] at hl hnb ⊢
      exact ih hnb hl

omit [Field F] [DecidableEq F] in
private theorem mem_bvmToTvmPub_w {vm : BVarMap} {x : Var} {nx : String} {rx : Rep}
    (h : (x, nx, rx) ∈ bvmToTvmPub vm) :
    (x, nx, .base rx) ∈ vm ∨ (rx = .nat natLimit ∧ (x, nx, .bigNat) ∈ vm) := by
  unfold bvmToTvmPub at h
  obtain ⟨⟨y, ny, ry⟩, hmem, heq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, hrx⟩ := heq
  cases ry with
  | base rb => simp only [BigRep.toBaseRep] at hrx; subst hrx; exact Or.inl hmem
  | bigNat => simp only [BigRep.toBaseRep] at hrx; exact Or.inr ⟨hrx.symm, hmem⟩

private theorem eval_tArgRaw_base_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F}
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {e : Lower.Expr} {ra : Rep}
    {st st' : TState} {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hnoBig : isBigVarArgPub vm a = false)
    (hraw : TypedLower.tArgRaw { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a st = .ok ((e, ra), st'))
    (henv : BEnvRel P cert plan fast h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ v, a.eval ρ = some v ∧ BTVR P cert plan fast h' (.base ra) v w ∧ Heap.Extends h h' := by
  unfold TypedLower.tArgRaw at hraw
  cases a with
  | var x =>
    cases hl : (bvmToTvmPub vm).lookup x with
    | none => simp only [hl] at hraw; exact False.elim (tLift_err_false (st := st) hraw (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hraw
      have hvm := lookup_bvmToTvmPub_eq_w hnoBig hl
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨hloc, rfl⟩ := evalExprN_var_inv ev
      obtain ⟨v, hρ, hbtvr⟩ := henv.rel x nx (.base rx) w hvm hloc
      exact ⟨v, hρ, hbtvr, Heap.Extends.refl _⟩
  | lit l =>
    cases l with
    | nat n =>
      by_cases hlt : n < natLimit
      · simp only [hlt, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hraw
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
        exact ⟨.lit (.nat n), rfl, .nat (Nat.lt_min.mpr ⟨Nat.lt_succ_self n, hlt⟩), Heap.Extends.refl _⟩
      · simp only [hlt, ↓reduceIte] at hraw
        exact False.elim (tLift_err_false (st := st) hraw (fun _ _ => rfl))
    | str s =>
      obtain ⟨_, s1, _, hraw⟩ := tBind_step_inv hraw
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
      have hqObj : qualifyName objName = objQName := rfl
      simp only [strE, mk, qualifyExprF, qualifyExpr, hqObj, Option.map_some,
        Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
      cases hargs with | cons evB htl =>
      cases htl
      obtain ⟨hb, ext⟩ := eval_bytesE evB
      exact ⟨.lit (.str s), rfl, .obj (.str hb), ext⟩
  | erased =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hraw)
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv_w ev
    exact ⟨.erased, rfl, .irr, Heap.Extends.refl _⟩

/-- `TypedLower.coerceE` from `.obj` to any numeric/word rep never evaluates on `strE s`
(since `strE s` constructs `Obj::S`, whereas numeric coercions match only `Obj::N`). -/
private theorem eval_coerceE_obj_num_strE_false {cx : TCx} {world : World F} {dDepth : Nat}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {toR : Rep} {s : String} {res : Lower.Expr} {st st' : TState}
    (htNum : (∃ b, toR = .nat b) ∨ toR = .w8 ∨ toR = .w16 ∨ toR = .w32 ∨ toR = .w64)
    (hco : TypedLower.coerceE cx .obj toR (strE s) st = .ok (res, st'))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') : False := by
  have hStrVal : ∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F (strE s)) h w0 hm →
      ∃ wb, w0 = .construct objQName "S" [wb] := by
    intro w0 hm evS
    have hqObj : qualifyName objName = objQName := rfl
    simp only [strE, mk, qualifyExprF, qualifyExpr, hqObj, Option.map_some,
      Aiur.Generic.Expr.map, List.map] at evS
    obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evS
    cases hargs with | cons _ htl => cases htl; exact ⟨_, rfl⟩
  have hMatchN : ∀ (vn : String) (body : Lower.Expr),
      EvalExprN world dDepth [] locals (qualifyExprF F (matchE (strE s) [(pN (.bind vn), body)])) h r h' → False := by
    intro vn body evM
    have hqObj : qualifyName objName = objQName := rfl
    simp only [matchE, pN, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy, hqObj,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evM
    obtain ⟨w0, hm, bs, bd, evS, hsel, _⟩ := evalExprN_match_inv evM
    obtain ⟨wb, rfl⟩ := hStrVal w0 hm evS
    rw [selectArm_obj_bind1_ne_w (by decide)] at hsel
    exact selectArm_nil_ne_some_w hsel
  unfold TypedLower.coerceE at hco
  rcases htNum with ⟨b, rfl⟩ | rfl | rfl | rfl | rfl
  · simp only [show (Rep.obj == Rep.nat b) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hco
    obtain ⟨_, s1, _, hco⟩ := tBind_step_inv hco
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hco)
    exact hMatchN _ _ ev
  · simp only [show (Rep.obj == Rep.w8) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hco
    obtain ⟨_, s1, _, hco⟩ := tBind_step_inv hco
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hco)
    exact hMatchN _ _ ev
  · simp only [show (Rep.obj == Rep.w16) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hco
    obtain ⟨_, s1, _, hco⟩ := tBind_step_inv hco
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hco)
    exact hMatchN _ _ ev
  · simp only [show (Rep.obj == Rep.w32) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hco
    obtain ⟨_, s1, _, hco⟩ := tBind_step_inv hco
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hco)
    exact hMatchN _ _ ev
  · simp only [show (Rep.obj == Rep.w64) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hco
    obtain ⟨_, s1, _, hco⟩ := tBind_step_inv hco
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hco)
    exact hMatchN _ _ ev

private theorem eval_tArgRaw_to_nat_big_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {ea xa : Lower.Expr} {ra : Rep}
    {st st1 st1' st2 : TState} {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hnoBig : isBigVarArgPub vm a = false)
    (hnoObj : isObjArgPub vm a = false)
    (hu32Tier : (∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) → lp.tier = .u32 ∨ lp.tier = .u64)
    (hraw : TypedLower.tArgRaw { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a st = .ok ((ea, ra), st1))
    (hco : TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } ra (.nat natLimit) ea st1' = .ok (xa, st2))
    (hdem : DemandLe st2.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F xa) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧
      (ra.isFieldNat = true → n < ra.fieldBound) ∧
      n < natLimit ∧ w = .field (n : F) ∧ Heap.Extends h h' := by
  have hraNeObj : ra ≠ .obj := by
    intro hObj; subst hObj
    unfold TypedLower.tArgRaw at hraw
    cases a with
    | var x =>
      cases hl : (bvmToTvmPub vm).lookup x with
      | none => simp only [hl] at hraw; exact False.elim (tLift_err_false (st := st) hraw (fun _ _ => rfl))
      | some nr =>
        rcases nr with ⟨nx, rx⟩
        simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
        obtain ⟨⟨_, rfl⟩, _⟩ := hraw
        have hvm := lookup_bvmToTvmPub_eq_w hnoBig hl
        simp [isObjArgPub, hvm] at hnoObj
    | lit l =>
      cases l with
      | nat n =>
        by_cases hlt : n < natLimit <;> simp only [hlt, ↓reduceIte] at hraw
        · cases (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hraw)).1).2
        · exact False.elim (tLift_err_false (st := st) hraw (fun _ _ => rfl))
      | str s =>
        obtain ⟨_, s1', _, hraw⟩ := tBind_step_inv hraw
        obtain ⟨⟨rfl, _⟩, _⟩ := Prod.mk.inj (Except.ok.inj hraw)
        exact eval_coerceE_obj_num_strE_false (Or.inl ⟨natLimit, rfl⟩) hco ev
    | erased => cases (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hraw)).1).2
  have hu32 : (ra = .w32 ∨ Rep.nat natLimit = .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
    rintro (rfl | h2)
    · apply hu32Tier
      unfold TypedLower.tArgRaw at hraw
      cases a with
      | var x =>
        cases hl : (bvmToTvmPub vm).lookup x with
        | none => simp only [hl] at hraw; exact False.elim (tLift_err_false (st := st) hraw (fun _ _ => rfl))
        | some nr =>
          rcases nr with ⟨nx, rx⟩
          simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
          obtain ⟨⟨_, rfl⟩, _⟩ := hraw
          exact ⟨x, nx, rfl, lookup_bvmToTvmPub_eq_w hnoBig hl⟩
      | lit l =>
        cases l with
        | nat n =>
          by_cases hlt : n < natLimit <;> simp only [hlt, ↓reduceIte] at hraw
          · cases (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hraw)).1).2
          · exact False.elim (tLift_err_false (st := st) hraw (fun _ _ => rfl))
        | str _ =>
          obtain ⟨_, _, _, hraw⟩ := tBind_step_inv hraw
          cases (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hraw)).1).2
      | erased => cases (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hraw)).1).2
    · cases h2
  obtain ⟨v, ⟨hav, hfb⟩, hbtvr, ext⟩ := eval_coerceE_base_word fc ww ps
    ⟨fun h => False.elim (hraNeObj h), fun _ => by decide, fun _ => Or.inr (by decide)⟩
    hu32 hco hdem ev
    (Q := fun v => a.eval ρ = some v ∧ (ra.isFieldNat = true → ∀ n, v = .lit (.nat n) → n < ra.fieldBound))
    (fun w0 hm _ ev0 => by
      obtain ⟨v, hav, hb, ext0⟩ := eval_tArgRaw_base_w hnoBig hraw henv ev0
      refine ⟨v, ⟨hav, fun hfn n hvn => ?_⟩, hb, ext0⟩
      obtain ⟨m, hmfb, _, hvm, _⟩ := hb.fieldNat_inv (by simpa [BigRep.isFieldNat] using hfn)
      have hmn : n = m := Lam.Lit.nat.inj (Fir.Val.lit.inj (hvn.symm.trans hvm))
      subst hmn
      have hle : (BigRep.base ra).fieldBound ≤ ra.fieldBound := by
        cases ra <;> simp [BigRep.fieldBound, Rep.fieldBound]
      exact Nat.lt_of_lt_of_le hmfb hle)
    (fun _ _ => Or.inr (Or.inl rfl))
  obtain ⟨n, hnb, hn, rfl, rfl⟩ := hbtvr.fieldNat_inv rfl
  exact ⟨n, hav, fun hfn => hfb hfn n rfl, hn, rfl, ext⟩

private theorem eval_tArgE_base_word_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {target : Rep}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hnoBig : isBigVarArgPub vm a = false)
    (hnoObj : isObjArgPub vm a = false)
    (htNum : (∃ b, target = .nat b) ∨ target = .w8 ∨ target = .w16 ∨ target = .w32 ∨ target = .w64)
    (hu32Tier : ((∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ target = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a target st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hTarget : ∀ v, a.eval ρ = some v →
      ((target = .w8 ∨ target = .w16 ∨ target = .w32 ∨ target = .w64) →
        ∃ n, v = .lit (.nat n) ∧ n < U64.base) →
      CoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, a.eval ρ = some v ∧ BTVR P cert plan (bigFast P cert) h' (.base target) v w ∧ Heap.Extends h h' := by
  have htNotObj : target ≠ .obj := by
    rcases htNum with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> (intro h; cases h)
  have hFromRaw : ∀ {ea : Lower.Expr} {ra : Rep} {s1 : TState},
      TypedLower.tArgRaw { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a st = .ok ((ea, ra), s1) →
      TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } ra target ea s1 = .ok (e, st') →
      ∃ v, a.eval ρ = some v ∧ BTVR P cert plan (bigFast P cert) h' (.base target) v w ∧ Heap.Extends h h' := by
    intro ea ra s1 hraw hco
    have hraNeObj : ra ≠ .obj := by
      intro hObj; subst hObj
      unfold TypedLower.tArgRaw at hraw
      cases a with
      | var x =>
        cases hl : (bvmToTvmPub vm).lookup x with
        | none => simp only [hl] at hraw; exact False.elim (tLift_err_false (st := st) hraw (fun _ _ => rfl))
        | some nr =>
          rcases nr with ⟨nx, rx⟩
          simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
          obtain ⟨⟨_, rfl⟩, _⟩ := hraw
          have hvm := lookup_bvmToTvmPub_eq_w hnoBig hl
          simp [isObjArgPub, hvm] at hnoObj
      | lit l =>
        cases l with
        | nat n =>
          by_cases hlt : n < natLimit <;> simp only [hlt, ↓reduceIte] at hraw
          · cases (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hraw)).1).2
          · exact False.elim (tLift_err_false (st := st) hraw (fun _ _ => rfl))
        | str s =>
          obtain ⟨_, _, _, hraw⟩ := tBind_step_inv hraw
          obtain ⟨⟨rfl, _⟩, _⟩ := Prod.mk.inj (Except.ok.inj hraw)
          exact eval_coerceE_obj_num_strE_false htNum hco ev
      | erased => cases (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hraw)).1).2
    have hu32 : (ra = .w32 ∨ target = .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
      rintro (rfl | h2)
      · apply hu32Tier; left
        unfold TypedLower.tArgRaw at hraw
        cases a with
        | var x =>
          cases hl : (bvmToTvmPub vm).lookup x with
          | none => simp only [hl] at hraw; exact False.elim (tLift_err_false (st := st) hraw (fun _ _ => rfl))
          | some nr =>
            rcases nr with ⟨nx, rx⟩
            simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
            obtain ⟨⟨_, rfl⟩, _⟩ := hraw
            exact ⟨x, nx, rfl, lookup_bvmToTvmPub_eq_w hnoBig hl⟩
        | lit l =>
          cases l with
          | nat n =>
            by_cases hlt : n < natLimit <;> simp only [hlt, ↓reduceIte] at hraw
            · cases (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hraw)).1).2
            · exact False.elim (tLift_err_false (st := st) hraw (fun _ _ => rfl))
          | str _ =>
            obtain ⟨_, _, _, hraw⟩ := tBind_step_inv hraw
            cases (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hraw)).1).2
        | erased => cases (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hraw)).1).2
      · exact hu32Tier (Or.inr h2)
    have hNatOfWordTgt : ∀ {ra : Rep} {v : Fir.Val} {w0 : SourceValue F} {hm : Heap F},
        ra ≠ .obj →
        (target = .w8 ∨ target = .w16 ∨ target = .w32 ∨ target = .w64) →
        BTVR P cert plan (bigFast P cert) hm (.base ra) v w0 →
        TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } ra target ea s1 = .ok (e, st') →
        ∃ n, v = .lit (.nat n) ∧ n < U64.base := by
      intro ra0 v0 w0 hm0 hneObj htW hb0 hco0
      cases ra0 with
      | nat _ => obtain ⟨n, _, hn, rfl, _⟩ := hb0.fieldNat_inv rfl; exact ⟨n, rfl, Nat.lt_trans hn (by decide)⟩
      | w8 => obtain ⟨n, hn, rfl, _⟩ := BTVR_w8_inv hb0; exact ⟨n, rfl, Nat.lt_trans hn (by decide)⟩
      | w16 => obtain ⟨n, hn, rfl, _⟩ := BTVR_w16_inv hb0; exact ⟨n, rfl, Nat.lt_trans hn (by decide)⟩
      | w32 => obtain ⟨n, hwu, rfl⟩ := BTVR_w32_inv hb0; exact ⟨n, rfl, Nat.lt_trans (TypedBackward.WordSupport.isU32Word_lt hwu) (by decide)⟩
      | w64 => obtain ⟨n, hwu, rfl⟩ := BTVR_w64_inv hb0; exact ⟨n, rfl, TypedBackward.WordSupport.isU64Val_lt hwu⟩
      | obj => exact False.elim (hneObj rfl)
      | irr =>
        have hne : (Rep.irr == target) = false := by rcases htW with rfl | rfl | rfl | rfl <;> rfl
        unfold TypedLower.coerceE at hco0; rw [hne] at hco0
        simp only [Bool.false_eq_true, ↓reduceIte] at hco0
        rcases htW with rfl | rfl | rfl | rfl <;>
          exact False.elim (tLift_err_false (st := s1) hco0 (fun _ _ => rfl))
      | «enum» ind =>
        have hne : (Rep.enum ind == target) = false := by rcases htW with rfl | rfl | rfl | rfl <;> rfl
        unfold TypedLower.coerceE at hco0; rw [hne] at hco0
        simp only [Bool.false_eq_true, ↓reduceIte] at hco0
        rcases htW with rfl | rfl | rfl | rfl <;>
          exact False.elim (tLift_err_false (st := s1) hco0 (fun _ _ => rfl))
      | data d =>
        have hne : (Rep.data d == target) = false := by rcases htW with rfl | rfl | rfl | rfl <;> rfl
        unfold TypedLower.coerceE at hco0; rw [hne] at hco0
        simp only [Bool.false_eq_true, ↓reduceIte] at hco0
        rcases htW with rfl | rfl | rfl | rfl <;>
          exact False.elim (tLift_err_false (st := s1) hco0 (fun _ _ => rfl))
    obtain ⟨v, ⟨hav, _⟩, hb, ext⟩ := eval_coerceE_base_word fc ww ps
      ⟨fun h => False.elim (hraNeObj h), fun _ => htNotObj, fun _ => Or.inr htNotObj⟩
      hu32 hco hdem ev
      (Q := fun v => a.eval ρ = some v ∧ ((target = .w8 ∨ target = .w16 ∨ target = .w32 ∨ target = .w64) →
        ∃ n, v = .lit (.nat n) ∧ n < U64.base))
      (fun w0 hm _ ev0 => by
        obtain ⟨v, hav, hb, ext0⟩ := eval_tArgRaw_base_w hnoBig hraw henv ev0
        exact ⟨v, ⟨hav, fun htW => hNatOfWordTgt hraNeObj htW hb hco⟩, hb, ext0⟩)
      (fun v ⟨hav, hnat⟩ => hTarget v hav hnat)
    exact ⟨v, hav, hb, ext⟩
  unfold TypedLower.tArgE at ha
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      cases target with
      | w64 =>
        by_cases hlt : n < 2 ^ 64
        · simp only [hlt, ↓reduceIte] at ha
          obtain ⟨_, s1, h1, ha⟩ := tBind_step_inv ha
          have hs1 := tMark_inv h1 (fun _ _ => rfl)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ha)
          have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps
            (hdem.needU64Bitwise (by rw [hs1]))
          obtain ⟨hwu, rfl⟩ := TypedBackward.WordSupport.eval_u64LitExpr fc (ww.u64Extra hu64) ev
          rw [Nat.mod_eq_of_lt (show n < U64.base from hlt)] at hwu
          exact ⟨.lit (.nat n), rfl, .w64 hwu, Heap.Extends.refl _⟩
        · simp only [hlt, ↓reduceIte] at ha
          exact False.elim (tLift_err_false (st := st) ha (fun _ _ => rfl))
      | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
        obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := tBind_step_inv ha
        exact hFromRaw hraw hco
    | str _ =>
      obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := tBind_step_inv ha
      exact hFromRaw hraw hco
  | var _ | erased =>
    obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := tBind_step_inv ha
    exact hFromRaw hraw hco

private theorem eval_tArgE_natLimit_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hnoBig : isBigVarArgPub vm a = false) (hnoObj : isObjArgPub vm a = false)
    (hu32Tier : (∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) → lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a (.nat natLimit) st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < natLimit ∧ w = .field (n : F) ∧ Heap.Extends h h' := by
  obtain ⟨v, hav, hb, ext⟩ := eval_tArgE_base_word_w fc ww ps hnoBig hnoObj (Or.inl ⟨natLimit, rfl⟩)
    (fun h32 => hu32Tier (h32.resolve_right (by decide))) ha hdem henv ev (fun _ _ _ => Or.inr (Or.inl rfl))
  obtain ⟨n, _, hn, rfl, rfl⟩ := hb.fieldNat_inv rfl
  exact ⟨n, hav, hn, rfl, ext⟩

private theorem eval_tArgE_w8_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hnoBig : isBigVarArgPub vm a = false) (hnoObj : isObjArgPub vm a = false)
    (hu32Tier : (∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) → lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a .w8 st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hrng : ∀ n, a.eval ρ = some (.lit (.nat n)) → n < 256) :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < 256 ∧ w = .field (n : F) ∧ Heap.Extends h h' := by
  obtain ⟨v, hav, hb, ext⟩ := eval_tArgE_base_word_w fc ww ps hnoBig hnoObj (Or.inr (Or.inl rfl))
    (fun h32 => hu32Tier (h32.resolve_right (by decide))) ha hdem henv ev
    (fun v hv hnat => by
      obtain ⟨n, rfl, _⟩ := hnat (Or.inl rfl)
      exact coerceTargetOk_word_w (w := .w8) (by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits] using hrng n hv))
  obtain ⟨n, hn256, rfl, rfl⟩ := BTVR_w8_inv hb
  exact ⟨n, hav, hn256, rfl, ext⟩

private theorem eval_tArgE_w16_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hnoBig : isBigVarArgPub vm a = false) (hnoObj : isObjArgPub vm a = false)
    (hu32Tier : (∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) → lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a .w16 st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hrng : ∀ n, a.eval ρ = some (.lit (.nat n)) → n < 65536) :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < 65536 ∧ w = .field (n : F) ∧ Heap.Extends h h' := by
  obtain ⟨v, hav, hb, ext⟩ := eval_tArgE_base_word_w fc ww ps hnoBig hnoObj (Or.inr (Or.inr (Or.inl rfl)))
    (fun h32 => hu32Tier (h32.resolve_right (by decide))) ha hdem henv ev
    (fun v hv hnat => by
      obtain ⟨n, rfl, _⟩ := hnat (Or.inr (Or.inl rfl))
      exact coerceTargetOk_word_w (w := .w16) (by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits] using hrng n hv))
  obtain ⟨n, hn65, rfl, rfl⟩ := BTVR_w16_inv hb
  exact ⟨n, hav, hn65, rfl, ext⟩

private theorem eval_tArgE_w32_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hnoBig : isBigVarArgPub vm a = false) (hnoObj : isObjArgPub vm a = false)
    (hu32Tier : lp.tier = .u32 ∨ lp.tier = .u64)
    (ha : TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a .w32 st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hrng : ∀ n, a.eval ρ = some (.lit (.nat n)) → n < U32.base) :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ isU32Word n w ∧ Heap.Extends h h' := by
  obtain ⟨v, hav, hb, ext⟩ := eval_tArgE_base_word_w fc ww ps hnoBig hnoObj (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (fun _ => hu32Tier) ha hdem henv ev
    (fun v hv hnat => by
      obtain ⟨n, rfl, _⟩ := hnat (Or.inr (Or.inr (Or.inl rfl)))
      exact coerceTargetOk_word_w (w := .w32) (by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using hrng n hv))
  obtain ⟨n, hwu, rfl⟩ := BTVR_w32_inv hb
  exact ⟨n, hav, hwu, ext⟩

private theorem eval_tArgE_w64_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hnoBig : isBigVarArgPub vm a = false) (hnoObj : isObjArgPub vm a = false)
    (hu64 : lp.tier = .u64)
    (ha : TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a .w64 st = .ok (e, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ isU64Val n w ∧ Heap.Extends h h' := by
  obtain ⟨v, hav, hb, ext⟩ := eval_tArgE_base_word_w fc ww ps hnoBig hnoObj (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    (fun _ => Or.inr hu64) ha hdem henv ev
    (fun v _ hnat => by
      obtain ⟨n, rfl, hn64⟩ := hnat (Or.inr (Or.inr (Or.inr rfl)))
      exact coerceTargetOk_word_w (w := .w64) (by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using hn64))
  obtain ⟨n, hwu, rfl⟩ := BTVR_w64_inv hb
  exact ⟨n, hav, hwu, ext⟩

private theorem eval_tArgE_w32_of_argIsW32Var_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F}
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hnoBig : isBigVarArgPub vm a = false)
    (his : TypedLower.argIsW32Var (bvmToTvmPub vm) a = true)
    (ha : TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a .w32 st = .ok (e, st'))
    (henv : BEnvRel P cert plan fast h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ isU32Word n w ∧ Heap.Extends h h' := by
  cases a with
  | var x =>
    unfold TypedLower.argIsW32Var at his
    cases hl : (bvmToTvmPub vm).lookup x with
    | none => simp [hl] at his
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      cases rx <;> simp [hl] at his
      unfold TypedLower.tArgE TypedLower.tArgRaw at ha
      simp only [hl, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at ha
      rw [TypedBackward.WordSupport.coerceE_same ha] at ev
      have hraw : TypedLower.tArgRaw { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) (.var x) st =
          .ok ((vE nx, .w32), st) := by simp [TypedLower.tArgRaw, hl, pure, StateT.pure, Except.pure]
      obtain ⟨v, hav, hb, ext⟩ := eval_tArgRaw_base_w hnoBig hraw henv ev
      obtain ⟨n, hwu, rfl⟩ := BTVR_w32_inv hb
      exact ⟨n, hav, hwu, ext⟩
  | lit _ | erased => simp [TypedLower.argIsW32Var] at his

/-! ### 1-Line Gadget Wrappers over `BigWordWorld` & `BigProgramState` -/

private theorem eval_divmod56_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hdm : lp.demand.needDivMod56 = true) (hm : lp.demand.needMul56 = true)
    (hu56 : lp.demand.needCheckU56 = true) (hu24 : lp.demand.needCheckU24 = true)
    (hsb : lp.demand.needSubBorrow56 = true)
    {a b : Nat} {r : SourceValue F} {h h' : Heap F}
    (ha : a < natLimit) (hb : b < natLimit)
    (ev : EvalFn world (qualified "divmod_56") [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ 0 < b ∧ r = .tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)] :=
  TypedGadgets.eval_divmod_56 fc
    (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdm])))
    (ps.hasSplit32_24 ww.lw hm) (ps.hasCheckU24 ww.lw (Or.inl hu24))
    (ps.hasCheckU56 ww.lw (Or.inl hu56)) (ps.hasSubBorrow56 ww.lw hsb)
    (ps.hasMul56 ww.lw hm) (ps.hasDivMod56 ww.lw hdm) ha hb ev

private theorem eval_divmodU8_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hdm : lp.demand.needDivMod56 = true)
    {a b : Nat} {r : SourceValue F} {h h' : Heap F}
    (ha : a < natLimit) (hb : b ≤ 256)
    (ev : EvalFn world (qualified "divmod_u8") [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ 0 < b ∧ r = .tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)] :=
  TypedGadgets.eval_divmod_u8 fc
    (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdm])))
    (ps.hasDivModU8 ww.lw hdm) (Nat.lt_trans ha (by decide)) hb ev

private theorem eval_divmod256_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hdm : lp.demand.needDivMod56 = true)
    {a : Nat} {r : SourceValue F} {h h' : Heap F} (ha : a < natLimit)
    (ev : EvalFn world (qualified "divmod_256_56") [.field (a : F)] h r h') :
    h' = h ∧ r = .tuple [.field ((a / 256 : Nat) : F), .field ((a % 256 : Nat) : F)] :=
  TypedGadgets.eval_divmod_256_56 fc
    (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdm])))
    (ps.hasDivMod256_56 ww.lw hdm) ha ev

private theorem eval_divmodSmall_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hdm : lp.demand.needDivMod56 = true) (hu56 : lp.demand.needCheckU56 = true)
    {a b : Nat} {r : SourceValue F} {h h' : Heap F}
    (ha : a < natLimit) (hb : b ≤ 255)
    (ev : EvalFn world (qualified "divmod_small_56") [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ 0 < b ∧ r = .tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)] :=
  TypedGadgets.eval_divmod_small_56 fc
    (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdm])))
    (ps.hasCheckU56 ww.lw (Or.inl hu56)) (ps.hasDivModSmall56 ww.lw hdm) ha hb ev

private theorem eval_subBorrowFnName_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hsb : lp.demand.needSubBorrow56 = true) {ra rb : Rep}
    {a b : Nat} {r : SourceValue F} {h h' : Heap F}
    (hfbA : ra.isFieldNat = true → a < ra.fieldBound) (hfbB : rb.isFieldNat = true → b < rb.fieldBound)
    (ha : a < natLimit) (hb : b < natLimit)
    (ev : EvalFn world (qualifyName (TypedLower.subBorrowFnName ra rb)) [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ r = .tuple [.field ((a - b : Nat) : F), .field (if b ≤ a then (1 : F) else 0)] := by
  have hbc := ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hsb]))
  unfold TypedLower.subBorrowFnName at ev
  by_cases h8 : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256) = true
  · simp only [h8, ↓reduceIte] at ev
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h8
    have hq : qualifyName "sub_borrow_u8" = qualified "sub_borrow_u8" := rfl
    rw [hq] at ev
    exact TypedGadgets.eval_sub_borrow_u8 fc hbc (ps.hasSubBorrowU8 ww.lw hsb)
      (Nat.lt_of_lt_of_le (hfbA h8.1.1.1) h8.1.2) (Nat.lt_of_lt_of_le (hfbB h8.1.1.2) h8.2) ev
  · simp only [h8, Bool.false_eq_true, ↓reduceIte] at ev
    by_cases h16 : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 65536 && rb.fieldBound ≤ 65536) = true
    · simp only [h16, ↓reduceIte] at ev
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h16
      have hq : qualifyName "sub_borrow_u16" = qualified "sub_borrow_u16" := rfl
      rw [hq] at ev
      exact TypedGadgets.eval_sub_borrow_u16 fc hbc (ps.hasSubBorrowU16 ww.lw hsb)
        (Nat.lt_of_lt_of_le (hfbA h16.1.1.1) h16.1.2) (Nat.lt_of_lt_of_le (hfbB h16.1.1.2) h16.2) ev
    · simp only [h16, Bool.false_eq_true, ↓reduceIte] at ev
      by_cases h32 : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 4294967296 && rb.fieldBound ≤ 4294967296) = true
      · simp only [h32, ↓reduceIte] at ev
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h32
        have hq : qualifyName "sub_borrow_u32" = qualified "sub_borrow_u32" := rfl
        rw [hq] at ev
        exact TypedGadgets.eval_sub_borrow_u32 fc hbc (ps.hasSubBorrowU32 ww.lw hsb)
          (Nat.lt_of_lt_of_le (hfbA h32.1.1.1) h32.1.2) (Nat.lt_of_lt_of_le (hfbB h32.1.1.2) h32.2) ev
      · simp only [h32, Bool.false_eq_true, ↓reduceIte] at ev
        have hq : qualifyName "sub_borrow_56" = qualified "sub_borrow_56" := rfl
        rw [hq] at ev
        exact TypedGadgets.eval_sub_borrow_56 fc hbc (ps.hasSubBorrow56 ww.lw hsb) ha hb ev

private theorem eval_mul56_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hm : lp.demand.needMul56 = true) (hu56 : lp.demand.needCheckU56 = true) (hu24 : lp.demand.needCheckU24 = true)
    {a b : Nat} {r : SourceValue F} {h h' : Heap F}
    (ha : a < natLimit) (hb : b < natLimit)
    (ev : EvalFn world (qualified "mul_56") [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ a * b < natLimit ∧ r = .field ((a * b : Nat) : F) :=
  TypedGadgets.eval_mul_56 fc
    (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hm])))
    (ps.hasSplit32_24 ww.lw hm) (ps.hasCheckU24 ww.lw (Or.inl hu24))
    (ps.hasCheckU56 ww.lw (Or.inl hu56)) (ps.hasMul56 ww.lw hm) ha hb ev

private theorem eval_pow56_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hp : lp.demand.needPow56 = true) (hdm : lp.demand.needDivMod56 = true)
    (hm : lp.demand.needMul56 = true) (hu56 : lp.demand.needCheckU56 = true)
    (hu24 : lp.demand.needCheckU24 = true) (hsb : lp.demand.needSubBorrow56 = true)
    {a b : Nat} {r : SourceValue F} {h h' : Heap F}
    (ha : a < natLimit) (hb : b < natLimit)
    (ev : EvalFn world (qualified "pow_56") [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ a ^ b < natLimit ∧ r = .field ((a ^ b : Nat) : F) :=
  TypedGadgets.eval_pow_56 fc
    (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdm])))
    (ps.hasSplit32_24 ww.lw hm) (ps.hasCheckU24 ww.lw (Or.inl hu24))
    (ps.hasCheckU56 ww.lw (Or.inl hu56)) (ps.hasSubBorrow56 ww.lw hsb)
    (ps.hasMul56 ww.lw hm) (ps.hasDivMod56 ww.lw hdm)
    (ps.hasPow56Loop ww.lw hp) (ps.hasPow56 ww.lw hp) ha hb ev

private theorem eval_gcd56_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hg : lp.demand.needGcd56 = true) (hdm : lp.demand.needDivMod56 = true)
    (hm : lp.demand.needMul56 = true) (hu56 : lp.demand.needCheckU56 = true)
    (hu24 : lp.demand.needCheckU24 = true) (hsb : lp.demand.needSubBorrow56 = true)
    {a b : Nat} {r : SourceValue F} {h h' : Heap F}
    (ha : a < natLimit) (hb : b < natLimit)
    (ev : EvalFn world (qualified "gcd_56") [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ Nat.gcd a b < natLimit ∧ r = .field ((Nat.gcd a b : Nat) : F) :=
  TypedGadgets.eval_gcd_56 fc
    (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdm])))
    (ps.hasSplit32_24 ww.lw hm) (ps.hasCheckU24 ww.lw (Or.inl hu24))
    (ps.hasCheckU56 ww.lw (Or.inl hu56)) (ps.hasSubBorrow56 ww.lw hsb)
    (ps.hasMul56 ww.lw hm) (ps.hasDivMod56 ww.lw hdm) (ps.hasGcd56 ww.lw hg) ha hb ev

private theorem eval_shl56_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hsl : lp.demand.needShl56 = true) (hp : lp.demand.needPow56 = true)
    (hdm : lp.demand.needDivMod56 = true) (hm : lp.demand.needMul56 = true)
    (hu56 : lp.demand.needCheckU56 = true) (hu24 : lp.demand.needCheckU24 = true)
    (hsb : lp.demand.needSubBorrow56 = true)
    {a b : Nat} {r : SourceValue F} {h h' : Heap F}
    (ha : a < natLimit) (hb : b < natLimit)
    (ev : EvalFn world (qualified "shl_56") [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ Nat.shiftLeft a b < natLimit ∧ r = .field ((Nat.shiftLeft a b : Nat) : F) :=
  TypedGadgets.eval_shl_56 fc
    (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdm])))
    (ps.hasSplit32_24 ww.lw hm) (ps.hasCheckU24 ww.lw (Or.inl hu24))
    (ps.hasCheckU56 ww.lw (Or.inl hu56)) (ps.hasSubBorrow56 ww.lw hsb)
    (ps.hasMul56 ww.lw hm) (ps.hasDivMod56 ww.lw hdm)
    (ps.hasPow56Loop ww.lw hp) (ps.hasPow56 ww.lw hp) (ps.hasShl56 ww.lw hsl) ha hb ev

private theorem eval_shr56_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hsr : lp.demand.needShr56 = true) (hp : lp.demand.needPow56 = true)
    (hdm : lp.demand.needDivMod56 = true) (hm : lp.demand.needMul56 = true)
    (hu56 : lp.demand.needCheckU56 = true) (hu24 : lp.demand.needCheckU24 = true)
    (hsb : lp.demand.needSubBorrow56 = true)
    {a b : Nat} {r : SourceValue F} {h h' : Heap F}
    (ha : a < natLimit) (hb : b < natLimit)
    (ev : EvalFn world (qualified "shr_56") [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ Nat.shiftRight a b < natLimit ∧ r = .field ((Nat.shiftRight a b : Nat) : F) :=
  TypedGadgets.eval_shr_56 fc
    (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hdm])))
    (ps.hasSplit32_24 ww.lw hm) (ps.hasCheckU24 ww.lw (Or.inl hu24))
    (ps.hasCheckU56 ww.lw (Or.inl hu56)) (ps.hasSubBorrow56 ww.lw hsb)
    (ps.hasMul56 ww.lw hm) (ps.hasDivMod56 ww.lw hdm)
    (ps.hasPow56Loop ww.lw hp) (ps.hasPow56 ww.lw hp) (ps.hasShr56 ww.lw hsr) ha hb ev

private theorem eval_constCmpExpr_inv_w {world : World F} {d : Nat}
    {locals : Environment F Nat} {h h' : Heap F} {xExpr hitE missE : Lower.Expr}
    {bound n : Nat} {r : SourceValue F} (fc : FieldCompatible64 F)
    (hn : n < natLimit) (hb : bound ≤ natLimit)
    (ev : EvalExprN world d [] locals (qualifyExprF F (TypedLower.constCmpExpr xExpr bound hitE missE)) h r h')
    (hx : ∀ w hm, EvalExprN world d [] locals (qualifyExprF F xExpr) h w hm →
      w = .field (n : F) ∧ Heap.Extends h hm) :
    ∃ hm, Heap.Extends h hm ∧
      EvalExprN world d [] locals (qualifyExprF F (if n < bound then hitE else missE)) hm r h' := by
  unfold TypedLower.constCmpExpr at ev
  by_cases hb0 : (bound == 0) = true
  · have hbe : bound = 0 := beq_iff_eq.mp hb0
    subst hbe
    simp only [beq_self_eq_true, ↓reduceIte, Nat.not_lt_zero, seqE, qualifyExprF, qualifyExpr,
      qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev ⊢
    obtain ⟨w0, hm, evX, evM⟩ := evalExprN_let_wildcard_inv ev
    obtain ⟨_, ext⟩ := hx w0 hm evX
    exact ⟨hm, ext, evM⟩
  · simp only [hb0, Bool.false_eq_true, ↓reduceIte, matchE, qualifyExprF, qualifyExpr,
      Aiur.Generic.Expr.map] at ev
    obtain ⟨w0, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv ev
    obtain ⟨rfl, ext⟩ := hx w0 hm evX
    have hselInv : ∀ (l : List Nat),
        (∀ k ∈ l, k < bound) →
        SourceSemantics.selectArm world [] hm (.field (n : F))
          (((l.map fun i => ((.literal i : Lower.Pat), hitE)) ++ [((.wildcard : Lower.Pat), missE)]).map
            fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
        bs = [] ∧
        ((n ∈ l ∧ body = qualifyExprF F hitE) ∨ (n ∉ l ∧ body = qualifyExprF F missE)) := by
      intro l; induction l with
      | nil =>
        intro _ hs
        simp [SourceSemantics.selectArm, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
          World.matchPattern, matchPatternWith] at hs
        obtain ⟨rfl, rfl⟩ := hs; exact ⟨rfl, Or.inr ⟨by simp, rfl⟩⟩
      | cons k kt ih =>
        intro hlt hs
        simp only [List.map_cons, List.cons_append, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
          bind, Except.bind, pure, Except.pure] at hs
        by_cases hfeq : (n : F) = (k : F)
        · simp only [hfeq, ↓reduceIte, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          have hnk : n = k := fc.toFieldCompatible.natCast_inj56 hn
            (Nat.lt_of_lt_of_le (hlt k List.mem_cons_self) hb) hfeq
          subst hnk; exact ⟨rfl, Or.inl ⟨List.mem_cons_self, rfl⟩⟩
        · have hfeq' : ¬ ((k : F) = (n : F)) := fun h => hfeq h.symm
          simp only [hfeq', ↓reduceIte] at hs
          have hne : n ≠ k := fun h => hfeq (by rw [h])
          obtain ⟨rfl, hres⟩ := ih (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) hs
          rcases hres with ⟨hmem, rfl⟩ | ⟨hnmem, rfl⟩
          · exact ⟨rfl, Or.inl ⟨List.mem_cons_of_mem _ hmem, rfl⟩⟩
          · exact ⟨rfl, Or.inr ⟨by simp [hne, hnmem], rfl⟩⟩
    have hsel' : SourceSemantics.selectArm world [] hm (.field (n : F))
        ((((List.range bound).map fun i => ((.literal i : Lower.Pat), hitE)) ++ [((.wildcard : Lower.Pat), missE)]).map
          fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) := by
      simpa only [List.map_map, Function.comp_def, qualifyPatF, qualifyExprF] using hsel
    obtain ⟨rfl, hres⟩ := hselInv (List.range bound) (fun k hk => List.mem_range.mp hk) hsel'
    rcases hres with ⟨hmem, rfl⟩ | ⟨hnmem, rfl⟩
    · have hlt : n < bound := List.mem_range.mp hmem
      simp only [hlt, ↓reduceIte]
      exact ⟨hm, ext, evB⟩
    · have hnlt : ¬ n < bound := fun h => hnmem (List.mem_range.mpr h)
      simp only [hnlt, ↓reduceIte]
      exact ⟨hm, ext, evB⟩

private theorem eval_constSubMatch_poly_w {world : World F} {d : Nat}
    {locals : Environment F Nat} {h h' : Heap F} {tmp : String} {k n : Nat} {r : SourceValue F}
    {fCS : Lower.Expr → Nat → Lower.Expr}
    (fc : FieldCompatible64 F) (hn : n < natLimit) (hk : k ≤ natLimit)
    (hloc : locals.find? (·.1 == tmp) = some (tmp, .field (n : F)))
    (hfCS : ∀ xE m, fCS xE m = matchE xE (((List.range m).map fun i => (.literal i, litE 0)) ++ [(.wildcard, subE xE (litE m))]))
    (ev : EvalExprN world d [] locals (qualifyExprF F (fCS (vE tmp) k)) h r h') :
    r = .field ((n - k : Nat) : F) ∧ h' = h := by
  rw [hfCS] at ev
  simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
  obtain ⟨w0, hm, bs, body, evV, hsel, evB⟩ := evalExprN_match_inv ev
  simp only [vE, qualifyExpr, Aiur.Generic.Expr.map] at evV
  obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
  rw [hloc] at hl; obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hl)
  have hselInv : ∀ (l : List Nat),
      (∀ j ∈ l, j < k) →
      SourceSemantics.selectArm world [] hm (.field (n : F))
        (((l.map fun i => ((.literal i : Lower.Pat), litE 0)) ++ [((.wildcard : Lower.Pat), subE (vE tmp) (litE k))]).map
          fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
      bs = [] ∧
      ((n ∈ l ∧ body = qualifyExprF F (litE 0)) ∨ (n ∉ l ∧ body = qualifyExprF F (subE (vE tmp) (litE k)))) := by
    intro l; induction l with
    | nil =>
      intro _ hs
      simp [SourceSemantics.selectArm, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
        World.matchPattern, matchPatternWith] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact ⟨rfl, Or.inr ⟨by simp, rfl⟩⟩
    | cons j jt ih =>
      intro hlt hs
      simp only [List.map_cons, List.cons_append, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
        Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        bind, Except.bind, pure, Except.pure] at hs
      by_cases hfeq : (n : F) = (j : F)
      · simp only [hfeq, ↓reduceIte, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have hnj : n = j := fc.toFieldCompatible.natCast_inj56 hn
          (Nat.lt_of_lt_of_le (hlt j List.mem_cons_self) hk) hfeq
        subst hnj; exact ⟨rfl, Or.inl ⟨List.mem_cons_self, rfl⟩⟩
      · have hfeq' : ¬ ((j : F) = (n : F)) := fun h => hfeq h.symm
        simp only [hfeq', ↓reduceIte] at hs
        have hne : n ≠ j := fun h => hfeq (by rw [h])
        obtain ⟨rfl, hres⟩ := ih (fun m hm => hlt m (List.mem_cons_of_mem _ hm)) hs
        rcases hres with ⟨hmem, rfl⟩ | ⟨hnmem, rfl⟩
        · exact ⟨rfl, Or.inl ⟨List.mem_cons_of_mem _ hmem, rfl⟩⟩
        · exact ⟨rfl, Or.inr ⟨by simp [hne, hnmem], rfl⟩⟩
  have hsel' : SourceSemantics.selectArm world [] hm (.field (n : F))
      ((((List.range k).map fun i => ((.literal i : Lower.Pat), litE 0)) ++ [((.wildcard : Lower.Pat), subE (vE tmp) (litE k))]).map
        fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) := by
    simpa only [List.map_map, Function.comp_def, qualifyPatF, qualifyExprF] using hsel
  obtain ⟨rfl, hres⟩ := hselInv (List.range k) (fun j hj => List.mem_range.mp hj) hsel'
  rcases hres with ⟨hmem, rfl⟩ | ⟨hnmem, rfl⟩
  · have hlt : n < k := List.mem_range.mp hmem
    simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evB
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evB
    have hsub0 : n - k = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    rw [hsub0]; exact ⟨rfl, rfl⟩
  · have hge : k ≤ n := Nat.le_of_not_lt (fun h => hnmem (List.mem_range.mpr h))
    simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evB
    obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evB
    obtain ⟨hll, rfl⟩ := evalExprN_var_inv evL
    simp only [List.nil_append] at hll
    rw [hloc] at hll; obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hll)
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
    simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
    exact ⟨by rw [Nat.cast_sub hge], rfl⟩

private theorem eval_boolPairExpr_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F}
    (hkeys : (P.ctors.map (·.key)).Nodup)
    {dDepth : Nat} {locals : Environment F Nat} {target : Rep}
    {st st' : TState} {ttE ffE : Lower.Expr} {h h' : Heap F} {r : SourceValue F} {b : Bool}
    (hbp : TypedLower.boolPairExpr { P, cert, feat := scanFeatures P, sched } target st = .ok ((ttE, ffE), st'))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F (if b then ttE else ffE)) h r h')
    (hTarget : ∀ v, Fir.boolVal P b = some v → BCoerceTargetOk P cert (scanFeatures P) (.base target) v) :
    ∃ v, Fir.boolVal P b = some v ∧ BTVR P cert plan fast h' (.base target) v r ∧ Heap.Extends h h' := by
  let fL : {α : Type} → Except String α → TLowerM α := fun x s =>
    match x with | .ok a => .ok (a, s) | .error e => .error e
  let fM : (Demand → Demand) → TLowerM Unit := fun u s => .ok ((), { s with demand := u s.demand })
  have hMatchEv : EvalExprN world dDepth [] locals
      (qualifyExprF F (matchE (litE (if b then 1 else 0)) [(.literal 0, ffE), (.wildcard, ttE)])) h r h' := by
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ev ⊢
      simp only [matchE, litE, qualifyExprF, qualifyExpr, qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
      refine .matchValue .literal (bindings := []) ?_ (by simpa using ev)
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        bind, Except.bind, pure, Except.pure, qualifyExprF]
    | true =>
      simp only [↓reduceIte] at ev ⊢
      simp only [matchE, litE, qualifyExprF, qualifyExpr, qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
      refine .matchValue .literal (bindings := []) ?_ (by simpa using ev)
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
        bind, Except.bind, pure, Except.pure, qualifyExprF]
  have hw : (let cx : TCx := { P, cert, feat := scanFeatures P, sched }
      match target with
      | .enum ind =>
        match cx.boolEnum? with
        | some (bind_, tt, ff) =>
          if bind_ == ind then
            pure (matchE (litE (if b then 1 else 0))
              [(.literal 0, .construct (enumName ind) (some []) ff []),
               (.wildcard, .construct (enumName ind) (some []) tt [])])
          else fL (throw "wrapBool: enum mismatch")
        | none => fL (throw "wrapBool: Bool enum missing")
      | .obj => do
        fM fun d => { d with needObj := true }
        let some (tt, ff) := (Lower.Cx.mk cx.P).boolNames
          | fL (throw "wrapBool: Bool pins missing")
        pure (matchE (litE (if b then 1 else 0)) [(.literal 0, mk ff []), (.wildcard, mk tt [])])
      | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr target}")) st =
      .ok (matchE (litE (if b then 1 else 0)) [(.literal 0, ffE), (.wildcard, ttE)], st') := by
    unfold TypedLower.boolPairExpr at hbp
    cases target with
    | «enum» ind =>
      cases hbe : TypedLower.TCx.boolEnum? { P, cert, feat := scanFeatures P, sched } with
      | none => simp only [hbe] at hbp; exact False.elim (tLift_err_false (st := st) hbp (fun _ _ => rfl))
      | some btf =>
        rcases btf with ⟨bind_, tt, ff⟩; simp only [hbe] at hbp ⊢
        by_cases hbi : (bind_ == ind) = true
        · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hbp ⊢
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hbp; exact ⟨rfl, rfl⟩
        · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hbp
          exact False.elim (tLift_err_false (st := st) hbp (fun _ _ => rfl))
    | obj =>
      obtain ⟨_, s1, h1, hbp⟩ := tBind_step_inv hbp
      have hs1 := tMark_inv h1 (fun _ _ => rfl)
      cases hbn : (Lower.Cx.mk P).boolNames with
      | none => simp only [hbn] at hbp; exact False.elim (tLift_err_false (st := s1) hbp (fun _ _ => rfl))
      | some tf =>
        rcases tf with ⟨tt, ff⟩
        simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hbp
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hbp
        simp [bind, StateT.bind, Except.bind, fM, hbn, hs1, pure, StateT.pure, Except.pure]
    | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
      exact False.elim (tLift_err_false (st := st) hbp (fun _ _ => rfl))
  exact eval_wrapBool_base hkeys hw (fun _ _ => rfl) (fun _ _ => rfl) hMatchEv
    (fun v hm evL => by
      simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evL
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL
      cases b <;> simp [Heap.Extends.refl])
    hTarget

private theorem eval_u8RawBit_w {world : World F} {dDepth : Nat} {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F} {e1 e2 : Lower.Expr} {a b : Nat} {fnName : String}
    (lib : U32LibraryContracts world) (ha : a < 256) (hb : b < 256)
    (hspec : fnName = "UInt8::raw_and" ∨ fnName = "UInt8::raw_or" ∨ fnName = "UInt8::raw_xor")
    (ev : EvalExprN world dDepth [] locals
      (qualifyExprF F (callE "UInt8::to_field" [callE fnName [e1, e2]])) h r h')
    (he1 : ∀ w1 h1, EvalExprN world dDepth [] locals (qualifyExprF F e1) h w1 h1 →
      w1 = .field (a : F) ∧ Heap.Extends h h1)
    (he2 : ∀ h1 w2 h2, Heap.Extends h h1 → EvalExprN world dDepth [] locals (qualifyExprF F e2) h1 w2 h2 →
      w2 = .field (b : F) ∧ Heap.Extends h1 h2) :
    Heap.Extends h h' ∧
      r = .field (((if fnName = "UInt8::raw_and" then a &&& b
                    else if fnName = "UInt8::raw_or" then a ||| b
                    else a ^^^ b) : Nat) : F) := by
  have hqRaw : qualifyName fnName = fnName := by
    rcases hspec with rfl | rfl | rfl <;> rfl
  simp only [callE, qualifyExprF, qualifyExpr,
    show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl, hqRaw,
    Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨_, vbit, h2, _, evBit, calToF⟩ := evalExprN_call1_inv ev
  obtain ⟨_, v1, v2, h1, h2', _, ev1, ev2, calBit⟩ := TypedBackward.evalExprN_call2_inv evBit
  obtain ⟨rfl, ext1⟩ := he1 v1 h1 ev1
  obtain ⟨rfl, ext2⟩ := he2 h1 v2 h2' ext1 ev2
  obtain ⟨rfl, htfEq⟩ := lib.u8_to_field _ _ r h' calToF.toEvalFn
  subst htfEq
  rcases hspec with rfl | rfl | rfl
  · obtain ⟨rfl, hEq⟩ := lib.u8_raw_and a b _ _ _ ha hb calBit.toEvalFn
    subst hEq; exact ⟨ext1.trans ext2, by simp⟩
  · obtain ⟨rfl, hEq⟩ := lib.u8_raw_or a b _ _ _ ha hb calBit.toEvalFn
    subst hEq; exact ⟨ext1.trans ext2, by simp⟩
  · obtain ⟨rfl, hEq⟩ := lib.u8_raw_xor a b _ _ _ ha hb calBit.toEvalFn
    subst hEq; exact ⟨ext1.trans ext2, by simp⟩


omit [Field F] [DecidableEq F] in
private theorem allLocalLt_not_mem_w {n m : Nat} {xs : List String}
    (h : AllLocalLt n xs) (hle : n ≤ m) : localName m ∉ xs := fun hm => by
  obtain ⟨k, hk, heq⟩ := h _ hm
  have := localName_inj heq; omega

omit [DecidableEq F] in
private theorem BEnvRel.cons_unused {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    (henv : BEnvRel P cert plan fast h vm ρ locals) {nm : String} {w : SourceValue F}
    (hfresh : nm ∉ vm.map fun p => p.2.1) :
    BEnvRel P cert plan fast h vm ρ ((nm, w) :: locals) := ⟨fun x nx rx wx hvm hloc => by
  have hne : nm ≠ nx := fun heq =>
    hfresh (heq ▸ List.mem_map.mpr ⟨(x, nx, rx), mem_of_lookup_eq_some_w hvm, rfl⟩)
  simp only [List.find?_cons, beq_false_of_ne hne] at hloc
  exact henv.rel x nx rx wx hvm hloc⟩

private theorem wrapBool_base_inv_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} {dDepth : Nat} {locals : Environment F Nat}
    {condExpr res : Lower.Expr} {target : Rep} {st st' : TState}
    {h h' : Heap F} {r : SourceValue F}
    {fL : {α : Type} → Except String α → TLowerM α}
    {fM : (Demand → Demand) → TLowerM Unit}
    (hw : (let cx : TCx := { P, cert, feat := scanFeatures P, sched }
           match target with
           | .enum ind =>
             match cx.boolEnum? with
             | some (bind_, tt, ff) =>
               if bind_ == ind then
                 pure (matchE condExpr
                   [(.literal 0, .construct (enumName ind) (some []) ff []),
                    (.wildcard, .construct (enumName ind) (some []) tt [])])
               else fL (throw "wrapBool: enum mismatch")
             | none => fL (throw "wrapBool: Bool enum missing")
           | .obj => do
             fM fun d => { d with needObj := true }
             let some (tt, ff) := (Lower.Cx.mk cx.P).boolNames
               | fL (throw "wrapBool: Bool pins missing")
             pure (matchE condExpr [(.literal 0, mk ff []), (.wildcard, mk tt [])])
           | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr target}")) st = .ok (res, st'))
    (hfL : ∀ {α : Type} (e : String) (s : TState), fL (α := α) (throw e) s = .error e)
    (hfM : ∀ (u : Demand → Demand) (s : TState), fM u s = .ok ((), { s with demand := u s.demand }))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    DemandLe st.demand st'.demand ∧
      ∃ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F condExpr) h w0 hm := by
  dsimp only at hw
  cases target with
  | «enum» ind =>
    cases hbe : TypedLower.TCx.boolEnum? { P, cert, feat := scanFeatures P, sched } with
    | none => simp only [hbe] at hw; rw [hfL] at hw; cases hw
    | some btf =>
      rcases btf with ⟨bind_, tt, ff⟩; simp only [hbe] at hw
      by_cases hbi : (bind_ == ind) = true
      · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨w0, hm, _, _, evC, _, _⟩ := evalExprN_match_inv ev
        exact ⟨DemandLe.refl _, w0, hm, evC⟩
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hw; rw [hfL] at hw; cases hw
  | obj =>
    obtain ⟨_, sm, h1, hw⟩ := tBind_step_inv hw
    rw [hfM] at h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
    cases hbn : (Lower.Cx.mk P).boolNames with
    | none => simp only [hbn] at hw; rw [hfL] at hw; cases hw
    | some tf =>
      rcases tf with ⟨tt, ff⟩
      simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨w0, hm, _, _, evC, _, _⟩ := evalExprN_match_inv ev
      exact ⟨⟨fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩,
        w0, hm, evC⟩
  | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
    dsimp only at hw; rw [hfL] at hw; cases hw

omit [Field F] [DecidableEq F] in
private theorem boolPairExpr_demandLe_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {target : Rep} {st st' : TState} {ttE ffE : Lower.Expr}
    (hbp : TypedLower.boolPairExpr { P, cert, feat := scanFeatures P, sched } target st = .ok ((ttE, ffE), st')) :
    DemandLe st.demand st'.demand := by
  unfold TypedLower.boolPairExpr at hbp
  cases target with
  | «enum» ind =>
    cases hbe : TypedLower.TCx.boolEnum? { P, cert, feat := scanFeatures P, sched } with
    | none => simp only [hbe] at hbp; exact False.elim (tLift_err_false (st := st) hbp (fun _ _ => rfl))
    | some btf =>
      rcases btf with ⟨bind_, tt, ff⟩; simp only [hbe] at hbp
      by_cases hbi : (bind_ == ind) = true
      · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hbp
        rw [← hbp.2]; exact DemandLe.refl _
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hbp
        exact False.elim (tLift_err_false (st := st) hbp (fun _ _ => rfl))
  | obj =>
    obtain ⟨_, sm, h1, hbp⟩ := tBind_step_inv hbp
    have hs1 := tMark_inv h1 (fun _ _ => rfl)
    cases hbn : (Lower.Cx.mk P).boolNames with
    | none => simp only [hbn] at hbp; exact False.elim (tLift_err_false (st := sm) hbp (fun _ _ => rfl))
    | some tf =>
      simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hbp
      rw [← hbp.2, hs1]
      exact ⟨fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩
  | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
    exact False.elim (tLift_err_false (st := st) hbp (fun _ _ => rfl))

/-! ### Word-Capable `TypedLower.tDivModE` over `BTVR` -/

private theorem eval_tDivModE_big_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {isMod : Bool} {dDepth : Nat} {vm : BVarMap} {a b : Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hnoBigA : isBigVarArgPub vm a = false) (hnoBigB : isBigVarArgPub vm b = false)
    (hnoObjA : isObjArgPub vm a = false) (hnoObjB : isObjArgPub vm b = false)
    (hu32Tier : ((∃ x nx, (a = .var x ∨ b = .var x) ∧ vm.lookup x = some (nx, .base .w32)) ∨ target = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hdm : TypedLower.tDivModE isMod { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a b target st = .ok (res, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, Fir.evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, b]) = .ok v →
      CoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, Fir.evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, b]) = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (.base target) v r ∧ Heap.Extends h h' := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  have hu32A : (∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) → lp.tier = .u32 ∨ lp.tier = .u64 :=
    fun ⟨x, nx, hax, hl⟩ => hu32Tier (Or.inl ⟨x, nx, Or.inl hax, hl⟩)
  have hu32B : (∃ x nx, b = .var x ∧ vm.lookup x = some (nx, .base .w32)) → lp.tier = .u32 ∨ lp.tier = .u64 :=
    fun ⟨x, nx, hbx, hl⟩ => hu32Tier (Or.inl ⟨x, nx, Or.inr hbx, hl⟩)
  have hu32Co : ∀ {b0 : Nat}, (Rep.nat b0 = .w32 ∨ target = .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
    rintro _ (h1 | h2)
    · cases h1
    · exact hu32Tier (Or.inr h2)
  have hNS : ∀ {b0 : Nat},
      (Rep.nat b0 = .obj → target = .irr ∨ (∃ ind, target = .enum ind) ∨ target = .obj) ∧
      (Rep.nat b0 = .w64 → target ≠ .obj) ∧
      (∀ d, Rep.nat b0 ≠ .data d ∨ target ≠ .obj) :=
    fun {_} => ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ => Or.inl (fun h => (nomatch h))⟩
  have hResVal : ∀ {na nb : Nat}, a.eval ρ = some (.lit (.nat na)) → b.eval ρ = some (.lit (.nat nb)) →
      Fir.evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, b]) =
        .ok (.lit (.nat (if isMod then na % nb else na / nb))) := by
    intro na nb ha hb
    cases isMod <;> simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs,
      IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2] <;>
      (intro h0; subst h0; simp)
  unfold TypedLower.tDivModE at hdm
  obtain ⟨⟨ea, ra⟩, s1, hrawA, hdm⟩ := tBind_step_inv hdm
  obtain ⟨xa, s2, hcoA, hdm⟩ := tBind_step_inv hdm
  -- Helper for the dynamic `let tx = xa; let ty = xb; match ty { 0 => ..., _ => (dmName tx ty).projIdx }` path
  have hDyn : ∀ {eb : Lower.Expr} {rb : Rep} {xb : Lower.Expr} {s3 s4 s5 s6 s7 : TState}
      {tx ty : String} {dmName : String} {outBound : Nat},
      TypedLower.tArgRaw cx (bvmToTvmPub vm) b s2 = .ok ((eb, rb), s3) →
      TypedLower.coerceE cx rb (.nat natLimit) eb s3 = .ok (xb, s4) →
      s5 = { s4 with demand := { s4.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } } →
      tx = localName s5.nextLocal → s6 = { s5 with nextLocal := s5.nextLocal + 1 } →
      ty = localName s6.nextLocal → s7 = { s6 with nextLocal := s6.nextLocal + 1 } →
      ((dmName = "divmod_u8" ∧ rb.isFieldNat = true ∧ rb.fieldBound ≤ 256) ∨
       (dmName = "divmod_small_56" ∧ rb.isFieldNat = true ∧ rb.fieldBound ≤ 256) ∨
       dmName = "divmod_56") →
      (outBound = natLimit ∨ (outBound = 256 ∧ ra.isFieldNat = true ∧ ra.fieldBound ≤ 256)) →
      TypedLower.coerceE cx (.nat outBound) target
        (letE tx xa <| letE ty xb <|
          matchE (vE ty)
            [(.literal 0, if isMod then vE tx else litE 0),
             (.wildcard, .project (callE dmName [vE tx, vE ty]) (if isMod then 1 else 0))]) s7 = .ok (res, st') →
      ∃ v, Fir.evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, b]) = .ok v ∧
        BTVR P cert plan (bigFast P cert) h' (.base target) v r ∧ Heap.Extends h h' := by
    intro eb rb xb s3 s4 s5 s6 s7 tx ty dmName outBound hrawB hcoB hs5 htx hs6 hty hs7 hdmNm hout hcoOut
    have hleCo := (TypedBackward.coerceE_spec hcoOut).1
    have hdemS5 : DemandLe s5.demand lp.demand := by
      have h57 : DemandLe s5.demand s7.demand := by rw [hs7, hs6]; exact DemandLe.refl _
      exact (h57.trans hleCo.demand).trans hdem
    have hdemS4 : DemandLe s4.demand lp.demand :=
      (by rw [hs5]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ : DemandLe s4.demand s5.demand).trans hdemS5
    have hdemS2 : DemandLe s2.demand lp.demand :=
      (((TypedBackward.tArgRaw_spec hrawB).1.trans (TypedBackward.coerceE_spec hcoB).1).demand).trans hdemS4
    have hleS2 : s2.nextLocal ≤ s5.nextLocal := by
      rw [hs5]; exact Nat.le_trans (TypedBackward.tArgRaw_spec hrawB).1.nextLocal (TypedBackward.coerceE_spec hcoB).1.nextLocal
    have hle02 : st.nextLocal ≤ s2.nextLocal :=
      Nat.le_trans (TypedBackward.tArgRaw_spec hrawA).1.nextLocal (TypedBackward.coerceE_spec hcoA).1.nextLocal
    have htxNeTy : tx ≠ ty := by
      rw [htx, hty, hs6]
      exact fun heq => Nat.ne_of_lt (Nat.lt_succ_self _) (localName_inj heq)
    refine eval_coerceE_base_word fc ww ps hNS hu32Co hcoOut hdem ev (fun w0 hm _ evBody => ?_) hTarget
    simp only [letE, matchE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map] at evBody
    obtain ⟨va, h1, evA, evK1⟩ := evalExprN_let_bind_inv evBody
    obtain ⟨na, haEv, hfbA, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps hnoBigA hnoObjA hu32A hrawA hcoA hdemS2 henv evA
    obtain ⟨vb, h2, evB, evM⟩ := evalExprN_let_bind_inv evK1
    have henv1 : BEnvRel P cert plan (bigFast P cert) h1 vm ρ ((tx, .field (na : F)) :: locals) :=
      (henv.extend ext1).cons_unused (by
        rw [htx]; exact allLocalLt_not_mem_w hlocVm (Nat.le_trans hle02 hleS2))
    obtain ⟨nb, hbEv, hfbB, hnb, rfl, ext2⟩ := eval_tArgRaw_to_nat_big_w fc ww ps hnoBigB hnoObjB hu32B hrawB hcoB hdemS4 henv1 evB
    obtain ⟨vy', h3, evVy, hbr⟩ := evalExprN_match_lit_wild_inv evM
    simp only [vE, qualifyExpr, Aiur.Generic.Expr.map] at evVy
    obtain ⟨hly, rfl⟩ := evalExprN_var_inv evVy
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hly
    obtain ⟨_, rfl⟩ := hly
    have hltOut : ∀ m, m ≤ na → m < min outBound natLimit := fun m hle => by
      rcases hout with rfl | ⟨rfl, hfn, hfb⟩
      · exact Nat.lt_min.mpr ⟨Nat.lt_of_le_of_lt hle hna, Nat.lt_of_le_of_lt hle hna⟩
      · exact Nat.lt_min.mpr ⟨Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (hfbA hfn) hfb), Nat.lt_of_le_of_lt hle hna⟩
    rcases hbr with ⟨h0F, ev0⟩ | ⟨hne0F, evDiv⟩
    · have hnb0 : nb = 0 := fc.toFieldCompatible.natCast_inj56 hnb (by unfold natLimit; omega) (by simpa using Aiur.Value.field.inj h0F)
      subst hnb0
      cases isMod with
      | true =>
        simp only [↓reduceIte, vE, qualifyExpr, Aiur.Generic.Expr.map] at ev0
        obtain ⟨hlx, rfl⟩ := evalExprN_var_inv ev0
        have hne : (ty == tx) = false := beq_false_of_ne htxNeTy.symm
        simp only [List.find?_cons, hne, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
        obtain ⟨_, rfl⟩ := hlx
        exact ⟨.lit (.nat (na % 0)), hResVal haEv hbEv,
          by rw [Nat.mod_zero]; exact .nat (hltOut na (le_refl _)), ext1.trans ext2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, litE, qualifyExpr, Aiur.Generic.Expr.map] at ev0
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
        exact ⟨.lit (.nat (na / 0)), hResVal haEv hbEv,
          by rw [Nat.div_zero]; exact .nat (hltOut 0 (Nat.zero_le _)), ext1.trans ext2⟩
    · have hqDm : qualifyName dmName = qualified dmName := by rcases hdmNm with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | rfl <;> rfl
      simp only [callE, vE, qualifyExpr, hqDm, Option.map_some, Aiur.Generic.Expr.map, List.map] at evDiv
      obtain ⟨vs, evC, hget⟩ := evalExprN_project_raw_w evDiv
      obtain ⟨_, vx', vy'', h3a, h3b, _, evX', evY'', cal⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX'
      have hne : (ty == tx) = false := beq_false_of_ne htxNeTy.symm
      simp only [List.find?_cons, hne, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
      obtain ⟨_, rfl⟩ := hlx
      obtain ⟨hly2, rfl⟩ := evalExprN_var_inv evY''
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hly2
      obtain ⟨_, rfl⟩ := hly2
      have hdm56 : lp.demand.needDivMod56 = true := hdemS5.needDivMod56 (by rw [hs5])
      have hm56 : lp.demand.needMul56 = true := hdemS5.needMul56 (by rw [hs5])
      have hu56 : lp.demand.needCheckU56 = true := hdemS5.needCheckU56 (by rw [hs5])
      have hu24 : lp.demand.needCheckU24 = true := hdemS5.needCheckU24 (by rw [hs5])
      have hsb56 : lp.demand.needSubBorrow56 = true := hdemS5.needSubBorrow56 (by rw [hs5])
      have hres : h3b = hm ∧ 0 < nb ∧
          Aiur.Value.tuple vs = .tuple [.field ((na / nb : Nat) : F), .field ((na % nb : Nat) : F)] := by
        rcases hdmNm with ⟨rfl, hfnB, hfbBLe⟩ | ⟨rfl, hfnB, hfbBLe⟩ | rfl
        · have hnb256 : nb ≤ 256 := Nat.le_of_lt (Nat.lt_of_lt_of_le (hfbB hfnB) hfbBLe)
          have ⟨heq, hp, hr⟩ := eval_divmodU8_w fc ww ps hdm56 hna hnb256 cal.toEvalFn; exact ⟨heq.symm, hp, hr⟩
        · have hnb255 : nb ≤ 255 := by have := Nat.lt_of_lt_of_le (hfbB hfnB) hfbBLe; omega
          have ⟨heq, hp, hr⟩ := eval_divmodSmall_w fc ww ps hdm56 hu56 hna hnb255 cal.toEvalFn; exact ⟨heq.symm, hp, hr⟩
        · have ⟨heq, hp, hr⟩ := eval_divmod56_w fc ww ps hdm56 hm56 hu56 hu24 hsb56 hna hnb cal.toEvalFn; exact ⟨heq.symm, hp, hr⟩
      obtain ⟨h2Eq, _, hvsEq⟩ := hres; subst h2Eq
      have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
      cases isMod with
      | true =>
        simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        exact ⟨.lit (.nat (na % nb)), hResVal haEv hbEv, .nat (hltOut (na % nb) (Nat.mod_le _ _)), ext1.trans ext2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        exact ⟨.lit (.nat (na / nb)), hResVal haEv hbEv, .nat (hltOut (na / nb) (Nat.div_le_self _ _)), ext1.trans ext2⟩
  cases b with
  | lit l =>
    cases l with
    | nat k =>
      dsimp only at hdm
      by_cases hkr : (1 ≤ k && k < natLimit) = true
      · simp only [hkr, ↓reduceIte] at hdm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hkr
        obtain ⟨hk1, hkLim⟩ := hkr
        by_cases hkEq1 : (k == 1) = true
        · have hke : k = 1 := beq_iff_eq.mp hkEq1; subst hke
          simp only [beq_self_eq_true, ↓reduceIte] at hdm
          cases isMod with
          | true =>
            simp only [↓reduceIte] at hdm
            have hdemS2 : DemandLe s2.demand lp.demand := (TypedBackward.coerceE_spec hdm).1.demand.trans hdem
            refine eval_coerceE_base_word fc ww ps hNS hu32Co hdm hdem ev (fun w0 hm _ evS => ?_) hTarget
            simp only [seqE, litE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at evS
            obtain ⟨_, h1, evA, ev0⟩ := evalExprN_let_wildcard_inv evS
            obtain ⟨na, haEv, _, _, _, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps hnoBigA hnoObjA hu32A hrawA hcoA hdemS2 henv evA
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
            exact ⟨.lit (.nat (na % 1)), hResVal haEv rfl,
              by rw [Nat.mod_one]; exact .nat (by unfold natLimit; omega), ext1⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hdm
            have hdemS2 : DemandLe s2.demand lp.demand := (TypedBackward.coerceE_spec hdm).1.demand.trans hdem
            refine eval_coerceE_base_word fc ww ps hNS hu32Co hdm hdem ev (fun w0 hm _ evA => ?_) hTarget
            obtain ⟨na, haEv, hfbA, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps hnoBigA hnoObjA hu32A hrawA hcoA hdemS2 henv evA
            have hlt : na < min ra.fieldBound natLimit := by
              cases ra with
              | nat _ | w8 | w16 => exact Nat.lt_min.mpr ⟨hfbA rfl, hna⟩
              | _ => simp [Rep.fieldBound]; exact hna
            exact ⟨.lit (.nat (na / 1)), hResVal haEv rfl,
              by rw [Nat.div_one]; exact .nat hlt, ext1⟩
        · simp only [hkEq1, Bool.false_eq_true, ↓reduceIte] at hdm
          -- Shared helper for all 4 constant-divisor `divmod_*` calls
          have hConstDm : ∀ {outBound : Nat} {s3 : TState} {dmName : String} {callArgs : List Lower.Expr},
              s3 = { s2 with demand := { s2.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } } →
              ((dmName = "divmod_u8" ∧ callArgs = [xa, litE k] ∧ ra.isFieldNat = true ∧ ra.fieldBound ≤ 256 ∧ k ≤ 256 ∧ outBound = if isMod then min k 256 else 256) ∨
               (dmName = "divmod_256_56" ∧ callArgs = [xa] ∧ k = 256 ∧ outBound = if isMod then 256 else natLimit) ∨
               (dmName = "divmod_small_56" ∧ callArgs = [xa, litE k] ∧ k ≤ 255 ∧ outBound = if isMod then k else natLimit) ∨
               (dmName = "divmod_56" ∧ callArgs = [xa, litE k] ∧ outBound = natLimit)) →
              TypedLower.coerceE cx (.nat outBound) target (.project (callE dmName callArgs) (if isMod then 1 else 0)) s3 = .ok (res, st') →
              ∃ v, Fir.evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, .lit (.nat k)]) = .ok v ∧
                BTVR P cert plan (bigFast P cert) h' (.base target) v r ∧ Heap.Extends h h' := by
            intro outBound s3 dmName callArgs hs3 hcase hcoOut
            have hdemS3 : DemandLe s3.demand lp.demand := (TypedBackward.coerceE_spec hcoOut).1.demand.trans hdem
            have hdemS2 : DemandLe s2.demand lp.demand :=
              (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ : DemandLe s2.demand s3.demand).trans hdemS3
            have hdm56 : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hs3])
            have hm56 : lp.demand.needMul56 = true := hdemS3.needMul56 (by rw [hs3])
            have hu56 : lp.demand.needCheckU56 = true := hdemS3.needCheckU56 (by rw [hs3])
            have hu24 : lp.demand.needCheckU24 = true := hdemS3.needCheckU24 (by rw [hs3])
            have hsb56 : lp.demand.needSubBorrow56 = true := hdemS3.needSubBorrow56 (by rw [hs3])
            refine eval_coerceE_base_word fc ww ps hNS hu32Co hcoOut hdem ev (fun w0 hm _ evP => ?_) hTarget
            obtain ⟨vs, evC, hget⟩ := evalExprN_project_w evP
            rcases hcase with ⟨rfl, rfl, hfnA, hfbA, hk256, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, hk255, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · simp only [callE, litE, qualifyExprF, qualifyExpr, show qualifyName "divmod_u8" = qualified "divmod_u8" from rfl,
                Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
              obtain ⟨_, va, vk, h1, h2, _, evA, evK, cal⟩ := TypedBackward.evalExprN_call2_inv evC
              obtain ⟨na, haEv, hfb, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps hnoBigA hnoObjA hu32A hrawA hcoA hdemS2 henv evA
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evK
              obtain ⟨h1Eq, _, hvsEq⟩ := eval_divmodU8_w fc ww ps hdm56 hna hk256 cal.toEvalFn; subst h1Eq
              have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
              cases isMod with
              | true =>
                simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                have hlt : na % k < min (min k 256) natLimit := by have := Nat.mod_lt na (by omega : 0 < k); unfold natLimit; omega
                exact ⟨.lit (.nat (na % k)), hResVal haEv rfl, .nat hlt, ext1⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                have hlt : na / k < min 256 natLimit := by have := Nat.div_le_self na k; have := hfb hfnA; unfold natLimit; omega
                exact ⟨.lit (.nat (na / k)), hResVal haEv rfl, .nat hlt, ext1⟩
            · simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "divmod_256_56" = qualified "divmod_256_56" from rfl,
                Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
              obtain ⟨_, va, h1, _, evA, cal⟩ := evalExprN_call1_inv evC
              obtain ⟨na, haEv, _, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps hnoBigA hnoObjA hu32A hrawA hcoA hdemS2 henv evA
              obtain ⟨h1Eq, hvsEq⟩ := eval_divmod256_w fc ww ps hdm56 hna cal.toEvalFn; subst h1Eq
              have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
              cases isMod with
              | true =>
                simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                have hlt : na % 256 < min 256 natLimit := by have := Nat.mod_lt na (by omega : 0 < 256); unfold natLimit; omega
                exact ⟨.lit (.nat (na % 256)), hResVal haEv rfl, .nat hlt, ext1⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                have hlt : na / 256 < min natLimit natLimit := by have := Nat.div_le_self na 256; omega
                exact ⟨.lit (.nat (na / 256)), hResVal haEv rfl, .nat hlt, ext1⟩
            · simp only [callE, litE, qualifyExprF, qualifyExpr, show qualifyName "divmod_small_56" = qualified "divmod_small_56" from rfl,
                Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
              obtain ⟨_, va, vk, h1, h2, _, evA, evK, cal⟩ := TypedBackward.evalExprN_call2_inv evC
              obtain ⟨na, haEv, _, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps hnoBigA hnoObjA hu32A hrawA hcoA hdemS2 henv evA
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evK
              obtain ⟨h1Eq, _, hvsEq⟩ := eval_divmodSmall_w fc ww ps hdm56 hu56 hna hk255 cal.toEvalFn; subst h1Eq
              have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
              cases isMod with
              | true =>
                simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                have hlt : na % k < min k natLimit := by have := Nat.mod_lt na (by omega : 0 < k); omega
                exact ⟨.lit (.nat (na % k)), hResVal haEv rfl, .nat hlt, ext1⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                have hlt : na / k < min natLimit natLimit := by have := Nat.div_le_self na k; omega
                exact ⟨.lit (.nat (na / k)), hResVal haEv rfl, .nat hlt, ext1⟩
            · simp only [callE, litE, qualifyExprF, qualifyExpr, show qualifyName "divmod_56" = qualified "divmod_56" from rfl,
                Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
              obtain ⟨_, va, vk, h1, h2, _, evA, evK, cal⟩ := TypedBackward.evalExprN_call2_inv evC
              obtain ⟨na, haEv, _, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps hnoBigA hnoObjA hu32A hrawA hcoA hdemS2 henv evA
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evK
              obtain ⟨h1Eq, _, hvsEq⟩ := eval_divmod56_w fc ww ps hdm56 hm56 hu56 hu24 hsb56 hna hkLim cal.toEvalFn; subst h1Eq
              have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
              cases isMod with
              | true =>
                simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                have hlt : na % k < min natLimit natLimit := by have := Nat.mod_le na k; omega
                exact ⟨.lit (.nat (na % k)), hResVal haEv rfl, .nat hlt, ext1⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                have hlt : na / k < min natLimit natLimit := by have := Nat.div_le_self na k; omega
                exact ⟨.lit (.nat (na / k)), hResVal haEv rfl, .nat hlt, ext1⟩
          by_cases hu8 : (ra.isFieldNat && ra.fieldBound ≤ 256 && k ≤ 256) = true
          · simp only [hu8, ↓reduceIte] at hdm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8
            obtain ⟨_, s3, h3, hdm⟩ := tBind_step_inv hdm
            exact hConstDm (tMark_inv h3 (fun _ _ => rfl)) (Or.inl ⟨rfl, rfl, hu8.1.1, hu8.1.2, hu8.2, rfl⟩) hdm
          · simp only [hu8, Bool.false_eq_true, ↓reduceIte] at hdm
            by_cases h256 : (k == 256) = true
            · simp only [h256, ↓reduceIte] at hdm
              obtain ⟨_, s3, h3, hdm⟩ := tBind_step_inv hdm
              exact hConstDm (tMark_inv h3 (fun _ _ => rfl)) (Or.inr (Or.inl ⟨rfl, rfl, beq_iff_eq.mp h256, rfl⟩)) hdm
            · simp only [h256, Bool.false_eq_true, ↓reduceIte] at hdm
              by_cases h255 : k ≤ 255
              · simp only [h255, ↓reduceIte] at hdm
                obtain ⟨_, s3, h3, hdm⟩ := tBind_step_inv hdm
                exact hConstDm (tMark_inv h3 (fun _ _ => rfl)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h255, rfl⟩))) hdm
              · simp only [h255, ↓reduceIte] at hdm
                obtain ⟨_, s3, h3, hdm⟩ := tBind_step_inv hdm
                exact hConstDm (tMark_inv h3 (fun _ _ => rfl)) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hdm
      · simp only [hkr, Bool.false_eq_true, ↓reduceIte] at hdm
        obtain ⟨⟨eb, rb⟩, s3, hrawB, hdm⟩ := tBind_step_inv hdm
        obtain ⟨xb, s4, hcoB, hdm⟩ := tBind_step_inv hdm
        obtain ⟨_, s5, h5, hdm⟩ := tBind_step_inv hdm
        obtain ⟨tx, s6, h6, hdm⟩ := tBind_step_inv hdm
        obtain ⟨ty, s7, h7, hdm⟩ := tBind_step_inv hdm
        obtain ⟨htx, hs6⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h6 (fun _ => rfl)
        obtain ⟨hty, hs7⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h7 (fun _ => rfl)
        exact hDyn hrawB hcoB (tMark_inv h5 (fun _ _ => rfl)) htx hs6 hty hs7
          (Or.inr (Or.inr rfl)) (Or.inl rfl) hdm
    | str _ =>
      obtain ⟨⟨eb, rb⟩, s3, hrawB, hdm⟩ := tBind_step_inv hdm
      obtain ⟨xb, s4, hcoB, hdm⟩ := tBind_step_inv hdm
      obtain ⟨_, s5, h5, hdm⟩ := tBind_step_inv hdm
      obtain ⟨tx, s6, h6, hdm⟩ := tBind_step_inv hdm
      obtain ⟨ty, s7, h7, hdm⟩ := tBind_step_inv hdm
      obtain ⟨htx, hs6⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h6 (fun _ => rfl)
      obtain ⟨hty, hs7⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h7 (fun _ => rfl)
      have hdmNm : ((if (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256) = true then "divmod_u8"
                      else if (rb.isFieldNat && rb.fieldBound ≤ 256) = true then "divmod_small_56" else "divmod_56") = "divmod_u8" ∧
                      rb.isFieldNat = true ∧ rb.fieldBound ≤ 256) ∨
                   ((if (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256) = true then "divmod_u8"
                      else if (rb.isFieldNat && rb.fieldBound ≤ 256) = true then "divmod_small_56" else "divmod_56") = "divmod_small_56" ∧
                      rb.isFieldNat = true ∧ rb.fieldBound ≤ 256) ∨
                   (if (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256) = true then "divmod_u8"
                    else if (rb.isFieldNat && rb.fieldBound ≤ 256) = true then "divmod_small_56" else "divmod_56") = "divmod_56" := by
        by_cases h1 : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256) = true
        · simp only [eq_true h1, ↓reduceIte]
          have ⟨⟨⟨_, hrb⟩, _⟩, hrb256⟩ :
              ((ra.isFieldNat = true ∧ rb.isFieldNat = true) ∧ ra.fieldBound ≤ 256) ∧ rb.fieldBound ≤ 256 := by
            simpa [Bool.and_eq_true] using h1
          exact Or.inl ⟨trivial, hrb, hrb256⟩
        · simp only [eq_false h1, ↓reduceIte]
          by_cases h2 : (rb.isFieldNat && rb.fieldBound ≤ 256) = true
          · simp only [eq_true h2, ↓reduceIte]
            have ⟨hrb, hrb256⟩ : rb.isFieldNat = true ∧ rb.fieldBound ≤ 256 := by
              simpa [Bool.and_eq_true] using h2
            exact Or.inr (Or.inl ⟨trivial, hrb, hrb256⟩)
          · simp only [eq_false h2, ↓reduceIte]; exact Or.inr (Or.inr trivial)
      have hout : (if (ra.isFieldNat && ra.fieldBound ≤ 256) = true then 256 else natLimit) = natLimit ∨
                  ((if (ra.isFieldNat && ra.fieldBound ≤ 256) = true then 256 else natLimit) = 256 ∧ ra.isFieldNat = true ∧ ra.fieldBound ≤ 256) := by
        by_cases h1 : (ra.isFieldNat && ra.fieldBound ≤ 256) = true
        · simp only [eq_true h1, ↓reduceIte]
          have ⟨hra, hra256⟩ : ra.isFieldNat = true ∧ ra.fieldBound ≤ 256 := by
            simpa [Bool.and_eq_true] using h1
          exact Or.inr ⟨trivial, hra, hra256⟩
        · simp only [eq_false h1, ↓reduceIte]; exact Or.inl trivial
      exact hDyn hrawB hcoB (tMark_inv h5 (fun _ _ => rfl)) htx hs6 hty hs7 hdmNm hout hdm
  | var _ | erased =>
    obtain ⟨⟨eb, rb⟩, s3, hrawB, hdm⟩ := tBind_step_inv hdm
    obtain ⟨xb, s4, hcoB, hdm⟩ := tBind_step_inv hdm
    obtain ⟨_, s5, h5, hdm⟩ := tBind_step_inv hdm
    obtain ⟨tx, s6, h6, hdm⟩ := tBind_step_inv hdm
    obtain ⟨ty, s7, h7, hdm⟩ := tBind_step_inv hdm
    obtain ⟨htx, hs6⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h6 (fun _ => rfl)
    obtain ⟨hty, hs7⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h7 (fun _ => rfl)
    have hdmNm : ((if (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256) = true then "divmod_u8"
                    else if (rb.isFieldNat && rb.fieldBound ≤ 256) = true then "divmod_small_56" else "divmod_56") = "divmod_u8" ∧
                    rb.isFieldNat = true ∧ rb.fieldBound ≤ 256) ∨
                 ((if (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256) = true then "divmod_u8"
                    else if (rb.isFieldNat && rb.fieldBound ≤ 256) = true then "divmod_small_56" else "divmod_56") = "divmod_small_56" ∧
                    rb.isFieldNat = true ∧ rb.fieldBound ≤ 256) ∨
                 (if (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256) = true then "divmod_u8"
                  else if (rb.isFieldNat && rb.fieldBound ≤ 256) = true then "divmod_small_56" else "divmod_56") = "divmod_56" := by
      by_cases h1 : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256) = true
      · simp only [eq_true h1, ↓reduceIte]
        have ⟨⟨⟨_, hrb⟩, _⟩, hrb256⟩ :
            ((ra.isFieldNat = true ∧ rb.isFieldNat = true) ∧ ra.fieldBound ≤ 256) ∧ rb.fieldBound ≤ 256 := by
          simpa [Bool.and_eq_true] using h1
        exact Or.inl ⟨trivial, hrb, hrb256⟩
      · simp only [eq_false h1, ↓reduceIte]
        by_cases h2 : (rb.isFieldNat && rb.fieldBound ≤ 256) = true
        · simp only [eq_true h2, ↓reduceIte]
          have ⟨hrb, hrb256⟩ : rb.isFieldNat = true ∧ rb.fieldBound ≤ 256 := by
            simpa [Bool.and_eq_true] using h2
          exact Or.inr (Or.inl ⟨trivial, hrb, hrb256⟩)
        · simp only [eq_false h2, ↓reduceIte]; exact Or.inr (Or.inr trivial)
    have hout : (if (ra.isFieldNat && ra.fieldBound ≤ 256) = true then 256 else natLimit) = natLimit ∨
                ((if (ra.isFieldNat && ra.fieldBound ≤ 256) = true then 256 else natLimit) = 256 ∧ ra.isFieldNat = true ∧ ra.fieldBound ≤ 256) := by
      by_cases h1 : (ra.isFieldNat && ra.fieldBound ≤ 256) = true
      · simp only [eq_true h1, ↓reduceIte]
        have ⟨hra, hra256⟩ : ra.isFieldNat = true ∧ ra.fieldBound ≤ 256 := by
          simpa [Bool.and_eq_true] using h1
        exact Or.inr ⟨trivial, hra, hra256⟩
      · simp only [eq_false h1, ↓reduceIte]; exact Or.inl trivial
    exact hDyn hrawB hcoB (tMark_inv h5 (fun _ _ => rfl)) htx hs6 hty hs7 hdmNm hout hdm

/-! ### Complete 16-Op `Nat` Backward Soundness in `TypedLower.tPrimE` over `BTVR` -/

set_option maxHeartbeats 800000 in
private theorem eval_tPrimE_nat_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {vm : BVarMap} {op : Prim} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hopNat : op.isWord = false ∧ ∀ aop, op ≠ .arr aop)
    (hnoBig : ∀ a ∈ as, isBigVarArgPub vm a = false)
    (hnoObj : ∀ a ∈ as, isObjArgPub vm a = false)
    (hu32Tier : ((∃ a ∈ as, ∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ target = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hprim : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched }
      (bvmToTvmPub vm) op as target st = .ok (res, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, Fir.evalRhs P ρ (.prim op as) = .ok v →
      CoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, Fir.evalRhs P ρ (.prim op as) = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (.base target) v r ∧ Heap.Extends h h' := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  have hkeys := ps.keysNd
  have hNS : ∀ {b0 : Nat},
      (Rep.nat b0 = .obj → target = .irr ∨ (∃ ind, target = .enum ind) ∨ target = .obj) ∧
      (Rep.nat b0 = .w64 → target ≠ .obj) ∧
      (∀ d, Rep.nat b0 ≠ .data d ∨ target ≠ .obj) :=
    fun {_} => ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ => Or.inl (fun h => (nomatch h))⟩
  have hu32Co : ∀ {b0 : Nat}, (Rep.nat b0 = .w32 ∨ target = .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
    rintro _ (h1 | h2)
    · cases h1
    · exact hu32Tier (Or.inr h2)
  have hu32Mem : ∀ {a0 : Arg}, a0 ∈ as →
      (∃ x nx, a0 = .var x ∧ vm.lookup x = some (nx, .base .w32)) → lp.tier = .u32 ∨ lp.tier = .u64 :=
    fun ha h32 => hu32Tier (Or.inl ⟨_, ha, h32⟩)
  have hSubBorrowComm : ∀ (ra rb : Rep), TypedLower.subBorrowFnName ra rb = TypedLower.subBorrowFnName rb ra := by
    intro ra rb; unfold TypedLower.subBorrowFnName
    have h8 : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256) =
        (rb.isFieldNat && ra.isFieldNat && rb.fieldBound ≤ 256 && ra.fieldBound ≤ 256) := by
      cases ra.isFieldNat <;> cases rb.isFieldNat <;> simp [Bool.and_comm]
    have h16 : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 65536 && rb.fieldBound ≤ 65536) =
        (rb.isFieldNat && ra.isFieldNat && rb.fieldBound ≤ 65536 && ra.fieldBound ≤ 65536) := by
      cases ra.isFieldNat <;> cases rb.isFieldNat <;> simp [Bool.and_comm]
    have h32 : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 4294967296 && rb.fieldBound ≤ 4294967296) =
        (rb.isFieldNat && ra.isFieldNat && rb.fieldBound ≤ 4294967296 && ra.fieldBound ≤ 4294967296) := by
      cases ra.isFieldNat <;> cases rb.isFieldNat <;> simp [Bool.and_comm]
    rw [h8, h16, h32]
  have hArgLit : ∀ {k : Nat} {x : Arg} {n : Nat},
      TypedLower.isLitNat k x = true → x.eval ρ = some (.lit (.nat n)) → n = k := by
    intro k x n hl hev; cases x with
    | var _ | erased => simp [TypedLower.isLitNat] at hl
    | lit l => cases l with
      | str _ => simp [TypedLower.isLitNat] at hl
      | nat m =>
        simp only [TypedLower.isLitNat, beq_iff_eq] at hl
        exact (Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj hev))).symm.trans hl
  have hSmallLit : ∀ {maxK : Nat} {x : Arg} {k : Nat},
      TypedLower.smallLitNat? maxK x = some k → x = .lit (.nat k) ∧ k ≤ maxK := by
    intro maxK x k hs; cases x with
    | var _ | erased => simp [TypedLower.smallLitNat?] at hs
    | lit l => cases l with
      | str _ => simp [TypedLower.smallLitNat?] at hs
      | nat m =>
        simp only [TypedLower.smallLitNat?] at hs
        by_cases hle : m ≤ maxK
        · simp only [hle, ↓reduceIte, Option.some.injEq] at hs; subst hs; exact ⟨rfl, hle⟩
        · simp only [hle, ↓reduceIte] at hs; cases hs
  unfold TypedLower.tPrimE at hprim
  cases op with
  | word _ _ => simp [Prim.isWord] at hopNat
  | arr aop => exact False.elim (hopNat.2 aop rfl)
  | natPred =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, s1, hraw, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xf, s2, hcoA, hprim⟩ := tBind_step_inv hprim
      obtain ⟨tmp, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tFreshLocal_inv h3 (fun _ => rfl)
      have hdemS2 : DemandLe s2.demand lp.demand := by
        have h23 : DemandLe s2.demand s3.demand := by rw [hs3]; exact DemandLe.refl _
        exact (h23.trans (TypedBackward.coerceE_spec hco).1.demand).trans hdem
      refine eval_coerceE_base_word fc ww ps hNS hu32Co hco hdem ev (fun w0 hm _ evBody => ?_) hTarget
      simp only [letE, matchE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map] at evBody
      obtain ⟨vx, h1, evA, evM⟩ := evalExprN_let_bind_inv evBody
      obtain ⟨na, haEv, hfbA, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
        (hnoBig a List.mem_cons_self) (hnoObj a List.mem_cons_self) (hu32Mem List.mem_cons_self) hraw hcoA hdemS2 henv evA
      obtain ⟨vx', h2, evV, hbr⟩ := evalExprN_match_lit_wild_inv evM
      simp only [vE, qualifyExpr, Aiur.Generic.Expr.map] at evV
      obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evV
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hloc
      obtain ⟨_, rfl⟩ := hloc
      have hlt : ∀ m, m ≤ na → m < min ra.fieldBound natLimit := fun m hle => by
        cases ra with
        | nat _ | w8 | w16 => exact Nat.lt_min.mpr ⟨Nat.lt_of_le_of_lt hle (hfbA rfl), Nat.lt_of_le_of_lt hle hna⟩
        | _ => simp [Rep.fieldBound]; exact Nat.lt_of_le_of_lt hle hna
      rcases hbr with ⟨h0F, ev0⟩ | ⟨hne0F, evSub⟩
      · have h0 : na = 0 := fc.toFieldCompatible.natCast_inj56 hna (by unfold natLimit; omega) (by simpa using Aiur.Value.field.inj h0F)
        subst h0
        simp only [litE, qualifyExpr, Aiur.Generic.Expr.map] at ev0
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
        exact ⟨.lit (.nat 0), by simp [Fir.evalRhs, Fir.evalArgs, haEv, Fir.primResult, Fir.natArgs],
          .nat (hlt 0 (le_refl _)), ext1⟩
      · have hpos : 0 < na := by
          by_contra hle; have h0 : na = 0 := by omega
          exact hne0F (by simp [h0])
        simp only [subE, vE, litE, qualifyExpr, Aiur.Generic.Expr.map] at evSub
        obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evSub
        obtain ⟨hll, rfl⟩ := evalExprN_var_inv evL
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hll
        obtain ⟨_, rfl⟩ := hll
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
        simp only [evalBinOp, Except.ok.injEq] at hsub
        rw [← hsub, ← Nat.cast_sub hpos]
        exact ⟨.lit (.nat (na - 1)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, Fir.primResult, Fir.natArgs],
          .nat (hlt (na - 1) (Nat.sub_le _ _)), ext1⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | natAdd =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
      obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xa, s3, hcoA, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv hprim
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      have hEvalAdd : ∀ {sEnd : TState} {h0 h2 : Heap F} {vSum : SourceValue F},
          DemandLe s4.demand lp.demand →
          EvalExprN world dDepth [] locals (qualifyExprF F (addE xa xb)) h0 vSum h2 →
          BEnvRel P cert plan (bigFast P cert) h0 vm ρ locals →
          ∃ na nb, a.eval ρ = some (.lit (.nat na)) ∧ b.eval ρ = some (.lit (.nat nb)) ∧
            (ra.isFieldNat = true → na < ra.fieldBound) ∧ (rb.isFieldNat = true → nb < rb.fieldBound) ∧
            na < natLimit ∧ nb < natLimit ∧ vSum = .field (((na + nb : Nat) : F)) ∧ Heap.Extends h0 h2 := by
        intro _ h0 h2 vSum hdemS4 evAdd henv0
        have hdemS3 : DemandLe s3.demand lp.demand := (TypedBackward.coerceE_spec hcoB).1.demand.trans hdemS4
        simp only [addE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evAdd
        obtain ⟨va, vb, h1, evA, evB, hadd⟩ := evalExprN_binary_inv evAdd
        obtain ⟨na, haEv, hfbA, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
          (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS3 henv0 evA
        obtain ⟨nb, hbEv, hfbB, hnb, rfl, ext2⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
          (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hrawB hcoB hdemS4 (henv0.extend ext1) evB
        simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
        exact ⟨na, nb, haEv, hbEv, hfbA, hfbB, hna, hnb, by rw [Nat.cast_add], ext1.trans ext2⟩
      by_cases hfit : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound + rb.fieldBound ≤ natLimit) = true
      · simp only [hfit, ↓reduceIte] at hprim
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
        have hdemS4 : DemandLe s4.demand lp.demand := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        refine eval_coerceE_base_word fc ww ps hNS hu32Co hprim hdem ev (fun w0 hm _ evAdd => ?_) hTarget
        obtain ⟨na, nb, haEv, hbEv, hfbA, hfbB, _, _, rfl, ext1⟩ := hEvalAdd (sEnd := s4) hdemS4 evAdd henv
        have hlt : na + nb < min (ra.fieldBound + rb.fieldBound) natLimit := by
          have := hfbA hfit.1.1; have := hfbB hfit.1.2; omega
        exact ⟨.lit (.nat (na + nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
          .nat hlt, ext1⟩
      · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hprim
        by_cases h0 : (TypedLower.isLitNat 0 a || TypedLower.isLitNat 0 b) = true
        · simp only [h0, ↓reduceIte] at hprim
          have hdemS4 : DemandLe s4.demand lp.demand := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
          refine eval_coerceE_base_word fc ww ps hNS hu32Co hprim hdem ev (fun w0 hm _ evAdd => ?_) hTarget
          obtain ⟨na, nb, haEv, hbEv, _, _, hna, hnb, rfl, ext1⟩ := hEvalAdd (sEnd := s4) hdemS4 evAdd henv
          have hsum : na + nb < natLimit := by
            rcases Bool.or_eq_true_iff.mp h0 with ha0 | hb0
            · rw [hArgLit ha0 haEv]; omega
            · rw [hArgLit hb0 hbEv]; omega
          exact ⟨.lit (.nat (na + nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
            .nat (Nat.lt_min.mpr ⟨hsum, hsum⟩), ext1⟩
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hprim
          by_cases h1 : (TypedLower.isLitNat 1 a || TypedLower.isLitNat 1 b) = true
          · simp only [h1, ↓reduceIte] at hprim
            obtain ⟨tmp, s5, h5, hco⟩ := tBind_step_inv hprim
            have hs5 := tFreshLocal_inv h5 (fun _ => rfl)
            have hdemS4 : DemandLe s4.demand lp.demand :=
              ((by rw [hs5]; exact DemandLe.refl _ : DemandLe s4.demand s5.demand).trans (TypedBackward.coerceE_spec hco).1.demand).trans hdem
            refine eval_coerceE_base_word fc ww ps hNS hu32Co hco hdem ev (fun w0 hm _ evBody => ?_) hTarget
            simp only [letE, seqE, litE, subE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at evBody
            obtain ⟨vs, h1p, evAdd, evK⟩ := evalExprN_let_bind_inv evBody
            obtain ⟨na, nb, haEv, hbEv, _, _, hna, hnb, rfl, ext1⟩ := hEvalAdd (sEnd := s4) hdemS4 evAdd henv
            obtain ⟨_, h2p, evDiv, evRet⟩ := evalExprN_let_wildcard_inv evK
            obtain ⟨vl, vr, h3p, ev1, evSub, hdiv⟩ := evalExprN_binary_inv evDiv
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
            obtain ⟨vs1, vs2, _, evV, evLim, hsub⟩ := evalExprN_binary_inv evSub
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
            obtain ⟨_, rfl⟩ := hl1
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evLim
            simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
            have hneF : ((na + nb : Nat) : F) - (natLimit : F) ≠ 0 := by
              intro hzero
              simp only [evalBinOp, hzero, ↓reduceIte] at hdiv
              cases hdiv
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            have hleLim : na + nb ≤ natLimit := by
              rcases Bool.or_eq_true_iff.mp h1 with ha1 | hb1
              · rw [hArgLit ha1 haEv]; omega
              · rw [hArgLit hb1 hbEv]; omega
            have hneLim : na + nb ≠ natLimit := fun heq => hneF (by rw [heq, sub_self])
            have hsum : na + nb < natLimit := by omega
            exact ⟨.lit (.nat (na + nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
              .nat (Nat.lt_min.mpr ⟨hsum, hsum⟩), ext1⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨_, s5, h5, hprim⟩ := tBind_step_inv hprim
            have hs5 := tMark_inv h5 (fun _ _ => rfl)
            obtain ⟨tmp, s6, h6, hco⟩ := tBind_step_inv hprim
            have hs6 := tFreshLocal_inv h6 (fun _ => rfl)
            have hdemS5 : DemandLe s5.demand lp.demand :=
              ((by rw [hs6]; exact DemandLe.refl _ : DemandLe s5.demand s6.demand).trans (TypedBackward.coerceE_spec hco).1.demand).trans hdem
            have hdemS4 : DemandLe s4.demand lp.demand :=
              (by rw [hs5]; exact ⟨id, id, fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ :
                DemandLe s4.demand s5.demand).trans hdemS5
            have hu56 : lp.demand.needCheckU56 = true := hdemS5.needCheckU56 (by rw [hs5])
            refine eval_coerceE_base_word fc ww ps hNS hu32Co hco hdem ev (fun w0 hm _ evBody => ?_) hTarget
            simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              show qualifyName "check_u56" = qualified "check_u56" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evBody
            obtain ⟨vs, h1p, evAdd, evK⟩ := evalExprN_let_bind_inv evBody
            obtain ⟨na, nb, haEv, hbEv, _, _, hna, hnb, rfl, ext1⟩ := hEvalAdd (sEnd := s4) hdemS4 evAdd henv
            obtain ⟨_, h2p, evChk, evRet⟩ := evalExprN_let_wildcard_inv evK
            obtain ⟨_, v1, h3p, _, evV1, cal⟩ := evalExprN_call1_inv evChk
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
            obtain ⟨_, rfl⟩ := hl1
            obtain ⟨rfl, h2Eq, ⟨m, hm56, hfeq⟩⟩ := TypedGadgets.eval_check_u56
              (ww.lw.byteCheck (ps.tier_ne_none_of_usesRangeCheck (by simp [hu56])))
              (ps.hasCheckU56 ww.lw (Or.inl hu56)) cal.toEvalFn
            subst h2Eq
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            have hsum57 : na + nb < 2 ^ 57 := by unfold natLimit at *; omega
            have hm57 : m < 2 ^ 57 := by unfold natLimit at hm56; omega
            have hnm : na + nb = m := fc.toFieldCompatible.natCast_inj hsum57 hm57 (Aiur.Value.field.inj hfeq)
            have hsum : na + nb < natLimit := hnm ▸ hm56
            exact ⟨.lit (.nat (na + nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs,
                IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
              .nat (Nat.lt_min.mpr ⟨hsum, hsum⟩), ext1⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | natSub =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xa, s2, hcoA, hprim⟩ := tBind_step_inv hprim
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      have hSubBorrow : ∀ {eb : Lower.Expr} {rb : Rep} {xb : Lower.Expr} {s3 s4 s5 : TState},
          TypedLower.tArgRaw cx (bvmToTvmPub vm) b s2 = .ok ((eb, rb), s3) →
          TypedLower.coerceE cx rb (.nat natLimit) eb s3 = .ok (xb, s4) →
          s5 = { s4 with demand := { s4.demand with needSubBorrow56 := true } } →
          TypedLower.coerceE cx (.nat ra.fieldBound) target
            (.project (callE (TypedLower.subBorrowFnName ra rb) [xa, xb]) 0) s5 = .ok (res, st') →
          ∃ v, Fir.evalRhs P ρ (.prim .natSub [a, b]) = .ok v ∧
            BTVR P cert plan (bigFast P cert) h' (.base target) v r ∧ Heap.Extends h h' := by
        intro eb rb xb s3 s4 s5 hrawB hcoB hs5 hcoOut
        have hdemS5 : DemandLe s5.demand lp.demand := (TypedBackward.coerceE_spec hcoOut).1.demand.trans hdem
        have hdemS4 : DemandLe s4.demand lp.demand :=
          (by rw [hs5]; exact ⟨id, id, id, id, id, fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ :
            DemandLe s4.demand s5.demand).trans hdemS5
        have hdemS2 : DemandLe s2.demand lp.demand :=
          ((TypedBackward.tArgRaw_spec hrawB).1.trans (TypedBackward.coerceE_spec hcoB).1).demand.trans hdemS4
        have hsb : lp.demand.needSubBorrow56 = true := hdemS5.needSubBorrow56 (by rw [hs5])
        refine eval_coerceE_base_word fc ww ps hNS hu32Co hcoOut hdem ev (fun w0 hm _ evP => ?_) hTarget
        obtain ⟨vs, evC, hget⟩ := evalExprN_project_w evP
        simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
        obtain ⟨_, va, vb, h1, h2, _, evA, evB, cal⟩ := TypedBackward.evalExprN_call2_inv evC
        obtain ⟨na, haEv, hfbA, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
          (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS2 henv evA
        obtain ⟨nb, hbEv, hfbB, hnb, rfl, ext2⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
          (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hrawB hcoB hdemS4 (henv.extend ext1) evB
        obtain ⟨h2Eq, hvsEq⟩ := eval_subBorrowFnName_w fc ww ps hsb hfbA hfbB hna hnb cal.toEvalFn; subst h2Eq
        have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        have hlt : na - nb < min ra.fieldBound natLimit := by
          have hle := Nat.sub_le na nb
          cases ra with
          | nat _ | w8 | w16 => exact Nat.lt_min.mpr ⟨Nat.lt_of_le_of_lt hle (hfbA rfl), Nat.lt_of_le_of_lt hle hna⟩
          | _ => simp [Rep.fieldBound]; exact Nat.lt_of_le_of_lt hle hna
        exact ⟨.lit (.nat (na - nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
          .nat hlt, ext1.trans ext2⟩
      cases b with
      | lit l =>
        cases l with
        | nat k =>
          cases k with
          | zero =>
            dsimp only at hprim
            have hdemS2 : DemandLe s2.demand lp.demand := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_base_word fc ww ps hNS hu32Co hprim hdem ev (fun w0 hm _ evA => ?_) hTarget
            obtain ⟨na, haEv, hfbA, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
              (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS2 henv evA
            have hlt : na < min ra.fieldBound natLimit := by
              cases ra with
              | nat _ | w8 | w16 => exact Nat.lt_min.mpr ⟨hfbA rfl, hna⟩
              | _ => simp [Rep.fieldBound]; exact hna
            have h0Ev : (Arg.lit (.nat 0)).eval ρ = some (.lit (.nat 0)) := rfl
            exact ⟨.lit (.nat (na - 0)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, h0Ev, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
              .nat (by simpa using hlt), ext1⟩
          | succ k' =>
            dsimp only at hprim
            by_cases hk4 : k' + 1 ≤ 4
            · simp only [hk4, ↓reduceIte] at hprim
              obtain ⟨tmp, s3, h3, hco⟩ := tBind_step_inv hprim
              have hs3 := tFreshLocal_inv h3 (fun _ => rfl)
              have hdemS2 : DemandLe s2.demand lp.demand :=
                ((by rw [hs3]; exact DemandLe.refl _ : DemandLe s2.demand s3.demand).trans (TypedBackward.coerceE_spec hco).1.demand).trans hdem
              refine eval_coerceE_base_word fc ww ps hNS hu32Co hco hdem ev (fun w0 hm _ evBody => ?_) hTarget
              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at evBody
              obtain ⟨vx, h1, evA, evM⟩ := evalExprN_let_bind_inv evBody
              obtain ⟨na, haEv, hfbA, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
                (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS2 henv evA
              obtain ⟨rfl, rfl⟩ := eval_constSubMatch_poly_w fc hna (by unfold natLimit; omega)
                (by simp) (fun _ _ => rfl) evM
              have hlt : na - (k' + 1) < min ra.fieldBound natLimit := by
                have hle := Nat.sub_le na (k' + 1)
                cases ra with
                | nat _ | w8 | w16 => exact Nat.lt_min.mpr ⟨Nat.lt_of_le_of_lt hle (hfbA rfl), Nat.lt_of_le_of_lt hle hna⟩
                | _ => simp [Rep.fieldBound]; exact Nat.lt_of_le_of_lt hle hna
              have hkEv : (Arg.lit (.nat (k' + 1))).eval ρ = some (.lit (.nat (k' + 1))) := rfl
              exact ⟨.lit (.nat (na - (k' + 1))), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hkEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
                .nat hlt, ext1⟩
            · simp only [hk4, ↓reduceIte] at hprim
              obtain ⟨⟨eb, rb⟩, s3, hrawB, hprim⟩ := tBind_step_inv hprim
              obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv hprim
              obtain ⟨_, s5, h5, hco⟩ := tBind_step_inv hprim
              exact hSubBorrow hrawB hcoB (tMark_inv h5 (fun _ _ => rfl)) hco
        | str _ =>
          obtain ⟨⟨eb, rb⟩, s3, hrawB, hprim⟩ := tBind_step_inv hprim
          obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv hprim
          obtain ⟨_, s5, h5, hco⟩ := tBind_step_inv hprim
          exact hSubBorrow hrawB hcoB (tMark_inv h5 (fun _ _ => rfl)) hco
      | var _ | erased =>
        obtain ⟨⟨eb, rb⟩, s3, hrawB, hprim⟩ := tBind_step_inv hprim
        obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv hprim
        obtain ⟨_, s5, h5, hco⟩ := tBind_step_inv hprim
        exact hSubBorrow hrawB hcoB (tMark_inv h5 (fun _ _ => rfl)) hco
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | natMul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
      obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xa, s3, hcoA, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv hprim
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      by_cases hfit : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound * rb.fieldBound ≤ natLimit) = true
      · simp only [hfit, ↓reduceIte] at hprim
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
        have hdemS4 : DemandLe s4.demand lp.demand := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        have hdemS3 : DemandLe s3.demand lp.demand := (TypedBackward.coerceE_spec hcoB).1.demand.trans hdemS4
        refine eval_coerceE_base_word fc ww ps hNS hu32Co hprim hdem ev (fun w0 hm _ evM => ?_) hTarget
        simp only [mulE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evM
        obtain ⟨va, vb, h1, evA, evB, hmul⟩ := evalExprN_binary_inv evM
        obtain ⟨na, haEv, hfbA, _, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
          (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS3 henv evA
        obtain ⟨nb, hbEv, hfbB, _, rfl, ext2⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
          (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hrawB hcoB hdemS4 (henv.extend ext1) evB
        simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
        have hlt1 : na * nb < ra.fieldBound * rb.fieldBound := by
          have ha' := hfbA hfit.1.1; have hb' := hfbB hfit.1.2
          rcases Nat.eq_zero_or_pos nb with rfl | hpos
          · simpa using Nat.mul_pos (by omega) (by omega)
          · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha' hpos) (Nat.mul_le_mul_left _ (Nat.le_of_lt hb'))
        exact ⟨.lit (.nat (na * nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
          by rw [← Nat.cast_mul]; exact .nat (Nat.lt_min.mpr ⟨hlt1, Nat.lt_of_lt_of_le hlt1 hfit.2⟩), ext1.trans ext2⟩
      · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hprim
        obtain ⟨_, s5, h5, hco⟩ := tBind_step_inv hprim
        have hs5 := tMark_inv h5 (fun _ _ => rfl)
        have hdemS5 : DemandLe s5.demand lp.demand := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
        have hdemS4 : DemandLe s4.demand lp.demand :=
          (by rw [hs5]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, id, fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ :
            DemandLe s4.demand s5.demand).trans hdemS5
        have hdemS3 : DemandLe s3.demand lp.demand := (TypedBackward.coerceE_spec hcoB).1.demand.trans hdemS4
        refine eval_coerceE_base_word fc ww ps hNS hu32Co hco hdem ev (fun w0 hm _ evC => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "mul_56" = qualified "mul_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
        obtain ⟨_, va, vb, h1, h2, _, evA, evB, cal⟩ := TypedBackward.evalExprN_call2_inv evC
        obtain ⟨na, haEv, _, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
          (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS3 henv evA
        obtain ⟨nb, hbEv, _, hnb, rfl, ext2⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
          (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hrawB hcoB hdemS4 (henv.extend ext1) evB
        obtain ⟨h2Eq, hprod, rfl⟩ := eval_mul56_w fc ww ps
          (hdemS5.needMul56 (by rw [hs5])) (hdemS5.needCheckU56 (by rw [hs5])) (hdemS5.needCheckU24 (by rw [hs5]))
          hna hnb cal.toEvalFn
        subst h2Eq
        exact ⟨.lit (.nat (na * nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
          .nat (Nat.lt_min.mpr ⟨hprod, hprod⟩), ext1.trans ext2⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | natDiv =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact eval_tDivModE_big_word (isMod := false) fc ww ps
        (hnoBig a List.mem_cons_self) (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self))
        (hnoObj a List.mem_cons_self) (hnoObj b (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun h32 => hu32Tier (by
          rcases h32 with ⟨x, nx, hax | hbx, hl⟩ | ht
          · exact Or.inl ⟨a, List.mem_cons_self, x, nx, hax, hl⟩
          · exact Or.inl ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, x, nx, hbx, hl⟩
          · exact Or.inr ht))
        hlocVm hprim hdem henv ev hTarget
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | natMod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact eval_tDivModE_big_word (isMod := true) fc ww ps
        (hnoBig a List.mem_cons_self) (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self))
        (hnoObj a List.mem_cons_self) (hnoObj b (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun h32 => hu32Tier (by
          rcases h32 with ⟨x, nx, hax | hbx, hl⟩ | ht
          · exact Or.inl ⟨a, List.mem_cons_self, x, nx, hax, hl⟩
          · exact Or.inl ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, x, nx, hbx, hl⟩
          · exact Or.inr ht))
        hlocVm hprim hdem henv ev hTarget
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | natPow =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      have hdemS3 : DemandLe s3.demand lp.demand := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdemS2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ :
          DemandLe s2.demand s3.demand).trans hdemS3
      have hdemS1 : DemandLe s1.demand lp.demand := (TypedBackward.tArgE_spec hxb).1.demand.trans hdemS2
      refine eval_coerceE_base_word fc ww ps hNS hu32Co hco hdem ev (fun w0 hm _ evC => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "pow_56" = qualified "pow_56" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, va, vb, h1, h2, _, evA, evB, cal⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_natLimit_w fc ww ps
        (hnoBig a List.mem_cons_self) (hnoObj a List.mem_cons_self) (hu32Mem List.mem_cons_self) hxa hdemS1 henv evA
      obtain ⟨nb, hbEv, hnb, rfl, ext2⟩ := eval_tArgE_natLimit_w fc ww ps
        (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)) (hnoObj b (List.mem_cons_of_mem _ List.mem_cons_self))
        (hu32Mem (List.mem_cons_of_mem _ List.mem_cons_self)) hxb hdemS2 (henv.extend ext1) evB
      obtain ⟨h2Eq, hpow, rfl⟩ := eval_pow56_w fc ww ps
        (hdemS3.needPow56 (by rw [hs3])) (hdemS3.needDivMod56 (by rw [hs3])) (hdemS3.needMul56 (by rw [hs3]))
        (hdemS3.needCheckU56 (by rw [hs3])) (hdemS3.needCheckU24 (by rw [hs3])) (hdemS3.needSubBorrow56 (by rw [hs3]))
        hna hnb cal.toEvalFn
      subst h2Eq
      exact ⟨.lit (.nat (na ^ nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
        .nat (Nat.lt_min.mpr ⟨hpow, hpow⟩), ext1.trans ext2⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | natGcd =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      have hdemS3 : DemandLe s3.demand lp.demand := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdemS2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, id, fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ :
          DemandLe s2.demand s3.demand).trans hdemS3
      have hdemS1 : DemandLe s1.demand lp.demand := (TypedBackward.tArgE_spec hxb).1.demand.trans hdemS2
      refine eval_coerceE_base_word fc ww ps hNS hu32Co hco hdem ev (fun w0 hm _ evC => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "gcd_56" = qualified "gcd_56" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, va, vb, h1, h2, _, evA, evB, cal⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_natLimit_w fc ww ps
        (hnoBig a List.mem_cons_self) (hnoObj a List.mem_cons_self) (hu32Mem List.mem_cons_self) hxa hdemS1 henv evA
      obtain ⟨nb, hbEv, hnb, rfl, ext2⟩ := eval_tArgE_natLimit_w fc ww ps
        (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)) (hnoObj b (List.mem_cons_of_mem _ List.mem_cons_self))
        (hu32Mem (List.mem_cons_of_mem _ List.mem_cons_self)) hxb hdemS2 (henv.extend ext1) evB
      obtain ⟨h2Eq, hgcd, rfl⟩ := eval_gcd56_w fc ww ps
        (hdemS3.needGcd56 (by rw [hs3])) (hdemS3.needDivMod56 (by rw [hs3])) (hdemS3.needMul56 (by rw [hs3]))
        (hdemS3.needCheckU56 (by rw [hs3])) (hdemS3.needCheckU24 (by rw [hs3])) (hdemS3.needSubBorrow56 (by rw [hs3]))
        hna hnb cal.toEvalFn
      subst h2Eq
      exact ⟨.lit (.nat (Nat.gcd na nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
        .nat (Nat.lt_min.mpr ⟨hgcd, hgcd⟩), ext1.trans ext2⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | natShl =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      have hdemS3 : DemandLe s3.demand lp.demand := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdemS2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, id, fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ :
          DemandLe s2.demand s3.demand).trans hdemS3
      have hdemS1 : DemandLe s1.demand lp.demand := (TypedBackward.tArgE_spec hxb).1.demand.trans hdemS2
      refine eval_coerceE_base_word fc ww ps hNS hu32Co hco hdem ev (fun w0 hm _ evC => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "shl_56" = qualified "shl_56" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, va, vb, h1, h2, _, evA, evB, cal⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_natLimit_w fc ww ps
        (hnoBig a List.mem_cons_self) (hnoObj a List.mem_cons_self) (hu32Mem List.mem_cons_self) hxa hdemS1 henv evA
      obtain ⟨nb, hbEv, hnb, rfl, ext2⟩ := eval_tArgE_natLimit_w fc ww ps
        (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)) (hnoObj b (List.mem_cons_of_mem _ List.mem_cons_self))
        (hu32Mem (List.mem_cons_of_mem _ List.mem_cons_self)) hxb hdemS2 (henv.extend ext1) evB
      obtain ⟨h2Eq, hsl, rfl⟩ := eval_shl56_w fc ww ps
        (hdemS3.needShl56 (by rw [hs3])) (hdemS3.needPow56 (by rw [hs3])) (hdemS3.needDivMod56 (by rw [hs3]))
        (hdemS3.needMul56 (by rw [hs3])) (hdemS3.needCheckU56 (by rw [hs3])) (hdemS3.needCheckU24 (by rw [hs3]))
        (hdemS3.needSubBorrow56 (by rw [hs3])) hna hnb cal.toEvalFn
      subst h2Eq
      exact ⟨.lit (.nat (Nat.shiftLeft na nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, Nat.shiftLeft_eq],
        .nat (Nat.lt_min.mpr ⟨hsl, hsl⟩), ext1.trans ext2⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | natShr =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      have hdemS3 : DemandLe s3.demand lp.demand := (TypedBackward.coerceE_spec hco).1.demand.trans hdem
      have hdemS2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, id, id, fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id⟩ :
          DemandLe s2.demand s3.demand).trans hdemS3
      have hdemS1 : DemandLe s1.demand lp.demand := (TypedBackward.tArgE_spec hxb).1.demand.trans hdemS2
      refine eval_coerceE_base_word fc ww ps hNS hu32Co hco hdem ev (fun w0 hm _ evC => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "shr_56" = qualified "shr_56" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, va, vb, h1, h2, _, evA, evB, cal⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_natLimit_w fc ww ps
        (hnoBig a List.mem_cons_self) (hnoObj a List.mem_cons_self) (hu32Mem List.mem_cons_self) hxa hdemS1 henv evA
      obtain ⟨nb, hbEv, hnb, rfl, ext2⟩ := eval_tArgE_natLimit_w fc ww ps
        (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)) (hnoObj b (List.mem_cons_of_mem _ List.mem_cons_self))
        (hu32Mem (List.mem_cons_of_mem _ List.mem_cons_self)) hxb hdemS2 (henv.extend ext1) evB
      obtain ⟨h2Eq, hsr, rfl⟩ := eval_shr56_w fc ww ps
        (hdemS3.needShr56 (by rw [hs3])) (hdemS3.needPow56 (by rw [hs3])) (hdemS3.needDivMod56 (by rw [hs3]))
        (hdemS3.needMul56 (by rw [hs3])) (hdemS3.needCheckU56 (by rw [hs3])) (hdemS3.needCheckU24 (by rw [hs3]))
        (hdemS3.needSubBorrow56 (by rw [hs3])) hna hnb cal.toEvalFn
      subst h2Eq
      have hshrEq : (if na.log2 < nb then 0 else na / 2 ^ nb) = Nat.shiftRight na nb := by
        change _ = na >>> nb
        rw [Nat.shiftRight_eq_div_pow]
        split
        · next hlt =>
          rcases Nat.eq_zero_or_pos na with rfl | hpos
          · simp
          · exact (Nat.div_eq_of_lt ((Nat.log2_lt (Nat.ne_of_gt hpos)).mp hlt)).symm
        · rfl
      exact ⟨.lit (.nat (Nat.shiftRight na nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hshrEq],
        .nat (Nat.lt_min.mpr ⟨hsr, hsr⟩), ext1.trans ext2⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | natBeq =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      by_cases hw64 : (TypedLower.argIsW64Var (bvmToTvmPub vm) a || TypedLower.argIsW64Var (bvmToTvmPub vm) b) = true
      · simp only [hw64, ↓reduceIte] at hprim
        obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
        obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
        obtain ⟨_, s3, h3, hwrap⟩ := tBind_step_inv hprim
        have hs3 := tMark_inv h3 (fun _ _ => rfl)
        obtain ⟨hleW, w0, hm0, evC0⟩ := wrapBool_base_inv_w hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev
        have hdemS3 : DemandLe s3.demand lp.demand := hleW.trans hdem
        have hdemS2 : DemandLe s2.demand lp.demand :=
          (by rw [hs3]; exact ⟨id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, fun _ => rfl, id, id, id, id⟩ :
            DemandLe s2.demand s3.demand).trans hdemS3
        have hdemS1 : DemandLe s1.demand lp.demand := (TypedBackward.tArgE_spec hxb).1.demand.trans hdemS2
        have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps (hdemS3.needU64Bitwise (by rw [hs3]))
        have hCond : ∀ w1 hm, EvalExprN world dDepth [] locals (qualifyExprF F (callE "UInt64::eq" [xa, xb])) h w1 hm →
            ∃ na nb, a.eval ρ = some (.lit (.nat na)) ∧ b.eval ρ = some (.lit (.nat nb)) ∧
              w1 = .field (if (na == nb) then (1 : F) else 0) ∧ Heap.Extends h hm := by
          intro w1 hm evC
          simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "UInt64::eq" = "UInt64::eq" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
          obtain ⟨_, va, vb, h1, h2, _, evA, evB, cal⟩ := TypedBackward.evalExprN_call2_inv evC
          obtain ⟨na, haEv, hwa, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdemS1 henv evA
          obtain ⟨nb, hbEv, hwb, ext2⟩ := eval_tArgE_w64_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) hu64 hxb hdemS2 (henv.extend ext1) evB
          obtain ⟨rfl, h2Eq⟩ := (ww.u64Extra hu64).eq na nb va vb h2 w1 hm hwa hwb cal.toEvalFn
          subst h2Eq
          exact ⟨na, nb, haEv, hbEv, by by_cases heq : na = nb <;> simp [heq], ext1.trans ext2⟩
        obtain ⟨na, nb, haEv, hbEv, _, _⟩ := hCond w0 hm0 evC0
        obtain ⟨v, hbv, hbtvr, ext⟩ := eval_wrapBool_base hkeys hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev
          (b := (na == nb))
          (fun w1 h1 evC1 => by
            obtain ⟨na', nb', ha', hb', hw1, ext1⟩ := hCond w1 h1 evC1
            have hnaEq : na' = na := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (ha'.symm.trans haEv)))
            have hnbEq : nb' = nb := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (hb'.symm.trans hbEv)))
            subst hnaEq; subst hnbEq; exact ⟨hw1, ext1⟩)
          (fun v hv => BCoerceTargetOk.of_base (hTarget v (by
            simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs,
              IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hv, IxCC.Sem.Result.ofOption])))
        exact ⟨v, by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs,
            IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hbv, IxCC.Sem.Result.ofOption],
          hbtvr, ext⟩
      · simp only [hw64, Bool.false_eq_true, ↓reduceIte] at hprim
        obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
        obtain ⟨xb, s2, hxb, hwrap⟩ := tBind_step_inv hprim
        obtain ⟨hleW, w0, hm0, evC0⟩ := wrapBool_base_inv_w hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev
        have hdemS2 : DemandLe s2.demand lp.demand := hleW.trans hdem
        have hdemS1 : DemandLe s1.demand lp.demand := (TypedBackward.tArgE_spec hxb).1.demand.trans hdemS2
        let isEqE := matchE (subE xa xb) [(.literal 0, litE 1), (.wildcard, litE 0)]
        have hCond : ∀ w1 hm, EvalExprN world dDepth [] locals (qualifyExprF F isEqE) h w1 hm →
            ∃ na nb, a.eval ρ = some (.lit (.nat na)) ∧ b.eval ρ = some (.lit (.nat nb)) ∧
              w1 = .field (if (na == nb) then (1 : F) else 0) ∧ Heap.Extends h hm := by
          intro w1 hm evM
          simp only [isEqE, matchE, subE, litE, qualifyExprF, qualifyExpr, qualifyPat,
            Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evM
          obtain ⟨vd, h1, evSub, hbr⟩ := evalExprN_match_lit_wild_inv evM
          obtain ⟨va, vb, h1a, evA, evB, hsub⟩ := evalExprN_binary_inv evSub
          obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_natLimit_w fc ww ps
            (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdemS1 henv evA
          obtain ⟨nb, hbEv, hnb, rfl, ext2⟩ := eval_tArgE_natLimit_w fc ww ps
            (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hxb hdemS2 (henv.extend ext1) evB
          simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
          rcases hbr with ⟨h0F, ev1⟩ | ⟨hne0F, ev0⟩
          · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
            have hnab : na = nb := (fc.toFieldCompatible.sub_eq_zero_iff
              (Nat.lt_trans hna (by unfold natLimit; omega)) (Nat.lt_trans hnb (by unfold natLimit; omega))).mp
              (by simpa using Aiur.Value.field.inj h0F)
            subst hnab; exact ⟨na, na, haEv, hbEv, by simp, ext1.trans ext2⟩
          · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
            have hne : na ≠ nb := fun heq => hne0F (by simp [heq])
            exact ⟨na, nb, haEv, hbEv, by simp [hne], ext1.trans ext2⟩
        obtain ⟨na, nb, haEv, hbEv, _, _⟩ := hCond w0 hm0 evC0
        obtain ⟨v, hbv, hbtvr, ext⟩ := eval_wrapBool_base hkeys hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev
          (b := (na == nb))
          (fun w1 h1 evC1 => by
            obtain ⟨na', nb', ha', hb', hw1, ext1⟩ := hCond w1 h1 evC1
            have hnaEq : na' = na := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (ha'.symm.trans haEv)))
            have hnbEq : nb' = nb := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (hb'.symm.trans hbEv)))
            subst hnaEq; subst hnbEq; exact ⟨hw1, ext1⟩)
          (fun v hv => BCoerceTargetOk.of_base (hTarget v (by
            simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs,
              IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hv, IxCC.Sem.Result.ofOption])))
        exact ⟨v, by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs,
            IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hbv, IxCC.Sem.Result.ofOption],
          hbtvr, ext⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | natBle =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      by_cases hw64 : (TypedLower.argIsW64Var (bvmToTvmPub vm) a || TypedLower.argIsW64Var (bvmToTvmPub vm) b) = true
      · simp only [hw64, ↓reduceIte] at hprim
        obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
        obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
        obtain ⟨_, s3, h3, hwrap⟩ := tBind_step_inv hprim
        have hs3 := tMark_inv h3 (fun _ _ => rfl)
        obtain ⟨hleW, w0, hm0, evC0⟩ := wrapBool_base_inv_w hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev
        have hdemS3 : DemandLe s3.demand lp.demand := hleW.trans hdem
        have hdemS2 : DemandLe s2.demand lp.demand :=
          (by rw [hs3]; exact ⟨id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, fun _ => rfl, id, id, id, id⟩ :
            DemandLe s2.demand s3.demand).trans hdemS3
        have hdemS1 : DemandLe s1.demand lp.demand := (TypedBackward.tArgE_spec hxb).1.demand.trans hdemS2
        have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps (hdemS3.needU64Bitwise (by rw [hs3]))
        let condE := subE (litE 1) (.project (callE "UInt64::sub_with_borrow" [xb, xa]) 1)
        have hCond : ∀ w1 hm, EvalExprN world dDepth [] locals (qualifyExprF F condE) h w1 hm →
            ∃ na nb, a.eval ρ = some (.lit (.nat na)) ∧ b.eval ρ = some (.lit (.nat nb)) ∧
              w1 = .field (if decide (na ≤ nb) then (1 : F) else 0) ∧ Heap.Extends h hm := by
          intro w1 hm evS
          simp only [condE, subE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evS
          obtain ⟨v1, vlt, h1, ev1, evP, hsub⟩ := evalExprN_binary_inv evS
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
          obtain ⟨vs, evC, hget⟩ := evalExprN_project_raw_w evP
          simp only [callE, qualifyExpr,
            show qualifyName "UInt64::sub_with_borrow" = "UInt64::sub_with_borrow" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
          obtain ⟨_, vb, va, h1b, h2, _, evB, evA, cal⟩ := TypedBackward.evalExprN_call2_inv evC
          obtain ⟨nb, hbEv, hwb, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) hu64 hxb hdemS2 henv evB
          obtain ⟨na, haEv, hwa, ext2⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdemS1 (henv.extend ext1) evA
          obtain ⟨wd, _, hvsEq, h2Eq⟩ := (ww.lw.u64 hu64).sub_with_borrow nb na vb va h2 _ hm hwb hwa cal.toEvalFn
          subst h2Eq
          have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
          refine ⟨na, nb, haEv, hbEv, ?_, ext1.trans ext2⟩
          by_cases hle : na ≤ nb
          · have hnl : ¬ nb < na := by omega
            simp [hle, hnl]
          · have hlt : nb < na := by omega
            simp [hle, hlt]
        obtain ⟨na, nb, haEv, hbEv, _, _⟩ := hCond w0 hm0 evC0
        obtain ⟨v, hbv, hbtvr, ext⟩ := eval_wrapBool_base hkeys hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev
          (b := decide (na ≤ nb))
          (fun w1 h1 evC1 => by
            obtain ⟨na', nb', ha', hb', hw1, ext1⟩ := hCond w1 h1 evC1
            have hnaEq : na' = na := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (ha'.symm.trans haEv)))
            have hnbEq : nb' = nb := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (hb'.symm.trans hbEv)))
            subst hnaEq; subst hnbEq; exact ⟨hw1, ext1⟩)
          (fun v hv => BCoerceTargetOk.of_base (hTarget v (by
            simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs,
              IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hv, IxCC.Sem.Result.ofOption])))
        exact ⟨v, by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs,
            IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hbv, IxCC.Sem.Result.ofOption],
          hbtvr, ext⟩
      · simp only [hw64, Bool.false_eq_true, ↓reduceIte] at hprim
        cases hsb : TypedLower.smallLitNat? 3 b with
        | some k =>
          simp only [hsb] at hprim
          obtain ⟨rfl, hk3⟩ := hSmallLit hsb
          obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
          obtain ⟨xa, s2, hcoA, hprim⟩ := tBind_step_inv hprim
          obtain ⟨⟨ttE, ffE⟩, s3, hbp, hprim⟩ := tBind_step_inv hprim
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hprim)
          have hdemS2 : DemandLe s2.demand lp.demand := (boolPairExpr_demandLe_w hbp).trans hdem
          have hExtractX : ∃ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F xa) h w0 hm := by
            unfold TypedLower.constCmpExpr at ev
            have hne : (k + 1 == 0) = false := by simp
            simp only [hne, Bool.false_eq_true, ↓reduceIte, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
            obtain ⟨w0, hm, _, _, evX, _, _⟩ := evalExprN_match_inv ev; exact ⟨w0, hm, evX⟩
          obtain ⟨w0, hm0, evX0⟩ := hExtractX
          obtain ⟨na, haEv, _, hna, _, _⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
            (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS2 henv evX0
          obtain ⟨hm, ext1, evRes⟩ := eval_constCmpExpr_inv_w fc hna (by unfold natLimit; omega) ev
            (fun w1 h1 ev1 => by
              obtain ⟨na', ha', _, _, rfl, ex⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
                (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS2 henv ev1
              have hEq : na' = na := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (ha'.symm.trans haEv)))
              subst hEq; exact ⟨rfl, ex⟩)
          have hiff : (na < k + 1) ↔ (na ≤ k) := Nat.lt_succ_iff
          have evRes' : EvalExprN world dDepth [] locals (qualifyExprF F (if decide (na ≤ k) then ttE else ffE)) hm r h' := by
            by_cases hle : na ≤ k
            · have hlt : na < k + 1 := hiff.mpr hle; simpa [hle, hlt] using evRes
            · have hnlt : ¬ na < k + 1 := fun h => hle (hiff.mp h); simpa [hle, hnlt] using evRes
          have hkEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
          obtain ⟨v, hbv, hbtvr, ext2⟩ := eval_boolPairExpr_w hkeys hbp evRes'
            (fun v hv => BCoerceTargetOk.of_base (hTarget v (by
              simp [Fir.evalRhs, Fir.evalArgs, haEv, hkEv, Fir.primResult, Fir.natArgs,
                IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hv, IxCC.Sem.Result.ofOption])))
          exact ⟨v, by simp [Fir.evalRhs, Fir.evalArgs, haEv, hkEv, Fir.primResult, Fir.natArgs,
              IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hbv, IxCC.Sem.Result.ofOption],
            hbtvr, ext1.trans ext2⟩
        | none =>
          simp only [hsb] at hprim
          cases hsa : TypedLower.smallLitNat? 3 a with
          | some k =>
            simp only [hsa] at hprim
            obtain ⟨rfl, hk3⟩ := hSmallLit hsa
            obtain ⟨⟨eb, rb⟩, s1, hrawB, hprim⟩ := tBind_step_inv hprim
            obtain ⟨xb, s2, hcoB, hprim⟩ := tBind_step_inv hprim
            obtain ⟨⟨ttE, ffE⟩, s3, hbp, hprim⟩ := tBind_step_inv hprim
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hprim)
            have hdemS2 : DemandLe s2.demand lp.demand := (boolPairExpr_demandLe_w hbp).trans hdem
            have hExtractX : ∃ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F xb) h w0 hm := by
              unfold TypedLower.constCmpExpr at ev
              by_cases hk0 : (k == 0) = true
              · simp only [hk0, ↓reduceIte, seqE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev
                obtain ⟨w0, hm, evX, _⟩ := evalExprN_let_wildcard_inv ev; exact ⟨w0, hm, evX⟩
              · simp only [hk0, Bool.false_eq_true, ↓reduceIte, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
                obtain ⟨w0, hm, _, _, evX, _, _⟩ := evalExprN_match_inv ev; exact ⟨w0, hm, evX⟩
            obtain ⟨w0, hm0, evX0⟩ := hExtractX
            obtain ⟨nb, hbEv, _, hnb, _, _⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
              (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hrawB hcoB hdemS2 henv evX0
            obtain ⟨hm, ext1, evRes⟩ := eval_constCmpExpr_inv_w fc hnb (by unfold natLimit; omega) ev
              (fun w1 h1 ev1 => by
                obtain ⟨nb', hb', _, _, rfl, ex⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
                  (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hrawB hcoB hdemS2 henv ev1
                have hEq : nb' = nb := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (hb'.symm.trans hbEv)))
                subst hEq; exact ⟨rfl, ex⟩)
            have evRes' : EvalExprN world dDepth [] locals (qualifyExprF F (if decide (k ≤ nb) then ttE else ffE)) hm r h' := by
              by_cases hlt : nb < k
              · have hle : ¬ k ≤ nb := by omega
                simpa [hlt, hle] using evRes
              · have hle : k ≤ nb := by omega
                simpa [hlt, hle] using evRes
            have hkEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
            obtain ⟨v, hbv, hbtvr, ext2⟩ := eval_boolPairExpr_w hkeys hbp evRes'
              (fun v hv => BCoerceTargetOk.of_base (hTarget v (by
                simp [Fir.evalRhs, Fir.evalArgs, hkEv, hbEv, Fir.primResult, Fir.natArgs,
                  IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hv, IxCC.Sem.Result.ofOption])))
            exact ⟨v, by simp [Fir.evalRhs, Fir.evalArgs, hkEv, hbEv, Fir.primResult, Fir.natArgs,
                IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hbv, IxCC.Sem.Result.ofOption],
              hbtvr, ext1.trans ext2⟩
          | none =>
            simp only [hsa] at hprim
            obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
            obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := tBind_step_inv hprim
            obtain ⟨xa, s3, hcoA, hprim⟩ := tBind_step_inv hprim
            obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv hprim
            obtain ⟨_, s5, h5, hwrap⟩ := tBind_step_inv hprim
            have hs5 := tMark_inv h5 (fun _ _ => rfl)
            obtain ⟨hleW, w0, hm0, evC0⟩ := wrapBool_base_inv_w hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev
            have hdemS5 : DemandLe s5.demand lp.demand := hleW.trans hdem
            have hdemS4 : DemandLe s4.demand lp.demand :=
              (by rw [hs5]; exact ⟨id, id, id, id, id, fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ :
                DemandLe s4.demand s5.demand).trans hdemS5
            have hdemS3 : DemandLe s3.demand lp.demand := (TypedBackward.coerceE_spec hcoB).1.demand.trans hdemS4
            have hsb56 : lp.demand.needSubBorrow56 = true := hdemS5.needSubBorrow56 (by rw [hs5])
            let geE := Aiur.Generic.Expr.project (callE (TypedLower.subBorrowFnName ra rb) [xb, xa]) 1
            have hCond : ∀ w1 hm, EvalExprN world dDepth [] locals (qualifyExprF F geE) h w1 hm →
                ∃ na nb, a.eval ρ = some (.lit (.nat na)) ∧ b.eval ρ = some (.lit (.nat nb)) ∧
                  w1 = .field (if decide (na ≤ nb) then (1 : F) else 0) ∧ Heap.Extends h hm := by
              intro w1 hm evP
              obtain ⟨vs, evC, hget⟩ := evalExprN_project_w evP
              simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
              obtain ⟨_, vb, va, h1, h2, _, evB, evA, cal⟩ := TypedBackward.evalExprN_call2_inv evC
              obtain ⟨nb, hbEv, hfbB, hnb, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
                (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hrawB hcoB hdemS4 henv evB
              obtain ⟨na, haEv, hfbA, hna, rfl, ext2⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
                (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS3 (henv.extend ext1) evA
              rw [hSubBorrowComm ra rb] at cal
              obtain ⟨h2Eq, hvsEq⟩ := eval_subBorrowFnName_w fc ww ps hsb56 hfbB hfbA hnb hna cal.toEvalFn; subst h2Eq
              have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
              exact ⟨na, nb, haEv, hbEv, by by_cases hle : na ≤ nb <;> simp [hle], ext1.trans ext2⟩
            obtain ⟨na, nb, haEv, hbEv, _, _⟩ := hCond w0 hm0 evC0
            obtain ⟨v, hbv, hbtvr, ext⟩ := eval_wrapBool_base hkeys hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev
              (b := decide (na ≤ nb))
              (fun w1 h1 evC1 => by
                obtain ⟨na', nb', ha', hb', hw1, ext1⟩ := hCond w1 h1 evC1
                have hnaEq : na' = na := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (ha'.symm.trans haEv)))
                have hnbEq : nb' = nb := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (hb'.symm.trans hbEv)))
                subst hnaEq; subst hnbEq; exact ⟨hw1, ext1⟩)
              (fun v hv => BCoerceTargetOk.of_base (hTarget v (by
                simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs,
                  IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hv, IxCC.Sem.Result.ofOption])))
            exact ⟨v, by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs,
                IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hbv, IxCC.Sem.Result.ofOption],
              hbtvr, ext⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | natBlt =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      by_cases hw64 : (TypedLower.argIsW64Var (bvmToTvmPub vm) a || TypedLower.argIsW64Var (bvmToTvmPub vm) b) = true
      · simp only [hw64, ↓reduceIte] at hprim
        obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
        obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
        obtain ⟨_, s3, h3, hwrap⟩ := tBind_step_inv hprim
        have hs3 := tMark_inv h3 (fun _ _ => rfl)
        obtain ⟨hleW, w0, hm0, evC0⟩ := wrapBool_base_inv_w hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev
        have hdemS3 : DemandLe s3.demand lp.demand := hleW.trans hdem
        have hdemS2 : DemandLe s2.demand lp.demand :=
          (by rw [hs3]; exact ⟨id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, fun _ => rfl, id, id, id, id⟩ :
            DemandLe s2.demand s3.demand).trans hdemS3
        have hdemS1 : DemandLe s1.demand lp.demand := (TypedBackward.tArgE_spec hxb).1.demand.trans hdemS2
        have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps (hdemS3.needU64Bitwise (by rw [hs3]))
        let ltE := Aiur.Generic.Expr.project (callE "UInt64::sub_with_borrow" [xa, xb]) 1
        have hCond : ∀ w1 hm, EvalExprN world dDepth [] locals (qualifyExprF F ltE) h w1 hm →
            ∃ na nb, a.eval ρ = some (.lit (.nat na)) ∧ b.eval ρ = some (.lit (.nat nb)) ∧
              w1 = .field (if decide (na < nb) then (1 : F) else 0) ∧ Heap.Extends h hm := by
          intro w1 hm evP
          obtain ⟨vs, evC, hget⟩ := evalExprN_project_w evP
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "UInt64::sub_with_borrow" = "UInt64::sub_with_borrow" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
          obtain ⟨_, va, vb, h1, h2, _, evA, evB, cal⟩ := TypedBackward.evalExprN_call2_inv evC
          obtain ⟨na, haEv, hwa, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdemS1 henv evA
          obtain ⟨nb, hbEv, hwb, ext2⟩ := eval_tArgE_w64_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) hu64 hxb hdemS2 (henv.extend ext1) evB
          obtain ⟨wd, _, hvsEq, h2Eq⟩ := (ww.lw.u64 hu64).sub_with_borrow na nb va vb h2 _ hm hwa hwb cal.toEvalFn
          subst h2Eq
          have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          exact ⟨na, nb, haEv, hbEv, by by_cases hlt : na < nb <;> simp [hlt], ext1.trans ext2⟩
        obtain ⟨na, nb, haEv, hbEv, _, _⟩ := hCond w0 hm0 evC0
        obtain ⟨v, hbv, hbtvr, ext⟩ := eval_wrapBool_base hkeys hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev
          (b := decide (na < nb))
          (fun w1 h1 evC1 => by
            obtain ⟨na', nb', ha', hb', hw1, ext1⟩ := hCond w1 h1 evC1
            have hnaEq : na' = na := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (ha'.symm.trans haEv)))
            have hnbEq : nb' = nb := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (hb'.symm.trans hbEv)))
            subst hnaEq; subst hnbEq; exact ⟨hw1, ext1⟩)
          (fun v hv => BCoerceTargetOk.of_base (hTarget v (by
            simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs,
              IxCC.Lam.Prim.sem, hv, IxCC.Sem.Result.ofOption])))
        exact ⟨v, by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs,
            IxCC.Lam.Prim.sem, hbv, IxCC.Sem.Result.ofOption],
          hbtvr, ext⟩
      · simp only [hw64, Bool.false_eq_true, ↓reduceIte] at hprim
        cases hsb : TypedLower.smallLitNat? 4 b with
        | some k =>
          simp only [hsb] at hprim
          obtain ⟨rfl, hk4⟩ := hSmallLit hsb
          obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
          obtain ⟨xa, s2, hcoA, hprim⟩ := tBind_step_inv hprim
          obtain ⟨⟨ttE, ffE⟩, s3, hbp, hprim⟩ := tBind_step_inv hprim
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hprim)
          have hdemS2 : DemandLe s2.demand lp.demand := (boolPairExpr_demandLe_w hbp).trans hdem
          have hExtractX : ∃ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F xa) h w0 hm := by
            unfold TypedLower.constCmpExpr at ev
            by_cases hk0 : (k == 0) = true
            · simp only [hk0, ↓reduceIte, seqE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev
              obtain ⟨w0, hm, evX, _⟩ := evalExprN_let_wildcard_inv ev; exact ⟨w0, hm, evX⟩
            · simp only [hk0, Bool.false_eq_true, ↓reduceIte, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
              obtain ⟨w0, hm, _, _, evX, _, _⟩ := evalExprN_match_inv ev; exact ⟨w0, hm, evX⟩
          obtain ⟨w0, hm0, evX0⟩ := hExtractX
          obtain ⟨na, haEv, _, hna, _, _⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
            (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS2 henv evX0
          obtain ⟨hm, ext1, evRes⟩ := eval_constCmpExpr_inv_w fc hna (by unfold natLimit; omega) ev
            (fun w1 h1 ev1 => by
              obtain ⟨na', ha', _, _, rfl, ex⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
                (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS2 henv ev1
              have hEq : na' = na := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (ha'.symm.trans haEv)))
              subst hEq; exact ⟨rfl, ex⟩)
          have evRes' : EvalExprN world dDepth [] locals (qualifyExprF F (if decide (na < k) then ttE else ffE)) hm r h' := by
            by_cases hlt : na < k <;> simpa [hlt] using evRes
          have hkEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
          obtain ⟨v, hbv, hbtvr, ext2⟩ := eval_boolPairExpr_w hkeys hbp evRes'
            (fun v hv => BCoerceTargetOk.of_base (hTarget v (by
              simp [Fir.evalRhs, Fir.evalArgs, haEv, hkEv, Fir.primResult, Fir.natArgs,
                IxCC.Lam.Prim.sem, hv, IxCC.Sem.Result.ofOption])))
          exact ⟨v, by simp [Fir.evalRhs, Fir.evalArgs, haEv, hkEv, Fir.primResult, Fir.natArgs,
              IxCC.Lam.Prim.sem, hbv, IxCC.Sem.Result.ofOption],
            hbtvr, ext1.trans ext2⟩
        | none =>
          simp only [hsb] at hprim
          cases hsa : TypedLower.smallLitNat? 3 a with
          | some k =>
            simp only [hsa] at hprim
            obtain ⟨rfl, hk3⟩ := hSmallLit hsa
            obtain ⟨⟨eb, rb⟩, s1, hrawB, hprim⟩ := tBind_step_inv hprim
            obtain ⟨xb, s2, hcoB, hprim⟩ := tBind_step_inv hprim
            obtain ⟨⟨ttE, ffE⟩, s3, hbp, hprim⟩ := tBind_step_inv hprim
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hprim)
            have hdemS2 : DemandLe s2.demand lp.demand := (boolPairExpr_demandLe_w hbp).trans hdem
            have hExtractX : ∃ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F xb) h w0 hm := by
              unfold TypedLower.constCmpExpr at ev
              have hne : (k + 1 == 0) = false := by simp
              simp only [hne, Bool.false_eq_true, ↓reduceIte, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
              obtain ⟨w0, hm, _, _, evX, _, _⟩ := evalExprN_match_inv ev; exact ⟨w0, hm, evX⟩
            obtain ⟨w0, hm0, evX0⟩ := hExtractX
            obtain ⟨nb, hbEv, _, hnb, _, _⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
              (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hrawB hcoB hdemS2 henv evX0
            obtain ⟨hm, ext1, evRes⟩ := eval_constCmpExpr_inv_w fc hnb (by unfold natLimit; omega) ev
              (fun w1 h1 ev1 => by
                obtain ⟨nb', hb', _, _, rfl, ex⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
                  (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hrawB hcoB hdemS2 henv ev1
                have hEq : nb' = nb := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (hb'.symm.trans hbEv)))
                subst hEq; exact ⟨rfl, ex⟩)
            have evRes' : EvalExprN world dDepth [] locals (qualifyExprF F (if decide (k < nb) then ttE else ffE)) hm r h' := by
              by_cases hlt : nb < k + 1
              · have hnk : ¬ k < nb := by omega
                simpa [hlt, hnk] using evRes
              · have hk : k < nb := by omega
                simpa [hlt, hk] using evRes
            have hkEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
            obtain ⟨v, hbv, hbtvr, ext2⟩ := eval_boolPairExpr_w hkeys hbp evRes'
              (fun v hv => BCoerceTargetOk.of_base (hTarget v (by
                simp [Fir.evalRhs, Fir.evalArgs, hkEv, hbEv, Fir.primResult, Fir.natArgs,
                  IxCC.Lam.Prim.sem, hv, IxCC.Sem.Result.ofOption])))
            exact ⟨v, by simp [Fir.evalRhs, Fir.evalArgs, hkEv, hbEv, Fir.primResult, Fir.natArgs,
                IxCC.Lam.Prim.sem, hbv, IxCC.Sem.Result.ofOption],
              hbtvr, ext1.trans ext2⟩
          | none =>
            simp only [hsa] at hprim
            obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
            obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := tBind_step_inv hprim
            obtain ⟨xa, s3, hcoA, hprim⟩ := tBind_step_inv hprim
            obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv hprim
            obtain ⟨_, s5, h5, hwrap⟩ := tBind_step_inv hprim
            have hs5 := tMark_inv h5 (fun _ _ => rfl)
            obtain ⟨hleW, w0, hm0, evC0⟩ := wrapBool_base_inv_w hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev
            have hdemS5 : DemandLe s5.demand lp.demand := hleW.trans hdem
            have hdemS4 : DemandLe s4.demand lp.demand :=
              (by rw [hs5]; exact ⟨id, id, id, id, id, fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ :
                DemandLe s4.demand s5.demand).trans hdemS5
            have hdemS3 : DemandLe s3.demand lp.demand := (TypedBackward.coerceE_spec hcoB).1.demand.trans hdemS4
            have hsb56 : lp.demand.needSubBorrow56 = true := hdemS5.needSubBorrow56 (by rw [hs5])
            let condE := subE (litE 1) (.project (callE (TypedLower.subBorrowFnName ra rb) [xa, xb]) 1)
            have hCond : ∀ w1 hm, EvalExprN world dDepth [] locals (qualifyExprF F condE) h w1 hm →
                ∃ na nb, a.eval ρ = some (.lit (.nat na)) ∧ b.eval ρ = some (.lit (.nat nb)) ∧
                  w1 = .field (if decide (na < nb) then (1 : F) else 0) ∧ Heap.Extends h hm := by
              intro w1 hm evS
              simp only [condE, subE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evS
              obtain ⟨v1, vge, h1, ev1, evP, hsub⟩ := evalExprN_binary_inv evS
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
              obtain ⟨vs, evC, hget⟩ := evalExprN_project_raw_w evP
              simp only [callE, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
              obtain ⟨_, va, vb, h1a, h2, _, evA, evB, cal⟩ := TypedBackward.evalExprN_call2_inv evC
              obtain ⟨na, haEv, hfbA, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
                (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS3 henv evA
              obtain ⟨nb, hbEv, hfbB, hnb, rfl, ext2⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
                (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hrawB hcoB hdemS4 (henv.extend ext1) evB
              obtain ⟨h2Eq, hvsEq⟩ := eval_subBorrowFnName_w fc ww ps hsb56 hfbA hfbB hna hnb cal.toEvalFn; subst h2Eq
              have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
              simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
              refine ⟨na, nb, haEv, hbEv, ?_, ext1.trans ext2⟩
              by_cases hlt : na < nb
              · have hnge : ¬ nb ≤ na := by omega
                simp [hlt, hnge]
              · have hge : nb ≤ na := by omega
                simp [hlt, hge]
            obtain ⟨na, nb, haEv, hbEv, _, _⟩ := hCond w0 hm0 evC0
            obtain ⟨v, hbv, hbtvr, ext⟩ := eval_wrapBool_base hkeys hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev
              (b := decide (na < nb))
              (fun w1 h1 evC1 => by
                obtain ⟨na', nb', ha', hb', hw1, ext1⟩ := hCond w1 h1 evC1
                have hnaEq : na' = na := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (ha'.symm.trans haEv)))
                have hnbEq : nb' = nb := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (hb'.symm.trans hbEv)))
                subst hnaEq; subst hnbEq; exact ⟨hw1, ext1⟩)
              (fun v hv => BCoerceTargetOk.of_base (hTarget v (by
                simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs,
                  IxCC.Lam.Prim.sem, hv, IxCC.Sem.Result.ofOption])))
            exact ⟨v, by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs,
                IxCC.Lam.Prim.sem, hbv, IxCC.Sem.Result.ofOption],
              hbtvr, ext⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | natLand | natLor | natXor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
      obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xa, s3, hcoA, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s5, h5, hprim⟩ := tBind_step_inv hprim
      have hs5 := tMark_inv h5 (fun _ _ => rfl)
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      by_cases hu8 : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256) = true
      · simp only [hu8, ↓reduceIte] at hprim
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8
        have hdemS5 : DemandLe s5.demand lp.demand := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        have hdemS4 : DemandLe s4.demand lp.demand :=
          (by rw [hs5]; exact ⟨id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, fun _ => rfl, id, id, id, id⟩ :
            DemandLe s4.demand s5.demand).trans hdemS5
        have hdemS3 : DemandLe s3.demand lp.demand := (TypedBackward.coerceE_spec hcoB).1.demand.trans hdemS4
        have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps (hdemS5.needU64Bitwise (by rw [hs5]))
        refine eval_coerceE_base_word fc ww ps hNS hu32Co hprim hdem ev (fun w0 hm _ evB => ?_) hTarget
        -- Extract `na, nb` first from `evB`
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evB
        obtain ⟨_, vbit, h2, _, evBit, calToF⟩ := evalExprN_call1_inv evB
        obtain ⟨_, va, vb, h1, h2', _, evA, evB', calBit⟩ := TypedBackward.evalExprN_call2_inv evBit
        obtain ⟨na, haEv, hfbA, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
          (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS3 henv evA
        obtain ⟨nb, hbEv, hfbB, hnb, rfl, ext2⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
          (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hrawB hcoB hdemS4 (henv.extend ext1) evB'
        have hna256 : na < 256 := Nat.lt_of_lt_of_le (hfbA hu8.1.1.1) hu8.1.2
        have hnb256 : nb < 256 := Nat.lt_of_lt_of_le (hfbB hu8.1.1.2) hu8.2
        obtain ⟨rfl, htfEq⟩ := (ww.u32Lib (Or.inr hu64)).u8_to_field _ _ w0 hm calToF.toEvalFn; subst htfEq
        first
        | (have hq : qualifyName "UInt8::raw_and" = "UInt8::raw_and" := rfl
           rw [hq] at calBit
           obtain ⟨rfl, hEq⟩ := (ww.u32Lib (Or.inr hu64)).u8_raw_and na nb _ _ _ hna256 hnb256 calBit.toEvalFn; subst hEq
           have hlt : na &&& nb < min 256 natLimit := by have := Nat.and_lt_two_pow na (n := 8) hnb256; unfold natLimit; omega
           exact ⟨.lit (.nat (na &&& nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
             .nat hlt, ext1.trans ext2⟩)
        | (have hq : qualifyName "UInt8::raw_or" = "UInt8::raw_or" := rfl
           rw [hq] at calBit
           obtain ⟨rfl, hEq⟩ := (ww.u32Lib (Or.inr hu64)).u8_raw_or na nb _ _ _ hna256 hnb256 calBit.toEvalFn; subst hEq
           have hlt : na ||| nb < min 256 natLimit := by have := Nat.or_lt_two_pow (n := 8) hna256 hnb256; unfold natLimit; omega
           exact ⟨.lit (.nat (na ||| nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
             .nat hlt, ext1.trans ext2⟩)
        | (have hq : qualifyName "UInt8::raw_xor" = "UInt8::raw_xor" := rfl
           rw [hq] at calBit
           obtain ⟨rfl, hEq⟩ := (ww.u32Lib (Or.inr hu64)).u8_raw_xor na nb _ _ _ hna256 hnb256 calBit.toEvalFn; subst hEq
           have hlt : na ^^^ nb < min 256 natLimit := by have := Nat.xor_lt_two_pow (n := 8) hna256 hnb256; unfold natLimit; omega
           exact ⟨.lit (.nat (na ^^^ nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
             .nat hlt, ext1.trans ext2⟩)
      · simp only [hu8, Bool.false_eq_true, ↓reduceIte] at hprim
        have hdemS5 : DemandLe s5.demand lp.demand := (TypedBackward.coerceE_spec hprim).1.demand.trans hdem
        have hdemS4 : DemandLe s4.demand lp.demand :=
          (by rw [hs5]; exact ⟨id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, fun _ => rfl, id, id, id, id⟩ :
            DemandLe s4.demand s5.demand).trans hdemS5
        have hdemS3 : DemandLe s3.demand lp.demand := (TypedBackward.coerceE_spec hcoB).1.demand.trans hdemS4
        have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps (hdemS5.needU64Bitwise (by rw [hs5]))
        refine eval_coerceE_base_word fc ww ps hNS hu32Co hprim hdem ev (fun w0 hm _ evB => ?_) hTarget
        simp only [callE, wordE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt64::to_field" = "UInt64::to_field" from rfl,
          show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evB
        obtain ⟨_, vbit, h2, _, evBit, calToF⟩ := evalExprN_call1_inv evB
        obtain ⟨_, wa, wb, h1, h2', _, evWa, evWb, calBit⟩ := TypedBackward.evalExprN_call2_inv evBit
        obtain ⟨_, va, h1a, _, evA, calFa⟩ := evalExprN_call1_inv evWa
        obtain ⟨_, vb, h2b, _, evB', calFb⟩ := evalExprN_call1_inv evWb
        obtain ⟨na, haEv, _, hna, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
          (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hrawA hcoA hdemS3 henv evA
        obtain ⟨ma, hmaLim, hfaEq, hwa, h1Eq⟩ := (ww.lw.u64 hu64).from_field _ h1a wa h1 calFa.toEvalFn
        subst h1Eq
        have hnaEq : na = ma := fc.toFieldCompatible.natCast_inj56 hna hmaLim (Aiur.Value.field.inj hfaEq); subst hnaEq
        obtain ⟨nb, hbEv, _, hnb, rfl, ext2⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
          (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hrawB hcoB hdemS4 (henv.extend ext1) evB'
        obtain ⟨mb, hmbLim, hfbEq, hwb, h2Eq⟩ := (ww.lw.u64 hu64).from_field _ h2b wb h2' calFb.toEvalFn
        subst h2Eq
        have hnbEq : nb = mb := fc.toFieldCompatible.natCast_inj56 hnb hmbLim (Aiur.Value.field.inj hfbEq); subst hnbEq
        first
        | (have hq : qualifyName "UInt64::and" = "UInt64::and" := rfl
           rw [hq] at calBit
           obtain ⟨hwRes, hEq⟩ := (ww.lw.u64 hu64).and na nb wa wb _ _ _ hwa hwb calBit.toEvalFn; subst hEq
           obtain ⟨hlim, rfl, hEq2⟩ := (ww.lw.u64 hu64).to_field _ vbit _ w0 hm hwRes calToF.toEvalFn; subst hEq2
           exact ⟨.lit (.nat (na &&& nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
             .nat (Nat.lt_min.mpr ⟨hlim, hlim⟩), ext1.trans ext2⟩)
        | (have hq : qualifyName "UInt64::or" = "UInt64::or" := rfl
           rw [hq] at calBit
           obtain ⟨hwRes, hEq⟩ := (ww.lw.u64 hu64).or na nb wa wb _ _ _ hwa hwb calBit.toEvalFn; subst hEq
           obtain ⟨hlim, rfl, hEq2⟩ := (ww.lw.u64 hu64).to_field _ vbit _ w0 hm hwRes calToF.toEvalFn; subst hEq2
           exact ⟨.lit (.nat (na ||| nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
             .nat (Nat.lt_min.mpr ⟨hlim, hlim⟩), ext1.trans ext2⟩)
        | (have hq : qualifyName "UInt64::xor" = "UInt64::xor" := rfl
           rw [hq] at calBit
           obtain ⟨hwRes, hEq⟩ := (ww.lw.u64 hu64).xor na nb wa wb _ _ _ hwa hwb calBit.toEvalFn; subst hEq
           obtain ⟨hlim, rfl, hEq2⟩ := (ww.lw.u64 hu64).to_field _ vbit _ w0 hm hwRes calToF.toEvalFn; subst hEq2
           exact ⟨.lit (.nat (na ^^^ nb)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2],
             .nat (Nat.lt_min.mpr ⟨hlim, hlim⟩), ext1.trans ext2⟩)
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))

/-! ### Complete 62-Op Fixed-Width Word Backward Soundness in `TypedLower.tPrimE` over `BTVR`

`BigNatLower.tPrimBigE` calls `TypedLower.tPrimE` for `.word w wop` (for every `wop` except
`.toNat`, which `tPrimBigE` handles directly, and `.decEq`/`.decLt`/`.decLe`, which `tPrimE`
rejects) with `target = wordOutRepW w wop`, so the outer `coerceE` is always identity via
`coerceE_same_w`. -/

private theorem coerceE_same_w {cx : TCx} {r : Rep} {e res : Lower.Expr} {st st' : TState}
    (h : TypedLower.coerceE cx r r e st = .ok (res, st')) : res = e ∧ st' = st := by
  unfold TypedLower.coerceE at h
  simp only [beq_self_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem evalExprN_array4_w {world : World F} {d : Nat}
    {locals : Environment F Nat} {e0 e1 e2 e3 : Aiur.Generic.Expr F}
    {h h' : Heap F} {v : SourceValue F}
    (ev : EvalExprN world d [] locals (.array [e0, e1, e2, e3]) h v h') :
    ∃ v0 v1 v2 v3 h1 h2 h3,
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 h2 ∧
      EvalExprN world d [] locals e2 h2 v2 h3 ∧
      EvalExprN world d [] locals e3 h3 v3 h' ∧
      v = .tuple [v0, v1, v2, v3] := by
  cases ev with
  | array evs =>
    cases evs with | cons ev0 evs =>
    cases evs with | cons ev1 evs =>
    cases evs with | cons ev2 evs =>
    cases evs with | cons ev3 evs =>
    cases evs with | nil =>
    exact ⟨_, _, _, _, _, _, _, ev0, ev1, ev2, ev3, rfl⟩

private def wordOutRepW (w : IxCC.Src.Width) : IxCC.Src.WordOp → Rep
  | .convert w' => wordRepOfW w'
  | _ => wordRepOfW w

private theorem eval_tArgE_w64_of_argIsW64Var_w {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F}
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hnoBig : isBigVarArgPub vm a = false)
    (hw64 : TypedLower.argIsW64Var (bvmToTvmPub vm) a = true)
    (ha : TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a .w64 st = .ok (e, st'))
    (henv : BEnvRel P cert plan fast h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ isU64Val n w ∧ Heap.Extends h h' := by
  cases a with
  | lit _ | erased => simp [TypedLower.argIsW64Var] at hw64
  | var x =>
    unfold TypedLower.argIsW64Var at hw64
    cases hl : (bvmToTvmPub vm).lookup x with
    | none => simp [hl] at hw64
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl] at hw64
      have hrx : rx = .w64 := by cases rx <;> simp at hw64; rfl
      subst hrx
      unfold TypedLower.tArgE at ha
      obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := tBind_step_inv ha
      unfold TypedLower.tArgRaw at hraw
      simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hraw
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hvm := lookup_bvmToTvmPub_eq_w hnoBig hl
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨hloc, rfl⟩ := evalExprN_var_inv ev
      obtain ⟨v, hρ, hbtvr⟩ := henv.rel x nx (.base .w64) w hvm hloc
      obtain ⟨n, hwu, rfl⟩ := BTVR_w64_inv hbtvr
      exact ⟨n, hρ, hwu, Heap.Extends.refl _⟩

private theorem eval_coerceE_w64_to_w32_mod_w {cx : TCx} {world : World F}
    (lib : U32LibraryContracts world) {d : Nat} {locals : Environment F Nat}
    {e res : Lower.Expr} {st st' : TState} {h h' : Heap F} {r : SourceValue F} {n : Nat}
    (hco : TypedLower.coerceE cx .w64 .w32 e st = .ok (res, st'))
    (ev : EvalExprN world d [] locals (qualifyExprF F res) h r h')
    (he : ∀ w hm, EvalExprN world d [] locals (qualifyExprF F e) h w hm →
      isU64Val n w ∧ Heap.Extends h hm) :
    isU32Word (n % U32.base) r ∧ Heap.Extends h h' := by
  unfold TypedLower.coerceE at hco
  simp only [show (Rep.w64 == Rep.w32) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hco
  obtain ⟨_, s0, _, hco⟩ := tBind_step_inv hco
  obtain ⟨tmp, s1, _, hco⟩ := tBind_step_inv hco
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hco)
  simp only [letE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
    show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  obtain ⟨wa, h1, evA, evB⟩ := evalExprN_let_bind_inv ev
  obtain ⟨hwa, ext1⟩ := he wa h1 evA
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hwa
  obtain ⟨_, varr, h2, _, evArr, cal⟩ := evalExprN_call1_inv evB
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_w evArr
  have hIdx : ∀ {i : Nat} {vi : SourceValue F} {ha hb : Heap F},
      EvalExprN world d [] ((tmp, .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
        .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)]) :: locals)
        (.index (.var tmp) i) ha vi hb →
      ([Aiur.Value.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
        .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)])[i]? = some vi ∧ hb = ha := by
    intro i vi ha hb evI
    obtain ⟨vs, evV, hget⟩ := evalExprN_index_w evI
    obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evV
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hloc
    obtain ⟨_, hvs⟩ := hloc
    have hEq := Aiur.Value.tuple.inj hvs; subst hEq
    exact ⟨hget, rfl⟩
  obtain ⟨h0, rfl⟩ := hIdx e0; simp at h0; subst h0
  obtain ⟨h1', rfl⟩ := hIdx e1; simp at h1'; subst h1'
  obtain ⟨h2', rfl⟩ := hIdx e2; simp at h2'; subst h2'
  obtain ⟨h3', rfl⟩ := hIdx e3; simp at h3'; subst h3'
  have hloW : isU32Word (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := lib.from_bytes _ _ _ _ _ hloW cal.toEvalFn
  have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % U32.base = U32.pack b0 b1 b2 b3 := by
    unfold U64.pack U32.pack U32.base; omega
  rw [hmod]; exact ⟨hloW, ext1⟩

set_option maxHeartbeats 800000 in
private theorem eval_tPrimE_w32_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {vm : BVarMap} {wop : IxCC.Src.WordOp} {as : List Arg}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hnoToNat : wop ≠ .toNat)
    (hnoBig : ∀ a ∈ as, isBigVarArgPub vm a = false)
    (hnoObj : ∀ a ∈ as, isObjArgPub vm a = false)
    (hu32Tier : lp.tier = .u32 ∨ lp.tier = .u64)
    (hargsOk : TypedBackward.WordSupport.WordArgsOk .w32 wop ρ as)
    (hprim : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched }
      (bvmToTvmPub vm) (.word .w32 wop) as (wordOutRepW .w32 wop) st = .ok (res, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ v, Fir.evalRhs P ρ (.prim (.word .w32 wop) as) = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (.base (wordOutRepW .w32 wop)) v r ∧ Heap.Extends h h' := by
  have lib := ww.u32Lib hu32Tier
  have u32 := TypedBackward.WordSupport.u32Contracts_of_lib lib
  have hneNone : lp.tier ≠ .none := by rcases hu32Tier with h32 | h64 <;> simp [*]
  have hbc := ww.lw.byteCheck hneNone
  unfold TypedLower.tPrimE at hprim
  cases wop with
  | toNat => exact False.elim (hnoToNat rfl)
  | decEq | decLt | decLe | mulWideLo | mulWideHi
  | clz64 | divWideQ | divWideR | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    dsimp only at hprim; exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | add | sub | land | lor | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := tBind_step_inv hprim
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a hMemA n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) hu32Tier hxb hdem (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b hMemB n hn)
      first
      | (have hq : qualifyName "UInt32::add" = "UInt32::add" := rfl; rw [hq] at cal
         obtain ⟨hw, rfl⟩ := lib.add na nb wa wb h2 r h' hnaW hnbW cal.toEvalFn
         exact ⟨.lit (.nat ((na + nb) % U32.base)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
             evalRhs_word2_w (P := P) haEv hbEv rfl rfl (TypedBackward.WordSupport.isU32Word_lt hnaW) (TypedBackward.WordSupport.isU32Word_lt hnbW),
           .w32 hw, ext1.trans ext2⟩)
      | (have hq : qualifyName "UInt32::sub" = "UInt32::sub" := rfl; rw [hq] at cal
         obtain ⟨hw, rfl⟩ := lib.sub na nb wa wb h2 r h' hnaW hnbW cal.toEvalFn
         have hnaLt := TypedBackward.WordSupport.isU32Word_lt hnaW
         have hnbLt := TypedBackward.WordSupport.isU32Word_lt hnbW
         have hsubEq : (IxCC.Src.Width.w32.size - nb + na) % IxCC.Src.Width.w32.size = (na + U32.base - nb) % U32.base := by
           simp only [IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] at hnbLt ⊢; omega
         exact ⟨.lit (.nat ((na + U32.base - nb) % U32.base)),
           by have hEv := evalRhs_word2_w (P := P) (w := .w32) (wop := .sub) haEv hbEv rfl rfl hnaLt hnbLt
              simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, hsubEq] using hEv,
           .w32 hw, ext1.trans ext2⟩)
      | (have hq : qualifyName "UInt32::and" = "UInt32::and" := rfl; rw [hq] at cal
         obtain ⟨hw, rfl⟩ := lib.and na nb wa wb h2 r h' hnaW hnbW cal.toEvalFn
         exact ⟨.lit (.nat (na &&& nb)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) haEv hbEv rfl rfl (TypedBackward.WordSupport.isU32Word_lt hnaW) (TypedBackward.WordSupport.isU32Word_lt hnbW),
           .w32 hw, ext1.trans ext2⟩)
      | (have hq : qualifyName "UInt32::or" = "UInt32::or" := rfl; rw [hq] at cal
         obtain ⟨hw, rfl⟩ := lib.or na nb wa wb h2 r h' hnaW hnbW cal.toEvalFn
         exact ⟨.lit (.nat (na ||| nb)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) haEv hbEv rfl rfl (TypedBackward.WordSupport.isU32Word_lt hnaW) (TypedBackward.WordSupport.isU32Word_lt hnbW),
           .w32 hw, ext1.trans ext2⟩)
      | (have hq : qualifyName "UInt32::xor" = "UInt32::xor" := rfl; rw [hq] at cal
         obtain ⟨hw, rfl⟩ := lib.xor na nb wa wb h2 r h' hnaW hnbW cal.toEvalFn
         exact ⟨.lit (.nat (na ^^^ nb)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) haEv hbEv rfl rfl (TypedBackward.WordSupport.isU32Word_lt hnaW) (TypedBackward.WordSupport.isU32Word_lt hnbW),
           .w32 hw, ext1.trans ext2⟩)
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | mul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, id, id, id, id, id, id, id, id, id, id, fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id⟩ :
          DemandLe s2.demand st'.demand).trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "u32_mul" = qualified "u32_mul" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a hMemA n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b hMemB n hn)
      obtain ⟨rfl, hw⟩ := TypedBackward.eval_u32_mul fc u32 (hasU32Mul_big ww.lw ps (hdem.needU32Mul (by rw [hs3])))
        hnaW hnbW cal.toEvalFn
      exact ⟨.lit (.nat ((na * nb) % U32.base)),
        by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
          evalRhs_word2_w (P := P) haEv hbEv rfl rfl (TypedBackward.WordSupport.isU32Word_lt hnaW) (TypedBackward.WordSupport.isU32Word_lt hnbW),
        .w32 hw, ext1.trans ext2⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | div | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; constructor <;> (first | exact id | exact (fun _ => rfl)) :
          DemandLe s2.demand st'.demand).trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a hMemA n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b hMemB n hn)
      have hm56 : lp.demand.needMul56 = true := hdem.needMul56 (by rw [hs3])
      have hdm56 : lp.demand.needDivMod56 = true := hdem.needDivMod56 (by rw [hs3])
      have hu56 : lp.demand.needCheckU56 = true := hdem.needCheckU56 (by rw [hs3])
      have hu24 : lp.demand.needCheckU24 = true := hdem.needCheckU24 (by rw [hs3])
      have hsb56 : lp.demand.needSubBorrow56 = true := hdem.needSubBorrow56 (by rw [hs3])
      first
      | (have hq : qualifyName "u32_div" = qualified "u32_div" := rfl; rw [hq] at cal
         obtain ⟨rfl, hw⟩ := TypedGadgets.eval_u32_div fc hbc u32
           (ps.hasSplit32_24 ww.lw hm56) (ps.hasCheckU24 ww.lw (Or.inl hu24)) (ps.hasCheckU56 ww.lw (Or.inl hu56))
           (ps.hasSubBorrow56 ww.lw hsb56) (ps.hasMul56 ww.lw hm56) (ps.hasDivMod56 ww.lw hdm56)
           (hasU32Div_big ww.lw ps (hdem.needU32Div (by rw [hs3]))) hnaW hnbW cal.toEvalFn
         exact ⟨.lit (.nat (na / nb)),
           by have hEv := evalRhs_word2_w (P := P) (w := .w32) (wop := .div) haEv hbEv rfl rfl
                (TypedBackward.WordSupport.isU32Word_lt hnaW) (TypedBackward.WordSupport.isU32Word_lt hnbW)
              simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using hEv,
           .w32 hw, ext1.trans ext2⟩)
      | (have hq : qualifyName "u32_mod" = qualified "u32_mod" := rfl; rw [hq] at cal
         obtain ⟨rfl, hw⟩ := TypedGadgets.eval_u32_mod fc hbc u32
           (ps.hasSplit32_24 ww.lw hm56) (ps.hasCheckU24 ww.lw (Or.inl hu24)) (ps.hasCheckU56 ww.lw (Or.inl hu56))
           (ps.hasSubBorrow56 ww.lw hsb56) (ps.hasMul56 ww.lw hm56) (ps.hasDivMod56 ww.lw hdm56)
           (hasU32Mod_big ww.lw ps (hdem.needU32Mod (by rw [hs3]))) hnaW hnbW cal.toEvalFn
         exact ⟨.lit (.nat (na % nb)),
           by have hEv := evalRhs_word2_w (P := P) (w := .w32) (wop := .mod) haEv hbEv rfl rfl
                (TypedBackward.WordSupport.isU32Word_lt hnaW) (TypedBackward.WordSupport.isU32Word_lt hnbW)
              simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using hEv,
           .w32 hw, ext1.trans ext2⟩)
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | shiftLeft =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          fun _ => rfl, id, id, id, fun _ => rfl, id, id, id, fun _ => rfl, id, id, id, id, id, id, id⟩ :
          DemandLe s2.demand st'.demand).trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "u32_shl" = qualified "u32_shl" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a hMemA n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b hMemB n hn)
      have hm56 : lp.demand.needMul56 = true := hdem.needMul56 (by rw [hs3])
      have hdm56 : lp.demand.needDivMod56 = true := hdem.needDivMod56 (by rw [hs3])
      have hu56 : lp.demand.needCheckU56 = true := hdem.needCheckU56 (by rw [hs3])
      have hu24 : lp.demand.needCheckU24 = true := hdem.needCheckU24 (by rw [hs3])
      have hsb56 : lp.demand.needSubBorrow56 = true := hdem.needSubBorrow56 (by rw [hs3])
      have hp56 : lp.demand.needPow56 = true := hdem.needPow56 (by rw [hs3])
      obtain ⟨rfl, hw⟩ := TypedBackward.eval_u32_shl fc hbc u32
        (ps.hasSplit32_24 ww.lw hm56) (ps.hasCheckU24 ww.lw (Or.inl hu24)) (ps.hasCheckU56 ww.lw (Or.inl hu56))
        (ps.hasSubBorrow56 ww.lw hsb56) (ps.hasMul56 ww.lw hm56) (ps.hasDivMod56 ww.lw hdm56)
        (ps.hasPow56Loop ww.lw hp56) (ps.hasPow56 ww.lw hp56)
        (hasU32Mul_big ww.lw ps (hdem.needU32Mul (by rw [hs3])))
        (hasU32Shl_big ww.lw ps (hdem.needU32Shl (by rw [hs3]))) hnaW hnbW cal.toEvalFn
      exact ⟨.lit (.nat ((na <<< (nb % 32)) % U32.base)),
        by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
          evalRhs_word2_w (P := P) haEv hbEv rfl rfl (TypedBackward.WordSupport.isU32Word_lt hnaW) (TypedBackward.WordSupport.isU32Word_lt hnbW),
        .w32 hw, ext1.trans ext2⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          fun _ => rfl, id, id, id, id, id, id, id, id, fun _ => rfl, id, id, id, id, id, id⟩ :
          DemandLe s2.demand st'.demand).trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "u32_shr" = qualified "u32_shr" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu32Tier hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a hMemA n hn)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w32_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) hu32Tier hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b hMemB n hn)
      have hm56 : lp.demand.needMul56 = true := hdem.needMul56 (by rw [hs3])
      have hdm56 : lp.demand.needDivMod56 = true := hdem.needDivMod56 (by rw [hs3])
      have hu56 : lp.demand.needCheckU56 = true := hdem.needCheckU56 (by rw [hs3])
      have hu24 : lp.demand.needCheckU24 = true := hdem.needCheckU24 (by rw [hs3])
      have hsb56 : lp.demand.needSubBorrow56 = true := hdem.needSubBorrow56 (by rw [hs3])
      have hp56 : lp.demand.needPow56 = true := hdem.needPow56 (by rw [hs3])
      obtain ⟨rfl, hw⟩ := TypedGadgets.eval_u32_shr fc hbc u32
        (ps.hasSplit32_24 ww.lw hm56) (ps.hasCheckU24 ww.lw (Or.inl hu24)) (ps.hasCheckU56 ww.lw (Or.inl hu56))
        (ps.hasSubBorrow56 ww.lw hsb56) (ps.hasMul56 ww.lw hm56) (ps.hasDivMod56 ww.lw hdm56)
        (ps.hasPow56Loop ww.lw hp56) (ps.hasPow56 ww.lw hp56)
        (hasU32Shr_big ww.lw ps (hdem.needU32Shr (by rw [hs3]))) hnaW hnbW cal.toEvalFn
      exact ⟨.lit (.nat (na >>> (nb % 32))),
        by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
          evalRhs_word2_w (P := P) haEv hbEv rfl rfl (TypedBackward.WordSupport.isU32Word_lt hnaW) (TypedBackward.WordSupport.isU32Word_lt hnbW),
        .w32 hw, ext1.trans ext2⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s2, h2, hco⟩ := tBind_step_inv hprim
      have hs2 := tMark_inv h2 (fun _ _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem1 : DemandLe s1.demand lp.demand :=
        (by rw [hs2]; exact ⟨id, id, id, id, id, id, id, id, id, id, id, id, id, fun _ => rfl, id, id, id, id, id, id, id, id, id, id⟩ :
          DemandLe s1.demand st'.demand).trans hdem
      simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "u32_complement" = qualified "u32_complement" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, wa, h1, _, eva, cal⟩ := evalExprN_call1_inv ev
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32_w fc ww ps (hnoBig a List.mem_cons_self) (hnoObj a List.mem_cons_self)
        hu32Tier hxa hdem1 henv eva (fun n hn => hargsOk (by decide) a List.mem_cons_self n hn)
      obtain ⟨rfl, hw⟩ := TypedGadgets.eval_u32_complement fc u32
        (hasU32Comp_big ww.lw ps (hdem.needU32Comp (by rw [hs2]))) hnaW cal.toEvalFn
      have hnaLt := TypedBackward.WordSupport.isU32Word_lt hnaW
      have hxor : 4294967295 ^^^ na = U32.base - 1 - na :=
        TypedBackward.WordSupport.allOnes_xor_eq_sub hnaLt
      exact ⟨.lit (.nat (U32.base - 1 - na)),
        by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hxor] using
          evalRhs_word1_w (P := P) (w := .w32) (wop := .complement) haEv rfl rfl (Or.inr hnaLt),
        .w32 hw, ext1⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hco⟩ := tBind_step_inv hprim
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      simp only [callE, litE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::sub" = "UInt32::sub" from rfl,
        show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, w0, wa, h1, h2, _, ev0, eva, calSub⟩ := TypedBackward.evalExprN_call2_inv ev
      obtain ⟨_, v0, h0, _, evL0, cal0⟩ := evalExprN_call1_inv ev0
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL0
      obtain ⟨m0, hm0Lt, h0F, hw0, rfl⟩ := lib.from_field _ _ _ _ cal0.toEvalFn
      have hm0 : m0 = 0 := (fc.toFieldCompatible.natCast_inj56 (by unfold natLimit; omega)
        (Nat.lt_trans hm0Lt (by decide)) (Aiur.Value.field.inj h0F)).symm
      subst hm0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32_w fc ww ps (hnoBig a List.mem_cons_self) (hnoObj a List.mem_cons_self)
        hu32Tier hxa hdem henv eva (fun n hn => hargsOk (by decide) a List.mem_cons_self n hn)
      obtain ⟨hw, rfl⟩ := lib.sub 0 na w0 wa h2 r h' hw0 hnaW calSub.toEvalFn
      have hnaLt := TypedBackward.WordSupport.isU32Word_lt hnaW
      exact ⟨.lit (.nat ((0 + U32.base - na) % U32.base)),
        by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits,
            show 4294967296 - na = 0 + U32.base - na by unfold U32.base; omega, U32.base] using
          evalRhs_word1_w (P := P) (w := .w32) (wop := .neg) haEv rfl rfl (Or.inr hnaLt),
        .w32 hw, ext1⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · split at hprim
      · rename_i n
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
        obtain ⟨hw, rfl⟩ := TypedBackward.WordSupport.eval_u32LitExpr fc lib ev
        exact ⟨.lit (.nat (n % U32.base)),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
            evalRhs_word1_w (P := P) (w := .w32) (wop := .ofNat) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl),
          .w32 hw, Heap.Extends.refl _⟩
      · have hMemA : a ∈ [a] := List.mem_cons_self
        by_cases hw64 : TypedLower.argIsW64Var (bvmToTvmPub vm) a = true
        · simp only [hw64, ↓reduceIte] at hprim
          obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
          obtain ⟨xc, s2, hco1, hco2⟩ := tBind_step_inv hprim
          obtain ⟨rfl, rfl⟩ := coerceE_same_w hco2
          have hExtract : ∃ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F xa) h w0 hm := by
            unfold TypedLower.coerceE at hco1
            simp only [show (Rep.w64 == Rep.w32) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hco1
            obtain ⟨_, s0', _, hco1⟩ := tBind_step_inv hco1
            obtain ⟨tmp, s1', _, hco1⟩ := tBind_step_inv hco1
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hco1)
            simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev
            obtain ⟨w0, hm, ev0, _⟩ := evalExprN_let_bind_inv ev; exact ⟨w0, hm, ev0⟩
          obtain ⟨w0, hm0, ev0⟩ := hExtract
          obtain ⟨na, haEv, _, _⟩ := eval_tArgE_w64_of_argIsW64Var_w (hnoBig a hMemA) hw64 hxa henv ev0
          obtain ⟨hw, ext1⟩ := eval_coerceE_w64_to_w32_mod_w lib hco1 ev (n := na) (fun w1 h1 ev1 => by
            obtain ⟨na', ha', hw1, ex⟩ := eval_tArgE_w64_of_argIsW64Var_w (hnoBig a hMemA) hw64 hxa henv ev1
            have hEq : na' = na := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (ha'.symm.trans haEv)))
            subst hEq; exact ⟨hw1, ex⟩)
          exact ⟨.lit (.nat (na % U32.base)),
            by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
              evalRhs_word1_w (P := P) (w := .w32) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
            .w32 hw, ext1⟩
        · simp only [hw64, Bool.false_eq_true, ↓reduceIte] at hprim
          by_cases hw32 : TypedLower.argIsW32Var (bvmToTvmPub vm) a = true
          · simp only [hw32, ↓reduceIte] at hprim
            obtain ⟨xa, s1, hxa, hco⟩ := tBind_step_inv hprim
            obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
            obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32_of_argIsW32Var_w (hnoBig a hMemA) hw32 hxa henv ev
            have hnaLt : na < U32.base := TypedBackward.WordSupport.isU32Word_lt hnaW
            exact ⟨.lit (.nat (na % U32.base)),
              by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
                evalRhs_word1_w (P := P) (w := .w32) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
              by rw [Nat.mod_eq_of_lt hnaLt]; exact .w32 hnaW, ext1⟩
          · simp only [hw32, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
            obtain ⟨_, s2, h2, hco⟩ := tBind_step_inv hprim
            have hs2 := tMark_inv h2 (fun _ _ => rfl)
            obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
            have hdem1 : DemandLe s1.demand lp.demand :=
              (by rw [hs2]; constructor <;> (first | exact id | exact (fun _ => rfl)) :
                DemandLe s1.demand st'.demand).trans hdem
            simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
            obtain ⟨_, va, h1, _, eva, cal⟩ := evalExprN_call1_inv ev
            obtain ⟨na, haEv, hnaLim, rfl, ext1⟩ := eval_tArgE_natLimit_w fc ww ps
              (hnoBig a hMemA) (hnoObj a hMemA) (fun _ => hu32Tier) hxa hdem1 henv eva
            obtain ⟨rfl, hw⟩ := TypedGadgets.eval_u32_of_field fc u32
              (hasU32OfField_big ww.lw ps (hdem.needU32OfField (by rw [hs2]))) hnaLim cal.toEvalFn
            exact ⟨.lit (.nat (na % U32.base)),
              by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
                evalRhs_word1_w (P := P) (w := .w32) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
              .w32 hw, ext1⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      have hMemA : a ∈ [a] := List.mem_cons_self
      cases w' with
      | w8 =>
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
          show qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
        obtain ⟨_, vi, h1, _, evI, calToF⟩ := evalExprN_call1_inv ev
        obtain ⟨vs, evB, hget⟩ := evalExprN_index_w evI
        obtain ⟨_, wa, h0, _, eva, calTB⟩ := evalExprN_call1_inv evB
        obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu32Tier hxa hdem henv eva
          (fun n hn => hargsOk (by decide) a hMemA n hn)
        obtain ⟨hvsEq, rfl⟩ := lib.to_bytes na wa _ _ _ hnaW calTB.toEvalFn
        obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hnaW
        have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ r h' calToF.toEvalFn
        have hmod : U32.pack b0 b1 b2 b3 % 256 = b0 := by unfold U32.pack; omega
        exact ⟨.lit (.nat b0),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hmod] using
            evalRhs_word1_w (P := P) (w := .w32) (wop := .convert .w8) haEv rfl rfl (Or.inr (U32.pack_lt hb0 hb1 hb2 hb3)),
          .w8 hb0, ext1⟩
      | w16 =>
        obtain ⟨tmp, s2, h2, hco⟩ := tBind_step_inv hprim
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
        have hdem1 : DemandLe s1.demand lp.demand := by
          have hs2 := tFreshLocal_inv h2 (fun _ => rfl); rw [hs2] at hdem; exact hdem
        simp only [letE, addE, mulE, litE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
          show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
          show qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        obtain ⟨vb, h1, evB, evAdd⟩ := evalExprN_let_bind_inv ev
        obtain ⟨_, wa, h0, _, eva, calTB⟩ := evalExprN_call1_inv evB
        obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu32Tier hxa hdem1 henv eva
          (fun n hn => hargsOk (by decide) a hMemA n hn)
        obtain ⟨rfl, rfl⟩ := lib.to_bytes na wa _ _ _ hnaW calTB.toEvalFn
        obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hnaW
        obtain ⟨vlo, vhi, h2, evLo, evHi, hadd⟩ := evalExprN_binary_inv evAdd
        obtain ⟨_, vi0, _, _, evI0, cal0⟩ := evalExprN_call1_inv evLo
        obtain ⟨vs0, evV0, hg0⟩ := evalExprN_index_w evI0
        obtain ⟨hl0, rfl⟩ := evalExprN_var_inv evV0
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl0
        have hvs0 := Aiur.Value.tuple.inj hl0.2; subst hvs0; simp at hg0; subst hg0
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cal0.toEvalFn
        obtain ⟨v256, v1, _, ev256, ev1, hmul⟩ := evalExprN_binary_inv evHi
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨_, vi1, _, _, evI1, cal1⟩ := evalExprN_call1_inv ev1
        obtain ⟨vs1, evV1, hg1⟩ := evalExprN_index_w evI1
        obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
        have hvs1 := Aiur.Value.tuple.inj hl1.2; subst hvs1; simp at hg1; subst hg1
        obtain ⟨rfl, rfl⟩ := lib.u8_to_field _ _ _ _ cal1.toEvalFn
        simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
        simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
        have hmod : U32.pack b0 b1 b2 b3 % 65536 = b0 + 256 * b1 := by unfold U32.pack; omega
        have hlt16 : b0 + 256 * b1 < 65536 := by omega
        exact ⟨.lit (.nat (b0 + 256 * b1)),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hmod] using
            evalRhs_word1_w (P := P) (w := .w32) (wop := .convert .w16) haEv rfl rfl (Or.inr (U32.pack_lt hb0 hb1 hb2 hb3)),
          by rw [show (b0 : F) + ((256 : Nat) : F) * (b1 : F) = ((b0 + 256 * b1 : Nat) : F) by simp [Nat.cast_add, Nat.cast_mul]]; exact .w16 hlt16,
          ext1⟩
      | w32 =>
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
        obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu32Tier hxa hdem henv ev
          (fun n hn => hargsOk (by decide) a hMemA n hn)
        have hnaLt := TypedBackward.WordSupport.isU32Word_lt hnaW
        exact ⟨.lit (.nat na),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits,
              Nat.mod_eq_of_lt hnaLt] using
            evalRhs_word1_w (P := P) (w := .w32) (wop := .convert .w32) haEv rfl rfl (Or.inr hnaLt),
          .w32 hnaW, ext1⟩
      | w64 =>
        obtain ⟨xc, s2, hco1, hco2⟩ := tBind_step_inv hprim
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco2
        have hdem1 := (TypedBackward.coerceE_spec hco1).1.demand.trans hdem
        refine eval_coerceE_base_word (fromR := .w32) (toR := .w64) fc ww ps
          ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ => Or.inl (fun h => (nomatch h))⟩
          (fun _ => hu32Tier) hco1 hdem ev
          (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w32 (.convert .w64)) [a]) = .ok v ∧ ∃ n, v = .lit (.nat n) ∧ n < U64.base)
          (fun w0 hm _ eva => by
            obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w32_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu32Tier hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a hMemA n hn)
            have hnaLt := TypedBackward.WordSupport.isU32Word_lt hnaW
            have hna64 : na < U64.base := Nat.lt_trans hnaLt (by decide)
            exact ⟨.lit (.nat na),
              ⟨by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits,
                  Nat.mod_eq_of_lt hna64] using
                evalRhs_word1_w (P := P) (w := .w32) (wop := .convert .w64) haEv rfl rfl (Or.inr hnaLt),
               na, rfl, hna64⟩,
              .w32 hnaW, ext1⟩)
          (fun v ⟨_, n, hv, hn64⟩ => by subst hv; exact coerceTargetOk_word_w (w := .w64) (by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using hn64))
        |>.imp fun v ⟨⟨hev, _⟩, hb, ext⟩ => ⟨hev, hb, ext⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))

set_option maxHeartbeats 800000 in
private theorem eval_tPrimE_w64_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {vm : BVarMap} {wop : IxCC.Src.WordOp} {as : List Arg}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hnoToNat : wop ≠ .toNat)
    (hnoBig : ∀ a ∈ as, isBigVarArgPub vm a = false)
    (hnoObj : ∀ a ∈ as, isObjArgPub vm a = false)
    (hlocVm : AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hprim : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched }
      (bvmToTvmPub vm) (.word .w64 wop) as (wordOutRepW .w64 wop) st = .ok (res, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ v, Fir.evalRhs P ρ (.prim (.word .w64 wop) as) = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (.base (wordOutRepW .w64 wop)) v r ∧ Heap.Extends h h' := by
  unfold TypedLower.tPrimE at hprim
  obtain ⟨_, s0, h0, hprim⟩ := tBind_step_inv hprim
  have hs0 := tMark_inv h0 (fun _ _ => rfl)
  have hlocVm0 : AllLocalLt s0.nextLocal (vm.map fun p => p.2.1) := by rw [hs0]; exact hlocVm
  -- Extract `lp.tier = .u64` from `s0.demand.needU64Bitwise = true` once we know `DemandLe s0.demand lp.demand`
  have hmkU64 : DemandLe s0.demand lp.demand → lp.tier = .u64 := fun hds0 =>
    tier_eq_u64_of_needU64Bitwise_big ps (hds0.needU64Bitwise (by rw [hs0]))
  cases wop with
  | toNat => exact False.elim (hnoToNat rfl)
  | decEq | decLt | decLe
  | clz64 | divWideQ | divWideR | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    dsimp only at hprim; exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
  | add | sub | mul | mulWideLo | mulWideHi =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := tBind_step_inv hprim
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem
      have hdem0 := (TypedBackward.tArgE_spec hxa).1.demand.trans hdem1
      have hu64 := hmkU64 hdem0
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨vs, evC, hget⟩ := evalExprN_project_w ev
      simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) hu64 hxb hdem (henv.extend ext1) evb
      have hnaLt := TypedBackward.WordSupport.isU64Val_lt hnaW
      have hnbLt := TypedBackward.WordSupport.isU64Val_lt hnbW
      first
      | (have hq : qualifyName "UInt64::add" = "UInt64::add" := rfl; rw [hq] at cal
         obtain ⟨ws, hws, hvsEq, rfl⟩ := (ww.u64Extra hu64).add na nb wa wb h2 _ h' hnaW hnbW cal.toEvalFn
         have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
         simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
         exact ⟨.lit (.nat ((na + nb) % U64.base)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
             evalRhs_word2_w (P := P) haEv hbEv rfl rfl hnaLt hnbLt,
           .w64 hws, ext1.trans ext2⟩)
      | (have hq : qualifyName "UInt64::sub_with_borrow" = "UInt64::sub_with_borrow" := rfl; rw [hq] at cal
         obtain ⟨wd, hwd, hvsEq, rfl⟩ := (ww.lw.u64 hu64).sub_with_borrow na nb wa wb h2 _ h' hnaW hnbW cal.toEvalFn
         have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
         simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
         have hsubEq : (IxCC.Src.Width.w64.size - nb + na) % IxCC.Src.Width.w64.size = (na + U64.base - nb) % U64.base := by
           simp only [IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] at hnbLt ⊢; omega
         exact ⟨.lit (.nat ((na + U64.base - nb) % U64.base)),
           by have hEv := evalRhs_word2_w (P := P) (w := .w64) (wop := .sub) haEv hbEv rfl rfl hnaLt hnbLt
              simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, hsubEq] using hEv,
           .w64 hwd, ext1.trans ext2⟩)
      | (have hq : qualifyName "UInt64::mul" = "UInt64::mul" := rfl; rw [hq] at cal
         obtain ⟨wlo, whi, hwlo, hwhi, hvsEq, rfl⟩ := (ww.lw.u64 hu64).mul na nb wa wb h2 _ h' hnaW hnbW cal.toEvalFn
         have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
         first
         | (simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            exact ⟨.lit (.nat ((na * nb) % U64.base)),
              by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
                evalRhs_word2_w (P := P) haEv hbEv rfl rfl hnaLt hnbLt,
              .w64 hwlo, ext1.trans ext2⟩)
         | (simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            exact ⟨.lit (.nat ((na * nb) / U64.base)),
              by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
                evalRhs_word2_w (P := P) haEv hbEv rfl rfl hnaLt hnbLt,
              .w64 hwhi, ext1.trans ext2⟩))
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
  | land | lor | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hco⟩ := tBind_step_inv hprim
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem
      have hdem0 := (TypedBackward.tArgE_spec hxa).1.demand.trans hdem1
      have hu64 := hmkU64 hdem0
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) hu64 hxb hdem (henv.extend ext1) evb
      have hnaLt := TypedBackward.WordSupport.isU64Val_lt hnaW
      have hnbLt := TypedBackward.WordSupport.isU64Val_lt hnbW
      first
      | (have hq : qualifyName "UInt64::and" = "UInt64::and" := rfl; rw [hq] at cal
         obtain ⟨hw, rfl⟩ := (ww.lw.u64 hu64).and na nb wa wb h2 r h' hnaW hnbW cal.toEvalFn
         exact ⟨.lit (.nat (na &&& nb)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) haEv hbEv rfl rfl hnaLt hnbLt,
           .w64 hw, ext1.trans ext2⟩)
      | (have hq : qualifyName "UInt64::or" = "UInt64::or" := rfl; rw [hq] at cal
         obtain ⟨hw, rfl⟩ := (ww.lw.u64 hu64).or na nb wa wb h2 r h' hnaW hnbW cal.toEvalFn
         exact ⟨.lit (.nat (na ||| nb)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) haEv hbEv rfl rfl hnaLt hnbLt,
           .w64 hw, ext1.trans ext2⟩)
      | (have hq : qualifyName "UInt64::xor" = "UInt64::xor" := rfl; rw [hq] at cal
         obtain ⟨hw, rfl⟩ := (ww.lw.u64 hu64).xor na nb wa wb h2 r h' hnaW hnbW cal.toEvalFn
         exact ⟨.lit (.nat (na ^^^ nb)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) haEv hbEv rfl rfl hnaLt hnbLt,
           .w64 hw, ext1.trans ext2⟩)
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
  | div | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hprim⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      obtain ⟨tx, s4, h4, hprim⟩ := tBind_step_inv hprim
      obtain ⟨ty, s5, h5, hco⟩ := tBind_step_inv hprim
      obtain ⟨htx, hs4⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h4 (fun _ => rfl)
      obtain ⟨hty, hs5⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h5 (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem3 : DemandLe s3.demand lp.demand := by rw [hs5, hs4] at hdem; exact hdem
      have hdem2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, fun _ => rfl, id⟩ :
          DemandLe s2.demand s3.demand).trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hdem0 := (TypedBackward.tArgE_spec hxa).1.demand.trans hdem1
      have hu64 := hmkU64 hdem0
      have hdm64 : lp.demand.needU64DivMod = true := hdem3.needU64DivMod (by rw [hs3])
      have hle03 : s0.nextLocal ≤ s3.nextLocal := by
        rw [hs3]; exact Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
      have htxNeTy : tx ≠ ty := by
        rw [htx, hty, hs4]; exact fun heq => Nat.ne_of_lt (Nat.lt_succ_self _) (localName_inj heq)
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      simp only [letE, matchE, callE, litE, vE, qualifyExprF, qualifyExpr, qualifyPat,
        show qualifyName "UInt64::is_zero" = "UInt64::is_zero" from rfl,
        show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
        show qualifyName "w_divmod" = qualified "w_divmod" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨wa, h1, eva, evK1⟩ := evalExprN_let_bind_inv ev
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdem1 henv eva
      obtain ⟨wb, h2, evb, evM⟩ := evalExprN_let_bind_inv evK1
      have henv1 : BEnvRel P cert plan (bigFast P cert) h1 vm ρ ((tx, wa) :: locals) :=
        (henv.extend ext1).cons_unused (by rw [htx]; exact allLocalLt_not_mem_w hlocVm0 hle03)
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) hu64 hxb hdem2 henv1 evb
      have hnaLt := TypedBackward.WordSupport.isU64Val_lt hnaW
      have hnbLt := TypedBackward.WordSupport.isU64Val_lt hnbW
      obtain ⟨viz, h3, evIz, hbr⟩ := evalExprN_match_lit_wild_inv evM
      obtain ⟨_, wb', _, _, evVy, calIz⟩ := evalExprN_call1_inv evIz
      obtain ⟨hly, rfl⟩ := evalExprN_var_inv evVy
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hly
      obtain ⟨_, rfl⟩ := hly
      obtain ⟨rfl, rfl⟩ := (ww.lw.u64 hu64).is_zero nb wb _ _ _ hnbW calIz.toEvalFn
      rcases hbr with ⟨h1F, evZ⟩ | ⟨hne1F, evNz⟩
      · have hnb0 : nb = 0 := by
          by_contra hne; simp only [eq_false hne, ↓reduceIte] at h1F
          exact (zero_ne_one (α := F)) (by simpa using Aiur.Value.field.inj h1F)
        subst hnb0
        first
        | (obtain ⟨_, v0, _, _, evL0, cal0⟩ := evalExprN_call1_inv evZ
           obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL0
           obtain ⟨m0, hm0Lim, h0F, hw0, rfl⟩ := (ww.lw.u64 hu64).from_field _ _ r h' cal0.toEvalFn
           have hm0 : m0 = 0 := (fc.toFieldCompatible.natCast_inj56 (by unfold natLimit; omega) hm0Lim (Aiur.Value.field.inj h0F)).symm
           subst hm0
           exact ⟨.lit (.nat 0),
             by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
               evalRhs_word2_w (P := P) (w := .w64) (wop := .div) haEv hbEv rfl rfl hnaLt hnbLt,
             .w64 hw0, ext1.trans ext2⟩)
        | (obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evZ
           have hne : (ty == tx) = false := beq_false_of_ne htxNeTy.symm
           simp only [List.find?_cons, hne, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
           obtain ⟨_, rfl⟩ := hlx
           exact ⟨.lit (.nat na),
             by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
               evalRhs_word2_w (P := P) (w := .w64) (wop := .mod) haEv hbEv rfl rfl hnaLt hnbLt,
             .w64 hnaW, ext1.trans ext2⟩)
      · obtain ⟨vs, evC, hget⟩ := evalExprN_project_raw_w evNz
        obtain ⟨_, wa', wb', _, _, _, evX', evY', calDm⟩ := TypedBackward.evalExprN_call2_inv evC
        obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX'
        have hne : (ty == tx) = false := beq_false_of_ne htxNeTy.symm
        simp only [List.find?_cons, hne, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
        obtain ⟨_, rfl⟩ := hlx
        obtain ⟨hly2, rfl⟩ := evalExprN_var_inv evY'
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hly2
        obtain ⟨_, rfl⟩ := hly2
        obtain ⟨hnbPos, qw, rw_, hqw, hrw, hvsEq, rfl⟩ :=
          TypedBackward.WordSupport.eval_w_divmod fc.toFieldCompatible (ww.lw.u64 hu64)
            (hasWAdd_big ww.lw ps hdm64) (hasWDivmod_big ww.lw ps hdm64) hnaW hnbW calDm.toEvalFn
        have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
        first
        | (simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
           exact ⟨.lit (.nat (na / nb)),
             by have hEv := evalRhs_word2_w (P := P) (w := .w64) (wop := .div) haEv hbEv rfl rfl hnaLt hnbLt
                simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using hEv,
             .w64 hqw, ext1.trans ext2⟩)
        | (simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
           exact ⟨.lit (.nat (na % nb)),
             by have hEv := evalRhs_word2_w (P := P) (w := .w64) (wop := .mod) haEv hbEv rfl rfl hnaLt hnbLt
                simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using hEv,
             .w64 hrw, ext1.trans ext2⟩)
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
  | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      have hGenShr : ∀ {xb : Lower.Expr} {s2 s3 : TState},
          TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) b .w64 s1 = .ok (xb, s2) →
          s3 = { s2 with demand := { s2.demand with needU64Shr := true, needDivMod56 := true, needPow56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } } →
          TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } .w64 .w64 (callE "u64_shr" [xa, xb]) s3 = .ok (res, st') →
          ∃ v, Fir.evalRhs P ρ (.prim (.word .w64 .shiftRight) [a, b]) = .ok v ∧
            BTVR P cert plan (bigFast P cert) h' (.base .w64) v r ∧ Heap.Extends h h' := by
        intro xb s2 s3 hxb hs3 hco
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
        have hdem2 : DemandLe s2.demand lp.demand :=
          (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
            fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, fun _ => rfl, id, id⟩ :
            DemandLe s2.demand st'.demand).trans hdem
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hdem0 := (TypedBackward.tArgE_spec hxa).1.demand.trans hdem1
        have hu64 := hmkU64 hdem0
        have hbc := ww.lw.byteCheck (by simp [hu64])
        have hm56 : lp.demand.needMul56 = true := hdem.needMul56 (by rw [hs3])
        have hdm56 : lp.demand.needDivMod56 = true := hdem.needDivMod56 (by rw [hs3])
        have hu56 : lp.demand.needCheckU56 = true := hdem.needCheckU56 (by rw [hs3])
        have hu24 : lp.demand.needCheckU24 = true := hdem.needCheckU24 (by rw [hs3])
        have hsb56 : lp.demand.needSubBorrow56 = true := hdem.needSubBorrow56 (by rw [hs3])
        have hp56 : lp.demand.needPow56 = true := hdem.needPow56 (by rw [hs3])
        simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "u64_shr" = qualified "u64_shr" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
        obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev
        obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdem1 henv eva
        obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) hu64 hxb hdem2 (henv.extend ext1) evb
        obtain ⟨rfl, hw⟩ := TypedBackward.WordSupport.eval_u64_shr fc hbc (ww.u32Lib (Or.inr hu64))
          (ps.hasSplit32_24 ww.lw hm56) (ps.hasCheckU24 ww.lw (Or.inl hu24)) (ps.hasCheckU56 ww.lw (Or.inl hu56))
          (ps.hasSubBorrow56 ww.lw hsb56) (ps.hasMul56 ww.lw hm56) (ps.hasDivMod56 ww.lw hdm56)
          (ps.hasPow56Loop ww.lw hp56) (ps.hasPow56 ww.lw hp56)
          (hasU64Shr_big ww.lw ps (hdem.needU64Shr (by rw [hs3]))) hnaW hnbW cal.toEvalFn
        exact ⟨.lit (.nat (na >>> (nb % 64))),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
            evalRhs_word2_w (P := P) haEv hbEv rfl rfl (TypedBackward.WordSupport.isU64Val_lt hnaW) (TypedBackward.WordSupport.isU64Val_lt hnbW),
          .w64 hw, ext1.trans ext2⟩
      split at hprim
      · obtain ⟨tmp, s2, h2, hprim⟩ := tBind_step_inv hprim
        obtain ⟨z0, s3, h3, hco⟩ := tBind_step_inv hprim
        obtain ⟨htmp, hs2⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h2 (fun _ => rfl)
        obtain ⟨hz0, hs3⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h3 (fun _ => rfl)
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
        have hdem1 : DemandLe s1.demand lp.demand := by rw [hs3, hs2] at hdem; exact hdem
        have hdem0 := (TypedBackward.tArgE_spec hxa).1.demand.trans hdem1
        have hu64 := hmkU64 hdem0
        have hneZ : z0 ≠ tmp := by
          rw [htmp, hz0, hs2]; exact fun heq => Nat.ne_of_lt (Nat.lt_succ_self _) (localName_inj heq).symm
        simp only [letE, callE, litE, vE, qualifyExprF, qualifyExpr, qualifyPat,
          show qualifyName "UInt8::from_fields" = "UInt8::from_fields" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        obtain ⟨wa, h1, eva, evK1⟩ := evalExprN_let_bind_inv ev
        obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdem1 henv eva
        obtain ⟨vz, _, h2, evZ, evArr⟩ := evalExprN_let_tuple2_wild_w evK1
        obtain ⟨_, v0a, v0b, _, _, _, ev0a, ev0b, calZ⟩ := TypedBackward.evalExprN_call2_inv evZ
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0a
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0b
        obtain ⟨hzTup, rfl, _⟩ := (ww.u32Lib (Or.inr hu64)).u8_from_fields _ _ _ _ _ calZ.toEvalFn
        simp only [Aiur.Value.tuple.injEq, List.cons.injEq, and_true] at hzTup
        obtain ⟨rfl, _⟩ := hzTup
        obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := hnaW
        obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
          e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := evalExprN_array8_w evArr
        have hIdx : ∀ {i : Nat} {vi : SourceValue F} {ha hb : Heap F},
            EvalExprN world dDepth [] ((z0, .field ((0 : Nat) : F)) :: (tmp, .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
              .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)]) :: locals)
              (.index (.var tmp) i) ha vi hb →
            ([Aiur.Value.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
              .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)])[i]? = some vi ∧ hb = ha := by
          intro i vi ha hb evI
          obtain ⟨vs, evV, hget⟩ := evalExprN_index_w evI
          obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evV
          simp only [List.find?_cons, beq_false_of_ne hneZ, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hloc
          have hvs := Aiur.Value.tuple.inj hloc.2; subst hvs; exact ⟨hget, rfl⟩
        have hZVar : ∀ {vi : SourceValue F} {ha hb : Heap F},
            EvalExprN world dDepth [] ((z0, .field ((0 : Nat) : F)) :: (tmp, .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
              .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)]) :: locals)
              (.var z0) ha vi hb → vi = .field ((0 : Nat) : F) ∧ hb = ha := by
          intro vi ha hb evV
          obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evV
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hloc
          exact ⟨hloc.2.symm, rfl⟩
        obtain ⟨h0', rfl⟩ := hIdx e0; simp at h0'; subst h0'
        obtain ⟨h1', rfl⟩ := hIdx e1; simp at h1'; subst h1'
        obtain ⟨h2', rfl⟩ := hIdx e2; simp at h2'; subst h2'
        obtain ⟨h3', rfl⟩ := hIdx e3; simp at h3'; subst h3'
        obtain ⟨rfl, rfl⟩ := hZVar e4
        obtain ⟨rfl, rfl⟩ := hZVar e5
        obtain ⟨rfl, rfl⟩ := hZVar e6
        obtain ⟨rfl, rfl⟩ := hZVar e7
        have hShr32 : U64.pack a0 a1 a2 a3 a4 a5 a6 a7 >>> 32 = U64.pack a4 a5 a6 a7 0 0 0 0 := by
          rw [TypedBackward.WordSupport.u64_pack_split32,
              TypedBackward.WordSupport.u64_shr_ge32 (U32.pack_lt ha0 ha1 ha2 ha3) (le_refl 32)]
          simp [U64.pack, U32.pack]
        have h32Ev : (Arg.lit (.nat 32)).eval ρ = some (.lit (.nat 32)) := rfl
        refine ⟨.lit (.nat (U64.pack a4 a5 a6 a7 0 0 0 0)), ?_,
          .w64 ⟨a4, a5, a6, a7, 0, 0, 0, 0, ha4, ha5, ha6, ha7, by decide, by decide, by decide, by decide, rfl, by simp⟩,
          ext1⟩
        simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hShr32] using
          evalRhs_word2_w (P := P) (w := .w64) (wop := .shiftRight) haEv h32Ev rfl rfl
            (U64.pack_lt ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7) (by decide)
      · obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
        obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
        exact hGenShr hxb (tMark_inv h3 (fun _ _ => rfl)) hco
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
  | shiftLeft =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          fun _ => rfl, id, id, id, fun _ => rfl, id, id, id, id, id, id, id, fun _ => rfl, id, id, id⟩ :
          DemandLe s2.demand st'.demand).trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hdem0 := (TypedBackward.tArgE_spec hxa).1.demand.trans hdem1
      have hu64 := hmkU64 hdem0
      have hbc := ww.lw.byteCheck (by simp [hu64])
      have hm56 : lp.demand.needMul56 = true := hdem.needMul56 (by rw [hs3])
      have hdm56 : lp.demand.needDivMod56 = true := hdem.needDivMod56 (by rw [hs3])
      have hu56 : lp.demand.needCheckU56 = true := hdem.needCheckU56 (by rw [hs3])
      have hu24 : lp.demand.needCheckU24 = true := hdem.needCheckU24 (by rw [hs3])
      have hsb56 : lp.demand.needSubBorrow56 = true := hdem.needSubBorrow56 (by rw [hs3])
      have hp56 : lp.demand.needPow56 = true := hdem.needPow56 (by rw [hs3])
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      simp only [callE, qualifyExprF, qualifyExpr, show qualifyName "u64_shl" = qualified "u64_shl" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, wa, wb, h1, h2, _, eva, evb, cal⟩ := TypedBackward.evalExprN_call2_inv ev
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdem1 henv eva
      obtain ⟨nb, hbEv, hnbW, ext2⟩ := eval_tArgE_w64_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) hu64 hxb hdem2 (henv.extend ext1) evb
      obtain ⟨rfl, hw⟩ := TypedBackward.WordSupport.eval_u64_shl fc hbc (ww.u32Lib (Or.inr hu64))
        (ps.hasSplit32_24 ww.lw hm56) (ps.hasCheckU24 ww.lw (Or.inl hu24)) (ps.hasCheckU56 ww.lw (Or.inl hu56))
        (ps.hasSubBorrow56 ww.lw hsb56) (ps.hasMul56 ww.lw hm56) (ps.hasDivMod56 ww.lw hdm56)
        (ps.hasPow56Loop ww.lw hp56) (ps.hasPow56 ww.lw hp56)
        (hasU32Mul_big ww.lw ps (hdem.needU32Mul (by rw [hs3])))
        (hasU64Shl_big ww.lw ps (hdem.needU64Shl (by rw [hs3]))) hnaW hnbW cal.toEvalFn
      exact ⟨.lit (.nat ((na <<< (nb % 64)) % U64.base)),
        by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
          evalRhs_word2_w (P := P) haEv hbEv rfl rfl (TypedBackward.WordSupport.isU64Val_lt hnaW) (TypedBackward.WordSupport.isU64Val_lt hnbW),
        .w64 hw, ext1.trans ext2⟩
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨tmp, s2, h2, hco⟩ := tBind_step_inv hprim
      obtain ⟨_, hs2⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h2 (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem1 : DemandLe s1.demand lp.demand := by rw [hs2] at hdem; exact hdem
      have hdem0 := (TypedBackward.tArgE_spec hxa).1.demand.trans hdem1
      have hu64 := hmkU64 hdem0
      simp only [letE, callE, subE, litE, vE, qualifyExprF, qualifyExpr, qualifyPat,
        show qualifyName "UInt64::from_fields" = "UInt64::from_fields" from rfl,
        show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨wa, h1, eva, evC⟩ := evalExprN_let_bind_inv ev
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a List.mem_cons_self) (hnoObj a List.mem_cons_self) hu64 hxa hdem1 henv eva
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, rfl, rfl⟩ := hnaW
      obtain ⟨_, varr, _, _, evArr, calFF⟩ := evalExprN_call1_inv evC
      obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, _, _, _, _, _, _,
        e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := evalExprN_array8_w evArr
      have hSubByte : ∀ {i bi : Nat} {vi : SourceValue F} {ha hb : Heap F},
          bi < 256 →
          (([Aiur.Value.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
            .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)] : List (SourceValue F)))[i]? = some (.field (bi : F)) →
          EvalExprN world dDepth [] ((tmp, .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F),
            .field (a4 : F), .field (a5 : F), .field (a6 : F), .field (a7 : F)]) :: locals)
            (.binary .sub (.literal ((255 : Nat) : F)) (.call "UInt8::to_field" (some []) [.index (.var tmp) i])) ha vi hb →
          vi = .field ((255 - bi : Nat) : F) ∧ hb = ha := by
        intro i bi vi ha hb hbi hget evSub
        obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL
        obtain ⟨_, vidx, _, _, evIdx, calTF⟩ := evalExprN_call1_inv evR
        obtain ⟨vs, evV, hg⟩ := evalExprN_index_w evIdx
        obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evV
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hloc
        have hvs := Aiur.Value.tuple.inj hloc.2; subst hvs
        rw [hget] at hg; obtain ⟨rfl⟩ := Option.some.inj hg
        obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_to_field _ _ _ _ calTF.toEvalFn
        simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
        exact ⟨by rw [Nat.cast_sub (by omega)], rfl⟩
      obtain ⟨rfl, rfl⟩ := hSubByte ha0 (by simp) e0
      obtain ⟨rfl, rfl⟩ := hSubByte ha1 (by simp) e1
      obtain ⟨rfl, rfl⟩ := hSubByte ha2 (by simp) e2
      obtain ⟨rfl, rfl⟩ := hSubByte ha3 (by simp) e3
      obtain ⟨rfl, rfl⟩ := hSubByte ha4 (by simp) e4
      obtain ⟨rfl, rfl⟩ := hSubByte ha5 (by simp) e5
      obtain ⟨rfl, rfl⟩ := hSubByte ha6 (by simp) e6
      obtain ⟨rfl, rfl⟩ := hSubByte ha7 (by simp) e7
      obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
        eq0, eq1, eq2, eq3, eq4, eq5, eq6, eq7, _, hresW, rfl⟩ :=
        (ww.u64Extra hu64).from_fields _ _ _ _ _ _ _ _ _ r h' calFF.toEvalFn
      have injB : ∀ {x y : Nat}, x < 256 → y < 256 → (Aiur.Value.field (x : F) : SourceValue F) = .field (y : F) → x = y :=
        fun hx hy hfeq => fc.toFieldCompatible.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega) (Aiur.Value.field.inj hfeq)
      have h0 : 255 - a0 = c0 := injB (by omega) hc0 eq0; subst h0
      have h1 : 255 - a1 = c1 := injB (by omega) hc1 eq1; subst h1
      have h2 : 255 - a2 = c2 := injB (by omega) hc2 eq2; subst h2
      have h3 : 255 - a3 = c3 := injB (by omega) hc3 eq3; subst h3
      have h4 : 255 - a4 = c4 := injB (by omega) hc4 eq4; subst h4
      have h5 : 255 - a5 = c5 := injB (by omega) hc5 eq5; subst h5
      have h6 : 255 - a6 = c6 := injB (by omega) hc6 eq6; subst h6
      have h7 : 255 - a7 = c7 := injB (by omega) hc7 eq7; subst h7
      rw [TypedBackward.WordSupport.u64_complement_pack ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7] at hresW
      have hnaLt := U64.pack_lt ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
      have hxor : 18446744073709551615 ^^^ U64.pack a0 a1 a2 a3 a4 a5 a6 a7 = U64.base - 1 - U64.pack a0 a1 a2 a3 a4 a5 a6 a7 :=
        TypedBackward.WordSupport.allOnes_xor_eq_sub (k := 64) hnaLt
      exact ⟨.lit (.nat (U64.base - 1 - U64.pack a0 a1 a2 a3 a4 a5 a6 a7)),
        by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hxor] using
          evalRhs_word1_w (P := P) (w := .w64) (wop := .complement) haEv rfl rfl (Or.inr hnaLt),
        .w64 hresW, ext1⟩
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hco⟩ := tBind_step_inv hprim
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem0 := (TypedBackward.tArgE_spec hxa).1.demand.trans hdem
      have hu64 := hmkU64 hdem0
      obtain ⟨vs, evC, hget⟩ := evalExprN_project_w ev
      simp only [callE, litE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::sub_with_borrow" = "UInt64::sub_with_borrow" from rfl,
        show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, w0, wa, h1, h2, _, ev0, eva, calSub⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨_, v0, _, _, evL0, cal0⟩ := evalExprN_call1_inv ev0
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL0
      obtain ⟨m0, hm0Lim, h0F, hw0, rfl⟩ := (ww.lw.u64 hu64).from_field _ _ _ _ cal0.toEvalFn
      have hm0 : m0 = 0 := (fc.toFieldCompatible.natCast_inj56 (by unfold natLimit; omega) hm0Lim (Aiur.Value.field.inj h0F)).symm
      subst hm0
      obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a List.mem_cons_self) (hnoObj a List.mem_cons_self) hu64 hxa hdem henv eva
      obtain ⟨wd, hwd, hvsEq, rfl⟩ := (ww.lw.u64 hu64).sub_with_borrow 0 na w0 wa h2 _ h' hw0 hnaW calSub.toEvalFn
      have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hnaLt := TypedBackward.WordSupport.isU64Val_lt hnaW
      exact ⟨.lit (.nat ((0 + U64.base - na) % U64.base)),
        by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits,
            show 18446744073709551616 - na = 0 + U64.base - na by unfold U64.base; omega, U64.base] using
          evalRhs_word1_w (P := P) (w := .w64) (wop := .neg) haEv rfl rfl (Or.inr hnaLt),
        .w64 hwd, ext1⟩
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · split at hprim
      · rename_i n _
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
        have hu64 := hmkU64 hdem
        obtain ⟨hw, rfl⟩ := TypedBackward.WordSupport.eval_u64LitExpr fc (ww.u64Extra hu64) ev
        exact ⟨.lit (.nat (n % U64.base)),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
            evalRhs_word1_w (P := P) (w := .w64) (wop := .ofNat) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl),
          .w64 hw, Heap.Extends.refl _⟩
      · have hMemA : a ∈ [a] := List.mem_cons_self
        by_cases hw64 : TypedLower.argIsW64Var (bvmToTvmPub vm) a = true
        · simp only [hw64, ↓reduceIte] at hprim
          obtain ⟨xa, s1, hxa, hco⟩ := tBind_step_inv hprim
          obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
          obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64_of_argIsW64Var_w (hnoBig a hMemA) hw64 hxa henv ev
          have hnaLt : na < U64.base := TypedBackward.WordSupport.isU64Val_lt hnaW
          exact ⟨.lit (.nat (na % U64.base)),
            by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
              evalRhs_word1_w (P := P) (w := .w64) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
            by rw [Nat.mod_eq_of_lt hnaLt]; exact .w64 hnaW, ext1⟩
        · simp only [hw64, Bool.false_eq_true, ↓reduceIte] at hprim
          obtain ⟨xa, s1, hxa, hco⟩ := tBind_step_inv hprim
          obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
          have hdem0 := (TypedBackward.tArgE_spec hxa).1.demand.trans hdem
          have hu64 := hmkU64 hdem0
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "UInt64::from_field" = "UInt64::from_field" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, va, h1, _, eva, calFF⟩ := evalExprN_call1_inv ev
          obtain ⟨na, haEv, hnaLim, rfl, ext1⟩ := eval_tArgE_natLimit_w fc ww ps
            (hnoBig a hMemA) (hnoObj a hMemA) (fun _ => Or.inr hu64) hxa hdem henv eva
          obtain ⟨m, hmLim, hfeq, hwm, rfl⟩ := (ww.lw.u64 hu64).from_field _ _ r h' calFF.toEvalFn
          have hnm : na = m := fc.toFieldCompatible.natCast_inj56 hnaLim hmLim (Aiur.Value.field.inj hfeq); subst hnm
          have hna64 : na < U64.base := Nat.lt_trans hnaLim (by decide)
          exact ⟨.lit (.nat (na % U64.base)),
            by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using
              evalRhs_word1_w (P := P) (w := .w64) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
            by rw [Nat.mod_eq_of_lt hna64]; exact .w64 hwm, ext1⟩
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      have hMemA : a ∈ [a] := List.mem_cons_self
      cases w' with
      | w8 =>
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
        have hdem0 := (TypedBackward.tArgE_spec hxa).1.demand.trans hdem
        have hu64 := hmkU64 hdem0
        simp only [callE, qualifyExprF, qualifyExpr,
          show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
        obtain ⟨_, vi, h1, _, evI, calToF⟩ := evalExprN_call1_inv ev
        obtain ⟨vs, eva, hget⟩ := evalExprN_index_w evI
        obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdem henv eva
        obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, hvsEq⟩ := hnaW
        have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_to_field _ _ r h' calToF.toEvalFn
        have hmod : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 % 256 = b0 := by unfold U64.pack; omega
        exact ⟨.lit (.nat b0),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hmod] using
            evalRhs_word1_w (P := P) (w := .w64) (wop := .convert .w8) haEv rfl rfl (Or.inr (U64.pack_lt hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7)),
          .w8 hb0, ext1⟩
      | w16 =>
        obtain ⟨tmp, s2, h2, hco⟩ := tBind_step_inv hprim
        obtain ⟨_, hs2⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h2 (fun _ => rfl)
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
        have hdem1 : DemandLe s1.demand lp.demand := by rw [hs2] at hdem; exact hdem
        have hdem0 := (TypedBackward.tArgE_spec hxa).1.demand.trans hdem1
        have hu64 := hmkU64 hdem0
        simp only [letE, addE, mulE, litE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
          show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        obtain ⟨wa, h1, eva, evAdd⟩ := evalExprN_let_bind_inv ev
        obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdem1 henv eva
        obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hnaW
        obtain ⟨vlo, vhi, h2, evLo, evHi, hadd⟩ := evalExprN_binary_inv evAdd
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
            evalRhs_word1_w (P := P) (w := .w64) (wop := .convert .w16) haEv rfl rfl (Or.inr (U64.pack_lt hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7)),
          by rw [show (b0 : F) + ((256 : Nat) : F) * (b1 : F) = ((b0 + 256 * b1 : Nat) : F) by simp [Nat.cast_add, Nat.cast_mul]]; exact .w16 hlt16,
          ext1⟩
      | w32 =>
        obtain ⟨xc, s2, hco1, hco2⟩ := tBind_step_inv hprim
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco2
        have hdem1 := (TypedBackward.coerceE_spec hco1).1.demand.trans hdem
        have hdem0 := (TypedBackward.tArgE_spec hxa).1.demand.trans hdem1
        have hu64 := hmkU64 hdem0
        have hExtract : ∃ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F xa) h w0 hm := by
          unfold TypedLower.coerceE at hco1
          simp only [show (Rep.w64 == Rep.w32) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hco1
          obtain ⟨_, s0', _, hco1⟩ := tBind_step_inv hco1
          obtain ⟨tmp, s1', _, hco1⟩ := tBind_step_inv hco1
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hco1)
          simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev
          obtain ⟨w0, hm, ev0, _⟩ := evalExprN_let_bind_inv ev; exact ⟨w0, hm, ev0⟩
        obtain ⟨w0, hm0, ev0⟩ := hExtract
        obtain ⟨na, haEv, hnaW0, _⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdem1 henv ev0
        have hnaLt := TypedBackward.WordSupport.isU64Val_lt hnaW0
        obtain ⟨hw, ext1⟩ := eval_coerceE_w64_to_w32_mod_w (ww.u32Lib (Or.inr hu64)) hco1 ev (n := na) (fun w1 h1 ev1 => by
          obtain ⟨na', ha', hw1, ex⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdem1 henv ev1
          have hEq : na' = na := Lam.Lit.nat.inj (Fir.Val.lit.inj (Option.some.inj (ha'.symm.trans haEv)))
          subst hEq; exact ⟨hw1, ex⟩)
        exact ⟨.lit (.nat (na % U32.base)),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using
            evalRhs_word1_w (P := P) (w := .w64) (wop := .convert .w32) haEv rfl rfl (Or.inr hnaLt),
          .w32 hw, ext1⟩
      | w64 =>
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
        have hdem0 := (TypedBackward.tArgE_spec hxa).1.demand.trans hdem
        have hu64 := hmkU64 hdem0
        obtain ⟨na, haEv, hnaW, ext1⟩ := eval_tArgE_w64_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) hu64 hxa hdem henv ev
        have hnaLt := TypedBackward.WordSupport.isU64Val_lt hnaW
        exact ⟨.lit (.nat na),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits,
              Nat.mod_eq_of_lt hnaLt] using
            evalRhs_word1_w (P := P) (w := .w64) (wop := .convert .w64) haEv rfl rfl (Or.inr hnaLt),
          .w64 hnaW, ext1⟩
    · exact False.elim (tLift_err_false (st := s0) hprim (fun _ _ => rfl))

set_option maxHeartbeats 800000 in
private theorem eval_tPrimE_w8_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {vm : BVarMap} {wop : IxCC.Src.WordOp} {as : List Arg}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hnoToNat : wop ≠ .toNat)
    (hnoBig : ∀ a ∈ as, isBigVarArgPub vm a = false)
    (hnoObj : ∀ a ∈ as, isObjArgPub vm a = false)
    (hu32Tier : ((∃ a ∈ as, ∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ wop.resultWidth .w8 = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hargsOk : TypedBackward.WordSupport.WordArgsOk .w8 wop ρ as)
    (hprim : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched }
      (bvmToTvmPub vm) (.word .w8 wop) as (wordOutRepW .w8 wop) st = .ok (res, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ v, Fir.evalRhs P ρ (.prim (.word .w8 wop) as) = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (.base (wordOutRepW .w8 wop)) v r ∧ Heap.Extends h h' := by
  have hu32Mem : ∀ {a0 : Arg}, a0 ∈ as →
      (∃ x nx, a0 = .var x ∧ vm.lookup x = some (nx, .base .w32)) → lp.tier = .u32 ∨ lp.tier = .u64 :=
    fun ha h32 => hu32Tier (Or.inl ⟨_, ha, h32⟩)
  unfold TypedLower.tPrimE at hprim
  cases wop with
  | toNat => exact False.elim (hnoToNat rfl)
  | decEq | decLt | decLe | mulWideLo | mulWideHi
  | clz64 | divWideQ | divWideR | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    dsimp only at hprim; exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · split at hprim
      · rename_i n
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
        exact ⟨.lit (.nat (n % 256)),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
            evalRhs_word1_w (P := P) (w := .w8) (wop := .ofNat) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl),
          .w8 (Nat.mod_lt n (by decide)), Heap.Extends.refl _⟩
      · have hMemA : a ∈ [a] := List.mem_cons_self
        obtain ⟨⟨ea, ra⟩, s1, hraw, hprim⟩ := tBind_step_inv hprim
        obtain ⟨xa, s2, hcoA, hprim⟩ := tBind_step_inv hprim
        by_cases hsm : (ra.isFieldNat && decide (ra.fieldBound ≤ 256)) = true
        · simp only [hsm, ↓reduceIte] at hprim
          obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
          obtain ⟨na, haEv, hfbA, _, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
            (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hraw hcoA hdem henv ev
          have ⟨hfn, hfb⟩ : ra.isFieldNat = true ∧ ra.fieldBound ≤ 256 := by simpa [Bool.and_eq_true] using hsm
          have hna256 : na < 256 := Nat.lt_of_lt_of_le (hfbA hfn) hfb
          exact ⟨.lit (.nat (na % 256)),
            by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word1_w (P := P) (w := .w8) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
            by rw [Nat.mod_eq_of_lt hna256]; exact .w8 hna256, ext1⟩
        · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hprim
          obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
          have hs3 := tMark_inv h3 (fun _ _ => rfl)
          obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
          have hdem2 : DemandLe s2.demand lp.demand :=
            (by rw [hs3]; constructor <;> (first | exact id | exact (fun _ => rfl)) :
              DemandLe s2.demand st'.demand).trans hdem
          obtain ⟨vs, evC, hget⟩ := evalExprN_project_w ev
          simp only [callE, qualifyExprF, qualifyExpr,
            show qualifyName "divmod_256_56" = qualified "divmod_256_56" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
          obtain ⟨_, va, _, _, eva, cal⟩ := evalExprN_call1_inv evC
          obtain ⟨na, haEv, _, hnaLim, rfl, ext1⟩ := eval_tArgRaw_to_nat_big_w fc ww ps
            (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hraw hcoA hdem2 henv eva
          obtain ⟨rfl, hvsEq⟩ := eval_divmod256_w fc ww ps (hdem.needDivMod56 (by rw [hs3])) hnaLim cal.toEvalFn
          have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          exact ⟨.lit (.nat (na % 256)),
            by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
              evalRhs_word1_w (P := P) (w := .w8) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
            .w8 (Nat.mod_lt na (by decide)), ext1⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | add | mul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ :
          DemandLe s2.demand st'.demand).trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨vs, evC, hget⟩ := evalExprN_project_w ev
      simp only [callE, addE, mulE, litE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_u8" = qualified "divmod_u8" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, vArg, v256, h1, h2, _, evArg, ev256, cal⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
      obtain ⟨va, vb, _, eva, evb, hbin⟩ := evalExprN_binary_inv evArg
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a hMemA n hn)
      obtain ⟨nb, hbEv, hnb, rfl, ext2⟩ := eval_tArgE_w8_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b hMemB n hn)
      simp only [evalBinOp, Except.ok.injEq] at hbin; subst hbin
      first
      | (rw [← Nat.cast_add] at cal
         obtain ⟨rfl, _, hvsEq⟩ := eval_divmodU8_w fc ww ps (hdem.needDivMod56 (by rw [hs3])) (by unfold natLimit; omega) (le_refl 256) cal.toEvalFn
         have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
         simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
         exact ⟨.lit (.nat ((na + nb) % 256)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) (w := .w8) (wop := .add) haEv hbEv rfl rfl hna hnb,
           .w8 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩)
      | (rw [← Nat.cast_mul] at cal
         have hmulLim : na * nb < natLimit := by
           have := Nat.mul_le_mul (Nat.le_of_lt hna) (Nat.le_of_lt hnb); unfold natLimit; omega
         obtain ⟨rfl, _, hvsEq⟩ := eval_divmodU8_w fc ww ps (hdem.needDivMod56 (by rw [hs3])) hmulLim (le_refl 256) cal.toEvalFn
         have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
         simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
         exact ⟨.lit (.nat ((na * nb) % 256)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) (w := .w8) (wop := .mul) haEv hbEv rfl rfl hna hnb,
           .w8 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩)
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | sub =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ :
          DemandLe s2.demand st'.demand).trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨vs, evC, hget⟩ := evalExprN_project_w ev
      simp only [callE, addE, subE, litE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_u8" = qualified "divmod_u8" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, vArg, v256, h1, h2, _, evArg, ev256, cal⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
      obtain ⟨va256, vb, _, evA256, evb, hsub⟩ := evalExprN_binary_inv evArg
      obtain ⟨va, v256', _, eva, ev256', hadd⟩ := evalExprN_binary_inv evA256
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a hMemA n hn)
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256'
      obtain ⟨nb, hbEv, hnb, rfl, ext2⟩ := eval_tArgE_w8_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b hMemB n hn)
      simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
      simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
      have hcast : (na : F) + ((256 : Nat) : F) - (nb : F) = ((na + 256 - nb : Nat) : F) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      rw [hcast] at cal
      obtain ⟨rfl, _, hvsEq⟩ := eval_divmodU8_w fc ww ps (hdem.needDivMod56 (by rw [hs3])) (by unfold natLimit; omega) (le_refl 256) cal.toEvalFn
      have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hsubEq : (IxCC.Src.Width.w8.size - nb + na) % IxCC.Src.Width.w8.size = (na + 256 - nb) % 256 := by
        simp only [IxCC.Src.Width.size, IxCC.Src.Width.bits]; omega
      exact ⟨.lit (.nat ((na + 256 - nb) % 256)),
        by have hEv := evalRhs_word2_w (P := P) (w := .w8) (wop := .sub) haEv hbEv rfl rfl hna hnb
           simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, hsubEq] using hEv,
        .w8 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | div | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      have hDyn : ∀ {isMod : Bool} {xb : Lower.Expr} {s2 s3 s4 s5 : TState} {tx ty : String},
          TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) b .w8 s1 = .ok (xb, s2) →
          s3 = { s2 with demand := { s2.demand with needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } } →
          tx = localName s3.nextLocal → s4 = { s3 with nextLocal := s3.nextLocal + 1 } →
          ty = localName s4.nextLocal → s5 = { s4 with nextLocal := s4.nextLocal + 1 } →
          TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } .w8 .w8
            (letE tx xa <| letE ty xb <| matchE (vE ty)
              [(.literal 0, if isMod then vE tx else litE 0),
               (.wildcard, .project (callE "divmod_u8" [vE tx, vE ty]) (if isMod then 1 else 0))]) s5 = .ok (res, st') →
          ∃ na nb, a.eval ρ = some (.lit (.nat na)) ∧ b.eval ρ = some (.lit (.nat nb)) ∧
            na < 256 ∧ nb < 256 ∧ r = .field (((if isMod then na % nb else na / nb) : Nat) : F) ∧ Heap.Extends h h' := by
        intro isMod xb s2 s3 s4 s5 tx ty hxb hs3 htx hs4 hty hs5 hco
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
        have hdem3 : DemandLe s3.demand lp.demand := by rw [hs5, hs4] at hdem; exact hdem
        have hdem2 : DemandLe s2.demand lp.demand :=
          (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
            id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ : DemandLe s2.demand s3.demand).trans hdem3
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hle03 : st.nextLocal ≤ s3.nextLocal := by
          rw [hs3]; exact Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        have htxNeTy : tx ≠ ty := by
          rw [htx, hty, hs4]; exact fun heq => Nat.ne_of_lt (Nat.lt_succ_self _) (localName_inj heq)
        simp only [letE, matchE, qualifyExprF, qualifyExpr, qualifyPat,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        obtain ⟨va, h1, eva, evK1⟩ := evalExprN_let_bind_inv ev
        obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
          (fun n hn => hargsOk (by decide) a hMemA n hn)
        obtain ⟨vb, h2, evb, evM⟩ := evalExprN_let_bind_inv evK1
        have henv1 : BEnvRel P cert plan (bigFast P cert) h1 vm ρ ((tx, .field (na : F)) :: locals) :=
          (henv.extend ext1).cons_unused (by rw [htx]; exact allLocalLt_not_mem_w hlocVm hle03)
        obtain ⟨nb, hbEv, hnb, rfl, ext2⟩ := eval_tArgE_w8_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hxb hdem2 henv1 evb
          (fun n hn => hargsOk (by decide) b hMemB n hn)
        obtain ⟨vy', h3, evVy, hbr⟩ := evalExprN_match_lit_wild_inv evM
        simp only [vE, qualifyExpr, Aiur.Generic.Expr.map] at evVy
        obtain ⟨hly, rfl⟩ := evalExprN_var_inv evVy
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hly
        obtain ⟨_, rfl⟩ := hly
        rcases hbr with ⟨h0F, ev0⟩ | ⟨_, evDiv⟩
        · have hnb0 : nb = 0 := fc.toFieldCompatible.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
            (by simpa using Aiur.Value.field.inj h0F)
          subst hnb0
          cases isMod with
          | true =>
            simp only [↓reduceIte, vE, qualifyExpr, Aiur.Generic.Expr.map] at ev0
            obtain ⟨hlx, rfl⟩ := evalExprN_var_inv ev0
            have hne : (ty == tx) = false := beq_false_of_ne htxNeTy.symm
            simp only [List.find?_cons, hne, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
            obtain ⟨_, rfl⟩ := hlx; exact ⟨na, 0, haEv, hbEv, hna, hnb, by simp, ext1.trans ext2⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, litE, qualifyExpr, Aiur.Generic.Expr.map] at ev0
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0; exact ⟨na, 0, haEv, hbEv, hna, hnb, by simp, ext1.trans ext2⟩
        · simp only [callE, vE, qualifyExpr, show qualifyName "divmod_u8" = qualified "divmod_u8" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evDiv
          obtain ⟨vs, evC, hget⟩ := evalExprN_project_raw_w evDiv
          obtain ⟨_, vx', vy'', _, _, _, evX', evY'', cal⟩ := TypedBackward.evalExprN_call2_inv evC
          obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX'
          have hne : (ty == tx) = false := beq_false_of_ne htxNeTy.symm
          simp only [List.find?_cons, hne, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
          obtain ⟨_, rfl⟩ := hlx
          obtain ⟨hly2, rfl⟩ := evalExprN_var_inv evY''
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hly2
          obtain ⟨_, rfl⟩ := hly2
          obtain ⟨rfl, _, hvsEq⟩ := eval_divmodU8_w fc ww ps (hdem3.needDivMod56 (by rw [hs3]))
            (by unfold natLimit; omega) (Nat.le_of_lt hnb) cal.toEvalFn
          have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
          cases isMod with
          | true =>
            simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            exact ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext1.trans ext2⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            exact ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext1.trans ext2⟩
      cases b with
      | lit l =>
        cases l with
        | nat k =>
          have hkEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
          have hk256 : k < 256 := hargsOk (by decide) (.lit (.nat k)) hMemB k hkEv
          have hmodk : k % 256 = k := Nat.mod_eq_of_lt hk256
          dsimp only at hprim; rw [hmodk] at hprim
          by_cases hk0 : (k == 0) = true
          · have hke : k = 0 := beq_iff_eq.mp hk0; subst hke
            simp only [beq_self_eq_true, ↓reduceIte] at hprim
            obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
            first
            | (simp only [seqE, litE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev
               obtain ⟨_, _, eva, ev0⟩ := evalExprN_let_wildcard_inv ev
               obtain ⟨na, haEv, hna, _, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem henv eva
                 (fun n hn => hargsOk (by decide) a hMemA n hn)
               obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
               exact ⟨.lit (.nat 0),
                 by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                   evalRhs_word2_w (P := P) (w := .w8) (wop := .div) haEv hkEv rfl rfl hna hk256,
                 .w8 (by decide), ext1⟩)
            | (obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem henv ev
                 (fun n hn => hargsOk (by decide) a hMemA n hn)
               exact ⟨.lit (.nat na),
                 by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                   evalRhs_word2_w (P := P) (w := .w8) (wop := .mod) haEv hkEv rfl rfl hna hk256,
                 .w8 hna, ext1⟩)
          · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hprim
            by_cases hk1 : (k == 1) = true
            · have hke : k = 1 := beq_iff_eq.mp hk1; subst hke
              simp only [beq_self_eq_true, ↓reduceIte] at hprim
              obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
              first
              | (obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem henv ev
                   (fun n hn => hargsOk (by decide) a hMemA n hn)
                 exact ⟨.lit (.nat (na / 1)),
                   by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                     evalRhs_word2_w (P := P) (w := .w8) (wop := .div) haEv hkEv rfl rfl hna hk256,
                   by rw [Nat.div_one]; exact .w8 hna, ext1⟩)
              | (simp only [seqE, litE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev
                 obtain ⟨_, _, eva, ev0⟩ := evalExprN_let_wildcard_inv ev
                 obtain ⟨na, haEv, hna, _, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem henv eva
                   (fun n hn => hargsOk (by decide) a hMemA n hn)
                 obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
                 exact ⟨.lit (.nat (na % 1)),
                   by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                     evalRhs_word2_w (P := P) (w := .w8) (wop := .mod) haEv hkEv rfl rfl hna hk256,
                   by rw [Nat.mod_one]; exact .w8 (by decide), ext1⟩)
            · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hprim
              obtain ⟨_, s2, h2, hco⟩ := tBind_step_inv hprim
              have hs2 := tMark_inv h2 (fun _ _ => rfl)
              obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
              have hdem1 : DemandLe s1.demand lp.demand :=
                (by rw [hs2]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                  id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ : DemandLe s1.demand st'.demand).trans hdem
              obtain ⟨vs, evC, hget⟩ := evalExprN_project_w ev
              simp only [callE, litE, qualifyExprF, qualifyExpr, show qualifyName "divmod_u8" = qualified "divmod_u8" from rfl,
                Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
              obtain ⟨_, va, vk, _, _, _, eva, evk, cal⟩ := TypedBackward.evalExprN_call2_inv evC
              obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
                (fun n hn => hargsOk (by decide) a hMemA n hn)
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evk
              obtain ⟨rfl, _, hvsEq⟩ := eval_divmodU8_w fc ww ps (hdem.needDivMod56 (by rw [hs2]))
                (by unfold natLimit; omega) (Nat.le_of_lt hk256) cal.toEvalFn
              have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
              first
              | (simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                 exact ⟨.lit (.nat (na / k)),
                   by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                     evalRhs_word2_w (P := P) (w := .w8) (wop := .div) haEv hkEv rfl rfl hna hk256,
                   .w8 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hna), ext1⟩)
              | (simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                 exact ⟨.lit (.nat (na % k)),
                   by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                     evalRhs_word2_w (P := P) (w := .w8) (wop := .mod) haEv hkEv rfl rfl hna hk256,
                   .w8 (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hna), ext1⟩)
        | str _ =>
          obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
          obtain ⟨_, s3, h3, hprim⟩ := tBind_step_inv hprim
          obtain ⟨tx, s4, h4, hprim⟩ := tBind_step_inv hprim
          obtain ⟨ty, s5, h5, hco⟩ := tBind_step_inv hprim
          obtain ⟨htx, hs4⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h4 (fun _ => rfl)
          obtain ⟨hty, hs5⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h5 (fun _ => rfl)
          first
          | (obtain ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext⟩ := hDyn (isMod := false) hxb (tMark_inv h3 (fun _ _ => rfl)) htx hs4 hty hs5 hco
             exact ⟨.lit (.nat (na / nb)),
               by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                 evalRhs_word2_w (P := P) (w := .w8) (wop := .div) haEv hbEv rfl rfl hna hnb,
               .w8 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hna), ext⟩)
          | (obtain ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext⟩ := hDyn (isMod := true) hxb (tMark_inv h3 (fun _ _ => rfl)) htx hs4 hty hs5 hco
             exact ⟨.lit (.nat (na % nb)),
               by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
                 evalRhs_word2_w (P := P) (w := .w8) (wop := .mod) haEv hbEv rfl rfl hna hnb,
               .w8 (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hna), ext⟩)
      | var _ | erased =>
        obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
        obtain ⟨_, s3, h3, hprim⟩ := tBind_step_inv hprim
        obtain ⟨tx, s4, h4, hprim⟩ := tBind_step_inv hprim
        obtain ⟨ty, s5, h5, hco⟩ := tBind_step_inv hprim
        obtain ⟨htx, hs4⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h4 (fun _ => rfl)
        obtain ⟨hty, hs5⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h5 (fun _ => rfl)
        first
        | (obtain ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext⟩ := hDyn (isMod := false) hxb (tMark_inv h3 (fun _ _ => rfl)) htx hs4 hty hs5 hco
           exact ⟨.lit (.nat (na / nb)),
             by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
               evalRhs_word2_w (P := P) (w := .w8) (wop := .div) haEv hbEv rfl rfl hna hnb,
             .w8 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hna), ext⟩)
        | (obtain ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext⟩ := hDyn (isMod := true) hxb (tMark_inv h3 (fun _ _ => rfl)) htx hs4 hty hs5 hco
           exact ⟨.lit (.nat (na % nb)),
             by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
               evalRhs_word2_w (P := P) (w := .w8) (wop := .mod) haEv hbEv rfl rfl hna hnb,
             .w8 (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hna), ext⟩)
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | land | lor | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, fun _ => rfl, id, id, id, id⟩ :
          DemandLe s2.demand st'.demand).trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps (hdem.needU64Bitwise (by rw [hs3]))
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      simp only [callE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, vbit, h2, _, evBit, calToF⟩ := evalExprN_call1_inv ev
      obtain ⟨_, va, vb, h1, h2', _, eva, evb, calBit⟩ := TypedBackward.evalExprN_call2_inv evBit
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a hMemA n hn)
      obtain ⟨nb, hbEv, hnb, rfl, ext2⟩ := eval_tArgE_w8_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b hMemB n hn)
      obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_to_field _ _ r h' calToF.toEvalFn
      first
      | (have hq : qualifyName "UInt8::raw_and" = "UInt8::raw_and" := rfl; rw [hq] at calBit
         obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_raw_and na nb _ _ _ hna hnb calBit.toEvalFn
         exact ⟨.lit (.nat (na &&& nb)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) (w := .w8) (wop := .land) haEv hbEv rfl rfl hna hnb,
           .w8 (Nat.and_lt_two_pow na (n := 8) (show nb < 2 ^ 8 from hnb)), ext1.trans ext2⟩)
      | (have hq : qualifyName "UInt8::raw_or" = "UInt8::raw_or" := rfl; rw [hq] at calBit
         obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_raw_or na nb _ _ _ hna hnb calBit.toEvalFn
         exact ⟨.lit (.nat (na ||| nb)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) (w := .w8) (wop := .lor) haEv hbEv rfl rfl hna hnb,
           .w8 (Nat.or_lt_two_pow (n := 8) (show na < 2 ^ 8 from hna) (show nb < 2 ^ 8 from hnb)), ext1.trans ext2⟩)
      | (have hq : qualifyName "UInt8::raw_xor" = "UInt8::raw_xor" := rfl; rw [hq] at calBit
         obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_raw_xor na nb _ _ _ hna hnb calBit.toEvalFn
         exact ⟨.lit (.nat (na ^^^ nb)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) (w := .w8) (wop := .xor) haEv hbEv rfl rfl hna hnb,
           .w8 (Nat.xor_lt_two_pow (n := 8) (show na < 2 ^ 8 from hna) (show nb < 2 ^ 8 from hnb)), ext1.trans ext2⟩)
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | shiftLeft | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      have hDyn : ∀ {isShr : Bool} {xb : Lower.Expr} {s2 s3 s4 s5 : TState} {tk tp : String},
          TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) b .w8 s1 = .ok (xb, s2) →
          s3 = { s2 with demand := { s2.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } } →
          tk = localName s3.nextLocal → s4 = { s3 with nextLocal := s3.nextLocal + 1 } →
          tp = localName s4.nextLocal → s5 = { s4 with nextLocal := s4.nextLocal + 1 } →
          TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } .w8 .w8
            (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_u8" [xb, litE 8]) <|
             letE tp (callE "pow_56" [litE 2, vE tk]) <|
             if isShr then .project (callE "divmod_u8" [xa, vE tp]) 0
             else .project (callE "divmod_u8" [mulE xa (vE tp), litE 256]) 1) s5 = .ok (res, st') →
          ∃ na nb, a.eval ρ = some (.lit (.nat na)) ∧ b.eval ρ = some (.lit (.nat nb)) ∧
            na < 256 ∧ nb < 256 ∧
            r = .field (((if isShr then na >>> (nb % 8) else (na <<< (nb % 8)) % 256) : Nat) : F) ∧
            Heap.Extends h h' := by
        intro isShr xb s2 s3 s4 s5 tk tp hxb hs3 htk hs4 htp hs5 hco
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
        have hdem3 : DemandLe s3.demand lp.demand := by rw [hs5, hs4] at hdem; exact hdem
        have hdem2 : DemandLe s2.demand lp.demand :=
          (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
            fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ : DemandLe s2.demand s3.demand).trans hdem3
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hle03 : st.nextLocal ≤ s3.nextLocal := by
          rw [hs3]; exact Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        have hle04 : st.nextLocal ≤ s4.nextLocal := by rw [hs4]; dsimp only; omega
        simp only [letE, callE, mulE, litE, vE, qualifyExprF, qualifyExpr, qualifyPat,
          show qualifyName "divmod_u8" = qualified "divmod_u8" from rfl,
          show qualifyName "pow_56" = qualified "pow_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        obtain ⟨_, vk, h1, evDm1, evK1⟩ := evalExprN_let_wild_tuple2_w ev
        obtain ⟨_, vb, v8, _, _, _, evb, ev8, calDm1⟩ := TypedBackward.evalExprN_call2_inv evDm1
        obtain ⟨nb, hbEv, hnb, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hxb hdem2 henv evb
          (fun n hn => hargsOk (by decide) b hMemB n hn)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev8
        obtain ⟨rfl, _, hdm1Eq⟩ := eval_divmodU8_w fc ww ps (hdem3.needDivMod56 (by rw [hs3]))
          (by unfold natLimit; omega) (by decide : 8 ≤ 256) calDm1.toEvalFn
        simp only [Aiur.Value.tuple.injEq, List.cons.injEq, and_true] at hdm1Eq
        obtain ⟨_, rfl⟩ := hdm1Eq
        obtain ⟨vp, h2, evPow, evRes⟩ := evalExprN_let_bind_inv evK1
        obtain ⟨_, v2, vk', _, _, _, ev2, evk', calPow⟩ := TypedBackward.evalExprN_call2_inv evPow
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
        obtain ⟨hlk, rfl⟩ := evalExprN_var_inv evk'
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlk
        obtain ⟨_, rfl⟩ := hlk
        have hshLt : nb % 8 < 8 := Nat.mod_lt nb (by decide)
        obtain ⟨rfl, _, rfl⟩ := eval_pow56_w fc ww ps
          (hdem3.needPow56 (by rw [hs3])) (hdem3.needDivMod56 (by rw [hs3])) (hdem3.needMul56 (by rw [hs3]))
          (hdem3.needCheckU56 (by rw [hs3])) (hdem3.needCheckU24 (by rw [hs3])) (hdem3.needSubBorrow56 (by rw [hs3]))
          (by unfold natLimit; omega) (by unfold natLimit; omega) calPow.toEvalFn
        have hp256 : 2 ^ (nb % 8) ≤ 256 := by
          have : 2 ^ (nb % 8) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have henv2 : BEnvRel P cert plan (bigFast P cert) h2 vm ρ
            ((tp, .field ((2 ^ (nb % 8) : Nat) : F)) :: (tk, .field ((nb % 8 : Nat) : F)) :: locals) :=
          ((henv.extend ext1).cons_unused (by rw [htk]; exact allLocalLt_not_mem_w hlocVm hle03)).cons_unused
            (by rw [htp]; exact allLocalLt_not_mem_w hlocVm hle04)
        cases isShr with
        | true =>
          simp only [↓reduceIte] at evRes
          obtain ⟨vs, evC, hget⟩ := evalExprN_project_w evRes
          simp only [qualifyExprF, qualifyExpr,
            show qualifyName "divmod_u8" = qualified "divmod_u8" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
          obtain ⟨_, va, vp', _, _, _, eva, evp', calDm2⟩ := TypedBackward.evalExprN_call2_inv evC
          obtain ⟨na, haEv, hna, rfl, ext2⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv2 eva
            (fun n hn => hargsOk (by decide) a hMemA n hn)
          obtain ⟨hlp, rfl⟩ := evalExprN_var_inv evp'
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlp
          obtain ⟨_, rfl⟩ := hlp
          obtain ⟨rfl, _, hvsEq⟩ := eval_divmodU8_w fc ww ps (hdem3.needDivMod56 (by rw [hs3]))
            (by unfold natLimit; omega) hp256 calDm2.toEvalFn
          have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          exact ⟨na, nb, haEv, hbEv, hna, hnb, by rw [Nat.shiftRight_eq_div_pow]; rfl, ext1.trans ext2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at evRes
          obtain ⟨vs, evC, hget⟩ := evalExprN_project_w evRes
          simp only [qualifyExprF, qualifyExpr,
            show qualifyName "divmod_u8" = qualified "divmod_u8" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
          obtain ⟨_, vprod, v256, _, _, _, evProd, ev256, calDm2⟩ := TypedBackward.evalExprN_call2_inv evC
          obtain ⟨va, vp', _, eva, evp', hmul⟩ := evalExprN_binary_inv evProd
          obtain ⟨na, haEv, hna, rfl, ext2⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv2 eva
            (fun n hn => hargsOk (by decide) a hMemA n hn)
          obtain ⟨hlp, rfl⟩ := evalExprN_var_inv evp'
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlp
          obtain ⟨_, rfl⟩ := hlp
          simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
          rw [← Nat.cast_mul] at calDm2
          have hprodLim : na * 2 ^ (nb % 8) < natLimit := by
            have := Nat.mul_le_mul (Nat.le_of_lt hna) hp256; unfold natLimit; omega
          obtain ⟨rfl, _, hvsEq⟩ := eval_divmodU8_w fc ww ps (hdem3.needDivMod56 (by rw [hs3]))
            hprodLim (le_refl 256) calDm2.toEvalFn
          have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          exact ⟨na, nb, haEv, hbEv, hna, hnb, by rw [Nat.shiftLeft_eq]; rfl, ext1.trans ext2⟩
      cases b with
      | lit l =>
        cases l with
        | nat k =>
          have hkEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
          have hk256 : k < 256 := hargsOk (by decide) (.lit (.nat k)) hMemB k hkEv
          simp only [hk256, ↓reduceIte] at hprim
          by_cases hs0 : (k % 8 == 0) = true
          · have hsh0 : k % 8 = 0 := beq_iff_eq.mp hs0
            simp only [hs0, ↓reduceIte] at hprim
            obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
            obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem henv ev
              (fun n hn => hargsOk (by decide) a hMemA n hn)
            first
            | exact ⟨.lit (.nat na),
                by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits,
                    hsh0, Nat.mod_eq_of_lt hna] using
                  evalRhs_word2_w (P := P) (w := .w8) (wop := .shiftLeft) haEv hkEv rfl rfl hna hk256,
                .w8 hna, ext1⟩
            | exact ⟨.lit (.nat na),
                by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hsh0] using
                  evalRhs_word2_w (P := P) (w := .w8) (wop := .shiftRight) haEv hkEv rfl rfl hna hk256,
                .w8 hna, ext1⟩
          · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨_, s2, h2, hco⟩ := tBind_step_inv hprim
            have hs2 := tMark_inv h2 (fun _ _ => rfl)
            obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
            have hdem1 : DemandLe s1.demand lp.demand :=
              (by rw [hs2]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ : DemandLe s1.demand st'.demand).trans hdem
            have hp256 : 2 ^ (k % 8) ≤ 256 := by
              have : k % 8 < 8 := Nat.mod_lt k (by decide)
              have : 2 ^ (k % 8) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega); omega
            obtain ⟨vs, evC, hget⟩ := evalExprN_project_w ev
            simp only [callE, mulE, litE, qualifyExprF, qualifyExpr,
              show qualifyName "divmod_u8" = qualified "divmod_u8" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
            obtain ⟨_, v1, v2, _, _, _, ev1, ev2, cal⟩ := TypedBackward.evalExprN_call2_inv evC
            first
            | (obtain ⟨va, vp, _, eva, evp, hmul⟩ := evalExprN_binary_inv ev1
               obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
                 (fun n hn => hargsOk (by decide) a hMemA n hn)
               obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evp
               obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
               simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
               rw [← Nat.cast_mul] at cal
               have hprodLim : na * 2 ^ (k % 8) < natLimit := by
                 have := Nat.mul_le_mul (Nat.le_of_lt hna) hp256; unfold natLimit; omega
               obtain ⟨rfl, _, hvsEq⟩ := eval_divmodU8_w fc ww ps (hdem.needDivMod56 (by rw [hs2])) hprodLim (le_refl 256) cal.toEvalFn
               have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
               simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
               exact ⟨.lit (.nat ((na <<< (k % 8)) % 256)),
                 by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
                   evalRhs_word2_w (P := P) (w := .w8) (wop := .shiftLeft) haEv hkEv rfl rfl hna hk256,
                 by rw [Nat.shiftLeft_eq]; exact .w8 (Nat.mod_lt _ (by decide)), ext1⟩)
            | (obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv ev1
                 (fun n hn => hargsOk (by decide) a hMemA n hn)
               obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
               obtain ⟨rfl, _, hvsEq⟩ := eval_divmodU8_w fc ww ps (hdem.needDivMod56 (by rw [hs2]))
                 (by unfold natLimit; omega) hp256 cal.toEvalFn
               have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
               simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
               exact ⟨.lit (.nat (na >>> (k % 8))),
                 by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
                   evalRhs_word2_w (P := P) (w := .w8) (wop := .shiftRight) haEv hkEv rfl rfl hna hk256,
                 by rw [Nat.shiftRight_eq_div_pow]; exact .w8 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hna), ext1⟩)
        | str _ =>
          obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
          obtain ⟨_, s3, h3, hprim⟩ := tBind_step_inv hprim
          obtain ⟨tk, s4, h4, hprim⟩ := tBind_step_inv hprim
          obtain ⟨tp, s5, h5, hco⟩ := tBind_step_inv hprim
          obtain ⟨htk, hs4⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h4 (fun _ => rfl)
          obtain ⟨htp, hs5⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h5 (fun _ => rfl)
          first
          | (obtain ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext⟩ := hDyn (isShr := false) hxb (tMark_inv h3 (fun _ _ => rfl)) htk hs4 htp hs5 hco
             exact ⟨.lit (.nat ((na <<< (nb % 8)) % 256)),
               by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
                 evalRhs_word2_w (P := P) (w := .w8) (wop := .shiftLeft) haEv hbEv rfl rfl hna hnb,
               .w8 (Nat.mod_lt _ (by decide)), ext⟩)
          | (obtain ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext⟩ := hDyn (isShr := true) hxb (tMark_inv h3 (fun _ _ => rfl)) htk hs4 htp hs5 hco
             exact ⟨.lit (.nat (na >>> (nb % 8))),
               by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
                 evalRhs_word2_w (P := P) (w := .w8) (wop := .shiftRight) haEv hbEv rfl rfl hna hnb,
               .w8 (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hna), ext⟩)
      | var _ | erased =>
        obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
        obtain ⟨_, s3, h3, hprim⟩ := tBind_step_inv hprim
        obtain ⟨tk, s4, h4, hprim⟩ := tBind_step_inv hprim
        obtain ⟨tp, s5, h5, hco⟩ := tBind_step_inv hprim
        obtain ⟨htk, hs4⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h4 (fun _ => rfl)
        obtain ⟨htp, hs5⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h5 (fun _ => rfl)
        first
        | (obtain ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext⟩ := hDyn (isShr := false) hxb (tMark_inv h3 (fun _ _ => rfl)) htk hs4 htp hs5 hco
           exact ⟨.lit (.nat ((na <<< (nb % 8)) % 256)),
             by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
               evalRhs_word2_w (P := P) (w := .w8) (wop := .shiftLeft) haEv hbEv rfl rfl hna hnb,
             .w8 (Nat.mod_lt _ (by decide)), ext⟩)
        | (obtain ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext⟩ := hDyn (isShr := true) hxb (tMark_inv h3 (fun _ _ => rfl)) htk hs4 htp hs5 hco
           exact ⟨.lit (.nat (na >>> (nb % 8))),
             by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
               evalRhs_word2_w (P := P) (w := .w8) (wop := .shiftRight) haEv hbEv rfl rfl hna hnb,
             .w8 (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hna), ext⟩)
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hco⟩ := tBind_step_inv hprim
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      simp only [subE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨v255, va, _, ev255, eva, hsub⟩ := evalExprN_binary_inv ev
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev255
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a List.mem_cons_self) (hnoObj a List.mem_cons_self)
        (hu32Mem List.mem_cons_self) hxa hdem henv eva (fun n hn => hargsOk (by decide) a List.mem_cons_self n hn)
      simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
      have hxor : 255 ^^^ na = 255 - na :=
        TypedBackward.WordSupport.allOnes_xor_eq_sub (k := 8) (show na < 2 ^ 8 from hna)
      have hcast : ((255 : Nat) : F) - (na : F) = ((255 - na : Nat) : F) := by rw [Nat.cast_sub (by omega)]
      exact ⟨.lit (.nat (255 - na)),
        by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hxor] using
          evalRhs_word1_w (P := P) (w := .w8) (wop := .complement) haEv rfl rfl (Or.inr hna),
        by rw [hcast]; exact .w8 (by omega), ext1⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨tmp, s2, h2, hco⟩ := tBind_step_inv hprim
      obtain ⟨_, hs2⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h2 (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem1 : DemandLe s1.demand lp.demand := by rw [hs2] at hdem; exact hdem
      simp only [letE, matchE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨va, h1, eva, evM⟩ := evalExprN_let_bind_inv ev
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a List.mem_cons_self) (hnoObj a List.mem_cons_self)
        (hu32Mem List.mem_cons_self) hxa hdem1 henv eva (fun n hn => hargsOk (by decide) a List.mem_cons_self n hn)
      obtain ⟨va', _, evV, hbr⟩ := evalExprN_match_lit_wild_inv evM
      simp only [vE, qualifyExpr, Aiur.Generic.Expr.map] at evV
      obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨_, rfl⟩ := hl
      rcases hbr with ⟨h0F, ev0⟩ | ⟨hne0F, evSub⟩
      · have h0 : na = 0 := fc.toFieldCompatible.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
          (by simpa using Aiur.Value.field.inj h0F)
        subst h0
        simp only [litE, qualifyExpr, Aiur.Generic.Expr.map] at ev0
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
        exact ⟨.lit (.nat 0),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
            evalRhs_word1_w (P := P) (w := .w8) (wop := .neg) haEv rfl rfl (Or.inr hna),
          .w8 (by decide), ext1⟩
      · have hpos : 0 < na := by
          by_contra hle
          have h0 : na = 0 := by omega
          exact hne0F (by rw [h0])
        simp only [subE, vE, litE, qualifyExpr, Aiur.Generic.Expr.map] at evSub
        obtain ⟨v256, va2, _, ev256, evV2, hsub⟩ := evalExprN_binary_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evV2
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
        obtain ⟨_, rfl⟩ := hl2
        simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
        have hcast : ((256 : Nat) : F) - (na : F) = ((256 - na : Nat) : F) := by rw [Nat.cast_sub (by omega)]
        have hmod : (256 - na) % 256 = 256 - na := Nat.mod_eq_of_lt (by omega)
        exact ⟨.lit (.nat (256 - na)),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hmod] using
            evalRhs_word1_w (P := P) (w := .w8) (wop := .neg) haEv rfl rfl (Or.inr hna),
          by rw [hcast]; exact .w8 (by omega), ext1⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      have hMemA : a ∈ [a] := List.mem_cons_self
      cases w' with
      | w8 =>
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
        obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem henv ev
          (fun n hn => hargsOk (by decide) a hMemA n hn)
        exact ⟨.lit (.nat na),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, Nat.mod_eq_of_lt hna] using
            evalRhs_word1_w (P := P) (w := .w8) (wop := .convert .w8) haEv rfl rfl (Or.inr hna),
          .w8 hna, ext1⟩
      | w16 =>
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
        obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem henv ev
          (fun n hn => hargsOk (by decide) a hMemA n hn)
        have hna16 : na < 65536 := by omega
        exact ⟨.lit (.nat na),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, Nat.mod_eq_of_lt hna16] using
            evalRhs_word1_w (P := P) (w := .w8) (wop := .convert .w16) haEv rfl rfl (Or.inr hna),
          .w16 hna16, ext1⟩
      | w32 =>
        obtain ⟨xc, s2, hco1, hco2⟩ := tBind_step_inv hprim
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco2
        have hdem1 := (TypedBackward.coerceE_spec hco1).1.demand.trans hdem
        refine eval_coerceE_base_word (fromR := .w8) (toR := .w32) fc ww ps
          ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ => Or.inl (fun h => (nomatch h))⟩
          (fun _ => hu32Tier (Or.inr rfl)) hco1 hdem ev
          (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 (.convert .w32)) [a]) = .ok v ∧ ∃ n, v = .lit (.nat n) ∧ n < U32.base)
          (fun w0 hm _ eva => by
            obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a hMemA n hn)
            have hna32 : na < U32.base := Nat.lt_trans hna (by decide)
            exact ⟨.lit (.nat na),
              ⟨by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base, Nat.mod_eq_of_lt hna32] using
                evalRhs_word1_w (P := P) (w := .w8) (wop := .convert .w32) haEv rfl rfl (Or.inr hna),
               na, rfl, hna32⟩,
              .w8 hna, ext1⟩)
          (fun v ⟨_, n, hv, hn32⟩ => by subst hv; exact coerceTargetOk_word_w (w := .w32) (by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using hn32))
        |>.imp fun v ⟨⟨hev, _⟩, hb, ext⟩ => ⟨hev, hb, ext⟩
      | w64 =>
        obtain ⟨xc, s2, hco1, hco2⟩ := tBind_step_inv hprim
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco2
        have hdem1 := (TypedBackward.coerceE_spec hco1).1.demand.trans hdem
        refine eval_coerceE_base_word (fromR := .w8) (toR := .w64) fc ww ps
          ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ => Or.inl (fun h => (nomatch h))⟩
          (fun h => nomatch h) hco1 hdem ev
          (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 (.convert .w64)) [a]) = .ok v ∧ ∃ n, v = .lit (.nat n) ∧ n < U64.base)
          (fun w0 hm _ eva => by
            obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w8_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a hMemA n hn)
            have hna64 : na < U64.base := Nat.lt_trans hna (by decide)
            exact ⟨.lit (.nat na),
              ⟨by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base, Nat.mod_eq_of_lt hna64] using
                evalRhs_word1_w (P := P) (w := .w8) (wop := .convert .w64) haEv rfl rfl (Or.inr hna),
               na, rfl, hna64⟩,
              .w8 hna, ext1⟩)
          (fun v ⟨_, n, hv, hn64⟩ => by subst hv; exact coerceTargetOk_word_w (w := .w64) (by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using hn64))
        |>.imp fun v ⟨⟨hev, _⟩, hb, ext⟩ => ⟨hev, hb, ext⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))

set_option maxHeartbeats 800000 in
private theorem eval_tPrimE_w16_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {vm : BVarMap} {wop : IxCC.Src.WordOp} {as : List Arg}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hnoToNat : wop ≠ .toNat)
    (hnoBig : ∀ a ∈ as, isBigVarArgPub vm a = false)
    (hnoObj : ∀ a ∈ as, isObjArgPub vm a = false)
    (hu32Tier : ((∃ a ∈ as, ∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ wop.resultWidth .w16 = .w32) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hargsOk : TypedBackward.WordSupport.WordArgsOk .w16 wop ρ as)
    (hprim : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched }
      (bvmToTvmPub vm) (.word .w16 wop) as (wordOutRepW .w16 wop) st = .ok (res, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ v, Fir.evalRhs P ρ (.prim (.word .w16 wop) as) = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (.base (wordOutRepW .w16 wop)) v r ∧ Heap.Extends h h' := by
  have hu32Mem : ∀ {a0 : Arg}, a0 ∈ as →
      (∃ x nx, a0 = .var x ∧ vm.lookup x = some (nx, .base .w32)) → lp.tier = .u32 ∨ lp.tier = .u64 :=
    fun ha h32 => hu32Tier (Or.inl ⟨_, ha, h32⟩)
  unfold TypedLower.tPrimE at hprim
  cases wop with
  | toNat => exact False.elim (hnoToNat rfl)
  | decEq | decLt | decLe | mulWideLo | mulWideHi
  | clz64 | divWideQ | divWideR | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    dsimp only at hprim; exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | ofNat =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · split at hprim
      · rename_i n
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
        exact ⟨.lit (.nat (n % 65536)),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
            evalRhs_word1_w (P := P) (w := .w16) (wop := .ofNat) (a := .lit (.nat n)) rfl rfl rfl (Or.inl rfl),
          .w16 (Nat.mod_lt n (by decide)), Heap.Extends.refl _⟩
      · have hMemA : a ∈ [a] := List.mem_cons_self
        obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
        obtain ⟨_, s2, h2, hco⟩ := tBind_step_inv hprim
        have hs2 := tMark_inv h2 (fun _ _ => rfl)
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
        have hdem1 : DemandLe s1.demand lp.demand :=
          (by rw [hs2]; constructor <;> (first | exact id | exact (fun _ => rfl)) : DemandLe s1.demand st'.demand).trans hdem
        obtain ⟨vs, evC, hget⟩ := evalExprN_project_w ev
        simp only [callE, litE, qualifyExprF, qualifyExpr, show qualifyName "divmod_56" = qualified "divmod_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
        obtain ⟨_, va, v65, _, _, _, eva, ev65, cal⟩ := TypedBackward.evalExprN_call2_inv evC
        obtain ⟨na, haEv, hnaLim, rfl, ext1⟩ := eval_tArgE_natLimit_w fc ww ps
          (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
        obtain ⟨rfl, _, hvsEq⟩ := eval_divmod56_w fc ww ps
          (hdem.needDivMod56 (by rw [hs2])) (hdem.needMul56 (by rw [hs2]))
          (hdem.needCheckU56 (by rw [hs2])) (hdem.needCheckU24 (by rw [hs2])) (hdem.needSubBorrow56 (by rw [hs2]))
          hnaLim (by unfold natLimit; omega) cal.toEvalFn
        have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        exact ⟨.lit (.nat (na % 65536)),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
            evalRhs_word1_w (P := P) (w := .w16) (wop := .ofNat) haEv rfl rfl (Or.inl rfl),
          .w16 (Nat.mod_lt na (by decide)), ext1⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | add | mul =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ : DemandLe s2.demand st'.demand).trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      have hdm56 : lp.demand.needDivMod56 = true := hdem.needDivMod56 (by rw [hs3])
      have hm56 : lp.demand.needMul56 = true := hdem.needMul56 (by rw [hs3])
      have hu56 : lp.demand.needCheckU56 = true := hdem.needCheckU56 (by rw [hs3])
      have hu24 : lp.demand.needCheckU24 = true := hdem.needCheckU24 (by rw [hs3])
      have hsb56 : lp.demand.needSubBorrow56 = true := hdem.needSubBorrow56 (by rw [hs3])
      obtain ⟨vs, evC, hget⟩ := evalExprN_project_w ev
      simp only [callE, addE, mulE, litE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_56" = qualified "divmod_56" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, vArg, v65, _, _, _, evArg, ev65, cal⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
      obtain ⟨va, vb, _, eva, evb, hbin⟩ := evalExprN_binary_inv evArg
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a hMemA n hn)
      obtain ⟨nb, hbEv, hnb, rfl, ext2⟩ := eval_tArgE_w16_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b hMemB n hn)
      simp only [evalBinOp, Except.ok.injEq] at hbin; subst hbin
      first
      | (rw [← Nat.cast_add] at cal
         obtain ⟨rfl, _, hvsEq⟩ := eval_divmod56_w fc ww ps hdm56 hm56 hu56 hu24 hsb56 (by unfold natLimit; omega) (by unfold natLimit; omega) cal.toEvalFn
         have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
         simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
         exact ⟨.lit (.nat ((na + nb) % 65536)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) (w := .w16) (wop := .add) haEv hbEv rfl rfl hna hnb,
           .w16 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩)
      | (rw [← Nat.cast_mul] at cal
         have hmulLim : na * nb < natLimit := by
           have := Nat.mul_le_mul (Nat.le_of_lt hna) (Nat.le_of_lt hnb); unfold natLimit; omega
         obtain ⟨rfl, _, hvsEq⟩ := eval_divmod56_w fc ww ps hdm56 hm56 hu56 hu24 hsb56 hmulLim (by unfold natLimit; omega) cal.toEvalFn
         have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
         simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
         exact ⟨.lit (.nat ((na * nb) % 65536)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) (w := .w16) (wop := .mul) haEv hbEv rfl rfl hna hnb,
           .w16 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩)
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | sub =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hco⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ : DemandLe s2.demand st'.demand).trans hdem
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      have hdm56 : lp.demand.needDivMod56 = true := hdem.needDivMod56 (by rw [hs3])
      have hm56 : lp.demand.needMul56 = true := hdem.needMul56 (by rw [hs3])
      have hu56 : lp.demand.needCheckU56 = true := hdem.needCheckU56 (by rw [hs3])
      have hu24 : lp.demand.needCheckU24 = true := hdem.needCheckU24 (by rw [hs3])
      have hsb56 : lp.demand.needSubBorrow56 = true := hdem.needSubBorrow56 (by rw [hs3])
      obtain ⟨vs, evC, hget⟩ := evalExprN_project_w ev
      simp only [callE, addE, subE, litE, qualifyExprF, qualifyExpr,
        show qualifyName "divmod_56" = qualified "divmod_56" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, vArg, v65, _, _, _, evArg, ev65, cal⟩ := TypedBackward.evalExprN_call2_inv evC
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
      obtain ⟨va65, vb, _, evA65, evb, hsub⟩ := evalExprN_binary_inv evArg
      obtain ⟨va, v65', _, eva, ev65', hadd⟩ := evalExprN_binary_inv evA65
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a hMemA n hn)
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65'
      obtain ⟨nb, hbEv, hnb, rfl, ext2⟩ := eval_tArgE_w16_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hxb hdem2 (henv.extend ext1) evb
        (fun n hn => hargsOk (by decide) b hMemB n hn)
      simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
      simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
      have hcast : (na : F) + ((65536 : Nat) : F) - (nb : F) = ((na + 65536 - nb : Nat) : F) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      rw [hcast] at cal
      obtain ⟨rfl, _, hvsEq⟩ := eval_divmod56_w fc ww ps hdm56 hm56 hu56 hu24 hsb56 (by unfold natLimit; omega) (by unfold natLimit; omega) cal.toEvalFn
      have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hsubEq : (IxCC.Src.Width.w16.size - nb + na) % IxCC.Src.Width.w16.size = (na + 65536 - nb) % 65536 := by
        simp only [IxCC.Src.Width.size, IxCC.Src.Width.bits]; omega
      exact ⟨.lit (.nat ((na + 65536 - nb) % 65536)),
        by have hEv := evalRhs_word2_w (P := P) (w := .w16) (wop := .sub) haEv hbEv rfl rfl hna hnb
           simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, hsubEq] using hEv,
        .w16 (Nat.mod_lt _ (by decide)), ext1.trans ext2⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | div | mod =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hprim⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      obtain ⟨tx, s4, h4, hprim⟩ := tBind_step_inv hprim
      obtain ⟨ty, s5, h5, hco⟩ := tBind_step_inv hprim
      obtain ⟨htx, hs4⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h4 (fun _ => rfl)
      obtain ⟨hty, hs5⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h5 (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem3 : DemandLe s3.demand lp.demand := by rw [hs5, hs4] at hdem; exact hdem
      have hdem2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ : DemandLe s2.demand s3.demand).trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hle03 : st.nextLocal ≤ s3.nextLocal := by
        rw [hs3]; exact Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
      have htxNeTy : tx ≠ ty := by
        rw [htx, hty, hs4]; exact fun heq => Nat.ne_of_lt (Nat.lt_succ_self _) (localName_inj heq)
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      simp only [letE, matchE, qualifyExprF, qualifyExpr, qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨va, h1, eva, evK1⟩ := evalExprN_let_bind_inv ev
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a hMemA n hn)
      obtain ⟨vb, h2, evb, evM⟩ := evalExprN_let_bind_inv evK1
      have henv1 : BEnvRel P cert plan (bigFast P cert) h1 vm ρ ((tx, .field (na : F)) :: locals) :=
        (henv.extend ext1).cons_unused (by rw [htx]; exact allLocalLt_not_mem_w hlocVm hle03)
      obtain ⟨nb, hbEv, hnb, rfl, ext2⟩ := eval_tArgE_w16_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hxb hdem2 henv1 evb
        (fun n hn => hargsOk (by decide) b hMemB n hn)
      obtain ⟨vy', h3, evVy, hbr⟩ := evalExprN_match_lit_wild_inv evM
      simp only [vE, qualifyExpr, Aiur.Generic.Expr.map] at evVy
      obtain ⟨hly, rfl⟩ := evalExprN_var_inv evVy
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hly
      obtain ⟨_, rfl⟩ := hly
      rcases hbr with ⟨h0F, ev0⟩ | ⟨_, evDiv⟩
      · have hnb0 : nb = 0 := fc.toFieldCompatible.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
          (by simpa using Aiur.Value.field.inj h0F)
        subst hnb0
        first
        | (simp only [litE, qualifyExpr, Aiur.Generic.Expr.map] at ev0
           obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
           exact ⟨.lit (.nat 0),
             by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
               evalRhs_word2_w (P := P) (w := .w16) (wop := .div) haEv hbEv rfl rfl hna hnb,
             .w16 (by decide), ext1.trans ext2⟩)
        | (simp only [vE, qualifyExpr, Aiur.Generic.Expr.map] at ev0
           obtain ⟨hlx, rfl⟩ := evalExprN_var_inv ev0
           have hne : (ty == tx) = false := beq_false_of_ne htxNeTy.symm
           simp only [List.find?_cons, hne, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
           obtain ⟨_, rfl⟩ := hlx
           exact ⟨.lit (.nat na),
             by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
               evalRhs_word2_w (P := P) (w := .w16) (wop := .mod) haEv hbEv rfl rfl hna hnb,
             .w16 hna, ext1.trans ext2⟩)
      · simp only [callE, vE, qualifyExpr, show qualifyName "divmod_56" = qualified "divmod_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evDiv
        obtain ⟨vs, evC, hget⟩ := evalExprN_project_raw_w evDiv
        obtain ⟨_, vx', vy'', _, _, _, evX', evY'', cal⟩ := TypedBackward.evalExprN_call2_inv evC
        obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX'
        have hne : (ty == tx) = false := beq_false_of_ne htxNeTy.symm
        simp only [List.find?_cons, hne, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
        obtain ⟨_, rfl⟩ := hlx
        obtain ⟨hly2, rfl⟩ := evalExprN_var_inv evY''
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hly2
        obtain ⟨_, rfl⟩ := hly2
        obtain ⟨rfl, _, hvsEq⟩ := eval_divmod56_w fc ww ps
          (hdem3.needDivMod56 (by rw [hs3])) (hdem3.needMul56 (by rw [hs3]))
          (hdem3.needCheckU56 (by rw [hs3])) (hdem3.needCheckU24 (by rw [hs3])) (hdem3.needSubBorrow56 (by rw [hs3]))
          (by unfold natLimit; omega) (by unfold natLimit; omega) cal.toEvalFn
        have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
        first
        | (simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
           exact ⟨.lit (.nat (na / nb)),
             by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
               evalRhs_word2_w (P := P) (w := .w16) (wop := .div) haEv hbEv rfl rfl hna hnb,
             .w16 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hna), ext1.trans ext2⟩)
        | (simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
           exact ⟨.lit (.nat (na % nb)),
             by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val] using
               evalRhs_word2_w (P := P) (w := .w16) (wop := .mod) haEv hbEv rfl rfl hna hnb,
             .w16 (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hna), ext1.trans ext2⟩)
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | land | lor | xor =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
      obtain ⟨_, s3, h3, hprim⟩ := tBind_step_inv hprim
      have hs3 := tMark_inv h3 (fun _ _ => rfl)
      obtain ⟨ahi, s4, h4, hprim⟩ := tBind_step_inv hprim
      obtain ⟨alo, s5, h5, hprim⟩ := tBind_step_inv hprim
      obtain ⟨bhi, s6, h6, hprim⟩ := tBind_step_inv hprim
      obtain ⟨blo, s7, h7, hco⟩ := tBind_step_inv hprim
      obtain ⟨hahi, hs4⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h4 (fun _ => rfl)
      obtain ⟨halo, hs5⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h5 (fun _ => rfl)
      obtain ⟨hbhi, hs6⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h6 (fun _ => rfl)
      obtain ⟨hblo, hs7⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h7 (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem3 : DemandLe s3.demand lp.demand := by rw [hs7, hs6, hs5, hs4] at hdem; exact hdem
      have hdem2 : DemandLe s2.demand lp.demand :=
        (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          id, id, id, id, id, id, id, id, id, id, id, fun _ => rfl, id, id, id, id⟩ : DemandLe s2.demand s3.demand).trans hdem3
      have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
      have hu64 : lp.tier = .u64 := tier_eq_u64_of_needU64Bitwise_big ps (hdem3.needU64Bitwise (by rw [hs3]))
      have hdm56 : lp.demand.needDivMod56 = true := hdem3.needDivMod56 (by rw [hs3])
      have hle03 : st.nextLocal ≤ s3.nextLocal := by
        rw [hs3]; exact Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
      have hle04 : st.nextLocal ≤ s4.nextLocal := by rw [hs4]; dsimp only; omega
      have hne4 : blo ≠ bhi ∧ blo ≠ alo ∧ blo ≠ ahi ∧ bhi ≠ alo ∧ bhi ≠ ahi ∧ alo ≠ ahi := by
        rw [hahi, halo, hbhi, hblo, hs6, hs5, hs4]; dsimp only
        refine ⟨fun h => by have := localName_inj h; omega, fun h => by have := localName_inj h; omega,
          fun h => by have := localName_inj h; omega, fun h => by have := localName_inj h; omega,
          fun h => by have := localName_inj h; omega, fun h => by have := localName_inj h; omega⟩
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      simp only [addE, mulE, litE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
        show qualifyName "divmod_u8" = qualified "divmod_u8" from rfl,
        show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨vahi, valo, h1, evDmA, evK1⟩ := evalExprN_let_tuple2_w ev
      obtain ⟨_, va, v256a, _, _, _, eva, ev256a, calDmA⟩ := TypedBackward.evalExprN_call2_inv evDmA
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
        (fun n hn => hargsOk (by decide) a hMemA n hn)
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256a
      obtain ⟨rfl, _, hdmAEq⟩ := eval_divmodU8_w fc ww ps hdm56 (by unfold natLimit; omega) (le_refl 256) calDmA.toEvalFn
      simp only [Aiur.Value.tuple.injEq, List.cons.injEq, and_true] at hdmAEq
      obtain ⟨rfl, rfl⟩ := hdmAEq
      obtain ⟨vbhi, vblo, h2, evDmB, evAdd⟩ := evalExprN_let_tuple2_w evK1
      have henv1 : BEnvRel P cert plan (bigFast P cert) h1 vm ρ
          ((ahi, .field ((na / 256 : Nat) : F)) :: (alo, .field ((na % 256 : Nat) : F)) :: locals) :=
        ((henv.extend ext1).cons_unused (by rw [halo]; exact allLocalLt_not_mem_w hlocVm hle04)).cons_unused
          (by rw [hahi]; exact allLocalLt_not_mem_w hlocVm hle03)
      obtain ⟨_, vb, v256b, _, _, _, evb, ev256b, calDmB⟩ := TypedBackward.evalExprN_call2_inv evDmB
      obtain ⟨nb, hbEv, hnb, rfl, ext2⟩ := eval_tArgE_w16_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hxb hdem2 henv1 evb
        (fun n hn => hargsOk (by decide) b hMemB n hn)
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256b
      obtain ⟨rfl, _, hdmBEq⟩ := eval_divmodU8_w fc ww ps hdm56 (by unfold natLimit; omega) (le_refl 256) calDmB.toEvalFn
      simp only [Aiur.Value.tuple.injEq, List.cons.injEq, and_true] at hdmBEq
      obtain ⟨rfl, rfl⟩ := hdmBEq
      obtain ⟨vLo, vHiMul, _, evLo, evHiMul, hadd⟩ := evalExprN_binary_inv evAdd
      obtain ⟨_, vbl, _, _, evBitLo, calTFLo⟩ := evalExprN_call1_inv evLo
      obtain ⟨_, vAlo, vBlo, _, _, _, evAlo, evBlo, calBitLo⟩ := TypedBackward.evalExprN_call2_inv evBitLo
      obtain ⟨hlAlo, rfl⟩ := evalExprN_var_inv evAlo
      simp only [List.find?_cons, beq_false_of_ne hne4.2.2.2.1, beq_false_of_ne hne4.2.1,
        beq_false_of_ne hne4.2.2.2.2.2.symm, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlAlo
      obtain ⟨_, rfl⟩ := hlAlo
      obtain ⟨hlBlo, rfl⟩ := evalExprN_var_inv evBlo
      simp only [List.find?_cons, beq_false_of_ne hne4.1.symm, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlBlo
      obtain ⟨_, rfl⟩ := hlBlo
      obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_to_field _ _ _ _ calTFLo.toEvalFn
      obtain ⟨v256m, vHi, _, ev256m, evHi, hmul⟩ := evalExprN_binary_inv evHiMul
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256m
      obtain ⟨_, vbh, _, _, evBitHi, calTFHi⟩ := evalExprN_call1_inv evHi
      obtain ⟨_, vAhi, vBhi, _, _, _, evAhi, evBhi, calBitHi⟩ := TypedBackward.evalExprN_call2_inv evBitHi
      obtain ⟨hlAhi, rfl⟩ := evalExprN_var_inv evAhi
      simp only [List.find?_cons, beq_false_of_ne hne4.2.2.2.2.1, beq_false_of_ne hne4.2.2.1,
        beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlAhi
      obtain ⟨_, rfl⟩ := hlAhi
      obtain ⟨hlBhi, rfl⟩ := evalExprN_var_inv evBhi
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlBhi
      obtain ⟨_, rfl⟩ := hlBhi
      obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_to_field _ _ _ _ calTFHi.toEvalFn
      have haloLt : na % 256 < 256 := Nat.mod_lt _ (by decide)
      have hbloLt : nb % 256 < 256 := Nat.mod_lt _ (by decide)
      have hahiLt : na / 256 < 256 := by omega
      have hbhiLt : nb / 256 < 256 := by omega
      first
      | (have hq : qualifyName "UInt8::raw_and" = "UInt8::raw_and" := rfl
         rw [hq] at calBitLo calBitHi
         obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_raw_and _ _ _ _ _ haloLt hbloLt calBitLo.toEvalFn
         obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_raw_and _ _ _ _ _ hahiLt hbhiLt calBitHi.toEvalFn
         simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
         simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
         have hcast : ((na % 256 &&& nb % 256 : Nat) : F) + ((256 : Nat) : F) * ((na / 256 &&& nb / 256 : Nat) : F) =
             ((na &&& nb : Nat) : F) := by rw [← Nat.cast_mul, ← Nat.cast_add, TypedBackward.WordSupport.u16_land_split]
         exact ⟨.lit (.nat (na &&& nb)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) (w := .w16) (wop := .land) haEv hbEv rfl rfl hna hnb,
           by exact hcast.symm ▸ BTVR.w16 (Nat.and_lt_two_pow na (n := 16) (show nb < 2 ^ 16 from hnb)),
           ext1.trans ext2⟩)
      | (have hq : qualifyName "UInt8::raw_or" = "UInt8::raw_or" := rfl
         rw [hq] at calBitLo calBitHi
         obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_raw_or _ _ _ _ _ haloLt hbloLt calBitLo.toEvalFn
         obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_raw_or _ _ _ _ _ hahiLt hbhiLt calBitHi.toEvalFn
         simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
         simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
         have hcast : ((na % 256 ||| nb % 256 : Nat) : F) + ((256 : Nat) : F) * ((na / 256 ||| nb / 256 : Nat) : F) =
             ((na ||| nb : Nat) : F) := by rw [← Nat.cast_mul, ← Nat.cast_add, TypedBackward.WordSupport.u16_lor_split]
         exact ⟨.lit (.nat (na ||| nb)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) (w := .w16) (wop := .lor) haEv hbEv rfl rfl hna hnb,
           by exact hcast.symm ▸ BTVR.w16 (Nat.or_lt_two_pow (n := 16) (show na < 2 ^ 16 from hna) (show nb < 2 ^ 16 from hnb)),
           ext1.trans ext2⟩)
      | (have hq : qualifyName "UInt8::raw_xor" = "UInt8::raw_xor" := rfl
         rw [hq] at calBitLo calBitHi
         obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_raw_xor _ _ _ _ _ haloLt hbloLt calBitLo.toEvalFn
         obtain ⟨rfl, rfl⟩ := (ww.u32Lib (Or.inr hu64)).u8_raw_xor _ _ _ _ _ hahiLt hbhiLt calBitHi.toEvalFn
         simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
         simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
         have hcast : ((na % 256 ^^^ nb % 256 : Nat) : F) + ((256 : Nat) : F) * ((na / 256 ^^^ nb / 256 : Nat) : F) =
             ((na ^^^ nb : Nat) : F) := by rw [← Nat.cast_mul, ← Nat.cast_add, TypedBackward.WordSupport.u16_xor_split]
         exact ⟨.lit (.nat (na ^^^ nb)),
           by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
             evalRhs_word2_w (P := P) (w := .w16) (wop := .xor) haEv hbEv rfl rfl hna hnb,
           by exact hcast.symm ▸ BTVR.w16 (Nat.xor_lt_two_pow (n := 16) (show na < 2 ^ 16 from hna) (show nb < 2 ^ 16 from hnb)),
           ext1.trans ext2⟩)
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | shiftLeft | shiftRight =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      have hMemA : a ∈ [a, b] := List.mem_cons_self
      have hMemB : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
      have hDyn : ∀ {isShr : Bool} {xb : Lower.Expr} {s2 s3 s4 s5 : TState} {tk tp : String},
          TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) b .w16 s1 = .ok (xb, s2) →
          s3 = { s2 with demand := { s2.demand with needPow56 := true, needDivMod56 := true, needMul56 := true, needCheckU56 := true, needCheckU24 := true, needSubBorrow56 := true } } →
          tk = localName s3.nextLocal → s4 = { s3 with nextLocal := s3.nextLocal + 1 } →
          tp = localName s4.nextLocal → s5 = { s4 with nextLocal := s4.nextLocal + 1 } →
          TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } .w16 .w16
            (.letValue (.tuple [.wildcard, .bind tk]) (callE "divmod_56" [xb, litE 16]) <|
             letE tp (callE "pow_56" [litE 2, vE tk]) <|
             if isShr then .project (callE "divmod_56" [xa, vE tp]) 0
             else .project (callE "divmod_56" [mulE xa (vE tp), litE 65536]) 1) s5 = .ok (res, st') →
          ∃ na nb, a.eval ρ = some (.lit (.nat na)) ∧ b.eval ρ = some (.lit (.nat nb)) ∧
            na < 65536 ∧ nb < 65536 ∧
            r = .field (((if isShr then na >>> (nb % 16) else (na <<< (nb % 16)) % 65536) : Nat) : F) ∧
            Heap.Extends h h' := by
        intro isShr xb s2 s3 s4 s5 tk tp hxb hs3 htk hs4 htp hs5 hco
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
        have hdem3 : DemandLe s3.demand lp.demand := by rw [hs5, hs4] at hdem; exact hdem
        have hdem2 : DemandLe s2.demand lp.demand :=
          (by rw [hs3]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
            fun _ => rfl, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ : DemandLe s2.demand s3.demand).trans hdem3
        have hdem1 := (TypedBackward.tArgE_spec hxb).1.demand.trans hdem2
        have hdm56 : lp.demand.needDivMod56 = true := hdem3.needDivMod56 (by rw [hs3])
        have hm56 : lp.demand.needMul56 = true := hdem3.needMul56 (by rw [hs3])
        have hu56 : lp.demand.needCheckU56 = true := hdem3.needCheckU56 (by rw [hs3])
        have hu24 : lp.demand.needCheckU24 = true := hdem3.needCheckU24 (by rw [hs3])
        have hsb56 : lp.demand.needSubBorrow56 = true := hdem3.needSubBorrow56 (by rw [hs3])
        have hp56 : lp.demand.needPow56 = true := hdem3.needPow56 (by rw [hs3])
        have hle03 : st.nextLocal ≤ s3.nextLocal := by
          rw [hs3]; exact Nat.le_trans (TypedBackward.tArgE_spec hxa).1.nextLocal (TypedBackward.tArgE_spec hxb).1.nextLocal
        have hle04 : st.nextLocal ≤ s4.nextLocal := by rw [hs4]; dsimp only; omega
        simp only [letE, callE, mulE, litE, vE, qualifyExprF, qualifyExpr, qualifyPat,
          show qualifyName "divmod_56" = qualified "divmod_56" from rfl,
          show qualifyName "pow_56" = qualified "pow_56" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        obtain ⟨_, vk, h1, evDm1, evK1⟩ := evalExprN_let_wild_tuple2_w ev
        obtain ⟨_, vb, v16, _, _, _, evb, ev16, calDm1⟩ := TypedBackward.evalExprN_call2_inv evDm1
        obtain ⟨nb, hbEv, hnb, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig b hMemB) (hnoObj b hMemB) (hu32Mem hMemB) hxb hdem2 henv evb
          (fun n hn => hargsOk (by decide) b hMemB n hn)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev16
        obtain ⟨rfl, _, hdm1Eq⟩ := eval_divmod56_w fc ww ps hdm56 hm56 hu56 hu24 hsb56
          (by unfold natLimit; omega) (by unfold natLimit; omega) calDm1.toEvalFn
        simp only [Aiur.Value.tuple.injEq, List.cons.injEq, and_true] at hdm1Eq
        obtain ⟨_, rfl⟩ := hdm1Eq
        obtain ⟨vp, h2, evPow, evRes⟩ := evalExprN_let_bind_inv evK1
        obtain ⟨_, v2, vk', _, _, _, ev2, evk', calPow⟩ := TypedBackward.evalExprN_call2_inv evPow
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
        obtain ⟨hlk, rfl⟩ := evalExprN_var_inv evk'
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlk
        obtain ⟨_, rfl⟩ := hlk
        have hshLt : nb % 16 < 16 := Nat.mod_lt nb (by decide)
        obtain ⟨rfl, _, rfl⟩ := eval_pow56_w fc ww ps hp56 hdm56 hm56 hu56 hu24 hsb56
          (by unfold natLimit; omega) (by unfold natLimit; omega) calPow.toEvalFn
        have hp65 : 2 ^ (nb % 16) ≤ 32768 := by
          have : 2 ^ (nb % 16) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega); omega
        have henv2 : BEnvRel P cert plan (bigFast P cert) h2 vm ρ
            ((tp, .field ((2 ^ (nb % 16) : Nat) : F)) :: (tk, .field ((nb % 16 : Nat) : F)) :: locals) :=
          ((henv.extend ext1).cons_unused (by rw [htk]; exact allLocalLt_not_mem_w hlocVm hle03)).cons_unused
            (by rw [htp]; exact allLocalLt_not_mem_w hlocVm hle04)
        cases isShr with
        | true =>
          simp only [↓reduceIte] at evRes
          obtain ⟨vs, evC, hget⟩ := evalExprN_project_w evRes
          simp only [qualifyExprF, qualifyExpr,
            show qualifyName "divmod_56" = qualified "divmod_56" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
          obtain ⟨_, va, vp', _, _, _, eva, evp', calDm2⟩ := TypedBackward.evalExprN_call2_inv evC
          obtain ⟨na, haEv, hna, rfl, ext2⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv2 eva
            (fun n hn => hargsOk (by decide) a hMemA n hn)
          obtain ⟨hlp, rfl⟩ := evalExprN_var_inv evp'
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlp
          obtain ⟨_, rfl⟩ := hlp
          obtain ⟨rfl, _, hvsEq⟩ := eval_divmod56_w fc ww ps hdm56 hm56 hu56 hu24 hsb56
            (by unfold natLimit; omega) (by unfold natLimit; omega) calDm2.toEvalFn
          have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          exact ⟨na, nb, haEv, hbEv, hna, hnb, by rw [Nat.shiftRight_eq_div_pow]; rfl, ext1.trans ext2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at evRes
          obtain ⟨vs, evC, hget⟩ := evalExprN_project_w evRes
          simp only [qualifyExprF, qualifyExpr,
            show qualifyName "divmod_56" = qualified "divmod_56" from rfl,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
          obtain ⟨_, vprod, v65, _, _, _, evProd, ev65, calDm2⟩ := TypedBackward.evalExprN_call2_inv evC
          obtain ⟨va, vp', _, eva, evp', hmul⟩ := evalExprN_binary_inv evProd
          obtain ⟨na, haEv, hna, rfl, ext2⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv2 eva
            (fun n hn => hargsOk (by decide) a hMemA n hn)
          obtain ⟨hlp, rfl⟩ := evalExprN_var_inv evp'
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlp
          obtain ⟨_, rfl⟩ := hlp
          simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
          rw [← Nat.cast_mul] at calDm2
          have hprodLim : na * 2 ^ (nb % 16) < natLimit := by
            have := Nat.mul_le_mul (Nat.le_of_lt hna) hp65; unfold natLimit; omega
          obtain ⟨rfl, _, hvsEq⟩ := eval_divmod56_w fc ww ps hdm56 hm56 hu56 hu24 hsb56
            hprodLim (by unfold natLimit; omega) calDm2.toEvalFn
          have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          exact ⟨na, nb, haEv, hbEv, hna, hnb, by rw [Nat.shiftLeft_eq]; rfl, ext1.trans ext2⟩
      cases b with
      | lit l =>
        cases l with
        | nat k =>
          have hkEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
          have hk65 : k < 65536 := hargsOk (by decide) (.lit (.nat k)) hMemB k hkEv
          simp only [hk65, ↓reduceIte] at hprim
          by_cases hs0 : (k % 16 == 0) = true
          · have hsh0 : k % 16 = 0 := beq_iff_eq.mp hs0
            simp only [hs0, ↓reduceIte] at hprim
            obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
            obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem henv ev
              (fun n hn => hargsOk (by decide) a hMemA n hn)
            first
            | exact ⟨.lit (.nat na),
                by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits,
                    hsh0, Nat.mod_eq_of_lt hna] using
                  evalRhs_word2_w (P := P) (w := .w16) (wop := .shiftLeft) haEv hkEv rfl rfl hna hk65,
                .w16 hna, ext1⟩
            | exact ⟨.lit (.nat na),
                by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hsh0] using
                  evalRhs_word2_w (P := P) (w := .w16) (wop := .shiftRight) haEv hkEv rfl rfl hna hk65,
                .w16 hna, ext1⟩
          · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨_, s2, h2, hco⟩ := tBind_step_inv hprim
            have hs2 := tMark_inv h2 (fun _ _ => rfl)
            obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
            have hdem1 : DemandLe s1.demand lp.demand :=
              (by rw [hs2]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
                id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ : DemandLe s1.demand st'.demand).trans hdem
            have hp65 : 2 ^ (k % 16) ≤ 32768 := by
              have : k % 16 < 16 := Nat.mod_lt k (by decide)
              have : 2 ^ (k % 16) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega); omega
            obtain ⟨vs, evC, hget⟩ := evalExprN_project_w ev
            simp only [callE, mulE, litE, qualifyExprF, qualifyExpr,
              show qualifyName "divmod_56" = qualified "divmod_56" from rfl,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
            obtain ⟨_, v1, v2, _, _, _, ev1, ev2, cal⟩ := TypedBackward.evalExprN_call2_inv evC
            have hdm56 : lp.demand.needDivMod56 = true := hdem.needDivMod56 (by rw [hs2])
            have hm56 : lp.demand.needMul56 = true := hdem.needMul56 (by rw [hs2])
            have hu56 : lp.demand.needCheckU56 = true := hdem.needCheckU56 (by rw [hs2])
            have hu24 : lp.demand.needCheckU24 = true := hdem.needCheckU24 (by rw [hs2])
            have hsb56 : lp.demand.needSubBorrow56 = true := hdem.needSubBorrow56 (by rw [hs2])
            first
            | (obtain ⟨va, vp, _, eva, evp, hmul⟩ := evalExprN_binary_inv ev1
               obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
                 (fun n hn => hargsOk (by decide) a hMemA n hn)
               obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evp
               obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
               simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
               rw [← Nat.cast_mul] at cal
               have hprodLim : na * 2 ^ (k % 16) < natLimit := by
                 have := Nat.mul_le_mul (Nat.le_of_lt hna) hp65; unfold natLimit; omega
               obtain ⟨rfl, _, hvsEq⟩ := eval_divmod56_w fc ww ps hdm56 hm56 hu56 hu24 hsb56 hprodLim (by unfold natLimit; omega) cal.toEvalFn
               have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
               simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
               exact ⟨.lit (.nat ((na <<< (k % 16)) % 65536)),
                 by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
                   evalRhs_word2_w (P := P) (w := .w16) (wop := .shiftLeft) haEv hkEv rfl rfl hna hk65,
                 by rw [Nat.shiftLeft_eq]; exact .w16 (Nat.mod_lt _ (by decide)), ext1⟩)
            | (obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv ev1
                 (fun n hn => hargsOk (by decide) a hMemA n hn)
               obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
               obtain ⟨rfl, _, hvsEq⟩ := eval_divmod56_w fc ww ps hdm56 hm56 hu56 hu24 hsb56
                 (by unfold natLimit; omega) (by unfold natLimit; omega) cal.toEvalFn
               have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
               simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
               exact ⟨.lit (.nat (na >>> (k % 16))),
                 by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
                   evalRhs_word2_w (P := P) (w := .w16) (wop := .shiftRight) haEv hkEv rfl rfl hna hk65,
                 by rw [Nat.shiftRight_eq_div_pow]; exact .w16 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hna), ext1⟩)
        | str _ =>
          obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
          obtain ⟨_, s3, h3, hprim⟩ := tBind_step_inv hprim
          obtain ⟨tk, s4, h4, hprim⟩ := tBind_step_inv hprim
          obtain ⟨tp, s5, h5, hco⟩ := tBind_step_inv hprim
          obtain ⟨htk, hs4⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h4 (fun _ => rfl)
          obtain ⟨htp, hs5⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h5 (fun _ => rfl)
          first
          | (obtain ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext⟩ := hDyn (isShr := false) hxb (tMark_inv h3 (fun _ _ => rfl)) htk hs4 htp hs5 hco
             exact ⟨.lit (.nat ((na <<< (nb % 16)) % 65536)),
               by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
                 evalRhs_word2_w (P := P) (w := .w16) (wop := .shiftLeft) haEv hbEv rfl rfl hna hnb,
               .w16 (Nat.mod_lt _ (by decide)), ext⟩)
          | (obtain ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext⟩ := hDyn (isShr := true) hxb (tMark_inv h3 (fun _ _ => rfl)) htk hs4 htp hs5 hco
             exact ⟨.lit (.nat (na >>> (nb % 16))),
               by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
                 evalRhs_word2_w (P := P) (w := .w16) (wop := .shiftRight) haEv hbEv rfl rfl hna hnb,
               .w16 (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hna), ext⟩)
      | var _ | erased =>
        obtain ⟨xb, s2, hxb, hprim⟩ := tBind_step_inv hprim
        obtain ⟨_, s3, h3, hprim⟩ := tBind_step_inv hprim
        obtain ⟨tk, s4, h4, hprim⟩ := tBind_step_inv hprim
        obtain ⟨tp, s5, h5, hco⟩ := tBind_step_inv hprim
        obtain ⟨htk, hs4⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h4 (fun _ => rfl)
        obtain ⟨htp, hs5⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h5 (fun _ => rfl)
        first
        | (obtain ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext⟩ := hDyn (isShr := false) hxb (tMark_inv h3 (fun _ _ => rfl)) htk hs4 htp hs5 hco
           exact ⟨.lit (.nat ((na <<< (nb % 16)) % 65536)),
             by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
               evalRhs_word2_w (P := P) (w := .w16) (wop := .shiftLeft) haEv hbEv rfl rfl hna hnb,
             .w16 (Nat.mod_lt _ (by decide)), ext⟩)
        | (obtain ⟨na, nb, haEv, hbEv, hna, hnb, rfl, ext⟩ := hDyn (isShr := true) hxb (tMark_inv h3 (fun _ _ => rfl)) htk hs4 htp hs5 hco
           exact ⟨.lit (.nat (na >>> (nb % 16))),
             by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
               evalRhs_word2_w (P := P) (w := .w16) (wop := .shiftRight) haEv hbEv rfl rfl hna hnb,
             .w16 (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hna), ext⟩)
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | complement =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hco⟩ := tBind_step_inv hprim
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      simp only [subE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨v65, va, _, ev65, eva, hsub⟩ := evalExprN_binary_inv ev
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a List.mem_cons_self) (hnoObj a List.mem_cons_self)
        (hu32Mem List.mem_cons_self) hxa hdem henv eva (fun n hn => hargsOk (by decide) a List.mem_cons_self n hn)
      simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
      have hxor : 65535 ^^^ na = 65535 - na :=
        TypedBackward.WordSupport.allOnes_xor_eq_sub (k := 16) (show na < 2 ^ 16 from hna)
      have hcast : ((65535 : Nat) : F) - (na : F) = ((65535 - na : Nat) : F) := by rw [Nat.cast_sub (by omega)]
      exact ⟨.lit (.nat (65535 - na)),
        by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hxor] using
          evalRhs_word1_w (P := P) (w := .w16) (wop := .complement) haEv rfl rfl (Or.inr hna),
        by rw [hcast]; exact .w16 (by omega), ext1⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | neg =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      obtain ⟨tmp, s2, h2, hco⟩ := tBind_step_inv hprim
      obtain ⟨_, hs2⟩ := TypedBackward.WordSupport.tFreshLocal_ok_inv h2 (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
      have hdem1 : DemandLe s1.demand lp.demand := by rw [hs2] at hdem; exact hdem
      simp only [letE, matchE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨va, h1, eva, evM⟩ := evalExprN_let_bind_inv ev
      obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a List.mem_cons_self) (hnoObj a List.mem_cons_self)
        (hu32Mem List.mem_cons_self) hxa hdem1 henv eva (fun n hn => hargsOk (by decide) a List.mem_cons_self n hn)
      obtain ⟨va', _, evV, hbr⟩ := evalExprN_match_lit_wild_inv evM
      simp only [vE, qualifyExpr, Aiur.Generic.Expr.map] at evV
      obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨_, rfl⟩ := hl
      rcases hbr with ⟨h0F, ev0⟩ | ⟨hne0F, evSub⟩
      · have h0 : na = 0 := fc.toFieldCompatible.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega)
          (by simpa using Aiur.Value.field.inj h0F)
        subst h0
        simp only [litE, qualifyExpr, Aiur.Generic.Expr.map] at ev0
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
        exact ⟨.lit (.nat 0),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
            evalRhs_word1_w (P := P) (w := .w16) (wop := .neg) haEv rfl rfl (Or.inr hna),
          .w16 (by decide), ext1⟩
      · have hpos : 0 < na := by
          by_contra hle
          have h0 : na = 0 := by omega
          exact hne0F (by rw [h0])
        simp only [subE, vE, litE, qualifyExpr, Aiur.Generic.Expr.map] at evSub
        obtain ⟨v65, va2, _, ev65, evV2, hsub⟩ := evalExprN_binary_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
        obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evV2
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
        obtain ⟨_, rfl⟩ := hl2
        simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
        have hcast : ((65536 : Nat) : F) - (na : F) = ((65536 - na : Nat) : F) := by rw [Nat.cast_sub (by omega)]
        have hmod : (65536 - na) % 65536 = 65536 - na := Nat.mod_eq_of_lt (by omega)
        exact ⟨.lit (.nat (65536 - na)),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, hmod] using
            evalRhs_word1_w (P := P) (w := .w16) (wop := .neg) haEv rfl rfl (Or.inr hna),
          by rw [hcast]; exact .w16 (by omega), ext1⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
  | convert w' =>
    rcases as with _ | ⟨a, _ | _⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, hxa, hprim⟩ := tBind_step_inv hprim
      have hMemA : a ∈ [a] := List.mem_cons_self
      cases w' with
      | w8 =>
        obtain ⟨_, s2, h2, hco⟩ := tBind_step_inv hprim
        have hs2 := tMark_inv h2 (fun _ _ => rfl)
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco
        have hdem1 : DemandLe s1.demand lp.demand :=
          (by rw [hs2]; exact ⟨id, id, fun _ => rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
            id, id, id, id, id, id, id, id, id, id, id, id, id, id, id, id⟩ : DemandLe s1.demand st'.demand).trans hdem
        obtain ⟨vs, evC, hget⟩ := evalExprN_project_w ev
        simp only [callE, litE, qualifyExprF, qualifyExpr, show qualifyName "divmod_u8" = qualified "divmod_u8" from rfl,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
        obtain ⟨_, va, v256, _, _, _, eva, ev256, cal⟩ := TypedBackward.evalExprN_call2_inv evC
        obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
          (fun n hn => hargsOk (by decide) a hMemA n hn)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨rfl, _, hvsEq⟩ := eval_divmodU8_w fc ww ps (hdem.needDivMod56 (by rw [hs2]))
          (by unfold natLimit; omega) (le_refl 256) cal.toEvalFn
        have hvs := Aiur.Value.tuple.inj hvsEq; subst hvs
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        exact ⟨.lit (.nat (na % 256)),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits] using
            evalRhs_word1_w (P := P) (w := .w16) (wop := .convert .w8) haEv rfl rfl (Or.inr hna),
          .w8 (Nat.mod_lt na (by decide)), ext1⟩
      | w16 =>
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hprim
        obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem henv ev
          (fun n hn => hargsOk (by decide) a hMemA n hn)
        exact ⟨.lit (.nat na),
          by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, Nat.mod_eq_of_lt hna] using
            evalRhs_word1_w (P := P) (w := .w16) (wop := .convert .w16) haEv rfl rfl (Or.inr hna),
          .w16 hna, ext1⟩
      | w32 =>
        obtain ⟨xc, s2, hco1, hco2⟩ := tBind_step_inv hprim
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco2
        have hdem1 := (TypedBackward.coerceE_spec hco1).1.demand.trans hdem
        refine eval_coerceE_base_word (fromR := .w16) (toR := .w32) fc ww ps
          ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ => Or.inl (fun h => (nomatch h))⟩
          (fun _ => hu32Tier (Or.inr rfl)) hco1 hdem ev
          (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w16 (.convert .w32)) [a]) = .ok v ∧ ∃ n, v = .lit (.nat n) ∧ n < U32.base)
          (fun w0 hm _ eva => by
            obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a hMemA n hn)
            have hna32 : na < U32.base := Nat.lt_trans hna (by decide)
            exact ⟨.lit (.nat na),
              ⟨by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base, Nat.mod_eq_of_lt hna32] using
                evalRhs_word1_w (P := P) (w := .w16) (wop := .convert .w32) haEv rfl rfl (Or.inr hna),
               na, rfl, hna32⟩,
              .w16 hna, ext1⟩)
          (fun v ⟨_, n, hv, hn32⟩ => by subst hv; exact coerceTargetOk_word_w (w := .w32) (by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U32.base] using hn32))
        |>.imp fun v ⟨⟨hev, _⟩, hb, ext⟩ => ⟨hev, hb, ext⟩
      | w64 =>
        obtain ⟨xc, s2, hco1, hco2⟩ := tBind_step_inv hprim
        obtain ⟨rfl, rfl⟩ := coerceE_same_w hco2
        have hdem1 := (TypedBackward.coerceE_spec hco1).1.demand.trans hdem
        refine eval_coerceE_base_word (fromR := .w16) (toR := .w64) fc ww ps
          ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ => Or.inl (fun h => (nomatch h))⟩
          (fun h => nomatch h) hco1 hdem ev
          (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w16 (.convert .w64)) [a]) = .ok v ∧ ∃ n, v = .lit (.nat n) ∧ n < U64.base)
          (fun w0 hm _ eva => by
            obtain ⟨na, haEv, hna, rfl, ext1⟩ := eval_tArgE_w16_w fc ww ps (hnoBig a hMemA) (hnoObj a hMemA) (hu32Mem hMemA) hxa hdem1 henv eva
              (fun n hn => hargsOk (by decide) a hMemA n hn)
            have hna64 : na < U64.base := Nat.lt_trans hna (by decide)
            exact ⟨.lit (.nat na),
              ⟨by simpa [IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base, Nat.mod_eq_of_lt hna64] using
                evalRhs_word1_w (P := P) (w := .w16) (wop := .convert .w64) haEv rfl rfl (Or.inr hna),
               na, rfl, hna64⟩,
              .w16 hna, ext1⟩)
          (fun v ⟨_, n, hv, hn64⟩ => by subst hv; exact coerceTargetOk_word_w (w := .w64) (by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits, U64.base] using hn64))
        |>.imp fun v ⟨⟨hev, _⟩, hb, ext⟩ => ⟨hev, hb, ext⟩
    · exact False.elim (tLift_err_false (st := st) hprim (fun _ _ => rfl))

private theorem eval_tPrimE_word_base {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {dDepth : Nat} {vm : BVarMap} {w : IxCC.Src.Width} {wop : IxCC.Src.WordOp} {as : List Arg}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hnoToNat : wop ≠ .toNat)
    (hnoBig : ∀ a ∈ as, isBigVarArgPub vm a = false)
    (hnoObj : ∀ a ∈ as, isObjArgPub vm a = false)
    (hu32Tier : (w = .w32 ∨ wop.resultWidth w = .w32 ∨
        ∃ a ∈ as, ∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) →
      lp.tier = .u32 ∨ lp.tier = .u64)
    (hlocVm : AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (hargsOk : TypedBackward.WordSupport.WordArgsOk w wop ρ as)
    (hprim : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched }
      (bvmToTvmPub vm) (.word w wop) as (wordOutRepW w wop) st = .ok (res, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ v, Fir.evalRhs P ρ (.prim (.word w wop) as) = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (.base (wordOutRepW w wop)) v r ∧ Heap.Extends h h' := by
  cases w with
  | w8 =>
    exact eval_tPrimE_w8_word fc ww ps hnoToNat hnoBig hnoObj
      (fun h32 => hu32Tier (by rcases h32 with h1 | h2; exact Or.inr (Or.inr h1); exact Or.inr (Or.inl h2)))
      hlocVm hargsOk hprim hdem henv ev
  | w16 =>
    exact eval_tPrimE_w16_word fc ww ps hnoToNat hnoBig hnoObj
      (fun h32 => hu32Tier (by rcases h32 with h1 | h2; exact Or.inr (Or.inr h1); exact Or.inr (Or.inl h2)))
      hlocVm hargsOk hprim hdem henv ev
  | w32 =>
    exact eval_tPrimE_w32_word fc ww ps hnoToNat hnoBig hnoObj
      (hu32Tier (Or.inl rfl)) hargsOk hprim hdem henv ev
  | w64 =>
    exact eval_tPrimE_w64_word fc ww ps hnoToNat hnoBig hnoObj hlocVm hprim hdem henv ev

end BaseTypedPrimWord


end IxCC.AiurBackend.BigNatWordBackward
