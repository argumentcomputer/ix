import IxCCAiur.BigNatWholeCase
import IxCCAiur.BigNatWholePrim
import IxCCAiur.KernelPrimSpec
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
   isPlainExpr_of_isCleanNoU32 isCleanNoU32_rewriteExpr evalFnN_rewritten_clean_inv
   evalExprN_of_rewriteExpr_clean evalExprN_localsAgree evalArgsN_localsAgree
   evalExprN_assert01_elim evalExprN_tuple0_inv evalExprN_project_inv
   evalExprN_call1_inv evalExprN_call2_inv evalExprN_match_inv
   evalExprN_match_lit_wild_inv evalExprN_constSubMatch evalExprN_constCmpExpr eval_boolPairExpr
   isTrapExpr evalExprN_of_isTrapExpr
   heapValueEq_field_inv heapValueEq_tuple_inv heapValueEq_construct_inv heapValueEq_ptr_inv
   isU32Val_heapValueEq_unique isU64Val_heapValueEq_unique
   dummyEnc isNatCoreRep exportParamsOk paramsNodup natPinsDistinct noWordPrims
   datasNatCoreReps natCoreRepsOk coreProgram natCoreProgram natCoreProgram_coreProgram
   funList_mem_of_fun? ClockBound
   valOk_nat_bound valOk_w8_bound valOk_w16_bound valOk_irr_inv
   valOk_enum_inv valOk_data_inv valOk_fieldNat_bound
   NzRel OffsRel CapAgree evalCapArgs_of_capAgree
   find?_zip_of_nodup map_qualifyExprF_vE evalArgsN_map_var lookupLoaded_eq_some
   CoerceTargetOk coerceE_spec tArgRaw_spec tArgE_spec tPrimE_spec
   typed_backward_sound typed_entry_backward_sound)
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

open private bBind_step_inv except_err_elim ite_blower_inv bFreshLocal_poly bBindVm_poly markBigRep_ok_inv forIn_markBigRep_id_ok_inv forIn_markBigRep_snd_ok_inv bFreshLocals_ok_inv collectBigJpCaptures_poly from IxCCAiur.BigNatWholeState
open private mem_of_lookup_eq_some bTrapE_poly_isTrap evalExprN_load_ptr_data_b from IxCCAiur.BigNatWholeCase

/-! ## Section 6: Whole-Program Mutual Induction (`BFunSoundN`, `BCodeSoundAt`, `PtrEq` Wrappers, `eval_tCodeBigE_sound_N`) -/

section MainBigProof

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
private theorem evalCall_valOk_b {P : Program} {cert : ShapeCert} (hchk : Checked P cert)
    {f : FunId} {k : Nat} {vs : List Fir.Val} {v : Fir.Val}
    (hsz : f < P.size) (hvs : ValsOk cert dummyEnc (cert.fn f).params vs)
    (hcall : Fir.evalCall P k f vs = .ok v) :
    ValOk cert dummyEnc (cert.fn f).ret v :=
  Fir.Proof.Shape.checkSound P cert hchk f k vs v hsz hvs (by rw [Fir.run_eq]; exact hcall)

omit [Field F] [DecidableEq F] in
theorem paramsOk_eq_map_b {fsh : FunShapes} :
    ∀ {ps : List Var} {σs : List Shape},
      Fir.Shape.ParamsOk fsh ps σs → σs = ps.map fsh.var
  | _, _, .nil => rfl
  | _, _, .cons tl => congrArg (List.cons _) (paramsOk_eq_map_b tl)

omit [Field F] [DecidableEq F] in
theorem isBigCoreRep_varBigRep {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {fid : FunId} {x : Var}
    (hrep : fast.repOf ((cert.fn fid).var x) = repOf P cert (scanFeatures P) ((cert.fn fid).var x))
    (hcore : isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn fid).var x)) = true) :
    isBigCoreRep (varBigRep cert plan fast fid x) = true := by
  unfold varBigRep; rw [hrep]
  cases hr : repOf P cert (scanFeatures P) ((cert.fn fid).var x) with
  | nat _ => by_cases hb : plan.isBigVar fid x = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
  | _ => rw [hr] at hcore; exact hcore

omit [Field F] [DecidableEq F] in
private theorem isBigCoreRep_retBigRep {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {fid : FunId}
    (hrep : fast.repOf (cert.fn fid).ret = repOf P cert (scanFeatures P) (cert.fn fid).ret)
    (hcore : isNatCoreRep (repOf P cert (scanFeatures P) (cert.fn fid).ret) = true) :
    isBigCoreRep (retBigRep cert plan fast fid) = true := by
  unfold retBigRep; rw [hrep]
  cases hr : repOf P cert (scanFeatures P) (cert.fn fid).ret with
  | nat _ => by_cases hb : plan.isBigRet fid = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
  | _ => rw [hr] at hcore; exact hcore

omit [Field F] [DecidableEq F] in
private theorem bBindVmPub_mem :
    ∀ {vm : BVarMap} {ps : List Var} {nrs : List (String × BigRep)} {p : Var × String × BigRep},
      p ∈ bBindVmPub vm ps nrs → p ∈ vm ∨ ∃ x nr, (x, nr) ∈ ps.zip nrs ∧ p = (x, nr)
  | _, [], _, _, h => Or.inl h
  | _, _ :: _, [], _, h => Or.inl h
  | vm, x :: xs, nr :: nrs, p, h => by
    simp only [bBindVmPub] at h
    rcases bBindVmPub_mem h with h1 | ⟨y, nr', hm, rfl⟩
    · rcases List.mem_cons.mp h1 with rfl | htl
      · exact Or.inr ⟨x, nr, List.mem_cons_self, rfl⟩
      · exact Or.inl htl
    · exact Or.inr ⟨y, nr', List.mem_cons_of_mem _ hm, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem bBindVmPub_lookup_rep {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {fid : FunId} :
    ∀ {vm : BVarMap} {ps : List Var} {pns : List String},
      ps.length = pns.length →
      (∀ y ny ry, vm.lookup y = some (ny, ry) →
        ry = varBigRep cert plan fast fid y ∧
        fast.repOf ((cert.fn fid).var y) = repOf P cert (scanFeatures P) ((cert.fn fid).var y)) →
      (∀ p ∈ ps, fast.repOf ((cert.fn fid).var p) = repOf P cert (scanFeatures P) ((cert.fn fid).var p)) →
      ∀ y ny ry, (bBindVmPub vm ps (pns.zip (ps.map (varBigRep cert plan fast fid)))).lookup y = some (ny, ry) →
        ry = varBigRep cert plan fast fid y ∧
        fast.repOf ((cert.fn fid).var y) = repOf P cert (scanFeatures P) ((cert.fn fid).var y)
  | _, [], _, _, hvm, _, y, ny, ry, hl => hvm y ny ry hl
  | _, _ :: _, [], hlen, _, _, _, _, _, _ => by simp at hlen
  | vm, x :: xs, pn :: pnt, hlen, hvm, hps, y, ny, ry, hl => by
    simp only [List.map_cons, List.zip_cons_cons, bBindVmPub] at hl
    have hvm1 : ∀ z nz rz, ((x, (pn, varBigRep cert plan fast fid x)) :: vm).lookup z = some (nz, rz) →
        rz = varBigRep cert plan fast fid z ∧
        fast.repOf ((cert.fn fid).var z) = repOf P cert (scanFeatures P) ((cert.fn fid).var z) := by
      intro z nz rz h0
      by_cases hzx : z = x
      · subst hzx
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h0
        obtain ⟨_, rfl⟩ := h0
        exact ⟨rfl, hps z List.mem_cons_self⟩
      · have hne : (z == x) = false := beq_false_of_ne hzx
        simp only [List.lookup, hne] at h0
        exact hvm z nz rz h0
    exact bBindVmPub_lookup_rep (Nat.succ.inj hlen) hvm1
      (fun p hp => hps p (List.mem_cons_of_mem _ hp)) y ny ry hl

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_bBindVmPub {n m : Nat} {vm : BVarMap} {ps : List Var}
    {nrs : List (String × BigRep)}
    (hvm : AllLocalLt n (vm.map fun p => p.2.1))
    (hpns : AllLocalLt m (nrs.map Prod.fst))
    (hle : n ≤ m) :
    AllLocalLt m ((bBindVmPub vm ps nrs).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  rcases bBindVmPub_mem hp with h1 | ⟨_, nr, hnr, rfl⟩
  · exact hvm.mono hle _ (List.mem_map.mpr ⟨p, h1, rfl⟩)
  · exact hpns _ (List.mem_map.mpr ⟨nr, (List.of_mem_zip hnr).2, rfl⟩)

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_initBigOffs {m : Nat} {ps : List Var} {pns : List String} {rs : List BigRep}
    (hpns : AllLocalLt m pns) :
    AllLocalLt m
      (((ps.zip (pns.zip rs)).filterMap fun (p, nm, r) =>
          match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
  simp only [List.mem_filterMap] at hq
  obtain ⟨⟨p, nm, r⟩, hmem, hcase⟩ := hq
  cases r with
  | bigNat => simp at hcase
  | base rb =>
    cases rb <;> simp at hcase
    obtain ⟨rfl, rfl⟩ := hcase
    exact hpns _ (List.of_mem_zip (List.of_mem_zip hmem).2).1

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_offs_update_b {n m : Nat} {vm : BVarMap} {offs : OffMap}
    {x : Var} {xOff? : Option (String × Nat)}
    (hvm : AllLocalLt n (vm.map fun p => p.2.1))
    (hoffs : AllLocalLt n (offs.map fun p => p.2.1))
    (hxOff : ∀ bm d, xOff? = some (bm, d) → bm ∈ vm.map (fun p => p.2.1) ∨ bm ∈ offs.map (fun p => p.2.1))
    (hle : n ≤ m) :
    AllLocalLt m
      (((match xOff? with
        | some off => (x, off) :: offs.filter (·.1 != x)
        | none => offs.filter (·.1 != x)) : OffMap).map fun p => p.2.1) := by
  cases xOff? with
  | none =>
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    exact hoffs.mono hle _ (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)
  | some bd =>
    rcases bd with ⟨bm, d⟩
    intro s hs
    simp only [List.map_cons, List.mem_cons] at hs
    rcases hs with rfl | htl
    · rcases hxOff s d rfl with h1 | h2
      · exact hvm.mono hle _ h1
      · exact hoffs.mono hle _ h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp htl
      exact hoffs.mono hle _ (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_loaded_filter_b {n m : Nat} {loaded : LoadedMap} {x : Var}
    (hld : AllLocalLt n (loaded.map fun p => p.2.1)) (hle : n ≤ m) :
    AllLocalLt m ((loaded.filter (·.1 != x)).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  exact hld.mono hle _ (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_loaded_insert_b {n m k : Nat} {loaded : LoadedMap} {x : Var} {d : Nat}
    (hld : AllLocalLt n (loaded.map fun p => p.2.1)) (hk : k < m) (hle : n ≤ m) :
    AllLocalLt m (((x, (localName k, d)) :: loaded.filter (·.1 != x)).map fun p => p.2.1) := by
  intro s hs
  simp only [List.map_cons, List.mem_cons] at hs
  rcases hs with rfl | htl
  · exact ⟨k, hk, rfl⟩
  · exact AllLocalLt_loaded_filter_b hld hle s htl

private theorem eval_capNames_any_b {world : World F} {d : Nat} {locals : Environment F Nat} :
    ∀ {nms : List String} {h h' : Heap F} {ws : List (SourceValue F)},
      EvalArgsN world d [] locals (nms.map fun nm => qualifyExprF F (vE nm)) h ws h' →
      Backward.EvalCapArgs locals nms ws ∧ h' = h
  | [], _, _, _, .nil => ⟨trivial, rfl⟩
  | _ :: _, _, _, _, .cons h1 htl => by
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at h1
    obtain ⟨hlook, rfl⟩ := evalExprN_var_inv h1
    obtain ⟨htlCap, rfl⟩ := eval_capNames_any_b htl
    exact ⟨⟨hlook, htlCap⟩, rfl⟩

private theorem eval_tCaseBigE_scrut_loc {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {world : World F} {dDepth : Nat} {nx : String} {rx retR : BigRep}
    {altEs : List (CtorKey × Lower.Expr)} {dE : Option Lower.Expr}
    {st st' : BState} {res : Lower.Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hrxCore : isBigCoreRep rx = true)
    (hcase : tCaseBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      nx rx retR altEs dE st = .ok (res, st'))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ w, locals.find? (·.1 == nx) = some (nx, w) := by
  unfold tCaseBigE at hcase
  have hExtract : ∀ {α : Type} {g : BLowerM Lower.Expr} {f : Lower.Expr → BLowerM α}
      {r0 : α} {s' : BState},
      (match dE with
       | some e => (pure e : BLowerM Lower.Expr) >>= f
       | none => g >>= f) st = .ok (r0, s') →
      ∃ fb sFb, f fb sFb = .ok (r0, s') := by
    intro α g f r0 s' h0
    cases dE with
    | some e => obtain ⟨fb, sFb, _, h2⟩ := bBind_step_inv h0; exact ⟨fb, sFb, h2⟩
    | none => obtain ⟨fb, sFb, _, h2⟩ := bBind_step_inv h0; exact ⟨fb, sFb, h2⟩
  obtain ⟨fb, sFb, hcase⟩ := hExtract hcase
  cases rx with
  | bigNat =>
    obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
    obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
    obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
    obtain ⟨rfl, rfl⟩ := hcase
    obtain ⟨_, _, evZ, _⟩ := evalExprN_match_lit_wild_inv ev
    have hqZ : qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" := rfl
    simp only [callE, vE, qualifyExprF, qualifyExpr, hqZ, Option.map_some,
      Aiur.Generic.Expr.map, List.map] at evZ
    obtain ⟨_, w, _, _, evX, _⟩ := evalExprN_call1_inv evZ
    obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
    exact ⟨w, hlx⟩
  | base rb =>
    cases rb with
    | w32 | w64 => simp [isBigCoreRep, isNatCoreRep] at hrxCore
    | irr =>
      dsimp only at hcase
      have htrp := (bTrapE_poly_isTrap hcase (fun _ _ _ => rfl)
        (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1
      exact False.elim (evalExprN_of_isTrapExpr htrp ev)
    | nat _ | w8 | w16 =>
      obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
      obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
      obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
      exact ⟨w, hlx⟩
    | «enum» ind =>
      cases he : cert.enum? ind with
      | none => simp only [he] at hcase; exact False.elim (except_err_elim hcase rfl)
      | some ks =>
        simp only [he] at hcase
        obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
        rcases ite_blower_inv hcase with hcase | hcase
        · have htrp := (bTrapE_poly_isTrap hcase (fun _ _ _ => rfl)
            (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1
          exact False.elim (evalExprN_of_isTrapExpr htrp ev)
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
          obtain ⟨rfl, rfl⟩ := hcase
          simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
          obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
          exact ⟨w, hlx⟩
    | data did =>
      cases hd : (bigFast P cert).datasArr[did]? with
      | none => simp only [hd] at hcase; exact False.elim (except_err_elim hcase rfl)
      | some D =>
        simp only [hd] at hcase
        obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
        rcases ite_blower_inv hcase with hcase | hcase
        · have htrp := (bTrapE_poly_isTrap hcase (fun _ _ _ => rfl)
            (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1
          exact False.elim (evalExprN_of_isTrapExpr htrp ev)
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
          obtain ⟨rfl, rfl⟩ := hcase
          simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
          obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
          exact ⟨w, hlx⟩
    | obj =>
      obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
      obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
      obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
      dsimp only at hcase
      cases hskip : skipObjNatArm P (Lower.firstPerKey [] altEs) with
      | true =>
        simp only [hskip, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
        obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
        exact ⟨w, hlx⟩
      | false =>
        simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hcase
        obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
        obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
        obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
        obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
        obtain ⟨_, _, _, hcase⟩ := bBind_step_inv hcase
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
        obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
        exact ⟨w, hlx⟩

omit [Field F] [DecidableEq F] in
private theorem tAltsBigE_find_sound {cx : BigCx} {fid : FunId} {retR : BigRep}
    {vm : BVarMap} {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {scrut : Var} {scrutR : BigRep} :
    ∀ {alts : List Alt} {st st1 : BState} {altEs : List (CtorKey × Lower.Expr)} {k : CtorKey},
      altsBigOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.cert.fn fid) alts = true →
      tAltsBigE cx fid retR vm jenv nz offs loaded scrut scrutR alts st = .ok (altEs, st1) →
      (∀ p, altEs.find? (·.1 == k) = some p →
        ∃ b stA stB,
          Alt.mk k b ∈ alts ∧ b.size ≤ Code.altsSize alts ∧
          tCodeBigE cx fid retR vm jenv
            (if (scrutR == .bigNat || scrutR.isFieldNat) && cx.base.P.known.natSucc == some k then
              if nz.contains scrut then nz else scrut :: nz
             else nz)
            offs loaded b stA = .ok (p.2, stB) ∧
          st.base.nextLocal ≤ stA.base.nextLocal ∧
          (∀ g ∈ stB.base.lifted, g ∈ st1.base.lifted) ∧
          DemandLe stB.base.demand st1.base.demand ∧
          BFlagsLe stB st1 ∧
          (Fir.Shape.AltsOk cx.base.P cx.base.cert (cx.base.cert.fn fid) alts →
            Fir.Shape.CodeOk cx.base.P cx.base.cert (cx.base.cert.fn fid) b) ∧
          (TypedBackward.altsNarrowFree cx.base.P cx.base.cert (cx.base.cert.fn fid) alts = true →
            TypedBackward.codeNarrowFree cx.base.P cx.base.cert (cx.base.cert.fn fid) b = true) ∧
          (TypedBackward.altsParamsNodup alts = true → TypedBackward.codeParamsNodup b = true) ∧
          codeBigOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.cert.fn fid) b = true ∧
          ∀ kc ρ J d, Fir.evalAlts cx.base.P kc ρ J k alts d = Fir.eval cx.base.P kc ρ J b) ∧
      (altEs.find? (·.1 == k) = none →
        ∀ kc ρ J d, Fir.evalAlts cx.base.P kc ρ J k alts d =
          match d with | some dc => Fir.eval cx.base.P kc ρ J dc | none => .stuck)
  | [], st, st1, altEs, k, _, h => by
    simp only [tAltsBigE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ hp => by simp at hp, fun _ kc ρ J d => Fir.evalAlts_nil cx.base.P kc ρ J k d⟩
  | .mk k' b :: rest, st, st1, altEs, k, hok, h => by
    simp only [altsBigOk, Bool.and_eq_true] at hok
    obtain ⟨⟨_, hbBigOk⟩, hrBigOk⟩ := hok
    unfold tAltsBigE at h
    obtain ⟨be, sMid, hb, h⟩ := bBind_step_inv h
    obtain ⟨re, sEnd, hr, h⟩ := bBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hle1 := (tCodeBigE_spec hbBigOk hb).1
    have hle2 := (tAltsBigE_spec hrBigOk hr).1
    obtain ⟨ihSome, ihNone⟩ := tAltsBigE_find_sound (k := k) hrBigOk hr
    constructor
    · intro p hp
      simp only [List.find?_cons] at hp
      by_cases hk : k' = k
      · have hbeq : (k' == k) = true := beq_iff_eq.mpr hk
        simp only [hbeq, Option.some.injEq] at hp
        subst hp; subst hk
        refine ⟨b, st, sMid, List.mem_cons_self, by simp [Code.altsSize], hb, Nat.le_refl _,
          fun g hg => hle2.base.lifted g hg, hle2.base.demand, hle2.flags,
          fun hok => by cases hok with | cons hbOk _ => exact hbOk,
          fun hnf => by simp only [TypedBackward.altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf.1,
          fun hpn => by simp only [TypedBackward.altsParamsNodup, Bool.and_eq_true] at hpn; exact hpn.1,
          hbBigOk,
          fun kc ρ J d => by rw [Fir.evalAlts_cons]; simp⟩
      · have hbeq : (k' == k) = false := beq_false_of_ne hk
        simp only [hbeq] at hp
        obtain ⟨b', stA, stB, hmem, hsz, hcode, hleA, hlifB, hdemB, hflB, hokB, hnfB, hpnB, hbigB, hev⟩ :=
          ihSome p hp
        refine ⟨b', stA, stB, List.mem_cons_of_mem _ hmem, by simp only [Code.altsSize]; omega, hcode,
          Nat.le_trans hle1.base.nextLocal hleA, hlifB, hdemB, hflB,
          fun hok => hokB (by cases hok with | cons _ hrOk => exact hrOk),
          fun hnf => hnfB (by simp only [TypedBackward.altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf.2),
          fun hpn => hpnB (by simp only [TypedBackward.altsParamsNodup, Bool.and_eq_true] at hpn; exact hpn.2),
          hbigB,
          fun kc ρ J d => by rw [Fir.evalAlts_cons]; simp only [hk, ↓reduceIte]; exact hev kc ρ J d⟩
    · intro hnone kc ρ J d
      simp only [List.find?_cons] at hnone
      by_cases hk : k' = k
      · have hbeq : (k' == k) = true := beq_iff_eq.mpr hk
        simp [hbeq] at hnone
      · have hbeq : (k' == k) = false := beq_false_of_ne hk
        simp only [hbeq] at hnone
        rw [Fir.evalAlts_cons]
        simp only [hk, ↓reduceIte]
        exact ihNone hnone kc ρ J d

omit [Field F] [DecidableEq F] in
private theorem tOptBigE_none_inv {cx : BigCx} {fid : FunId} {retR : BigRep}
    {vm : BVarMap} {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {st st' : BState} {res : Option Lower.Expr}
    (h : tOptBigE cx fid retR vm jenv nz offs loaded none st = .ok (res, st')) :
    res = none ∧ st' = st := by
  simp only [tOptBigE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

omit [Field F] [DecidableEq F] in
private theorem tOptBigE_some_inv {cx : BigCx} {fid : FunId} {retR : BigRep}
    {vm : BVarMap} {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {c : Code} {st st' : BState} {res : Option Lower.Expr}
    (h : tOptBigE cx fid retR vm jenv nz offs loaded (some c) st = .ok (res, st')) :
    ∃ ce, tCodeBigE cx fid retR vm jenv nz offs loaded c st = .ok (ce, st') ∧ res = some ce := by
  unfold tOptBigE at h
  obtain ⟨ce, s1, hc, h⟩ := bBind_step_inv h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨ce, hc, rfl⟩

/-- The list of `ptrEq` wrapper specifications emitted by `BigNatLower` on a non-empty plan. -/
def bigPtrEqWraps (P : Program) (cert : ShapeCert) (sched : CircuitSchedule) : List PtrEqWrapSpec :=
  let fast := bigFast P cert
  let repDataId : Shape → Option Nat := fun s => match fast.repOf s with | .data d => some d | _ => none
  let repEnumId : Shape → Option Src.CId := fun s => match fast.repOf s with | .enum ind => some ind | _ => none
  PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId
    (PtrEqReflect.discoverPtrEqCands P cert)

/-- The active `ptrEq` wrapper specifications for `BigNatLower.lowerProgramWithBigNat`:
`discoverPtrEqPlan.wraps` on the empty-plan fast path, and `bigPtrEqWraps` on a non-empty plan. -/
def activePtrEqWraps (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (plan : BigNatPlan) : List PtrEqWrapSpec :=
  if plan.isEmpty then (PtrEqReflect.discoverPtrEqPlan P cert (scanFeatures P) sched).wraps
  else bigPtrEqWraps P cert sched

/-- Optional Fir clock budget for certified `ptrEq` reflexivity short-circuits in `BigNatLower`:
- `none`: unconstrained (`True`), used by the unbounded backward simulation.
- `some B`: every wrapped candidate `w ∈ activePtrEqWraps P cert sched plan` finishes its
  reflexivity call `Fir.evalCall P k w.fid` within clock `B` on every shape-valid key-equivalent
  pair `(v₁, v₂)`.
Vacuously holds with `B = 0` whenever `activePtrEqWraps P cert sched plan = []`. -/
def BigPtrEqClockBudget (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (plan : BigNatPlan) (oB : Option Nat) : Prop :=
  match oB with
  | none => True
  | some B =>
    ∀ w ∈ activePtrEqWraps P cert sched plan, ∀ pfxVals v₁ v₂,
      pfxVals.length = w.prefixLen →
      ValsOk cert dummyEnc (cert.fn w.fid).params (pfxVals ++ [v₁, v₂]) →
      PtrEqReflect.FirValKeyEq v₁ v₂ →
      ∃ k ci, k ≤ B ∧ Fir.evalCall P k w.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor ci []) ∧
        ci.key = w.trueCtor

theorem bigPtrEqClockBudget_none (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (plan : BigNatPlan) : BigPtrEqClockBudget P cert sched plan none := trivial

theorem bigPtrEqClockBudget_of_wraps_nil {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan}
    (hwraps : activePtrEqWraps P cert sched plan = []) :
    BigPtrEqClockBudget P cert sched plan (some 0) := by
  intro w hw
  simp [hwraps] at hw

theorem bigPtrEqClockBudget_mono {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂)
    (h : BigPtrEqClockBudget P cert sched plan (some B₁)) :
    BigPtrEqClockBudget P cert sched plan (some B₂) := by
  intro w hw pfxVals v₁ v₂ hpfx hvs hkeq
  obtain ⟨k, ci, hk, hcall, hkey⟩ := h w hw pfxVals v₁ v₂ hpfx hvs hkeq
  exact ⟨k, ci, hk.trans hle, hcall, hkey⟩

/-- **Value-depth-relative Fir clock budget for certified `ptrEq` reflexivity short-circuits
(`BigPtrEqClockBudgetRelative`):**
Every wrapped candidate `w ∈ activePtrEqWraps P cert sched plan` finishes its reflexivity call
`Fir.evalCall P k w.fid (pfxVals ++ [v₁, v₂])` within `ptrSlope * firValCtorDepth v₁ + ptrSlack`
Fir clock steps on every shape-valid key-equivalent pair `(v₁, v₂)`.
Unlike a uniform constant `B`, this is satisfiable for recursive structural equality functions
(`levelEqFO`, `exprEqFO`, `listEqFO`), and holds trivially with `(0, 0)` whenever
`activePtrEqWraps P cert sched plan = []`. -/
def BigPtrEqClockBudgetRelative (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (plan : BigNatPlan) (ptrSlope ptrSlack : Nat) : Prop :=
  ∀ w ∈ activePtrEqWraps P cert sched plan, ∀ pfxVals v₁ v₂,
    pfxVals.length = w.prefixLen →
    ValsOk cert dummyEnc (cert.fn w.fid).params (pfxVals ++ [v₁, v₂]) →
    PtrEqReflect.FirValKeyEq v₁ v₂ →
    ∃ k ci, k ≤ ptrSlope * firValCtorDepth v₁ + ptrSlack ∧
      Fir.evalCall P k w.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor ci []) ∧
      ci.key = w.trueCtor

omit [Field F] [DecidableEq F] in
theorem bigPtrEqClockBudgetRelative_of_wraps_nil {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan}
    (hwraps : activePtrEqWraps P cert sched plan = []) :
    BigPtrEqClockBudgetRelative P cert sched plan 0 0 := by
  intro w hw
  simp [hwraps] at hw

omit [Field F] [DecidableEq F] in
theorem bigPtrEqClockBudgetRelative_of_uniform {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan} {B : Nat}
    (h : BigPtrEqClockBudget P cert sched plan (some B)) :
    BigPtrEqClockBudgetRelative P cert sched plan 0 B := by
  intro w hw pfxVals v₁ v₂ hpfx hvs hkeq
  obtain ⟨k, ci, hk, hcall, hkey⟩ := h w hw pfxVals v₁ v₂ hpfx hvs hkeq
  exact ⟨k, ci, by simpa using hk, hcall, hkey⟩

omit [Field F] [DecidableEq F] in
theorem bigPtrEqClockBudgetRelative_mono {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan} {s₁ s₂ b₁ b₂ : Nat}
    (hs : s₁ ≤ s₂) (hb : b₁ ≤ b₂)
    (h : BigPtrEqClockBudgetRelative P cert sched plan s₁ b₁) :
    BigPtrEqClockBudgetRelative P cert sched plan s₂ b₂ := by
  intro w hw pfxVals v₁ v₂ hpfx hvs hkeq
  obtain ⟨k, ci, hk, hcall, hkey⟩ := h w hw pfxVals v₁ v₂ hpfx hvs hkeq
  have hm : s₁ * firValCtorDepth v₁ ≤ s₂ * firValCtorDepth v₁ :=
    Nat.mul_le_mul_right _ hs
  exact ⟨k, ci, by omega, hcall, hkey⟩

/-- The active `ptrEq` candidate list matching `activePtrEqWraps P cert sched plan`:
`(discoverPtrEqPlan P cert (scanFeatures P) sched).cands` on the empty-plan fast path,
and `discoverPtrEqCands P cert` on a non-empty BigNat plan. -/
def activePtrEqCands (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (plan : BigNatPlan) : List PtrEqCand :=
  if plan.isEmpty then (PtrEqReflect.discoverPtrEqPlan P cert (scanFeatures P) sched).cands
  else PtrEqReflect.discoverPtrEqCands P cert

omit [Field F] [DecidableEq F] in
/-- **Relative Clock-Budget Discharge via `checkReflEqProgramCtorBounded` (general `cands`, `S3-5`)**:
whenever `checkReflEqProgramCtorBounded P cert cands = true` and every active wrapper
`w ∈ activePtrEqWraps P cert sched plan` comes from some `c ∈ cands`, constructs
`BigPtrEqClockBudgetRelative P cert sched plan (ptrSlopeOf P cert cands) (ptrSlackOf P cert cands)`
— even when `activePtrEqWraps ≠ []`. -/
theorem bigPtrEqClockBudgetRelative_of_checkReflEq_cands {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan} {cands : List PtrEqCand}
    (hchk : Checked P cert)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P cert cands = true)
    (hsub : ∀ w ∈ activePtrEqWraps P cert sched plan,
      ∃ c ∈ cands, c.fid = w.fid ∧ c.trueCtor = w.trueCtor ∧ c.prefixLen = w.prefixLen) :
    BigPtrEqClockBudgetRelative P cert sched plan
      (PtrEqReflect.ptrSlopeOf P cert cands) (PtrEqReflect.ptrSlackOf P cert cands) := by
  intro w hw pfxVals v₁ v₂ hpfx hvs hkeq
  obtain ⟨c, hcmem, hfid, htc, hpfxC⟩ := hsub w hw
  have hvs' : ValsOk cert Fir.Shape.arrEnc (cert.fn c.fid).params (pfxVals ++ [v₁, v₂]) :=
    hfid.symm ▸ hvs
  obtain ⟨k, ci, hk, hcall, hkey⟩ :=
    PtrEqReflect.evalCall_refl_of_checkReflEq_clocked hchk hrefl hcmem
      (hpfx.trans hpfxC.symm) hvs' hkeq
  rw [← firValCtorDepth_eq_ctorDepth] at hk
  exact ⟨k, ci, hk, hfid ▸ hcall, hkey.trans htc⟩

omit [Field F] [DecidableEq F] in
/-- **Automatic `BigPtrEqClockBudgetRelative` Discharge (`S3-5`)**:
discharges `BigPtrEqClockBudgetRelative` directly from the single decidable Boolean check
`PtrEqReflect.checkReflEqProgramCtorBounded P cert (activePtrEqCands P cert sched plan) = true`,
handling BOTH empty and non-empty BigNat plans automatically — even when
`activePtrEqWraps P cert sched plan ≠ []`! -/
theorem bigPtrEqClockBudgetRelative_of_checkReflEq {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan}
    (hchk : Checked P cert)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P cert
      (activePtrEqCands P cert sched plan) = true) :
    BigPtrEqClockBudgetRelative P cert sched plan
      (PtrEqReflect.ptrSlopeOf P cert (activePtrEqCands P cert sched plan))
      (PtrEqReflect.ptrSlackOf P cert (activePtrEqCands P cert sched plan)) := by
  intro w hw pfxVals v₁ v₂ hpfx hvs hkeq
  cases hEmp : plan.isEmpty with
  | true =>
    simp only [activePtrEqWraps, activePtrEqCands, hEmp, ↓reduceIte] at hw hrefl ⊢
    have hplan := PtrEqReflect.discoverPtrEqPlan_checked P cert (scanFeatures P) sched
    unfold PtrEqReflect.checkPtrEqPlan at hplan
    simp only [Bool.and_eq_true, List.all_eq_true] at hplan
    obtain ⟨k, ci, hk, hcall, hkey⟩ :=
      PtrEqReflect.evalCall_wrap_refl_of_checkWrapSpec_clocked hchk hrefl (hplan.2 w hw) hpfx hvs hkeq
    rw [← firValCtorDepth_eq_ctorDepth] at hk
    exact ⟨k, ci, hk, hcall, hkey⟩
  | false =>
    simp only [activePtrEqWraps, activePtrEqCands, hEmp, Bool.false_eq_true, ↓reduceIte] at hw hrefl ⊢
    unfold bigPtrEqWraps at hw
    obtain ⟨k, ci, hk, hcall, hkey⟩ :=
      PtrEqReflect.evalCall_wrap_refl_of_buildPtrEqWraps_clocked hchk hrefl hw hpfx hvs hkeq
    rw [← firValCtorDepth_eq_ctorDepth] at hk
    exact ⟨k, ci, hk, hcall, hkey⟩

omit [Field F] [DecidableEq F] in
/-- Simple `(cands.length + 1)` linear-clock corollary of `bigPtrEqClockBudgetRelative_of_checkReflEq_cands`:
constructs `BigPtrEqClockBudgetRelative P cert sched plan (cands.length + 1) (cands.length + 1)`
whenever lower-SCC constructor gain is `0` and leaf unary call depth is at most `1`. -/
theorem bigPtrEqClockBudgetRelative_of_checkReflEq_simple {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan} {cands : List PtrEqCand}
    (hchk : Checked P cert)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P cert cands = true)
    (hgain : (PtrEqReflect.ptrStatsOf P cert cands).1 = 0)
    (hleaf : (PtrEqReflect.ptrStatsOf P cert cands).2 ≤ 1)
    (hsub : ∀ w ∈ activePtrEqWraps P cert sched plan,
      ∃ c ∈ cands, c.fid = w.fid ∧ c.trueCtor = w.trueCtor ∧ c.prefixLen = w.prefixLen) :
    BigPtrEqClockBudgetRelative P cert sched plan (cands.length + 1) (cands.length + 1) := by
  intro w hw pfxVals v₁ v₂ hpfx hvs hkeq
  obtain ⟨c, hcmem, hfid, htc, hpfxC⟩ := hsub w hw
  have hvs' : ValsOk cert Fir.Shape.arrEnc (cert.fn c.fid).params (pfxVals ++ [v₁, v₂]) :=
    hfid.symm ▸ hvs
  obtain ⟨k, ci, hk, hcall, hkey⟩ :=
    PtrEqReflect.evalCall_refl_of_checkReflEq_clocked_simple hchk hrefl hgain hleaf hcmem
      (hpfx.trans hpfxC.symm) hvs' hkeq
  rw [← firValCtorDepth_eq_ctorDepth] at hk
  exact ⟨k, ci, hk, hfid ▸ hcall, hkey.trans htc⟩

/-- Heap-scoped `ptrEq` clock budget for `BigNatLower`: when `oB = some (_, slack)`, every
active `ptrEq` wrapper terminates within `slack` Fir steps on any `BTVR`-represented pair whose
heap satisfies `HeapBelow oH h`. Derived automatically from `BigPtrEqClockBudgetRelative` plus
an upper bound on `firValCtorDepth` over the final heap `H`. -/
def BigPtrEqClockBudgetOn (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (plan : BigNatPlan) (oH : Option (Heap F)) (oB : Option (Nat × Nat)) : Prop :=
  match oB with
  | none => True
  | some (_, slack) =>
    ∀ w ∈ activePtrEqWraps P cert sched plan, ∀ h pfxVals v₁ v₂ w₁,
      HeapBelow oH h →
      BTVR P cert plan (bigFast P cert) h (.base (.data w.dataId)) v₁ w₁ →
      pfxVals.length = w.prefixLen →
      ValsOk cert dummyEnc (cert.fn w.fid).params (pfxVals ++ [v₁, v₂]) →
      PtrEqReflect.FirValKeyEq v₁ v₂ →
      ∃ k ci, k ≤ slack ∧ Fir.evalCall P k w.fid (pfxVals ++ [v₁, v₂]) = .ok (.ctor ci []) ∧
        ci.key = w.trueCtor

omit [DecidableEq F] in
theorem bigPtrEqClockBudgetOn_none (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (plan : BigNatPlan) (oH : Option (Heap F)) :
    BigPtrEqClockBudgetOn P cert sched plan oH none := trivial

omit [DecidableEq F] in
theorem bigPtrEqClockBudgetOn_of_wraps_nil {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan} {oH : Option (Heap F)}
    {slope slack : Nat}
    (hwraps : activePtrEqWraps P cert sched plan = []) :
    BigPtrEqClockBudgetOn P cert sched plan oH (some (slope, slack)) := by
  intro w hw
  simp [hwraps] at hw

omit [DecidableEq F] in
theorem bigPtrEqClockBudgetOn_of_uniform {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan} {oH : Option (Heap F)}
    {B slope slack : Nat} (hle : B ≤ slack)
    (h : BigPtrEqClockBudget P cert sched plan (some B)) :
    BigPtrEqClockBudgetOn P cert sched plan oH (some (slope, slack)) := by
  intro w hw _ pfxVals v₁ v₂ _ _ _ hpfx hvs hkeq
  obtain ⟨k, ci, hk, hcall, hkey⟩ := h w hw pfxVals v₁ v₂ hpfx hvs hkeq
  exact ⟨k, ci, hk.trans hle, hcall, hkey⟩

/-- Bound-function soundness hook for external precompile bindings (`f ∈ boundFids`) with
optional relative Fir clock bound `oB`. Vacuously holds for `boundFids = []`. -/
def BigBoundHook (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (boundFids : List FunId) (oB : Option (Nat × Nat)) : Prop :=
  ∀ f ∈ boundFids, ∀ (fd : Fun),
    P.fun? f = some fd → f < P.size →
    ∀ (d' : Nat) (vs : List Fir.Val) (ws : List (SourceValue F))
      (h : Heap F) (r : SourceValue F) (h' : Heap F),
      BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws →
      ValsOk cert dummyEnc (cert.fn f).params vs →
      EvalFnN world d' (qualified (funName f)) ws h r h' →
      ∃ k v, RelClockBound oB (d' + 1) k ∧ Fir.evalCall P k f vs = .ok v ∧
        BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r

theorem bigBoundHook_nil (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (world : World F) (oB : Option (Nat × Nat)) :
    BigBoundHook P cert plan world [] oB :=
  fun _ h => nomatch h

/-- Depth-capped counterpart of `BigBoundHook` (`S5-02`): requires the bound-function
soundness contract only for calls at depth `d' < maxDepth` (matching
`CodecBytesBoundSound.BigBoundHookBelow` definitionally!). -/
def BigBoundHookCap (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (boundFids : List FunId) (oB : Option (Nat × Nat)) (maxDepth : Nat) : Prop :=
  ∀ f ∈ boundFids, ∀ (fd : Fun),
    P.fun? f = some fd → f < P.size →
    ∀ (d' : Nat), d' < maxDepth →
    ∀ (vs : List Fir.Val) (ws : List (SourceValue F))
      (h : Heap F) (r : SourceValue F) (h' : Heap F),
      BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws →
      ValsOk cert dummyEnc (cert.fn f).params vs →
      EvalFnN world d' (qualified (funName f)) ws h r h' →
      ∃ k v, RelClockBound oB (d' + 1) k ∧ Fir.evalCall P k f vs = .ok v ∧
        BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r

/-- Depth-indexed BigNat-aware function soundness invariant (calls at depths `< d`) with
optional ambient heap `oH` and relative Fir clock bound `oB`. -/
def BFunSoundN (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv)
    (world : World F) (oH : Option (Heap F)) (oB : Option (Nat × Nat)) (d : Nat) : Prop :=
  ∀ d' < d, ∀ (f : FunId) (fd : Fun),
    P.fun? f = some fd → f < P.size →
    ∀ (vs : List Fir.Val) (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      BTVRs P cert plan fast h (paramBigReps cert plan fast f fd) vs ws →
      ValsOk cert dummyEnc (cert.fn f).params vs →
      EvalFnN world d' (qualified (funName f)) ws h r h' →
      HeapBelow oH h' →
      ∃ k v, RelClockBound oB (d' + 1) k ∧ Fir.evalCall P k f vs = .ok v ∧
        BTVR P cert plan fast h' (retBigRep cert plan fast f) v r

/-- Depth-indexed inductive invariant for BigNat-lowered `Fir.Code` backward simulation with
optional ambient heap `oH` and relative Fir clock bound `oB`, for code that is narrow-free
(`codeNarrowFree`: no branch narrowing after a `Nat` bound test), as the gate
`noNatBoundNarrowing` guarantees for every function body. -/
def BCodeSoundAt (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan) (world : World F)
    (ps : BigProgramState P cert sched lp plan) (oH : Option (Heap F))
    (oB : Option (Nat × Nat)) (d : Nat) : Prop :=
  ∀ (fid : FunId) (retR : BigRep)
    (vm : BVarMap) (jenv : List BJEntry) (nz : List Var) (offs : OffMap) (loaded : LoadedMap)
    (c : Code) (st st' : BState) (e : Lower.Expr)
    (ρ : Env) (J : List Fir.JEntry) (locals : Environment F Nat)
    (h : Heap F) (r : SourceValue F) (h' : Heap F),
    let feat := scanFeatures P
    let fast := bigFast P cert
    retR = retBigRep cert plan fast fid →
    fast.repOf (cert.fn fid).ret = repOf P cert feat (cert.fn fid).ret →
    isBigCoreRep retR = true →
    Fir.Shape.CodeOk P cert (cert.fn fid) c →
    TypedBackward.codeNarrowFree P cert (cert.fn fid) c = true →
    TypedBackward.codeParamsNodup c = true →
    codeBigOk P cert feat fast (cert.fn fid) c = true →
    (∀ p ∈ vm, isBigCoreRep p.2.2 = true) →
    (∀ y ny ry, vm.lookup y = some (ny, ry) →
      ry = varBigRep cert plan fast fid y ∧
      fast.repOf ((cert.fn fid).var y) = repOf P cert feat ((cert.fn fid).var y)) →
    (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, isBigCoreRep pr = true) →
    tCodeBigE { base := { P, cert, feat, sched }, bigPlan := plan, fast }
      fid retR vm jenv nz offs loaded c st = .ok (e, st') →
    DemandLe st'.base.demand lp.demand →
    BFlagsLe st' ps.stFinal →
    AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1) →
    AllLocalLt st.base.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
    AllLocalLt st.base.nextLocal (offs.map fun p => p.2.1) →
    AllLocalLt st.base.nextLocal (loaded.map fun p => p.2.1) →
    (∀ g ∈ st'.base.lifted,
      isCleanNoU32 g.body = true ∧
      WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
        (qualifyExprF F (Peephole.rewriteExpr g.body))) →
    EnvOk cert dummyEnc (cert.fn fid) ρ →
    BEnvRel P cert plan fast h vm ρ locals →
    BJEnvRel P cert plan fast world oH oB d h fid jenv J locals →
    NzRel ρ nz →
    OffsRel ρ locals offs →
    BLoadedRel P cert plan fast h ρ vm locals loaded →
    EvalExprN world d [] locals (qualifyExprF F e) h r h' →
    HeapBelow oH h' →
    ∃ k v, RelClockBound oB d k ∧ Fir.eval P k ρ J c = .ok v ∧
      BTVR P cert plan fast h' retR v r

/-- A local invariant for FIR calls in backward simulation. Obligations at calls
are checked on the actual evaluated arguments. Join entries must be safe for
arbitrary arguments, and a call must preserve safety for arbitrary returns. -/
structure CallGuard (P : Program) where
  allowed : FunId → List Fir.Val → Prop
  safe : Env → Code → Prop
  start : ∀ {f fd}, P.fun? f = some fd → f < P.size → ∀ ρ, safe ρ fd.body
  call : ∀ {ρ x g as k vs}, safe ρ (.bind x (.call g as) k) →
    evalArgs ρ as = some vs → allowed g vs
  afterCall : ∀ {ρ x g as k}, safe ρ (.bind x (.call g as) k) → ∀ v, safe (ρ.insert x v) k
  bind : ∀ {ρ x rhs k v}, safe ρ (.bind x rhs k) →
    evalRhs P ρ rhs = .ok v → safe (ρ.insert x v) k
  join : ∀ {ρ j ps recFlag body k}, safe ρ (.jp j ps recFlag body k) →
    (∀ vs, safe (Fir.bindAll ρ ps vs) body) ∧ safe ρ k
  branch : ∀ {ρ x alts d v key fs body}, safe ρ (.case x alts d) →
    ρ.get? x = some v → v.asCtor P.known = some (key, fs) →
    Alt.mk key body ∈ alts → safe ρ body
  fallback : ∀ {ρ x alts body}, safe ρ (.case x alts (some body)) → safe ρ body
  tail : ∀ {ρ g as vs}, safe ρ (.tcall g as) → evalArgs ρ as = some vs → allowed g vs

def CallGuard.unrestricted (P : Program) : CallGuard P where
  allowed _ _ := True
  safe _ _ := True
  start := by intros; trivial
  call := by intros; trivial
  afterCall := by intros; trivial
  bind := by intros; trivial
  join := by intros; exact ⟨fun _ => trivial, trivial⟩
  branch := by intros; trivial
  fallback := by intros; trivial
  tail := by intros; trivial

/-- The depth-capped hook needs to cover only calls allowed by the invariant. -/
def GuardedBoundHookCap (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (boundFids : List FunId) (oB : Option (Nat × Nat)) (maxDepth : Nat) (guard : CallGuard P) : Prop :=
  ∀ f ∈ boundFids, ∀ (fd : Fun),
    P.fun? f = some fd → f < P.size →
    ∀ (d' : Nat), d' < maxDepth →
    ∀ (vs : List Fir.Val) (ws : List (SourceValue F))
      (h : Heap F) (r : SourceValue F) (h' : Heap F),
      BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws →
      ValsOk cert dummyEnc (cert.fn f).params vs →
      EvalFnN world d' (qualified (funName f)) ws h r h' →
      guard.allowed f vs →
      ∃ k v, RelClockBound oB (d' + 1) k ∧ Fir.evalCall P k f vs = .ok v ∧
        BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r

/-- The guarded hook must be available at every unbound entry. Its invariant
is discharged internally for calls made by the generated FIR code. -/
def GuardedHookBelow (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (world : World F)
    (ids : List FunId) (oB : Option (Nat × Nat)) (cap : Nat) : Prop :=
  ∃ guard : CallGuard P, (∀ f, f ∉ ids → ∀ vs, guard.allowed f vs) ∧
    GuardedBoundHookCap P cert plan world ids oB cap guard

theorem GuardedHookBelow.of_unrestricted {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {ids : List FunId} {oB : Option (Nat × Nat)} {cap : Nat}
    (full : BigBoundHookCap P cert plan world ids oB cap) :
    GuardedHookBelow P cert plan world ids oB cap :=
  ⟨.unrestricted P, fun _ _ _ => trivial,
    fun f hf fd hfun hsz n hn vs ws h r h' reps ok ev _ =>
      full f hf fd hfun hsz n hn vs ws h r h' reps ok ev⟩

/-- Function soundness at calls permitted by the invariant. -/
def GuardedBFunSoundN (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv)
    (world : World F) (oH : Option (Heap F)) (oB : Option (Nat × Nat)) (d : Nat) (guard : CallGuard P) : Prop :=
  ∀ d' < d, ∀ (f : FunId) (fd : Fun),
    P.fun? f = some fd → f < P.size →
    ∀ (vs : List Fir.Val) (ws : List (SourceValue F)) (h : Heap F) (r : SourceValue F) (h' : Heap F),
      BTVRs P cert plan fast h (paramBigReps cert plan fast f fd) vs ws →
      ValsOk cert dummyEnc (cert.fn f).params vs →
      EvalFnN world d' (qualified (funName f)) ws h r h' →
      HeapBelow oH h' →
      guard.allowed f vs →
      ∃ k v, RelClockBound oB (d' + 1) k ∧ Fir.evalCall P k f vs = .ok v ∧
        BTVR P cert plan fast h' (retBigRep cert plan fast f) v r

/-- Depth-indexed inductive invariant for BigNat-lowered `Fir.Code` backward simulation with
optional ambient heap `oH` and relative Fir clock bound `oB`, for narrow-free code
(`codeNarrowFree`) that is safe for `guard`. -/
def GuardedBCodeSoundAt (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan) (world : World F)
    (ps : BigProgramState P cert sched lp plan) (oH : Option (Heap F))
    (oB : Option (Nat × Nat)) (d : Nat) (guard : CallGuard P) : Prop :=
  ∀ (fid : FunId) (retR : BigRep)
    (vm : BVarMap) (jenv : List BJEntry) (nz : List Var) (offs : OffMap) (loaded : LoadedMap)
    (c : Code) (st st' : BState) (e : Lower.Expr)
    (ρ : Env) (J : List Fir.JEntry) (locals : Environment F Nat)
    (h : Heap F) (r : SourceValue F) (h' : Heap F),
    guard.safe ρ c →
    let feat := scanFeatures P
    let fast := bigFast P cert
    retR = retBigRep cert plan fast fid →
    fast.repOf (cert.fn fid).ret = repOf P cert feat (cert.fn fid).ret →
    isBigCoreRep retR = true →
    Fir.Shape.CodeOk P cert (cert.fn fid) c →
    TypedBackward.codeNarrowFree P cert (cert.fn fid) c = true →
    TypedBackward.codeParamsNodup c = true →
    codeBigOk P cert feat fast (cert.fn fid) c = true →
    (∀ p ∈ vm, isBigCoreRep p.2.2 = true) →
    (∀ y ny ry, vm.lookup y = some (ny, ry) →
      ry = varBigRep cert plan fast fid y ∧
      fast.repOf ((cert.fn fid).var y) = repOf P cert feat ((cert.fn fid).var y)) →
    (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, isBigCoreRep pr = true) →
    tCodeBigE { base := { P, cert, feat, sched }, bigPlan := plan, fast }
      fid retR vm jenv nz offs loaded c st = .ok (e, st') →
    DemandLe st'.base.demand lp.demand →
    BFlagsLe st' ps.stFinal →
    AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1) →
    AllLocalLt st.base.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
    AllLocalLt st.base.nextLocal (offs.map fun p => p.2.1) →
    AllLocalLt st.base.nextLocal (loaded.map fun p => p.2.1) →
    (∀ g ∈ st'.base.lifted,
      isCleanNoU32 g.body = true ∧
      WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
        (qualifyExprF F (Peephole.rewriteExpr g.body))) →
    EnvOk cert dummyEnc (cert.fn fid) ρ →
    BEnvRel P cert plan fast h vm ρ locals →
    BJEnvRel P cert plan fast world oH oB d h fid jenv J locals →
    NzRel ρ nz →
    OffsRel ρ locals offs →
    BLoadedRel P cert plan fast h ρ vm locals loaded →
    EvalExprN world d [] locals (qualifyExprF F e) h r h' →
    HeapBelow oH h' →
    ∃ k v, RelClockBound oB d k ∧ Fir.eval P k ρ J c = .ok v ∧
      BTVR P cert plan fast h' retR v r

omit [Field F] [DecidableEq F] in
private theorem buildPtrEqWraps_mem_inv {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {fast : FastRepEnv} {cands : List PtrEqCand} {w : PtrEqWrapSpec}
    (hmem : w ∈ PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData
      (fun s => match fast.repOf s with | .data d => some d | _ => none)
      (fun s => match fast.repOf s with | .enum ind => some ind | _ => none) cands) :
    ∃ cand fd pa pb ks idx entry,
      cand ∈ cands ∧
      P.fun? cand.fid = some fd ∧
      fd.params.length = cand.prefixLen + 2 ∧
      (fd.params.map Prod.fst).drop cand.prefixLen = [pa, pb] ∧
      fast.repOf ((cert.fn cand.fid).var pa) = .data w.dataId ∧
      fast.repOf ((cert.fn cand.fid).var pb) = .data w.dataId ∧
      fast.repOf (cert.fn cand.fid).ret = .enum w.retEnumId ∧
      fast.isPtrData w.dataId = true ∧
      cert.enum? w.retEnumId = some ks ∧
      cand.trueCtor ∈ ks ∧
      ctorEntry? P cand.trueCtor = some (idx, entry) ∧
      entry.arity = 0 ∧
      w.fid = cand.fid ∧
      w.trueCtor = cand.trueCtor ∧
      w.trueIdx = idx ∧
      w.trueNm = ctorNameOf idx cand.trueCtor ∧
      w.prefixLen = cand.prefixLen := by
  unfold PtrEqReflect.buildPtrEqWraps at hmem
  obtain ⟨cand, hcandMem, hsome⟩ := List.mem_filterMap.mp hmem
  cases hfun : P.fun? cand.fid with
  | none => simp [hfun] at hsome
  | some fd =>
    simp only [hfun] at hsome
    split at hsome
    · cases hsome
    · split at hsome
      · cases hsome
      · rename_i hNotSkip hNotNeLen
        have hlen : fd.params.length = cand.prefixLen + 2 := by simpa using hNotNeLen
        cases hdrop : (fd.params.map Prod.fst).drop cand.prefixLen with
        | nil => simp [hdrop] at hsome
        | cons pa r0 =>
          cases r0 with
          | nil => simp [hdrop] at hsome
          | cons pb r1 =>
            cases r1 with
            | cons _ _ => simp [hdrop] at hsome
            | nil =>
              simp only [hdrop] at hsome
              cases hra : fast.repOf ((cert.fn cand.fid).var pa) with
              | data da =>
                cases hrb : fast.repOf ((cert.fn cand.fid).var pb) with
                | data db =>
                  cases hrr : fast.repOf (cert.fn cand.fid).ret with
                  | «enum» ind =>
                    simp only [hra, hrb, hrr] at hsome
                    split at hsome
                    · rename_i hdaPtr
                      simp only [Bool.and_eq_true, beq_iff_eq] at hdaPtr
                      obtain ⟨rfl, hptr⟩ := hdaPtr
                      cases henum : cert.enum? ind with
                      | none => simp [henum] at hsome
                      | some ks =>
                        cases hce : ctorEntry? P cand.trueCtor with
                        | none => simp [henum, hce] at hsome
                        | some ie =>
                          rcases ie with ⟨idx, entry⟩
                          simp only [henum, hce] at hsome
                          split at hsome
                          · rename_i hctAr
                            simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hctAr
                            simp only [Option.some.injEq] at hsome
                            subst hsome
                            exact ⟨cand, fd, pa, pb, ks, idx, entry, hcandMem, hfun, hlen, hdrop,
                              hra, hrb, hrr, hptr, henum, hctAr.1, hce, hctAr.2, rfl, rfl, rfl, rfl, rfl⟩
                          · cases hsome
                    · cases hsome
                  | _ => simp [hra, hrb, hrr] at hsome
                | _ => simp [hra, hrb] at hsome
              | _ => simp [hra] at hsome

omit [DecidableEq F] in
theorem bigPtrEqClockBudgetOn_of_relative {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan}
    {H : Heap F} {ptrSlope ptrSlack valCap slope slack : Nat}
    (hne : plan.isEmpty = false)
    (hrel : BigPtrEqClockBudgetRelative P cert sched plan ptrSlope ptrSlack)
    (hcap : ∀ (d : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P cert).isPtrData d = true →
      BTVR P cert plan (bigFast P cert) H (.base (.data d)) v w →
      firValCtorDepth v ≤ valCap)
    (hle : ptrSlope * valCap + ptrSlack ≤ slack) :
    BigPtrEqClockBudgetOn P cert sched plan (some H) (some (slope, slack)) := by
  intro w hw h pfxVals v₁ v₂ w₁ hBelow hbtvr hpfx hvs hkeq
  have hwBig : w ∈ bigPtrEqWraps P cert sched := by
    simpa [activePtrEqWraps, hne] using hw
  have hptr : (bigFast P cert).isPtrData w.dataId = true := by
    unfold bigPtrEqWraps at hwBig
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hptr, _⟩ :=
      buildPtrEqWraps_mem_inv hwBig
    exact hptr
  have hdep : firValCtorDepth v₁ ≤ valCap :=
    hcap w.dataId v₁ w₁ hptr (hbtvr.extend hBelow)
  obtain ⟨k, ci, hk, hcall, hkey⟩ := hrel w hw pfxVals v₁ v₂ hpfx hvs hkeq
  have hmul : ptrSlope * firValCtorDepth v₁ ≤ ptrSlope * valCap :=
    Nat.mul_le_mul_left ptrSlope hdep
  exact ⟨k, ci, by omega, hcall, hkey⟩

omit [Field F] [DecidableEq F] in
/-- Automatic `(activePtrEqCands.length + 1)` simple corollary discharging `hsub` for
both empty and non-empty BigNat plans. -/
theorem bigPtrEqClockBudgetRelative_of_checkReflEq_active_simple {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan}
    (hchk : Checked P cert)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P cert
      (activePtrEqCands P cert sched plan) = true)
    (hgain : (PtrEqReflect.ptrStatsOf P cert (activePtrEqCands P cert sched plan)).1 = 0)
    (hleaf : (PtrEqReflect.ptrStatsOf P cert (activePtrEqCands P cert sched plan)).2 ≤ 1) :
    BigPtrEqClockBudgetRelative P cert sched plan
      ((activePtrEqCands P cert sched plan).length + 1)
      ((activePtrEqCands P cert sched plan).length + 1) := by
  refine bigPtrEqClockBudgetRelative_of_checkReflEq_simple hchk hrefl hgain hleaf ?_
  intro w hw
  cases hEmp : plan.isEmpty with
  | true =>
    simp only [activePtrEqWraps, activePtrEqCands, hEmp, ↓reduceIte] at hw ⊢
    have hplan := PtrEqReflect.discoverPtrEqPlan_checked P cert (scanFeatures P) sched
    unfold PtrEqReflect.checkPtrEqPlan at hplan
    simp only [Bool.and_eq_true, List.all_eq_true] at hplan
    have hws := hplan.2 w hw
    unfold PtrEqReflect.checkWrapSpec at hws
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hws
    obtain ⟨⟨⟨⟨⟨c, hcmem, ⟨hfid, htc⟩, hpfxC⟩, _⟩, _⟩, _⟩, _⟩ := hws
    exact ⟨c, hcmem, hfid, htc, hpfxC⟩
  | false =>
    simp only [activePtrEqWraps, activePtrEqCands, hEmp, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    unfold bigPtrEqWraps at hw
    obtain ⟨cand, _, _, _, _, _, _, hcandMem, _, _, _, _, _, _, _, _, _, _, _,
      hwFid, hwTc, _, _, hwPfx⟩ := buildPtrEqWraps_mem_inv hw
    exact ⟨cand, hcandMem, hwFid.symm, hwTc.symm, hwPfx.symm⟩

/-- Per-wrapper clock budget for `eval_bigPtrEqWrapperBody_sound`. -/
def bigPtrEqWrapBudget (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv)
    (w : PtrEqWrapSpec) (oH : Option (Heap F)) (oB : Option (Nat × Nat)) : Prop :=
  match oB with
  | none => True
  | some (_, slack) =>
    ∀ h pfxVals va vb w1,
      HeapBelow oH h →
      BTVR P cert plan fast h (.base (.data w.dataId)) va w1 →
      pfxVals.length = w.prefixLen →
      ValsOk cert dummyEnc (cert.fn w.fid).params (pfxVals ++ [va, vb]) →
      PtrEqReflect.FirValKeyEq va vb →
      ∃ k ci, k ≤ slack ∧ Fir.evalCall P k w.fid (pfxVals ++ [va, vb]) = .ok (.ctor ci []) ∧
        ci.key = w.trueCtor

/-- Operational soundness of `TypedLower.ptrEqWrapperBody` under `BTVR` and `BigNatLower`'s
`buildPtrEqWraps`, with optional ambient heap `oH` and relative Fir clock bound `oB`. -/
theorem eval_bigPtrEqWrapperBody_sound
    (fc : FieldCompatible F) {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F}
    {oH : Option (Heap F)} {oB : Option (Nat × Nat)} {d : Nat}
    {w : PtrEqWrapSpec} {pfxNames : List String} {p0 p1 : String}
    {pfxVs : List Fir.Val} {v1 v2 : Fir.Val}
    {pfxWs : List (SourceValue F)} {w1 w2 r : SourceValue F} {h h' : Heap F}
    (hchk : Checked P cert) (hdn : dataCtorsNodup cert = true) (hnd : (objCtorNames P).Nodup)
    (hwMem : w ∈ PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData
      (fun s => match fast.repOf s with | .data d => some d | _ => none)
      (fun s => match fast.repOf s with | .enum ind => some ind | _ => none)
      (PtrEqReflect.discoverPtrEqCands P cert))
    (hbud : bigPtrEqWrapBudget P cert plan fast w oH oB)
    (hBelow : HeapBelow oH h)
    (hpnsNd : (pfxNames ++ [p0, p1]).Nodup)
    (hpfxVLen : pfxVs.length = w.prefixLen)
    (hpfxWLen : pfxNames.length = pfxWs.length)
    (hbtvr1 : BTVR P cert plan fast h (.base (.data w.dataId)) v1 w1)
    (hbtvr2 : BTVR P cert plan fast h (.base (.data w.dataId)) v2 w2)
    (hvsOk : ValsOk cert dummyEnc (cert.fn w.fid).params (pfxVs ++ [v1, v2]))
    (ev : EvalExprN world d [] ((pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2]))
      (qualifyExprF F (ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1)) h r h') :
    (h' = h ∧ ∃ k v, RelClockBound oB 0 k ∧ Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok v ∧
      BTVR P cert plan fast h' (.base (.enum w.retEnumId)) v r) ∨
    (∃ d'', d'' < d ∧
      EvalFnN world d'' (qualified (slowFunName w.fid)) (pfxWs ++ [w1, w2]) h r h') := by
  unfold ptrEqWrapperBody at ev
  obtain ⟨_, hmid, evPtr, hArm⟩ := evalExprN_match_lit_wild_inv ev
  simp only [qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map, List.map] at evPtr
  obtain ⟨_, _, _, hm, equal, evL, evR, _, _, rfl, hsound⟩ := evalExprN_ptrEq_inv evPtr
  obtain ⟨hloc1, hhm⟩ := evalExprN_var_inv evL
  subst hm
  obtain ⟨hloc2, hhmid⟩ := evalExprN_var_inv evR
  subst hmid
  have hzipEq : (pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2]) =
      pfxNames.zip pfxWs ++ [(p0, w1), (p1, w2)] := by
    rw [List.zip_append hpfxWLen]; rfl
  have hfind0 : ((pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2])).find? (·.1 == p0) = some (p0, w1) :=
    find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  have hfind1 : ((pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2])).find? (·.1 == p1) = some (p1, w2) :=
    find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  rw [hfind0, Option.some.injEq, Prod.mk.injEq] at hloc1
  obtain ⟨_, hw1Eq⟩ := hloc1
  rw [hfind1, Option.some.injEq, Prod.mk.injEq] at hloc2
  obtain ⟨_, hw2Eq⟩ := hloc2
  rcases hArm with ⟨hv1, evArm1⟩ | ⟨_, evArm2⟩
  · left
    have heqTrue : equal = true := by
      cases equal with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.field.injEq, Nat.cast_one] at hv1
        exact absurd hv1 (zero_ne_one (α := F))
    have hveq : HeapValueEq h w1 w2 := by rw [hw1Eq, hw2Eq]; exact hsound heqTrue
    have hkeq : PtrEqReflect.FirValKeyEq v1 v2 :=
      BTVR_heapValueEq_inj fc hdn hnd hbtvr1 hbtvr2 hveq
    obtain ⟨cand, _, _, _, ks, idx, entry, hcandMem, _, _, _, _, _, _, _, henum, htcMem, hce, har0,
      hwFid, hwTc, _, hwNm, hwPfx⟩ := buildPtrEqWraps_mem_inv hwMem
    obtain ⟨hatIdx, hentryKey⟩ := ctorEntry?_sound hce
    have hrefl := PtrEqReflect.discoverPtrEqCands_sound P cert
    have hvsOk' : ValsOk cert Fir.Shape.arrEnc (cert.fn cand.fid).params (pfxVs ++ [v1, v2]) :=
      hwFid ▸ hvsOk
    simp only [qualifyExprF, qualifyExpr, TypedBackward.qualifyName_enumName, Option.map_some,
      List.map_nil, Aiur.Generic.Expr.map] at evArm1
    obtain ⟨_, evArgs, rfl⟩ := evalExprN_construct_inv evArm1
    cases evArgs
    cases oB with
    | none =>
      obtain ⟨k, ci, hcall, hkci⟩ :=
        PtrEqReflect.evalCall_refl_of_checkReflEq hchk hrefl hcandMem (hpfxVLen.trans hwPfx) hvsOk' hkeq
      refine ⟨rfl, k, .ctor ci [], trivial, hwFid.symm ▸ hcall, ?_⟩
      rw [hwNm, ← hkci]
      exact .enumVal henum (hkci.symm ▸ htcMem) hatIdx (hentryKey.trans hkci.symm) har0
    | some ss =>
      dsimp only [bigPtrEqWrapBudget] at hbud
      obtain ⟨k, ci, hkB, hcall, hkci⟩ := hbud h pfxVs v1 v2 w1 hBelow hbtvr1 hpfxVLen hvsOk hkeq
      refine ⟨rfl, k, .ctor ci [], RelClockBound.of_le_slack hkB, hcall, ?_⟩
      have hkci' : ci.key = cand.trueCtor := hkci.trans hwTc
      rw [hwNm, ← hkci']
      exact .enumVal henum (hkci'.symm ▸ htcMem) hatIdx (hentryKey.trans hkci'.symm) har0
  · right
    simp only [callE, qualifyExprF, qualifyExpr, TypedBackward.qualifyName_slowFunName,
      Option.map_some, Aiur.Generic.Expr.map, map_qualifyExprF_vE] at evArm2
    obtain ⟨d'', _, _, hd'', evArgs, evSlow⟩ := evalExprN_call_inv evArm2
    have hallLen : (pfxNames ++ [p0, p1]).length = (pfxWs ++ [w1, w2]).length := by simp [hpfxWLen]
    obtain ⟨rfl, rfl⟩ := evalArgsN_map_var hallLen
      (fun p hp => find?_zip_of_nodup hpnsNd hp) evArgs
    exact ⟨d'', hd'', evSlow⟩

private theorem evalArgs_map_var_big {world : World F} {locals : Environment F Nat} {h : Heap F} :
    ∀ {ks : List String} {ws : List (SourceValue F)},
      ks.length = ws.length →
      (∀ p ∈ ks.zip ws, locals.find? (·.1 == p.1) = some p) →
      EvalArgs world [] locals (ks.map Aiur.Generic.Expr.var) h ws h
  | [], [], _, _ => .nil
  | _ :: _, [], hlen, _ => by cases hlen
  | [], _ :: _, hlen, _ => by cases hlen
  | k :: ks, w :: ws, hlen, hloc =>
    .cons (.var (hloc (k, w) (by simp)))
      (evalArgs_map_var_big (Nat.succ.inj hlen) (fun p hp => hloc p (by simp [hp])))

omit [Field F] [DecidableEq F] in
private theorem fuseList_map_vE_big (env : Peephole.ConstEnv) :
    ∀ xs : List String, Peephole.fuseList env (xs.map vE) = xs.map vE
  | [] => rfl
  | _ :: tl => by simp [Peephole.fuseList, Peephole.fuseExpr, vE, fuseList_map_vE_big env tl]

omit [Field F] [DecidableEq F] in
private theorem tryFuseCall_nil_slowFunName (fid : FunId) (args : List Lower.Expr) :
    Peephole.tryFuseCall [] (PtrEqReflect.slowFunName fid) (some []) args = none := by
  have hneAdd : (PtrEqReflect.slowFunName fid == "UInt32::add") = false := by
    apply beq_false_of_ne
    intro heq
    have h := congrArg String.toList heq
    simp [PtrEqReflect.slowFunName] at h
  have hneOr : (PtrEqReflect.slowFunName fid == "UInt32::or") = false := by
    apply beq_false_of_ne
    intro heq
    have h := congrArg String.toList heq
    simp [PtrEqReflect.slowFunName] at h
  unfold Peephole.tryFuseCall
  cases args with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      cases rest' with
      | cons _ _ => rfl
      | nil =>
        simp only [hneAdd, Bool.false_eq_true, ↓reduceIte, hneOr]
        split
        · cases b <;> rfl
        · rfl

omit [Field F] [DecidableEq F] in
private theorem rewriteExpr_ptrEqWrapperBody_big (w : PtrEqWrapSpec) (allParams : List String)
    (p0 p1 : String) :
    Peephole.rewriteExpr (ptrEqWrapperBody w allParams p0 p1) =
      ptrEqWrapperBody w allParams p0 p1 := by
  have hclean := isCleanNoU32_ptrEqWrapperBody w allParams p0 p1
  have hfuse : Peephole.fuseExpr [] (ptrEqWrapperBody w allParams p0 p1) =
      ptrEqWrapperBody w allParams p0 p1 := by
    simp only [ptrEqWrapperBody, matchE, callE, vE, Peephole.fuseExpr, Peephole.fuseList,
      Peephole.fuseArms, Peephole.patBoundNames, Peephole.envRemove, List.filter_nil,
      fuseList_map_vE_big, tryFuseCall_nil_slowFunName, Option.getD_none]
  unfold Peephole.rewriteExpr
  rw [hfuse, TypedBackward.lowerByteShifts_eq_self_of_clean [] hclean]

/-- **Forward Operational Simulation of `TypedLower.ptrEqWrapperBody` under `BTVR` (`S3-10` #2)**:
given `BTVR`-related arguments `(v1, w1)` and `(v2, w2)`, certified reflexivity
`PtrEqReflect.checkReflEqProgram P cert cands = true`, `w ∈ buildPtrEqWraps ... cands`,
and a Fir evaluation `Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok v`:
* when `w1 = w2` (pointer-equal), `ptrEq` returns `1` and short-circuits directly to `w.trueNm`
  on unchanged heap `h`, and by `BTVR_heapValueEq_inj` + `evalCall_refl_of_checkReflEq` +
  `Fir.evalCall` determinism (`Fir.evalCall_mono`), `v` MUST be `.ctor ci []` with
  `ci.key = w.trueCtor`, matching the `ptrEq` fast-path return `w.trueNm`;
* when `w1 ≠ w2`, `ptrEq` returns `0` and delegates directly to `Prog::f<fid>_slow`, so
  forward `EvalFn` of `Prog::f<fid>_slow` (`hSlow`) yields forward `EvalExpr` of `ptrEqWrapperBody`. -/
theorem eval_bigPtrEqWrapperBody_fwd
    (fc : FieldCompatible F) {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F}
    {cands : List PtrEqCand} {w : PtrEqWrapSpec} {pfxNames : List String} {p0 p1 : String}
    {pfxVs : List Fir.Val} {v1 v2 v : Fir.Val} {k : Nat}
    {pfxWs : List (SourceValue F)} {w1 w2 : SourceValue F} {h : Heap F}
    (hchk : Checked P cert) (hdn : dataCtorsNodup cert = true) (hnd : (objCtorNames P).Nodup)
    (hrefl : PtrEqReflect.checkReflEqProgram P cert cands = true)
    (hwMem : w ∈ PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData
      (fun s => match fast.repOf s with | .data d => some d | _ => none)
      (fun s => match fast.repOf s with | .enum ind => some ind | _ => none)
      cands)
    (hpnsNd : (pfxNames ++ [p0, p1]).Nodup)
    (hpfxVLen : pfxVs.length = w.prefixLen)
    (hpfxWLen : pfxNames.length = pfxWs.length)
    (hbtvr1 : BTVR P cert plan fast h (.base (.data w.dataId)) v1 w1)
    (hbtvr2 : BTVR P cert plan fast h (.base (.data w.dataId)) v2 w2)
    (hvsOk : ValsOk cert dummyEnc (cert.fn w.fid).params (pfxVs ++ [v1, v2]))
    (hcall : Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok v)
    (hSlow : w1 ≠ w2 → ∃ r h', Heap.Extends h h' ∧
      EvalFn world (qualified (PtrEqReflect.slowFunName w.fid)) (pfxWs ++ [w1, w2]) h r h' ∧
      BTVR P cert plan fast h' (.base (.enum w.retEnumId)) v r) :
    ∃ r h', Heap.Extends h h' ∧
      EvalExpr world [] ((pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2]))
        (qualifyExprF F (ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1)) h r h' ∧
      BTVR P cert plan fast h' (.base (.enum w.retEnumId)) v r := by
  obtain ⟨cand, _, _, _, ks, idx, entry, hcandMem, _, _, _, _, _, _, hptr, henum, htcMem, hce,
    har0, hwFid, _, _, hwNm, hwPfx⟩ := buildPtrEqWraps_mem_inv hwMem
  obtain ⟨hatIdx, hentryKey⟩ := ctorEntry?_sound hce
  obtain ⟨a1, ha1Lt, rfl⟩ : ∃ a1, a1 < h.length ∧ w1 = Value.ptr (.enum (dataQName w.dataId)) a1 := by
    cases hbtvr1 with
    | dataVal hnp => rw [hptr] at hnp; cases hnp
    | dataPtrVal _ hat => exact ⟨_, (List.getElem?_eq_some_iff.mp hat).1, rfl⟩
  obtain ⟨a2, ha2Lt, rfl⟩ : ∃ a2, a2 < h.length ∧ w2 = Value.ptr (.enum (dataQName w.dataId)) a2 := by
    cases hbtvr2 with
    | dataVal hnp => rw [hptr] at hnp; cases hnp
    | dataPtrVal _ hat => exact ⟨_, (List.getElem?_eq_some_iff.mp hat).1, rfl⟩
  have hzipEq : (pfxNames ++ [p0, p1]).zip
      (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]) =
      pfxNames.zip pfxWs ++
        [(p0, Value.ptr (.enum (dataQName w.dataId)) a1), (p1, Value.ptr (.enum (dataQName w.dataId)) a2)] := by
    rw [List.zip_append hpfxWLen]; rfl
  have hfind0 : ((pfxNames ++ [p0, p1]).zip
      (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2])).find?
      (·.1 == p0) = some (p0, Value.ptr (.enum (dataQName w.dataId)) a1) :=
    find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  have hfind1 : ((pfxNames ++ [p0, p1]).zip
      (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2])).find?
      (·.1 == p1) = some (p1, Value.ptr (.enum (dataQName w.dataId)) a2) :=
    find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  have hbodyEq : qualifyExprF F (ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1) =
      .matchValue (.builtin .ptrEq [.var p0, .var p1])
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (PtrEqReflect.slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) ] := by
    simp only [ptrEqWrapperBody, matchE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
      TypedBackward.qualifyName_enumName, TypedBackward.qualifyName_slowFunName,
      Option.map_some, List.map_cons, List.map_nil,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, map_qualifyExprF_vE]
  rw [hbodyEq]
  by_cases ha : a1 = a2
  · subst ha
    have evPtr : EvalExpr world [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a1]))
        (.builtin .ptrEq [.var p0, .var p1]) h (.field (1 : F)) h :=
      .builtin (.cons (.var hfind0) (.cons (.var hfind1) .nil))
        ⟨rfl, ha1Lt, ha1Lt, true, rfl, fun _ => .refl _⟩
    have hsel : SourceSemantics.selectArm world [] h (.field (1 : F))
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (PtrEqReflect.slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) ] =
        .ok (some ([], .construct (enumQName w.retEnumId) (some []) w.trueNm [])) := by
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
    have evArm1 : EvalExpr world [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a1]))
        (.construct (enumQName w.retEnumId) (some []) w.trueNm []) h
        (.construct (enumQName w.retEnumId) w.trueNm []) h := by
      simpa [instanceName, Instance.symbol] using
        (SourceSemantics.EvalExpr.construct (world := world) (types := [])
          (locals := (pfxNames ++ [p0, p1]).zip
            (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a1]))
          (name := enumQName w.retEnumId) (args := some []) (ctor := w.trueNm) (before := h) .nil)
    have hkeq : PtrEqReflect.FirValKeyEq v1 v2 :=
      BTVR_heapValueEq_inj fc hdn hnd hbtvr1 hbtvr2 (.refl _)
    have hvsOk' : ValsOk cert Fir.Shape.arrEnc (cert.fn cand.fid).params (pfxVs ++ [v1, v2]) :=
      hwFid ▸ hvsOk
    obtain ⟨k', ci, hcallRefl, hkci⟩ :=
      PtrEqReflect.evalCall_refl_of_checkReflEq hchk hrefl hcandMem (hpfxVLen.trans hwPfx) hvsOk' hkeq
    have hcallRefl' : Fir.evalCall P k' w.fid (pfxVs ++ [v1, v2]) = .ok (.ctor ci []) :=
      hwFid.symm ▸ hcallRefl
    have hvEq : v = .ctor ci [] := by
      have heq := (IxCC.Fir.evalCall_mono P w.fid (pfxVs ++ [v1, v2])).eq_of_ne_timeout
        (k := k) (k' := k')
        (by rw [hcall]; intro hto; cases hto)
        (by rw [hcallRefl']; intro hto; cases hto)
      rw [hcall, hcallRefl', Sem.Result.ok.injEq] at heq
      exact heq
    refine ⟨.construct (enumQName w.retEnumId) w.trueNm [], h, Heap.Extends.refl h,
      .matchValue evPtr hsel evArm1, ?_⟩
    rw [hvEq, hwNm, ← hkci]
    exact .enumVal henum (hkci.symm ▸ htcMem) hatIdx (hentryKey.trans hkci.symm) har0
  · have hneW : (Value.ptr (.enum (dataQName w.dataId)) a1 : SourceValue F) ≠
        Value.ptr (.enum (dataQName w.dataId)) a2 := fun h => ha (Value.ptr.inj h).2
    obtain ⟨r, h', hext, evSlow, hbtvrR⟩ := hSlow hneW
    have evPtr : EvalExpr world [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]))
        (.builtin .ptrEq [.var p0, .var p1]) h (.field (0 : F)) h :=
      .builtin (.cons (.var hfind0) (.cons (.var hfind1) .nil))
        ⟨rfl, ha1Lt, ha2Lt, false, rfl, fun h => by cases h⟩
    have hsel : SourceSemantics.selectArm world [] h (.field (0 : F))
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (PtrEqReflect.slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) ] =
        .ok (some ([], .call (qualified (PtrEqReflect.slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var))) := by
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
    have hallLen : (pfxNames ++ [p0, p1]).length =
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]).length := by
      simp [hpfxWLen]
    have evArgs : EvalArgs world [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]))
        ((pfxNames ++ [p0, p1]).map .var) h
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]) h :=
      evalArgs_map_var_big hallLen (fun p hp => find?_zip_of_nodup hpnsNd hp)
    have evArm2 : EvalExpr world [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]))
        (.call (qualified (PtrEqReflect.slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) h r h' :=
      .call evArgs (by simpa [instanceName, Instance.symbol] using evSlow)
    exact ⟨r, h', hext, .matchValue evPtr hsel evArm2, hbtvrR⟩

/-- Function-level forward simulation for a `BigNatLower` `ptrEq`-wrapped function `Prog::f<fid>`. -/
theorem evalFn_bigPtrEqWrapper_fwd
    (fc : FieldCompatible F) {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F}
    {cands : List PtrEqCand} {w : PtrEqWrapSpec} {pfxNames : List String} {p0 p1 : String}
    {pfxVs : List Fir.Val} {v1 v2 v : Fir.Val} {k : Nat}
    {pfxWs : List (SourceValue F)} {w1 w2 : SourceValue F} {h : Heap F}
    (hchk : Checked P cert) (hdn : dataCtorsNodup cert = true) (hnd : (objCtorNames P).Nodup)
    (hrefl : PtrEqReflect.checkReflEqProgram P cert cands = true)
    (hwMem : w ∈ PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData
      (fun s => match fast.repOf s with | .data d => some d | _ => none)
      (fun s => match fast.repOf s with | .enum ind => some ind | _ => none)
      cands)
    (hpnsNd : (pfxNames ++ [p0, p1]).Nodup)
    (hpfxVLen : pfxVs.length = w.prefixLen)
    (hpfxWLen : pfxNames.length = pfxWs.length)
    (hbtvr1 : BTVR P cert plan fast h (.base (.data w.dataId)) v1 w1)
    (hbtvr2 : BTVR P cert plan fast h (.base (.data w.dataId)) v2 w2)
    (hvsOk : ValsOk cert dummyEnc (cert.fn w.fid).params (pfxVs ++ [v1, v2]))
    (hcall : Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok v)
    (hprep : world.prepare (qualified (funName w.fid)) (pfxWs ++ [w1, w2]) =
      .ok ([], (pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2]),
        qualifyExprF F (Peephole.rewriteExpr (ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1))))
    (hSlow : w1 ≠ w2 → ∃ r h', Heap.Extends h h' ∧
      EvalFn world (qualified (PtrEqReflect.slowFunName w.fid)) (pfxWs ++ [w1, w2]) h r h' ∧
      BTVR P cert plan fast h' (.base (.enum w.retEnumId)) v r) :
    ∃ r h', Heap.Extends h h' ∧
      EvalFn world (qualified (funName w.fid)) (pfxWs ++ [w1, w2]) h r h' ∧
      BTVR P cert plan fast h' (.base (.enum w.retEnumId)) v r := by
  rw [rewriteExpr_ptrEqWrapperBody_big] at hprep
  obtain ⟨r, h', hext, evBody, hbtvr⟩ :=
    eval_bigPtrEqWrapperBody_fwd fc hchk hdn hnd hrefl hwMem hpnsNd hpfxVLen hpfxWLen
      hbtvr1 hbtvr2 hvsOk hcall hSlow
  exact ⟨r, h', hext, .intro hprep evBody, hbtvr⟩

/-- Derive function soundness for calls admitted by the FIR invariant at depths
up to the cap. Each function starts in a safe state for every argument environment. -/
theorem bFunSoundN_of_bCodeSound_guarded {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true)
    {oH : Option (Heap F)} {oB : Option (Nat × Nat)} {maxDepth : Nat}
    (hbud : BigPtrEqClockBudgetOn P cert sched plan oH oB)
    (guard : CallGuard P)
    (hBound : GuardedBoundHookCap P cert plan world boundFids oB maxDepth guard) {d : Nat}
    (hd : d ≤ maxDepth)
    (hCode : ∀ d' < d, GuardedBCodeSoundAt P cert sched lp plan world ps oH oB d' guard) :
    GuardedBFunSoundN P cert plan (bigFast P cert) world oH oB d guard := by
  intro d' hd' f fd hfun hsz vs ws h r h' hbtvrs hvsOk evFn hBelow hAllow
  by_cases hb : f ∈ boundFids
  · exact hBound f hb fd hfun hsz d' (Nat.lt_of_lt_of_le hd' hd) vs ws h r h' hbtvrs hvsOk evFn hAllow
  · have hchk := bigCoreProgram_checked hbc
    have hfok := bigCoreProgram_fastOk hbc
    have hdn := fastRepEnvOk_dataCtorsNodup hfok
    obtain ⟨hpsOk, hbodyOk⟩ := hchk.funs f fd hfun
    obtain ⟨hpsNodup, hcodeNd, hparamInfo, hrepRet, hretCoreBase, hcodeBigOk⟩ :=
      bigCoreProgram_funInfo hbc hfun hsz
    obtain ⟨baseIdx, stIn, stOut, body, hnl, _, hcode, hdemLp, hflLp, hbodyClean, hwfMain, hwfLifted⟩ :=
      ps.hasFun lw hbc hfun hsz hb
    set feat := scanFeatures P
    set fast := bigFast P cert
    set fsh := cert.fn f
    set psNames := fd.params.map Prod.fst
    set paramReps := paramBigReps cert plan fast f fd
    set pns := (List.range fd.params.length).map (fun k => localName (baseIdx + k))
    set initOffs : OffMap :=
      (psNames.zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
        match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
    have hretCore : isBigCoreRep (retBigRep cert plan fast f) = true :=
      isBigCoreRep_retBigRep hrepRet hretCoreBase
    have hpnsLen : psNames.length = pns.length := by simp [psNames, pns]
    have hpnsNodup : pns.Nodup :=
      List.Nodup.map (fun _ _ heq => by have := localName_inj heq; omega) List.nodup_range
    have hvslen : vs.length = fd.params.length := by
      have := hbtvrs.length_eq
      simp only [paramReps, paramBigReps, List.length_map] at this
      omega
    have henv0 : BEnvRel P cert plan fast h [] .leaf [] :=
      { rel := fun _ _ _ _ h _ => (by cases h) }
    have hprepsEq : paramReps = psNames.map (varBigRep cert plan fast f) := rfl
    have henv : BEnvRel P cert plan fast h (bBindVmPub [] psNames (pns.zip paramReps))
        (Fir.bindAll .leaf psNames vs) (pns.zip ws) := by
      simpa [hprepsEq] using
        BEnvRel.bBindVmPub_append hpnsLen hpnsNodup (by simp) (by simp) henv0 hbtvrs
    have hvmCore : ∀ p ∈ bBindVmPub [] psNames (pns.zip paramReps), isBigCoreRep p.2.2 = true := by
      intro p hp
      rcases bBindVmPub_mem hp with h1 | ⟨_, ⟨nm, pr⟩, hnr, rfl⟩
      · cases h1
      · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip (List.of_mem_zip hnr).2).2
        rw [← hqEq]
        exact isBigCoreRep_varBigRep (hparamInfo q hq).1 (hparamInfo q hq).2
    have hvmRep : ∀ y ny ry, (bBindVmPub [] psNames (pns.zip paramReps)).lookup y = some (ny, ry) →
        ry = varBigRep cert plan fast f y ∧
        fast.repOf (fsh.var y) = repOf P cert feat (fsh.var y) :=
      bBindVmPub_lookup_rep hpnsLen (fun _ _ _ h0 => by cases h0) (fun p hp => (hparamInfo p hp).1)
    have hpnsLt : AllLocalLt stIn.base.nextLocal pns := by
      intro s hs
      simp only [pns, List.mem_map, List.mem_range] at hs
      obtain ⟨k, hk, rfl⟩ := hs
      exact ⟨baseIdx + k, by omega, rfl⟩
    have hlocVm : AllLocalLt stIn.base.nextLocal ((bBindVmPub [] psNames (pns.zip paramReps)).map fun p => p.2.1) := by
      apply AllLocalLt_bBindVmPub (n := 0) (by intro s hs; cases hs) _ (Nat.zero_le _)
      intro s hs
      obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp hs
      exact hpnsLt _ (List.of_mem_zip hnr).1
    have hlocJ : AllLocalLt stIn.base.nextLocal (([] : List BJEntry).flatMap fun je => je.capVars.map Prod.fst) := by
      intro s hs; simp at hs
    have hlocOffs : AllLocalLt stIn.base.nextLocal (initOffs.map fun p => p.2.1) :=
      AllLocalLt_initBigOffs hpnsLt
    have hlocLoaded : AllLocalLt stIn.base.nextLocal (([] : LoadedMap).map fun p => p.2.1) := by
      intro s hs; simp at hs
    have hEnvOk : EnvOk cert dummyEnc fsh (Fir.bindAll .leaf psNames vs) :=
      Fir.Proof.Shape.envOk_bindAll psNames fsh.params vs .leaf
        (Fir.Proof.Shape.envOk_leaf cert dummyEnc fsh) hpsOk hvsOk
    have hoffs : OffsRel (Fir.bindAll .leaf psNames vs) (pns.zip ws) initOffs := by
      have h0 := OffsRel.of_initBigOffs (ρ := .leaf) (base := ([] : Environment F Nat))
        hpsNodup hpnsLen hpnsNodup (by simp) (hprepsEq ▸ hbtvrs)
      rw [List.nil_append] at h0
      convert h0 using 1
      simp only [initOffs, hprepsEq]
      congr 1
    have hnz : NzRel (Fir.bindAll .leaf psNames vs) [] := fun _ hx => by cases hx
    have hRunBody : ∀ (dBody : Nat), dBody < d →
        EvalExprN world dBody [] (pns.zip ws) (qualifyExprF F body) h r h' →
        HeapBelow oH h' →
        ∃ k v, RelClockBound oB (dBody + 1) k ∧ Fir.evalCall P k f vs = .ok v ∧
          BTVR P cert plan fast h' (retBigRep cert plan fast f) v r := by
      intro dBody hdBody evBody hBelowBody
      obtain ⟨k, v, hk, heval, hbtvr⟩ := hCode dBody hdBody f (retBigRep cert plan fast f)
        (bBindVmPub [] psNames (pns.zip paramReps)) [] [] initOffs [] fd.body stIn stOut body
        (Fir.bindAll .leaf psNames vs) [] (pns.zip ws) h r h' (guard.start hfun hsz _)
        rfl hrepRet hretCore hbodyOk (bigCoreProgram_codeNarrowFree hbc hfun hsz) hcodeNd hcodeBigOk hvmCore hvmRep (fun _ hm => by cases hm)
        hcode hdemLp hflLp hlocVm hlocJ hlocOffs hlocLoaded hwfLifted hEnvOk henv .nil hnz hoffs .nil evBody hBelowBody
      refine ⟨k + 1, v, hk.succ, ?_, hbtvr⟩
      rw [Fir.evalCall_of P (k + 1) hfun]
      simp only [Fir.callFun, hvslen, ↓reduceIte, Sem.later]
      exact heval
    rcases hwfMain with hwfDirect | ⟨w, p0, p1, _, hpnsDrop, hwMem, hwFid, hwfWrap, hwfSlow⟩
    · obtain ⟨_, evBody⟩ := evalFnN_rewritten_clean_inv hwfDirect hbodyClean evFn
      exact hRunBody d' hd' evBody hBelow
    · obtain ⟨_, evWrap⟩ :=
        evalFnN_rewritten_clean_inv hwfWrap (isCleanNoU32_ptrEqWrapperBody w pns p0 p1) evFn
      obtain ⟨cand, fd', pa, pb, _, _, _, _, hfun', hlen', hdrop', hra, hrb, hrr, _, _, _, _, _,
        hwFid', _, _, _, hwPfx⟩ := buildPtrEqWraps_mem_inv hwMem
      have hfdEq : fd' = fd := by rw [← hwFid', hwFid, hfun] at hfun'; exact Option.some.inj hfun'.symm
      subst hfdEq
      have hpsDrop : psNames.drop w.prefixLen = [pa, pb] := by rw [hwPfx]; exact hdrop'
      have hvarA : varBigRep cert plan fast f pa = .base (.data w.dataId) := by
        unfold varBigRep; rw [← hwFid, hwFid', hra]
      have hvarB : varBigRep cert plan fast f pb = .base (.data w.dataId) := by
        unfold varBigRep; rw [← hwFid, hwFid', hrb]
      have hretW : retBigRep cert plan fast f = .base (.enum w.retEnumId) := by
        unfold retBigRep; rw [← hwFid, hwFid', hrr]
      have hparamRepsDrop : paramReps.drop w.prefixLen = [.base (.data w.dataId), .base (.data w.dataId)] := by
        rw [hprepsEq, ← List.map_drop, hpsDrop, List.map_cons, List.map_cons, List.map_nil, hvarA, hvarB]
      have hbtvrsDrop := hbtvrs.drop w.prefixLen
      rw [hparamRepsDrop] at hbtvrsDrop
      generalize hvsDrop : vs.drop w.prefixLen = vsD at hbtvrsDrop
      generalize hwsDrop : ws.drop w.prefixLen = wsD at hbtvrsDrop
      cases hbtvrsDrop with
      | cons hbtvr1 rest1 =>
        cases rest1 with
        | cons hbtvr2 rest2 =>
          cases rest2
          rename_i v1 w1 v2 w2
          have hpnsSplit : pns.take w.prefixLen ++ [p0, p1] = pns := by
            rw [← hpnsDrop, List.take_append_drop]
          have hvsSplit : vs.take w.prefixLen ++ [v1, v2] = vs := by
            rw [← hvsDrop, List.take_append_drop]
          have hwsSplit : ws.take w.prefixLen ++ [w1, w2] = ws := by
            rw [← hwsDrop, List.take_append_drop]
          have hpfxVLen : (vs.take w.prefixLen).length = w.prefixLen := by
            rw [List.length_take]; omega
          have hwsLen : ws.length = pns.length := by
            have := hbtvrs.length_eq
            simp only [pns, paramReps, paramBigReps, List.length_map] at *
            omega
          have hpfxWLen : (pns.take w.prefixLen).length = (ws.take w.prefixLen).length := by
            simp [List.length_take, hwsLen]
          have hpnsNd' : (pns.take w.prefixLen ++ [p0, p1]).Nodup := hpnsSplit.symm ▸ hpnsNodup
          have hvsOk' : ValsOk cert dummyEnc (cert.fn w.fid).params (vs.take w.prefixLen ++ [v1, v2]) := by
            rw [hwFid, hvsSplit]; exact hvsOk
          have evWrap' : EvalExprN world d' []
              ((pns.take w.prefixLen ++ [p0, p1]).zip (ws.take w.prefixLen ++ [w1, w2]))
              (qualifyExprF F (ptrEqWrapperBody w (pns.take w.prefixLen ++ [p0, p1]) p0 p1)) h r h' := by
            rw [hpnsSplit, hwsSplit]; exact evWrap
          have hbudW : bigPtrEqWrapBudget P cert plan fast w oH oB := by
            cases oB with
            | none => trivial
            | some ss =>
              have hwAct : w ∈ activePtrEqWraps P cert sched plan := by
                simp only [activePtrEqWraps, ps.planNe, Bool.false_eq_true, ↓reduceIte]
                exact hwMem
              exact hbud w hwAct
          have hres := eval_bigPtrEqWrapperBody_sound fc.toFieldCompatible hchk hdn ps.namesNd
            hwMem hbudW (hBelow.of_extends evWrap'.heap_extends) hpnsNd' hpfxVLen hpfxWLen
            hbtvr1 hbtvr2 hvsOk' evWrap'
          rcases hres with ⟨_, k, v, hk0, hcall, hbtvrRet⟩ | ⟨d'', hd'', evSlow⟩
          · exact ⟨k, v, hk0.mono_bound (Nat.zero_le _),
              by rw [← hwFid, ← hvsSplit]; exact hcall, by rw [hretW]; exact hbtvrRet⟩
          · rw [hwsSplit] at evSlow
            obtain ⟨_, evBody⟩ := evalFnN_rewritten_clean_inv hwfSlow hbodyClean (hwFid ▸ evSlow)
            obtain ⟨k, v, hk, hcall, hbtvrRet⟩ := hRunBody d'' (Nat.lt_trans hd'' hd') evBody hBelow
            exact ⟨k, v, hk.mono_bound (by omega), hcall, hbtvrRet⟩

theorem bFunSoundN_of_bCodeSound_cap {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true)
    {oH : Option (Heap F)} {oB : Option (Nat × Nat)} {maxDepth : Nat}
    (hbud : BigPtrEqClockBudgetOn P cert sched plan oH oB)
    (hBound : BigBoundHookCap P cert plan world boundFids oB maxDepth) {d : Nat}
    (hd : d ≤ maxDepth)
    (hCode : ∀ d' < d, BCodeSoundAt P cert sched lp plan world ps oH oB d') :
    BFunSoundN P cert plan (bigFast P cert) world oH oB d := by
  intro d' hd' f fd hfun hsz vs ws h r h' hbtvrs hvsOk evFn hBelow
  refine bFunSoundN_of_bCodeSound_guarded fc lw ps hbc hbud (.unrestricted P) ?_ hd ?_
    d' hd' f fd hfun hsz vs ws h r h' hbtvrs hvsOk evFn hBelow trivial
  · exact fun g hg gd gf gs n hn xs ys a b c rep valid ev _ =>
      hBound g hg gd gf gs n hn xs ys a b c rep valid ev
  · intro n hn fid rr vm je nz offs ld c st st' e ρ J loc a b c' _
    exact hCode n hn fid rr vm je nz offs ld c st st' e ρ J loc a b c'

/-- Derive `BFunSoundN` at depth `d` from `∀ d' < d, BCodeSoundAt ... oH oB d'`, supporting
ambient heap `oH`, relative Fir clock bounds `oB`, and external bound precompiles `boundFids` via `hBound`. -/
theorem bFunSoundN_of_bCodeSound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true)
    {oH : Option (Heap F)} {oB : Option (Nat × Nat)}
    (hbud : BigPtrEqClockBudgetOn P cert sched plan oH oB)
    (hBound : BigBoundHook P cert plan world boundFids oB) {d : Nat}
    (hCode : ∀ d' < d, BCodeSoundAt P cert sched lp plan world ps oH oB d') :
    BFunSoundN P cert plan (bigFast P cert) world oH oB d :=
  bFunSoundN_of_bCodeSound_cap fc lw ps hbc hbud
    (fun f hf fd hfun hsz d' _ => hBound f hf fd hfun hsz d') (Nat.le_refl d) hCode

/-- Backward simulation for safe code at each depth up to the cap. At bound calls
the FIR invariant supplies the argument condition required by the guarded hook. -/
theorem eval_tCodeBigE_sound_N_guarded {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true)
    {oH : Option (Heap F)} {oB : Option (Nat × Nat)} {maxDepth : Nat}
    (hbud : BigPtrEqClockBudgetOn P cert sched plan oH oB)
    (guard : CallGuard P)
    (hBound : GuardedBoundHookCap P cert plan world boundFids oB maxDepth guard) :
    ∀ d ≤ maxDepth, GuardedBCodeSoundAt P cert sched lp plan world ps oH oB d guard := by
  have hchk := bigCoreProgram_checked hbc
  have hwf := hchk.wf
  set feat := scanFeatures P
  set fast := bigFast P cert
  set cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  intro d
  induction d using Nat.strongRecOn with
  | _ d ihD0 =>
    intro hd
    have ihD : ∀ d' < d, GuardedBCodeSoundAt P cert sched lp plan world ps oH oB d' guard :=
      fun d' hd' => ihD0 d' hd' (Nat.le_trans (Nat.le_of_lt hd') hd)
    have hFunSound : GuardedBFunSoundN P cert plan fast world oH oB d guard :=
      bFunSoundN_of_bCodeSound_guarded fc lw ps hbc hbud guard hBound hd ihD
    have bySize : ∀ (n : Nat) (c : Code), c.size = n →
        ∀ fid retR vm jenv nz offs loaded st st' e ρ J locals h r h',
          retR = retBigRep cert plan fast fid →
          fast.repOf (cert.fn fid).ret = repOf P cert feat (cert.fn fid).ret →
          isBigCoreRep retR = true →
          Fir.Shape.CodeOk P cert (cert.fn fid) c →
          TypedBackward.codeNarrowFree P cert (cert.fn fid) c = true →
          TypedBackward.codeParamsNodup c = true →
          codeBigOk P cert feat fast (cert.fn fid) c = true →
          (∀ p ∈ vm, isBigCoreRep p.2.2 = true) →
          (∀ y ny ry, vm.lookup y = some (ny, ry) →
            ry = varBigRep cert plan fast fid y ∧
            fast.repOf ((cert.fn fid).var y) = repOf P cert feat ((cert.fn fid).var y)) →
          (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, isBigCoreRep pr = true) →
          tCodeBigE cx fid retR vm jenv nz offs loaded c st = .ok (e, st') →
          DemandLe st'.base.demand lp.demand →
          BFlagsLe st' ps.stFinal →
          AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1) →
          AllLocalLt st.base.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
          AllLocalLt st.base.nextLocal (offs.map fun p => p.2.1) →
          AllLocalLt st.base.nextLocal (loaded.map fun p => p.2.1) →
          (∀ g ∈ st'.base.lifted,
            isCleanNoU32 g.body = true ∧
            WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
              (qualifyExprF F (Peephole.rewriteExpr g.body))) →
          EnvOk cert dummyEnc (cert.fn fid) ρ →
          BEnvRel P cert plan fast h vm ρ locals →
          BJEnvRel P cert plan fast world oH oB d h fid jenv J locals →
          NzRel ρ nz →
          OffsRel ρ locals offs →
          BLoadedRel P cert plan fast h ρ vm locals loaded →
          EvalExprN world d [] locals (qualifyExprF F e) h r h' →
          HeapBelow oH h' →
          guard.safe ρ c →
          ∃ k v, RelClockBound oB d k ∧ Fir.eval P k ρ J c = .ok v ∧
            BTVR P cert plan fast h' retR v r := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ihS =>
        intro c hcsz fid retR vm jenv nz offs loaded st st' e ρ J locals h r h'
          hretEq hrepRet hretCore hCodeOk hnf hcpNd hbigOk hvmCore hvmRep hjCore hcode hdemLp hflLp
          hlocVm hlocJ hlocOffs hlocLoaded hLifted hEnvOk henv hjenv hnz hoffs hloaded ev hBelow hSafe
        cases c with
        | bind x rhs k =>
          cases TypedBackward.codeOk_bind_inv_of_narrowFree hCodeOk hnf with
          | intro hrhsOk hkOk =>
            simp only [TypedBackward.codeParamsNodup, codeBigOk, Bool.and_eq_true, beq_iff_eq] at hcpNd hbigOk
            obtain ⟨⟨⟨hrAllow, hrepBind⟩, hrxCoreBase⟩, hkBigOk⟩ := hbigOk
            have hrxCore : isBigCoreRep (varBigRep cert plan fast fid x) = true :=
              isBigCoreRep_varBigRep hrepBind hrxCoreBase
            unfold tCodeBigE at hcode
            obtain ⟨_, s1, hmr, hcode⟩ := bBind_step_inv hcode
            obtain ⟨_, _, _, hle1⟩ := markBigRep_ok_inv hmr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              (fun r' s' h1 h2 h3 => by cases r' with
                | bigNat => exact False.elim (h1 rfl)
                | base rb => cases rb with
                  | obj => exact False.elim (h2 rfl)
                  | w64 => exact False.elim (h3 rfl)
                  | _ => rfl)
            have hkSize : k.size < n := by rw [← hcsz]; simp [Code.size]
            have hBindCore :
                ∀ (sPre : BState) (loc0 : Environment F Nat) (ld0 : LoadedMap)
                  (re : Lower.Expr) (xOff? : Option (String × Nat)) (s2 s4 : BState) (ke : Lower.Expr),
                  tRhsBigE cx vm nz offs ld0 rhs (cx.varRep fid x) sPre = .ok ((re, xOff?), s2) →
                  tCodeBigE cx fid retR ((x, localName s2.base.nextLocal, cx.varRep fid x) :: vm) jenv
                    (nz.filter (· != x))
                    (match xOff? with
                      | some off => (x, off) :: offs.filter (·.1 != x)
                      | none => offs.filter (·.1 != x))
                    (ld0.filter (·.1 != x)) k
                    { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + 1 } } = .ok (ke, s4) →
                  s4 = st' →
                  AllLocalLt sPre.base.nextLocal (vm.map fun p => p.2.1) →
                  AllLocalLt sPre.base.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
                  AllLocalLt sPre.base.nextLocal (offs.map fun p => p.2.1) →
                  AllLocalLt sPre.base.nextLocal (ld0.map fun p => p.2.1) →
                  BEnvRel P cert plan fast h vm ρ loc0 →
                  BJEnvRel P cert plan fast world oH oB d h fid jenv J loc0 →
                  OffsRel ρ loc0 offs →
                  BLoadedRel P cert plan fast h ρ vm loc0 ld0 →
                  EvalExprN world d [] loc0 (qualifyExprF F (letE (localName s2.base.nextLocal) re ke)) h r h' →
                  ∃ k' v', RelClockBound oB d k' ∧ Fir.eval P k' ρ J (.bind x rhs k) = .ok v' ∧
                    BTVR P cert plan fast h' retR v' r := by
              intro sPre loc0 ld0 re xOff? s2 s4 ke hrhs hk hs4Eq
                hlocVm0 hlocJ0 hlocOffs0 hlocLoaded0 henv0 hjenv0 hoffs0 hloaded0 evLet
              subst hs4Eq
              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                Aiur.Generic.Pattern.map] at evLet
              obtain ⟨w1, hm, evRhs, evK⟩ := evalExprN_let_bind_inv evLet
              have hle2 := (tRhsBigE_spec hrAllow hrhs).1
              have hle4 := (tCodeBigE_spec hkBigOk hk).1
              have hle3 : BStateLe s2 { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + 1 } } :=
                ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
              have hdemS2 : DemandLe s2.base.demand lp.demand :=
                (hle3.base.demand.trans hle4.base.demand).trans hdemLp
              have hflS2 : BFlagsLe s2 ps.stFinal := (hle3.flags.trans hle4.flags).trans hflLp
              have hPreLeS2 : sPre.base.nextLocal ≤ s2.base.nextLocal := hle2.base.nextLocal
              have hfreshVm : localName s2.base.nextLocal ∉ vm.map (fun p => p.2.1) :=
                (hlocVm0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hfreshJ : localName s2.base.nextLocal ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) :=
                (hlocJ0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hfreshOffs : localName s2.base.nextLocal ∉ offs.map (fun p => p.2.1) :=
                (hlocOffs0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hfreshLoaded : localName s2.base.nextLocal ∉ ld0.map (fun p => p.2.1) :=
                (hlocLoaded0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hvmCore' : ∀ p ∈ ((x, localName s2.base.nextLocal, cx.varRep fid x) :: vm),
                  isBigCoreRep p.2.2 = true := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | htl
                · exact hrxCore
                · exact hvmCore p htl
              have hvmRep' : ∀ y ny ry, ((x, localName s2.base.nextLocal, cx.varRep fid x) :: vm).lookup y = some (ny, ry) →
                  ry = varBigRep cert plan fast fid y ∧
                  fast.repOf ((cert.fn fid).var y) = repOf P cert feat ((cert.fn fid).var y) := by
                intro y ny ry hl
                by_cases hyx : y = x
                · subst hyx
                  simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
                  obtain ⟨_, rfl⟩ := hl
                  exact ⟨rfl, hrepBind⟩
                · have hne : (y == x) = false := beq_false_of_ne hyx
                  simp only [List.lookup, hne] at hl
                  exact hvmRep y ny ry hl
              have hlocVm' : AllLocalLt (s2.base.nextLocal + 1)
                  (((x, localName s2.base.nextLocal, cx.varRep fid x) :: vm).map fun p => p.2.1) := by
                intro s hs
                simp only [List.map_cons, List.mem_cons] at hs
                rcases hs with rfl | htl
                · exact ⟨s2.base.nextLocal, by omega, rfl⟩
                · exact hlocVm0.mono (by omega) s htl
              have hlocJ' : AllLocalLt (s2.base.nextLocal + 1)
                  (jenv.flatMap fun je => je.capVars.map Prod.fst) :=
                hlocJ0.mono (by omega)
              have hlocLoaded' : AllLocalLt (s2.base.nextLocal + 1)
                  ((ld0.filter (·.1 != x)).map fun p => p.2.1) :=
                AllLocalLt_loaded_filter_b hlocLoaded0 (by omega)
              by_cases hcall : ∃ g as, rhs = .call g as
              · obtain ⟨g, as, rfl⟩ := hcall
                unfold tRhsBigE at hrhs
                dsimp only [cx] at hrhs
                cases hfun : P.fun? g with
                | none => simp only [hfun] at hrhs; exact False.elim (except_err_elim hrhs rfl)
                | some gd =>
                  simp only [hfun] at hrhs
                  by_cases hsz : g < P.size
                  · simp only [hsz, ↓reduceIte] at hrhs
                    by_cases har : (as.length == gd.params.length) = true
                    · simp only [har, ↓reduceIte] at hrhs
                      obtain ⟨argEs, s2a, hmap, hrhs⟩ := bBind_step_inv hrhs
                      obtain ⟨eCo, s2b, hco, hrhs⟩ := bBind_step_inv hrhs
                      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
                      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
                      obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv dummyEnc hrhsOk
                      obtain ⟨hgParamsOk, _⟩ := hchk.funs g gd hfun
                      have hgParamsEq : (cert.fn g).params = (gd.params.map Prod.fst).map (cert.fn g).var :=
                        paramsOk_eq_map_b hgParamsOk
                      obtain ⟨_, _, hgParamInfo, hgRepRet, hgRetCoreBase, _⟩ :=
                        bigCoreProgram_funInfo hbc hfun hsz
                      have hgRetCore : isBigCoreRep (retBigRep cert plan fast g) = true :=
                        isBigCoreRep_retBigRep hgRepRet hgRetCoreBase
                      have hrsLen : (paramBigReps cert plan fast g gd).length = (cert.fn g).params.length := by
                        simp [paramBigReps, hgParamsEq]
                      have hrsCore : ∀ pr ∈ paramBigReps cert plan fast g gd, isBigCoreRep pr = true := by
                        intro pr hpr
                        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr
                        exact isBigCoreRep_varBigRep (hgParamInfo p hp).1 (hgParamInfo p hp).2
                      have hrsTarget : ∀ (idx : Nat) σ pr, (cert.fn g).params[idx]? = some σ →
                          (paramBigReps cert plan fast g gd)[idx]? = some pr →
                          ∀ v, ValOk cert dummyEnc σ v → BCoerceTargetOk P cert feat pr v := by
                        intro idx σ pr hσ hpr v hv
                        rw [hgParamsEq, List.getElem?_map] at hσ
                        rw [paramBigReps, List.getElem?_map] at hpr
                        cases hpGet : (gd.params.map Prod.fst)[idx]? with
                        | none => simp [hpGet] at hσ
                        | some p =>
                          rw [hpGet, Option.map_some, Option.some.injEq] at hσ hpr
                          subst hσ; subst hpr
                          exact BCoerceTargetOk.of_valOk_var hv (hgParamInfo p (List.mem_of_getElem? hpGet)).1
                      have hleCo := (coerceBigE_spec hco).1
                      obtain ⟨v1, ⟨vs, hvs, k1, hk1, hcall1, hv1Ok⟩, hbtvr1, ext12⟩ :=
                        eval_coerceBigE_ext fc lw ps hbc hwf hco hgRetCore hrxCore hdemS2 hflS2 evRhs
                          (Q := fun v => ∃ vs, Fir.evalArgs ρ as = some vs ∧
                            ∃ k1, RelClockBound oB d k1 ∧ Fir.evalCall P k1 g vs = .ok v ∧
                              ValOk cert dummyEnc ((cert.fn fid).var x) v)
                          (fun w0 hm0 extHm0 evCall => by
                            simp only [callE, qualifyExprF, qualifyExpr, Lower.qualifyName_funName,
                              Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evCall
                            obtain ⟨d', ws, hm1, hd', hargsEv, hcal⟩ := evalExprN_call_inv evCall
                            have hargsEv' : EvalArgsN world d [] loc0 (argEs.map (qualifyExprF F)) h ws hm1 :=
                              hargsEv
                            obtain ⟨vs, hvs, hvsOk, hbtvrs, ext1⟩ :=
                              eval_tArgBigEs fc lw ps hbc hwf hvmCore hEnvOk
                                hArgsOk hrsLen hrsCore hrsTarget hmap
                                (hleCo.base.demand.trans hdemS2) (hleCo.flags.trans hflS2) henv0 hargsEv'
                            obtain ⟨k1, v1, hk1, hcall1, hbtvr1⟩ :=
                              hFunSound d' hd' g gd hfun hsz vs ws hm1 w0 hm0 hbtvrs hvsOk hcal
                                (hBelow.of_extends (extHm0.trans evK.heap_extends)) (guard.call hSafe hvs)
                            have hv1Ok := hRetImp v1 (evalCall_valOk_b hchk hsz hvsOk hcall1)
                            exact ⟨v1, ⟨vs, hvs, k1, hk1.mono_bound hd', hcall1, hv1Ok⟩,
                              hbtvr1, ext1.trans hcal.heap_extends⟩)
                          (fun _ ⟨_, _, _, _, _, hvOk⟩ => BCoerceTargetOk.of_valOk_var hvOk hrepBind)
                      have henv' := (henv0.extend ext12).cons_fresh (x := x) hfreshVm hbtvr1
                      have hjenv' := (hjenv0.extend ext12).cons_unused (wx := w1) hfreshJ
                      have hnz' := hnz.filter_ne x v1
                      have hoffs' := hoffs0.update (x := x) (nx := localName s2b.base.nextLocal) (v := v1)
                        (w1 := w1) (xOff? := none) hfreshOffs (fun _ _ h0 => by cases h0)
                      have hloaded' := (hloaded0.extend ext12).filter_bind (x := x)
                        (nx := localName s2b.base.nextLocal) (rx := cx.varRep fid x) (v := v1) (w1 := w1) hfreshLoaded
                      have hlocOffs' := AllLocalLt_offs_update_b (m := s2b.base.nextLocal + 1) hlocVm0 hlocOffs0
                        (x := x) (xOff? := none) (fun _ _ h0 => by cases h0) (by omega)
                      have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk hv1Ok
                      obtain ⟨k2, v2, hk2, heval2, hbtvr2⟩ :=
                        ihS k.size hkSize k rfl fid retR _ jenv _ _ _ _ s4 ke
                          (ρ.insert x v1) J ((localName s2b.base.nextLocal, w1) :: loc0) hm r h'
                          hretEq hrepRet hretCore hkOk (TypedBackward.codeNarrowFree_bind hnf) hcpNd hkBigOk hvmCore' hvmRep' hjCore hk hdemLp hflLp
                          hlocVm' hlocJ' hlocOffs' hlocLoaded' hLifted hEnvOk' henv' hjenv' hnz' hoffs' hloaded' evK hBelow
                          (guard.afterCall hSafe v1)
                      refine ⟨max k1 k2, v2, hk1.max hk2, ?_, hbtvr2⟩
                      rw [Fir.eval_bindCall, hvs]
                      simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                      rw [FirFacts.evalCall_mono P hcall1 (Nat.le_max_left k1 k2)]
                      simp only [Sem.Result.bind_ok]
                      exact FirFacts.eval_mono P heval2 (Nat.le_max_right k1 k2)
                    · have harf : (as.length == gd.params.length) = false := Bool.eq_false_iff.mpr har
                      simp only [harf, Bool.false_eq_true, ↓reduceIte] at hrhs
                      obtain ⟨_, _, h1, _⟩ := bBind_step_inv hrhs
                      exact False.elim (except_err_elim h1 rfl)
                  · simp only [hsz, ↓reduceIte] at hrhs
                    obtain ⟨_, _, h1, _⟩ := bBind_step_inv hrhs
                    exact False.elim (except_err_elim h1 rfl)
              · have hnotCall : ∀ g as, rhs ≠ .call g as := fun g as heq => hcall ⟨g, as, heq⟩
                obtain ⟨v1, hEvalRhs, hv1Ok, hbtvr1, ext1, hxOff⟩ :=
                  eval_tRhsBigE_noncall fc lw ps hbc hwf hrAllow hrhsOk hEnvOk hvmCore hvmRep
                    hlocVm0 hrepBind hrxCore hrhs hdemS2 hflS2 henv0 hnz hoffs0 hloaded0 hnotCall evRhs
                    (fun {_ _} _ hallowP hp hTgt =>
                      eval_tPrimBigE fc lw ps hbc hwf hallowP hvmCore hlocVm0 hrxCore hp hdemS2 hflS2 henv0 evRhs hTgt)
                have henv' := (henv0.extend ext1).cons_fresh (x := x) hfreshVm hbtvr1
                have hjenv' := (hjenv0.extend ext1).cons_unused (wx := w1) hfreshJ
                have hnz' := hnz.filter_ne x v1
                have hoffs' := hoffs0.update (x := x) (nx := localName s2.base.nextLocal) (v := v1)
                  (w1 := w1) (xOff? := xOff?) hfreshOffs (fun baseNm d0 ho => by
                    obtain ⟨hmem, n0, hvEq, hn0, hbase⟩ := hxOff baseNm d0 ho
                    have hneNx : localName s2.base.nextLocal ≠ baseNm := by
                      intro heq; subst heq
                      rcases hmem with hm1 | hm2
                      · exact hfreshVm hm1
                      · exact hfreshOffs hm2
                    exact ⟨hneNx, n0, hvEq, hn0, hbase⟩)
                have hloaded' := (hloaded0.extend ext1).filter_bind (x := x)
                  (nx := localName s2.base.nextLocal) (rx := cx.varRep fid x) (v := v1) (w1 := w1) hfreshLoaded
                have hlocOffs' := AllLocalLt_offs_update_b (m := s2.base.nextLocal + 1) hlocVm0 hlocOffs0
                  (x := x) (xOff? := xOff?) (fun baseNm d0 ho => (hxOff baseNm d0 ho).1) (by omega)
                have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk hv1Ok
                cases xOff? <;>
                  (obtain ⟨k2, v2, hk2, heval2, hbtvr2⟩ :=
                    ihS k.size hkSize k rfl fid retR _ jenv _ _ _ _ s4 ke
                      (ρ.insert x v1) J ((localName s2.base.nextLocal, w1) :: loc0) hm r h'
                      hretEq hrepRet hretCore hkOk (TypedBackward.codeNarrowFree_bind hnf) hcpNd hkBigOk hvmCore' hvmRep' hjCore hk hdemLp hflLp
                      hlocVm' hlocJ' hlocOffs' hlocLoaded' hLifted hEnvOk' henv' hjenv' hnz' hoffs' hloaded' evK hBelow
                      (guard.bind hSafe hEvalRhs);
                   refine ⟨k2, v2, hk2, ?_, hbtvr2⟩;
                   rw [Fir.eval_bindRhs P k2 ρ J x rhs k hnotCall, hEvalRhs];
                   exact heval2)
            cases hpre : preloadBigProj? cx vm loaded x rhs k with
            | some znd =>
              rcases znd with ⟨z, nzNm, dZ⟩
              simp only [hpre] at hcode
              obtain ⟨vx, s1a, hvx, hcode⟩ := bBind_step_inv hcode
              obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := bBind_step_inv hcode
              obtain ⟨nx, s3, hnx, hcode⟩ := bBind_step_inv hcode
              obtain ⟨ke, s4, hk, hcode⟩ := bBind_step_inv hcode
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
              obtain ⟨rfl, rfl⟩ := hcode
              obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hvx (fun _ => rfl)
              obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hnx (fun _ => rfl)
              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                Aiur.Generic.Pattern.map] at ev
              obtain ⟨wNode, hm0, evLoad, evInner⟩ := evalExprN_let_bind_inv ev
              obtain ⟨hlookZ, hptrZ⟩ := preloadBigProj?_some hpre
              obtain ⟨rfl, vz, hρz, hnodeZ⟩ := evalExprN_load_ptr_data_b hlookZ hptrZ henv
                (by simpa only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad)
              have hle1Nl : st.base.nextLocal ≤ s1.base.nextLocal := hle1.base.nextLocal
              have hle1Succ : st.base.nextLocal ≤ s1.base.nextLocal + 1 := Nat.le_trans hle1Nl (Nat.le_succ _)
              have hfreshVm0 : localName s1.base.nextLocal ∉ vm.map (fun p => p.2.1) :=
                (hlocVm.mono hle1Nl).not_mem (Nat.le_refl _)
              have hfreshJ0 : localName s1.base.nextLocal ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) :=
                (hlocJ.mono hle1Nl).not_mem (Nat.le_refl _)
              have hfreshOffs0 : localName s1.base.nextLocal ∉ offs.map (fun p => p.2.1) :=
                (hlocOffs.mono hle1Nl).not_mem (Nat.le_refl _)
              have hfreshLoaded0 : localName s1.base.nextLocal ∉ loaded.map (fun p => p.2.1) :=
                (hlocLoaded.mono hle1Nl).not_mem (Nat.le_refl _)
              exact hBindCore { s1 with base := { s1.base with nextLocal := s1.base.nextLocal + 1 } }
                ((localName s1.base.nextLocal, wNode) :: locals)
                ((z, (localName s1.base.nextLocal, dZ)) :: loaded.filter (·.1 != z))
                re xOff? s2 s4 ke hrhs hk rfl
                (hlocVm.mono hle1Succ) (hlocJ.mono hle1Succ) (hlocOffs.mono hle1Succ)
                (AllLocalLt_loaded_insert_b hlocLoaded (Nat.lt_succ_self _) hle1Succ)
                (henv.cons_unused hfreshVm0) (hjenv.cons_unused hfreshJ0)
                (hoffs.cons_unused hfreshOffs0)
                (hloaded.insert hlookZ hptrZ hρz hnodeZ hfreshLoaded0)
                (by simpa only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                  Aiur.Generic.Pattern.map] using evInner)
            | none =>
              simp only [hpre] at hcode
              obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := bBind_step_inv hcode
              obtain ⟨nx, s3, hnx, hcode⟩ := bBind_step_inv hcode
              obtain ⟨ke, s4, hk, hcode⟩ := bBind_step_inv hcode
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
              obtain ⟨rfl, rfl⟩ := hcode
              obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hnx (fun _ => rfl)
              exact hBindCore s1 locals loaded re xOff? s2 s4 ke hrhs hk rfl
                (hlocVm.mono hle1.base.nextLocal) (hlocJ.mono hle1.base.nextLocal)
                (hlocOffs.mono hle1.base.nextLocal) (hlocLoaded.mono hle1.base.nextLocal)
                henv hjenv hoffs hloaded ev
        | jp j psVars isRec body k =>
          cases hCodeOk with
          | jp hpsOk hbodyOk hkOk =>
            simp only [TypedBackward.codeParamsNodup, codeBigOk, Bool.and_eq_true] at hcpNd hbigOk
            obtain ⟨⟨hpsBigOk, hbodyBigOk⟩, hkBigOk⟩ := hbigOk
            have hpsNodup : psVars.Nodup := (allDistinct_iff_nodup psVars).mp hcpNd.1.1
            have hpsInfo : ∀ p ∈ psVars,
                fast.repOf ((cert.fn fid).var p) = repOf P cert feat ((cert.fn fid).var p) ∧
                isBigCoreRep (varBigRep cert plan fast fid p) = true := by
              intro p hp
              have h1 := List.all_eq_true.mp hpsBigOk p hp
              simp only [Bool.and_eq_true, beq_iff_eq] at h1
              exact ⟨h1.1, isBigCoreRep_varBigRep h1.1 h1.2⟩
            unfold tCodeBigE at hcode
            obtain ⟨uid, s1, huid, hcode⟩ := bBind_step_inv hcode
            have huidEq : uid = st.base.nextJp ∧
                s1 = { st with base := { st.base with nextJp := st.base.nextJp + 1 } } := by
              have hs : ∀ (fJ : BLowerM Nat), fJ st = .ok (uid, s1) →
                  (∀ s, fJ s = .ok (s.base.nextJp, { s with base := { s.base with nextJp := s.base.nextJp + 1 } })) →
                  uid = st.base.nextJp ∧ s1 = { st with base := { st.base with nextJp := st.base.nextJp + 1 } } :=
                fun _ hf hd => by rw [hd] at hf; obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj hf); exact ⟨h1.symm, h2.symm⟩
              exact hs _ huid (fun _ => rfl)
            obtain ⟨rfl, rfl⟩ := huidEq
            have hle1 : BStateLe st { st with base := { st.base with nextJp := st.base.nextJp + 1 } } :=
              ⟨⟨Nat.le_refl _, Nat.le_succ _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
            obtain ⟨_, s2, hmCaps, hcode⟩ := bBind_step_inv hcode
            obtain ⟨_, s3, hmParams, hcode⟩ := bBind_step_inv hcode
            obtain ⟨_, s4, hmRet, hcode⟩ := bBind_step_inv hcode
            obtain ⟨pns, s5, hpns, hcode⟩ := bBind_step_inv hcode
            obtain ⟨bodyExpr, s6, hbody, hcode⟩ := bBind_step_inv hcode
            obtain ⟨_, s7, hemit, hk⟩ := bBind_step_inv hcode
            obtain ⟨_, _, _, hle2⟩ := forIn_markBigRep_snd_ok_inv hmCaps (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              (fun r' s' h1 h2 h3 => by cases r' with
                | bigNat => exact False.elim (h1 rfl)
                | base rb => cases rb with
                  | obj => exact False.elim (h2 rfl)
                  | w64 => exact False.elim (h3 rfl)
                  | _ => rfl)
            obtain ⟨_, _, _, hle3⟩ := forIn_markBigRep_id_ok_inv hmParams (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              (fun r' s' h1 h2 h3 => by cases r' with
                | bigNat => exact False.elim (h1 rfl)
                | base rb => cases rb with
                  | obj => exact False.elim (h2 rfl)
                  | w64 => exact False.elim (h3 rfl)
                  | _ => rfl)
            obtain ⟨_, _, _, hle4⟩ := markBigRep_ok_inv hmRet (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              (fun r' s' h1 h2 h3 => by cases r' with
                | bigNat => exact False.elim (h1 rfl)
                | base rb => cases rb with
                  | obj => exact False.elim (h2 rfl)
                  | w64 => exact False.elim (h3 rfl)
                  | _ => rfl)
            obtain ⟨rfl, rfl⟩ := bFreshLocals_ok_inv hpns (fun _ => rfl) (fun _ _ => rfl)
            have hCapSpec :
                ∀ {fCap : BVarMap → List BJEntry → List Var → JoinId → Bool → Code → Bool → List (String × BigRep)}
                  {fBV : BVarMap → List Var → List (String × BigRep) → BVarMap}
                  {fE : Lower.Fn → BLowerM Unit},
                let capVars := fCap vm jenv psVars j isRec body cx.base.sched.filterJpCaptures
                let jpName := jpFunName fid st.base.nextJp
                let paramReps := psVars.map fun p => cx.varRep fid p
                let pns0 := (List.range psVars.length).map fun i => localName (s4.base.nextLocal + i)
                let ji : BJEntry := ⟨j, jpName, capVars, paramReps, retR⟩
                let bodyVm := fBV vm psVars (pns0.zip paramReps)
                let bodyJenv := if isRec then ji :: jenv else jenv
                let bodyNz := nz.filter fun v => !psVars.contains v
                let bodyOffs : OffMap :=
                  (psVars.zip (pns0.zip paramReps)).filterMap fun (p, nm, r) =>
                    match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
                let liftedFn : Lower.Fn := {
                  name := jpName
                  params := capVars.map (fun (nm, r) => (nm, cx.aiurTy r)) ++
                    (pns0.zip paramReps).map (fun (nm, r) => (nm, cx.aiurTy r))
                  result := cx.aiurTy retR
                  body := bodyExpr
                  isInline := shouldInlineJp cx.base.sched j isRec body k (cx.base.sched.forFun fid).splitFastpath
                }
                tCodeBigE cx fid retR bodyVm bodyJenv bodyNz bodyOffs [] body
                  { s4 with base := { s4.base with nextLocal := s4.base.nextLocal + psVars.length } } = .ok (bodyExpr, s6) →
                fE liftedFn s6 = .ok ((), s7) →
                tCodeBigE cx fid retR vm (ji :: jenv) nz offs loaded k s7 = .ok (e, st') →
                (∀ vm jenv psV j isRec body fcB,
                  ((fCap vm jenv psV j isRec body fcB).map Prod.fst).Nodup ∧
                  ∀ p ∈ fCap vm jenv psV j isRec body fcB,
                    p ∈ (vm.map fun (q : Var × String × BigRep) => q.2) ++ jenv.flatMap BJEntry.capVars) →
                (∀ vm psV nrs, fBV vm psV nrs = bBindVmPub vm psV nrs) →
                (∀ g' s, fE g' s = .ok ((), { s with base := { s.base with lifted := s.base.lifted ++ [g'] } })) →
                ∃ kOut vOut, RelClockBound oB d kOut ∧ Fir.eval P kOut ρ J (.jp j psVars isRec body k) = .ok vOut ∧
                  BTVR P cert plan fast h' retR vOut r := by
              intro fCap fBV fE capVars jpName paramReps pns0 ji bodyVm bodyJenv bodyNz bodyOffs
                liftedFn hbody' hemit' hk' hCap hBV hEmit
              have hs7Eq : s7 = { s6 with base := { s6.base with lifted := s6.base.lifted ++ [liftedFn] } } := by
                rw [hEmit] at hemit'; exact (Prod.mk.inj (Except.ok.inj hemit')).2.symm
              subst hs7Eq
              have hbodyVmEq : bodyVm = bBindVmPub vm psVars (pns0.zip paramReps) := hBV _ _ _
              obtain ⟨hcapNodup, hcapMem⟩ := hCap vm jenv psVars j isRec body cx.base.sched.filterJpCaptures
              have hlePre : BStateLe st s4 := ((hle1.trans hle2).trans hle3).trans hle4
              have hle6 := (tCodeBigE_spec hbodyBigOk hbody').1
              have hle8 := (tCodeBigE_spec hkBigOk hk').1
              have hdem6 : DemandLe s6.base.demand lp.demand := hle8.base.demand.trans hdemLp
              have hfl6 : BFlagsLe s6 ps.stFinal :=
                (BFlagsLe.withBase s6 _).trans (hle8.flags.trans hflLp)
              have hlocCap : AllLocalLt st.base.nextLocal (capVars.map Prod.fst) := by
                intro s hs
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
                rcases List.mem_append.mp (hcapMem p hp) with h1 | h2
                · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp h1
                  exact hlocVm _ (List.mem_map.mpr ⟨q, hq, congrArg Prod.fst hqEq⟩)
                · obtain ⟨je, hje, hpe⟩ := List.mem_flatMap.mp h2
                  exact hlocJ _ (List.mem_flatMap.mpr ⟨je, hje, List.mem_map.mpr ⟨p, hpe, rfl⟩⟩)
              have hpnsLen : psVars.length = pns0.length := by simp [pns0]
              have hpnsNodup : pns0.Nodup :=
                List.Nodup.map (fun _ _ heq => by have := localName_inj heq; omega) List.nodup_range
              have hpnsLt : AllLocalLt (s4.base.nextLocal + psVars.length) pns0 := by
                intro s hs
                simp only [pns0, List.mem_map, List.mem_range] at hs
                obtain ⟨idx, hidx, rfl⟩ := hs
                exact ⟨s4.base.nextLocal + idx, by omega, rfl⟩
              have hpnsNotInCap : ∀ p ∈ pns0, p ∉ capVars.map Prod.fst := by
                intro p hp hmem
                simp only [pns0, List.mem_map, List.mem_range] at hp
                obtain ⟨idx, _, rfl⟩ := hp
                exact (hlocCap.mono hlePre.base.nextLocal).not_mem (by omega) hmem
              have hpnsNotInVm : ∀ p ∈ pns0, p ∉ vm.map (fun q => q.2.1) := by
                intro p hp hmem
                simp only [pns0, List.mem_map, List.mem_range] at hp
                obtain ⟨idx, _, rfl⟩ := hp
                exact (hlocVm.mono hlePre.base.nextLocal).not_mem (by omega) hmem
              have hpnsNotInJ : ∀ p ∈ pns0, p ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) := by
                intro p hp hmem
                simp only [pns0, List.mem_map, List.mem_range] at hp
                obtain ⟨idx, _, rfl⟩ := hp
                exact (hlocJ.mono hlePre.base.nextLocal).not_mem (by omega) hmem
              have hwfLiftedBody : ∀ g ∈ s6.base.lifted,
                  isCleanNoU32 g.body = true ∧
                  WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
                    (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
                fun g hg => hLifted g (hle8.base.lifted g (List.mem_append_left _ hg))
              have hwfJpRaw : isCleanNoU32 liftedFn.body = true ∧
                  WorldHasFn world (qualified liftedFn.name) (liftedFn.params.map Prod.fst)
                    (qualifyExprF F (Peephole.rewriteExpr liftedFn.body)) :=
                hLifted liftedFn (hle8.base.lifted liftedFn (List.mem_append_right _ List.mem_cons_self))
              have hliftedParams : liftedFn.params.map Prod.fst = capVars.map Prod.fst ++ pns0 := by
                simp only [liftedFn, List.map_append, List.map_map]
                congr 1
                have hlenZip : pns0.length = paramReps.length := by simp [pns0, paramReps]
                change (pns0.zip paramReps).map Prod.fst = pns0
                exact List.map_fst_zip (Nat.le_of_eq hlenZip)
              have hbodyClean : isCleanNoU32 bodyExpr = true := hwfJpRaw.1
              have hwfJp : WorldHasFn world (qualified jpName) (capVars.map Prod.fst ++ pns0)
                  (qualifyExprF F (Peephole.rewriteExpr bodyExpr)) := by
                simpa [liftedFn, hliftedParams] using hwfJpRaw.2
              have hparamRepsCore : ∀ pr ∈ paramReps, isBigCoreRep pr = true := by
                intro pr hpr
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr
                exact (hpsInfo p hp).2
              have hbodyVmCore : ∀ p ∈ bodyVm, isBigCoreRep p.2.2 = true := by
                rw [hbodyVmEq]
                intro p hp
                rcases bBindVmPub_mem hp with h1 | ⟨_, ⟨nm, pr⟩, hnr, rfl⟩
                · exact hvmCore p h1
                · exact hparamRepsCore pr (List.of_mem_zip (List.of_mem_zip hnr).2).2
              have hbodyVmRep : ∀ y ny ry, bodyVm.lookup y = some (ny, ry) →
                  ry = varBigRep cert plan fast fid y ∧
                  fast.repOf ((cert.fn fid).var y) = repOf P cert feat ((cert.fn fid).var y) := by
                rw [hbodyVmEq]
                exact bBindVmPub_lookup_rep hpnsLen hvmRep (fun p hp => (hpsInfo p hp).1)
              have hjCoreCons : ∀ ji' ∈ (ji :: jenv), ∀ pr ∈ ji'.paramReps, isBigCoreRep pr = true := by
                intro ji' hji'
                rcases List.mem_cons.mp hji' with rfl | htl
                · exact hparamRepsCore
                · exact hjCore ji' htl
              have hjCoreBody : ∀ ji' ∈ bodyJenv, ∀ pr ∈ ji'.paramReps, isBigCoreRep pr = true := by
                dsimp only [bodyJenv]
                cases isRec
                · exact hjCore
                · exact hjCoreCons
              have hlePreNl : st.base.nextLocal ≤ s4.base.nextLocal := hlePre.base.nextLocal
              have hlocVmBody : AllLocalLt (s4.base.nextLocal + psVars.length) (bodyVm.map fun p => p.2.1) := by
                rw [hbodyVmEq]
                apply AllLocalLt_bBindVmPub hlocVm _ (by omega)
                intro s hs
                obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp hs
                exact hpnsLt _ (List.of_mem_zip hnr).1
              have hlocJBody : AllLocalLt (s4.base.nextLocal + psVars.length)
                  (bodyJenv.flatMap fun je => je.capVars.map Prod.fst) := by
                dsimp only [bodyJenv]
                cases isRec
                · exact hlocJ.mono (by omega)
                · intro s hs
                  rcases List.mem_append.mp hs with h1 | h2
                  · exact hlocCap.mono (by omega) s h1
                  · exact hlocJ.mono (by omega) s h2
              have hlocOffsBody : AllLocalLt (s4.base.nextLocal + psVars.length) (bodyOffs.map fun p => p.2.1) :=
                AllLocalLt_initBigOffs hpnsLt
              set je : Fir.JEntry := { id := j, charged := false, env := ρ, params := psVars, body := body, isRec := isRec }
              have jiSound : ∀ m < d, ∀ h1, Heap.Extends h h1 →
                  ∀ capWs vs ws r1 h2,
                    Backward.EvalCapArgs locals (ji.capVars.map Prod.fst) capWs →
                    BTVRs P cert plan fast h1 ji.paramReps vs ws →
                    ValsOk cert dummyEnc ((cert.fn fid).join j) vs →
                    EvalFnN world m (qualified ji.fnName) (capWs ++ ws) h1 r1 h2 →
                    HeapBelow oH h2 →
                    ∃ k' v', RelClockBound oB m k' ∧
                      Fir.eval P k' (Fir.bindAll ρ psVars vs) (je.after J) body = .ok v' ∧
                      BTVR P cert plan fast h2 (retBigRep cert plan fast fid) v' r1 := by
                intro m
                induction m using Nat.strongRecOn with
                | _ m ihM =>
                  intro hmLt h1 ext1 capWs vs ws r1 h2 hcapDef hbtvrs hvsOk evJp hBelow2
                  obtain ⟨_, evBody⟩ := evalFnN_rewritten_clean_inv hwfJp hbodyClean evJp
                  have hcapLen : capWs.length = (capVars.map Prod.fst).length := hcapDef.length_eq
                  have hzipEq : (capVars.map Prod.fst ++ pns0).zip (capWs ++ ws) =
                      (capVars.map Prod.fst).zip capWs ++ pns0.zip ws :=
                    List.zip_append (by omega)
                  rw [hzipEq] at evBody
                  have henvCap : BEnvRel P cert plan fast h1 vm ρ ((capVars.map Prod.fst).zip capWs) :=
                    (henv.extend ext1).of_capZip hcapNodup hcapDef
                  have hpnsDisjBase : ∀ p ∈ pns0, p ∉ ((capVars.map Prod.fst).zip capWs).map Prod.fst := by
                    intro p hp hmem
                    rw [List.map_fst_zip (by omega)] at hmem
                    exact hpnsNotInCap p hp hmem
                  have henvBody : BEnvRel P cert plan fast h1 bodyVm (Fir.bindAll ρ psVars vs)
                      ((capVars.map Prod.fst).zip capWs ++ pns0.zip ws) := by
                    rw [hbodyVmEq]
                    exact BEnvRel.bBindVmPub_append hpnsLen hpnsNodup hpnsDisjBase hpnsNotInVm henvCap hbtvrs
                  have hdisjJExtra : ∀ p ∈ pns0.zip ws,
                      p.1 ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) :=
                    fun p hp => hpnsNotInJ p.1 (List.of_mem_zip hp).1
                  have hjenvBase : BJEnvRel P cert plan fast world oH oB m h1 fid jenv J
                      ((capVars.map Prod.fst).zip capWs ++ pns0.zip ws) :=
                    (((hjenv.extend ext1).mono_depth (Nat.le_of_lt hmLt)).of_capZip hcapNodup hcapDef).append_right
                      hdisjJExtra
                  have hjenvBody : BJEnvRel P cert plan fast world oH oB m h1 fid bodyJenv (je.after J)
                      ((capVars.map Prod.fst).zip capWs ++ pns0.zip ws) := by
                    dsimp only [bodyJenv]
                    cases hrec : isRec with
                    | false => simpa [je, Fir.JEntry.after, hrec] using hjenvBase
                    | true =>
                      simp only [je, Fir.JEntry.after, hrec, ↓reduceIte]
                      have hcaRec : CapAgree (ji.capVars.map Prod.fst) locals
                          ((capVars.map Prod.fst).zip capWs ++ pns0.zip ws) :=
                        ((CapAgree.refl (capVars.map Prod.fst) locals).of_capZip hcapNodup hcapDef).append_right
                          (fun p hp => hpnsNotInCap p.1 (List.of_mem_zip hp).1)
                      refine .cons rfl (Lower.qualifyName_jpFunName fid st.base.nextJp) hpsOk
                        (fun p hp => (hpsInfo p hp).1) rfl hretEq hcaRec ?_ hjenvBase
                      intro m' hm' h1' ext1' capWs' vs' ws' r1' h2' hcapDef' hbtvrs' hvsOk' evRec hBelow2'
                      have hres := ihM m' hm' (Nat.lt_trans hm' hmLt) h1' (ext1.trans ext1')
                        capWs' vs' ws' r1' h2' hcapDef' hbtvrs' hvsOk' evRec hBelow2'
                      simpa [je, Fir.JEntry.after, hrec] using hres
                  have hEnvOkBody : EnvOk cert dummyEnc (cert.fn fid) (Fir.bindAll ρ psVars vs) :=
                    Fir.Proof.Shape.envOk_bindAll psVars ((cert.fn fid).join j) vs ρ hEnvOk hpsOk hvsOk
                  have hnzBody : NzRel (Fir.bindAll ρ psVars vs) bodyNz := hnz.filter_bindAll psVars vs
                  have hoffsBody : OffsRel (Fir.bindAll ρ psVars vs)
                      ((capVars.map Prod.fst).zip capWs ++ pns0.zip ws) bodyOffs :=
                    OffsRel.of_initBigOffs hpsNodup hpnsLen hpnsNodup hpnsDisjBase hbtvrs
                  have hlocLoadedBody : AllLocalLt (s4.base.nextLocal + psVars.length) (([] : LoadedMap).map fun p => p.2.1) := by
                    intro s hs; simp at hs
                  obtain ⟨k', v', hk', hevB, hbtvrB⟩ := ihD m hmLt fid retR bodyVm bodyJenv bodyNz bodyOffs []
                    body _ s6 bodyExpr (Fir.bindAll ρ psVars vs) (je.after J)
                    ((capVars.map Prod.fst).zip capWs ++ pns0.zip ws) h1 r1 h2 ((guard.join hSafe).1 vs)
                    hretEq hrepRet hretCore hbodyOk (TypedBackward.codeNarrowFree_jp hnf).1 hcpNd.1.2 hbodyBigOk hbodyVmCore hbodyVmRep hjCoreBody
                    hbody' hdem6 hfl6 hlocVmBody hlocJBody hlocOffsBody hlocLoadedBody hwfLiftedBody
                    hEnvOkBody henvBody hjenvBody hnzBody hoffsBody .nil evBody hBelow2
                  exact ⟨k', v', hk', hevB, hretEq ▸ hbtvrB⟩
              have hst6Ge : st.base.nextLocal ≤ s6.base.nextLocal :=
                Nat.le_trans (Nat.le_trans hlePre.base.nextLocal (Nat.le_add_right _ _)) hle6.base.nextLocal
              have hlocVmK : AllLocalLt s6.base.nextLocal (vm.map fun p => p.2.1) := hlocVm.mono hst6Ge
              have hlocJK : AllLocalLt s6.base.nextLocal ((ji :: jenv).flatMap fun je => je.capVars.map Prod.fst) := by
                intro s hs
                simp only [List.flatMap_cons, List.mem_append] at hs
                rcases hs with h1 | h2
                · exact hlocCap.mono hst6Ge s h1
                · exact hlocJ.mono hst6Ge s h2
              have hlocOffsK : AllLocalLt s6.base.nextLocal (offs.map fun p => p.2.1) := hlocOffs.mono hst6Ge
              have hlocLoadedK : AllLocalLt s6.base.nextLocal (loaded.map fun p => p.2.1) := hlocLoaded.mono hst6Ge
              have hjenvK : BJEnvRel P cert plan fast world oH oB d h fid (ji :: jenv) (je :: J) locals :=
                .cons rfl (Lower.qualifyName_jpFunName fid st.base.nextJp) hpsOk
                  (fun p hp => (hpsInfo p hp).1) rfl hretEq (CapAgree.refl _ locals) jiSound hjenv
              have hkSize : k.size < n := by rw [← hcsz]; simp [Code.size]
              obtain ⟨kOut, vOut, hkOut, hevalK, hbtvrOut⟩ := ihS k.size hkSize k rfl fid retR vm
                (ji :: jenv) nz offs loaded _ st' e ρ (je :: J) locals h r h'
                hretEq hrepRet hretCore hkOk (TypedBackward.codeNarrowFree_jp hnf).2 hcpNd.2 hkBigOk hvmCore hvmRep hjCoreCons
                hk' hdemLp hflLp hlocVmK hlocJK hlocOffsK hlocLoadedK hLifted hEnvOk henv hjenvK hnz hoffs hloaded ev hBelow (guard.join hSafe).2
              exact ⟨kOut, vOut, hkOut, by rw [Fir.eval_jp]; exact hevalK, hbtvrOut⟩
            exact hCapSpec hbody hemit hk
              (collectBigJpCaptures_poly _ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => ⟨_, rfl⟩))
              (bBindVm_poly _ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))
              (fun _ _ => rfl)
        | jmp j as =>
          cases hCodeOk with
          | jmp hArgsOk =>
            unfold tCodeBigE at hcode
            cases hf : jenv.find? (·.id == j) with
            | none => simp only [hf] at hcode; exact False.elim (except_err_elim hcode rfl)
            | some ji =>
              simp only [hf] at hcode
              by_cases har : (as.length == ji.paramReps.length) = true
              · simp only [har, ↓reduceIte] at hcode
                obtain ⟨argEs, s1, hmap, hcode⟩ := bBind_step_inv hcode
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
                obtain ⟨rfl, rfl⟩ := hcode
                obtain ⟨je, Jrest, localsDef, hlookJ, hqual, hParamsOk, hParamsRep, hRepsEq, hCapAgree, hJSound⟩ :=
                  hjenv.find_lookup hf
                have hJoinEq : (cert.fn fid).join j = je.params.map (cert.fn fid).var :=
                  paramsOk_eq_map_b hParamsOk
                have hrsLen : ji.paramReps.length = ((cert.fn fid).join j).length := by
                  rw [hRepsEq, hJoinEq]; simp
                have hrsCore : ∀ pr ∈ ji.paramReps, isBigCoreRep pr = true :=
                  hjCore ji (List.mem_of_find?_eq_some hf)
                have hrsTarget : ∀ (idx : Nat) σ pr, ((cert.fn fid).join j)[idx]? = some σ →
                    ji.paramReps[idx]? = some pr →
                    ∀ v, ValOk cert dummyEnc σ v → BCoerceTargetOk P cert feat pr v := by
                  intro idx σ pr hσ hpr v hv
                  rw [hJoinEq, List.getElem?_map] at hσ
                  rw [hRepsEq, List.getElem?_map] at hpr
                  cases hpGet : je.params[idx]? with
                  | none => simp [hpGet] at hσ
                  | some p =>
                    rw [hpGet, Option.map_some, Option.some.injEq] at hσ hpr
                    subst hσ; subst hpr
                    exact BCoerceTargetOk.of_valOk_var hv (hParamsRep p (List.mem_of_getElem? hpGet))
                simp only [callE, qualifyExprF, qualifyExpr, hqual, Option.map_some,
                  Aiur.Generic.Expr.map, List.map_append, List.map_map] at ev
                obtain ⟨d', allWs, hm, hd', hargsEv, hcal⟩ := evalExprN_call_inv ev
                obtain ⟨capWs, argWs, hm1, rfl, hcapEv, hargEv⟩ := evalArgsN_append_inv hargsEv
                have hcapEv' : EvalArgsN world d [] locals
                    ((ji.capVars.map Prod.fst).map fun nm => qualifyExprF F (vE nm)) h capWs hm1 := by
                  simpa [qualifyExprF, List.map_map, Function.comp_def] using hcapEv
                obtain ⟨hcapLoc, hm1Eq⟩ := eval_capNames_any_b hcapEv'
                rw [hm1Eq] at hargEv
                have hcapDef := evalCapArgs_of_capAgree hCapAgree hcapLoc
                have hargEv' : EvalArgsN world d [] locals (argEs.map (qualifyExprF F)) h argWs hm := hargEv
                obtain ⟨vs, hvs, hvsOk, hbtvrs, ext1⟩ :=
                  eval_tArgBigEs fc lw ps hbc hwf hvmCore hEnvOk
                    hArgsOk hrsLen hrsCore hrsTarget hmap hdemLp hflLp henv hargEv'
                have hvslen : vs.length = je.params.length := by
                  have h1 := hbtvrs.length_eq
                  rw [hRepsEq, List.length_map] at h1
                  omega
                obtain ⟨k1, v1, hk1, heval1, hbtvr1⟩ :=
                  hJSound d' hd' hm ext1 capWs vs argWs r h' hcapDef hbtvrs hvsOk hcal hBelow
                refine ⟨k1 + 1, v1, hk1.succ_of_lt hd', ?_, hretEq ▸ hbtvr1⟩
                rw [Fir.eval_jmp, hlookJ, hvs]
                simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.jumpTo, hvslen, ↓reduceIte]
                cases je.charged
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact FirFacts.eval_mono P heval1 (Nat.le_succ k1)
                · simp [Sem.later, heval1]
              · have harf : (as.length == ji.paramReps.length) = false := Bool.eq_false_iff.mpr har
                simp only [harf, Bool.false_eq_true, ↓reduceIte] at hcode
                obtain ⟨_, _, h1, _⟩ := bBind_step_inv hcode
                exact False.elim (except_err_elim h1 rfl)
        | case x alts dOpt =>
          cases hCodeOk with
          | case hAltsOk hOptOk =>
            simp only [TypedBackward.codeParamsNodup, codeBigOk, Bool.and_eq_true] at hcpNd hbigOk
            obtain ⟨hAltsBigOk, hOptBigOk⟩ := hbigOk
            unfold tCodeBigE at hcode
            cases hlook : vm.lookup x with
            | none => simp only [hlook] at hcode; exact False.elim (except_err_elim hcode rfl)
            | some nr =>
              rcases nr with ⟨nx, rx⟩
              simp only [hlook] at hcode
              have hrxCore : isBigCoreRep rx = true := hvmCore (x, (nx, rx)) (mem_of_lookup_eq_some hlook)
              have hCaseCore :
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
                    BJEnvRel P cert plan fast world oH oB d h fid jenv J loc0 →
                    OffsRel ρ loc0 offs →
                    BLoadedRel P cert plan fast h ρ vm loc0 ld0 →
                    EvalExprN world d [] loc0 (qualifyExprF F ce) h r h' →
                    ∃ k' v', RelClockBound oB d k' ∧ Fir.eval P k' ρ J (.case x alts dOpt) = .ok v' ∧
                      BTVR P cert plan fast h' retR v' r := by
                intro scrutNm ld0 s0 s1 s2 altEs dE ce loc0 wx vx
                  halts hdOpt hcase hρx hlocx hbtvrX
                  hlocVm0 hlocJ0 hlocOffs0 hlocLoaded0 henv0 hjenv0 hoffs0 hloaded0 evCase
                have hleAlts := (tAltsBigE_spec hAltsBigOk halts).1
                have hleOpt := (tOptBigE_spec hOptBigOk hdOpt).1
                have hleCase := (tCaseBigE_spec hcase).1
                obtain ⟨ck, fs, be, loc', hasCtor, hbranch, evBe, hlocRel⟩ :=
                  eval_tCaseBigE fc lw ps hbc hrxCore hcase hlocx hbtvrX evCase
                have hdemS2 : DemandLe s2.base.demand lp.demand := hleCase.base.demand.trans hdemLp
                have hdemS1 : DemandLe s1.base.demand lp.demand := hleOpt.base.demand.trans hdemS2
                have hflS2 : BFlagsLe s2 ps.stFinal := hleCase.flags.trans hflLp
                have hflS1 : BFlagsLe s1 ps.stFinal := hleOpt.flags.trans hflS2
                have hlifS2 : ∀ g ∈ s2.base.lifted,
                    isCleanNoU32 g.body = true ∧
                    WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
                      (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
                  fun g hg => hLifted g (hleCase.base.lifted ▸ hg)
                have hlifS1 : ∀ g ∈ s1.base.lifted,
                    isCleanNoU32 g.body = true ∧
                    WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
                      (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
                  fun g hg => hlifS2 g (hleOpt.base.lifted g hg)
                have hLocPres :
                    BEnvRel P cert plan fast h vm ρ loc' ∧
                    BJEnvRel P cert plan fast world oH oB d h fid jenv J loc' ∧
                    OffsRel ρ loc' offs ∧
                    BLoadedRel P cert plan fast h ρ vm loc' ld0 := by
                  rcases hlocRel with rfl | ⟨_, kq, wq, hkqGe, rfl⟩
                  · exact ⟨henv0, hjenv0, hoffs0, hloaded0⟩
                  · have hs0LeKq : s0.base.nextLocal ≤ kq :=
                      Nat.le_trans (hleAlts.trans hleOpt).base.nextLocal hkqGe
                    exact ⟨henv0.cons_unused (hlocVm0.not_mem hs0LeKq),
                           hjenv0.cons_unused (hlocJ0.not_mem hs0LeKq),
                           hoffs0.cons_unused (hlocOffs0.not_mem hs0LeKq),
                           hloaded0.cons_unused (hlocLoaded0.not_mem hs0LeKq)⟩
                obtain ⟨henv', hjenv', hoffs', hloaded'⟩ := hLocPres
                obtain ⟨hSome, hNone⟩ := tAltsBigE_find_sound (k := ck) hAltsBigOk halts
                rcases hbranch with hfindSome | ⟨hfindNone, hdEq⟩
                · obtain ⟨b, stA, stB, hbMem, hbSz, hbCode, hleA, hlifB, hdemB, hflB, hbOk, hbNf, hbNd, hbBig, hevAlts⟩ :=
                    hSome (ck, be) hfindSome
                  have hnzB : NzRel ρ (if (rx == .bigNat || rx.isFieldNat) && P.known.natSucc == some ck then
                      if nz.contains x then nz else x :: nz else nz) := by
                    by_cases hcond : ((rx == .bigNat || rx.isFieldNat) && P.known.natSucc == some ck) = true
                    · simp only [hcond, ↓reduceIte]
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
                      obtain ⟨hnb, hks⟩ := hcond
                      have hpos : ∃ n0, vx = .lit (.nat n0) ∧ 0 < n0 := by
                        have hNatVal : ∃ n0, vx = .lit (.nat n0) := by
                          rcases hnb with rfl | hfnat
                          · obtain ⟨n0, rfl, _⟩ := BTVR_bigNat_inv hbtvrX; exact ⟨n0, rfl⟩
                          · cases rx with
                            | bigNat => simp [BigRep.isFieldNat] at hfnat
                            | base rb =>
                              cases rb with
                              | nat _ | w8 | w16 =>
                                obtain ⟨n0, _, _, rfl, _⟩ := BTVR.fieldNat_inv hfnat hbtvrX
                                exact ⟨n0, rfl⟩
                              | irr | w32 | w64 | «enum» _ | data _ | obj =>
                                simp [BigRep.isFieldNat, Rep.isFieldNat] at hfnat
                        obtain ⟨n0, rfl⟩ := hNatVal
                        cases n0 with
                        | zero =>
                          simp only [Fir.Val.asCtor] at hasCtor
                          cases hkz : P.known.natZero with
                          | none => simp [hkz] at hasCtor
                          | some kz =>
                            simp only [hkz] at hasCtor
                            cases hasCtor
                            have hnp := bigCoreProgram_natPinsDistinct hbc
                            simp [natPinsDistinct, hkz, hks] at hnp
                        | succ m0 => exact ⟨m0 + 1, rfl, Nat.succ_pos m0⟩
                      obtain ⟨n0, rfl, hn0Pos⟩ := hpos
                      split
                      · exact hnz
                      · exact hnz.cons hρx hn0Pos
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                      exact hnz
                  have hbLt : b.size < n := by rw [← hcsz]; simp only [Code.size]; omega
                  obtain ⟨k1, v1, hk1, hevalB, hbtvr1⟩ := ihS b.size hbLt b rfl fid retR vm jenv _ offs ld0
                    stA stB be ρ J loc' h r h'
                    hretEq hrepRet hretCore (hbOk hAltsOk) (hbNf (TypedBackward.codeNarrowFree_case hnf).1) (hbNd hcpNd.1) hbBig hvmCore hvmRep hjCore
                    hbCode (hdemB.trans hdemS1) (hflB.trans hflS1) (hlocVm0.mono hleA) (hlocJ0.mono hleA)
                    (hlocOffs0.mono hleA) (hlocLoaded0.mono hleA) (fun g hg => hlifS1 g (hlifB g hg))
                    hEnvOk henv' hjenv' hnzB hoffs' hloaded' evBe hBelow
                    (guard.branch hSafe hρx hasCtor hbMem)
                  refine ⟨k1, v1, hk1, ?_, hbtvr1⟩
                  rw [Fir.eval_case, hρx]
                  simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasCtor]
                  rw [hevAlts k1 ρ J dOpt]
                  exact hevalB
                · cases dOpt with
                  | none =>
                    obtain ⟨hdNone, _⟩ := tOptBigE_none_inv hdOpt
                    rw [hdNone] at hdEq; cases hdEq
                  | some dc =>
                    obtain ⟨de, hcodeD, hdSome⟩ := tOptBigE_some_inv hdOpt
                    rw [hdSome, Option.some.injEq] at hdEq
                    subst hdEq
                    cases hOptOk with
                    | present hdcOk =>
                      have hdcLt : dc.size < n := by rw [← hcsz]; simp only [Code.size, Code.optSize]; omega
                      obtain ⟨k1, v1, hk1, hevalD, hbtvr1⟩ := ihS dc.size hdcLt dc rfl fid retR vm jenv
                        nz offs ld0 s1 s2 de ρ J loc' h r h'
                        hretEq hrepRet hretCore hdcOk (TypedBackward.codeNarrowFree_case hnf).2 hcpNd.2 hOptBigOk hvmCore hvmRep hjCore
                        hcodeD hdemS2 hflS2
                        (hlocVm0.mono hleAlts.base.nextLocal) (hlocJ0.mono hleAlts.base.nextLocal)
                        (hlocOffs0.mono hleAlts.base.nextLocal) (hlocLoaded0.mono hleAlts.base.nextLocal) hlifS2
                        hEnvOk henv' hjenv' hnz hoffs' hloaded' evBe hBelow (guard.fallback hSafe)
                      refine ⟨k1, v1, hk1, ?_, hbtvr1⟩
                      rw [Fir.eval_case, hρx]
                      simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasCtor]
                      rw [hNone hfindNone k1 ρ J (some dc)]
                      exact hevalD
              cases rx with
              | bigNat =>
                obtain ⟨altEs, s1, halts, hcode⟩ := bBind_step_inv hcode
                obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_step_inv hcode
                obtain ⟨wx, hlocx⟩ := eval_tCaseBigE_scrut_loc hrxCore hcase ev
                obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx .bigNat wx hlook hlocx
                exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
                  halts hdOpt hcase hρx hlocx hbtvrX
                  hlocVm hlocJ hlocOffs hlocLoaded henv hjenv hoffs hloaded ev
              | base rb =>
                cases rb with
                | data did =>
                  by_cases hptr : fast.isPtrData did = true
                  · simp only [cx, BigCx.isPtrData, hptr, ↓reduceIte] at hcode
                    cases hll : lookupLoaded loaded x did with
                    | some vx =>
                      simp only [hll] at hcode
                      obtain ⟨altEs, s1, halts, hcode⟩ := bBind_step_inv hcode
                      obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_step_inv hcode
                      obtain ⟨_, vxFir, nd0, _, _, hρx, hlocVx, hnd0⟩ :=
                        hloaded x vx did (lookupLoaded_eq_some hll)
                      exact hCaseCore vx loaded st s1 s2 altEs dE e locals nd0 vxFir
                        halts hdOpt hcase hρx hlocVx hnd0
                        hlocVm hlocJ hlocOffs hlocLoaded henv hjenv hoffs hloaded ev
                    | none =>
                      simp only [hll] at hcode
                      obtain ⟨vx, s0, hvx, hcode⟩ := bBind_step_inv hcode
                      obtain ⟨altEs, s1, halts, hcode⟩ := bBind_step_inv hcode
                      obtain ⟨dE, s2, hdOpt, hcode⟩ := bBind_step_inv hcode
                      obtain ⟨ce, s3, hcase, hcode⟩ := bBind_step_inv hcode
                      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
                      obtain ⟨rfl, rfl⟩ := hcode
                      obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hvx (fun _ => rfl)
                      simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                        Aiur.Generic.Pattern.map] at ev
                      obtain ⟨wNode, hm0, evLoad, evCase⟩ := evalExprN_let_bind_inv ev
                      obtain ⟨rfl, vxFir, hρx, hnd0⟩ := evalExprN_load_ptr_data_b hlook hptr henv
                        (by simpa only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad)
                      have hfreshVm0 : localName st.base.nextLocal ∉ vm.map (fun p => p.2.1) :=
                        hlocVm.not_mem (Nat.le_refl _)
                      have hfreshJ0 : localName st.base.nextLocal ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) :=
                        hlocJ.not_mem (Nat.le_refl _)
                      have hfreshOffs0 : localName st.base.nextLocal ∉ offs.map (fun p => p.2.1) :=
                        hlocOffs.not_mem (Nat.le_refl _)
                      have hfreshLoaded0 : localName st.base.nextLocal ∉ loaded.map (fun p => p.2.1) :=
                        hlocLoaded.not_mem (Nat.le_refl _)
                      exact hCaseCore (localName st.base.nextLocal)
                        ((x, (localName st.base.nextLocal, did)) :: loaded.filter (·.1 != x))
                        { st with base := { st.base with nextLocal := st.base.nextLocal + 1 } }
                        s1 s2 altEs dE ce ((localName st.base.nextLocal, wNode) :: locals) wNode vxFir
                        halts hdOpt hcase hρx (by simp) hnd0
                        (hlocVm.mono (Nat.le_succ _)) (hlocJ.mono (Nat.le_succ _))
                        (hlocOffs.mono (Nat.le_succ _))
                        (AllLocalLt_loaded_insert_b hlocLoaded (Nat.lt_succ_self _) (Nat.le_succ _))
                        (henv.cons_unused hfreshVm0) (hjenv.cons_unused hfreshJ0)
                        (hoffs.cons_unused hfreshOffs0)
                        (hloaded.insert hlook hptr hρx hnd0 hfreshLoaded0) evCase
                  · have hptrf : fast.isPtrData did = false := Bool.eq_false_iff.mpr hptr
                    simp only [cx, BigCx.isPtrData, hptrf, Bool.false_eq_true, ↓reduceIte] at hcode
                    obtain ⟨altEs, s1, halts, hcode⟩ := bBind_step_inv hcode
                    obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_step_inv hcode
                    obtain ⟨wx, hlocx⟩ := eval_tCaseBigE_scrut_loc hrxCore hcase ev
                    obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx (.base (.data did)) wx hlook hlocx
                    exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
                      halts hdOpt hcase hρx hlocx (BTVR_data_noPtr_inv hptrf hbtvrX)
                      hlocVm hlocJ hlocOffs hlocLoaded henv hjenv hoffs hloaded ev
                | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
                  obtain ⟨altEs, s1, halts, hcode⟩ := bBind_step_inv hcode
                  obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_step_inv hcode
                  obtain ⟨wx, hlocx⟩ := eval_tCaseBigE_scrut_loc hrxCore hcase ev
                  obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx _ wx hlook hlocx
                  exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
                    halts hdOpt hcase hρx hlocx hbtvrX
                    hlocVm hlocJ hlocOffs hlocLoaded henv hjenv hoffs hloaded ev
        | ret a =>
          cases hCodeOk with
          | ret hArgOk =>
            unfold tCodeBigE at hcode
            obtain ⟨v1, haEv, hbtvr1, _⟩ :=
              eval_tArgBigE fc lw ps hbc hwf hcode hvmCore hretCore hdemLp hflLp henv ev
                (fun v hv => hretEq ▸ BCoerceTargetOk.of_valOk_ret (Fir.Proof.Shape.argSound hEnvOk hArgOk hv) hrepRet)
            exact ⟨0, v1, RelClockBound.zero, by simp [Fir.eval_ret, haEv, Sem.Result.ofOption], hbtvr1⟩
        | tcall g as =>
          cases hCodeOk with
          | tcall hArgsOk hRetLe =>
            unfold tCodeBigE at hcode
            dsimp only [cx] at hcode
            cases hfun : P.fun? g with
            | none => simp only [hfun] at hcode; exact False.elim (except_err_elim hcode rfl)
            | some gd =>
              simp only [hfun] at hcode
              by_cases hsz : g < P.size
              · simp only [hsz, ↓reduceIte] at hcode
                by_cases har : (as.length == gd.params.length) = true
                · simp only [har, ↓reduceIte] at hcode
                  obtain ⟨argEs, s1, hmap, hco⟩ := bBind_step_inv hcode
                  obtain ⟨hgParamsOk, _⟩ := hchk.funs g gd hfun
                  have hgParamsEq : (cert.fn g).params = (gd.params.map Prod.fst).map (cert.fn g).var :=
                    paramsOk_eq_map_b hgParamsOk
                  obtain ⟨_, _, hgParamInfo, hgRepRet, hgRetCoreBase, _⟩ :=
                    bigCoreProgram_funInfo hbc hfun hsz
                  have hgRetCore : isBigCoreRep (retBigRep cert plan fast g) = true :=
                    isBigCoreRep_retBigRep hgRepRet hgRetCoreBase
                  have hrsLen : (paramBigReps cert plan fast g gd).length = (cert.fn g).params.length := by
                    simp [paramBigReps, hgParamsEq]
                  have hrsCore : ∀ pr ∈ paramBigReps cert plan fast g gd, isBigCoreRep pr = true := by
                    intro pr hpr
                    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr
                    exact isBigCoreRep_varBigRep (hgParamInfo p hp).1 (hgParamInfo p hp).2
                  have hrsTarget : ∀ (idx : Nat) σ pr, (cert.fn g).params[idx]? = some σ →
                      (paramBigReps cert plan fast g gd)[idx]? = some pr →
                      ∀ v, ValOk cert dummyEnc σ v → BCoerceTargetOk P cert feat pr v := by
                    intro idx σ pr hσ hpr v hv
                    rw [hgParamsEq, List.getElem?_map] at hσ
                    rw [paramBigReps, List.getElem?_map] at hpr
                    cases hpGet : (gd.params.map Prod.fst)[idx]? with
                    | none => simp [hpGet] at hσ
                    | some p =>
                      rw [hpGet, Option.map_some, Option.some.injEq] at hσ hpr
                      subst hσ; subst hpr
                      exact BCoerceTargetOk.of_valOk_var hv (hgParamInfo p (List.mem_of_getElem? hpGet)).1
                  have hleCo := (coerceBigE_spec hco).1
                  obtain ⟨v1, ⟨vs, hvs, k1, hk1, hcall1, hv1Ok⟩, hbtvr1, _⟩ :=
                    eval_coerceBigE_ext fc lw ps hbc hwf hco hgRetCore hretCore hdemLp hflLp ev
                      (Q := fun v => ∃ vs, Fir.evalArgs ρ as = some vs ∧
                        ∃ k1, RelClockBound oB d k1 ∧ Fir.evalCall P k1 g vs = .ok v ∧
                          ValOk cert dummyEnc (cert.fn fid).ret v)
                      (fun w0 hm0 extHm0 evCall => by
                        simp only [callE, qualifyExprF, qualifyExpr, Lower.qualifyName_funName,
                          Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evCall
                        obtain ⟨d', ws, hm1, hd', hargsEv, hcal⟩ := evalExprN_call_inv evCall
                        have hargsEv' : EvalArgsN world d [] locals (argEs.map (qualifyExprF F)) h ws hm1 :=
                          hargsEv
                        obtain ⟨vs, hvs, hvsOk, hbtvrs, ext1⟩ :=
                          eval_tArgBigEs fc lw ps hbc hwf hvmCore hEnvOk
                            hArgsOk hrsLen hrsCore hrsTarget hmap
                            (hleCo.base.demand.trans hdemLp) (hleCo.flags.trans hflLp) henv hargsEv'
                        obtain ⟨k1, v1, hk1, hcall1, hbtvr1⟩ :=
                          hFunSound d' hd' g gd hfun hsz vs ws hm1 w0 hm0 hbtvrs hvsOk hcal
                            (hBelow.of_extends extHm0) (guard.tail hSafe hvs)
                        have hv1Ok := Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hRetLe
                          (evalCall_valOk_b hchk hsz hvsOk hcall1)
                        exact ⟨v1, ⟨vs, hvs, k1, hk1.mono_bound hd', hcall1, hv1Ok⟩,
                          hbtvr1, ext1.trans hcal.heap_extends⟩)
                      (fun _ ⟨_, _, _, _, _, hvOk⟩ => hretEq ▸ BCoerceTargetOk.of_valOk_ret hvOk hrepRet)
                  refine ⟨k1, v1, hk1, ?_, hbtvr1⟩
                  rw [Fir.eval_tcall, hvs]
                  simpa [Sem.Result.ofOption, Fir.run_eq] using hcall1
                · have harf : (as.length == gd.params.length) = false := Bool.eq_false_iff.mpr har
                  simp only [harf, Bool.false_eq_true, ↓reduceIte] at hcode
                  obtain ⟨_, _, h1, _⟩ := bBind_step_inv hcode
                  exact False.elim (except_err_elim h1 rfl)
              · simp only [hsz, ↓reduceIte] at hcode
                obtain ⟨_, _, h1, _⟩ := bBind_step_inv hcode
                exact False.elim (except_err_elim h1 rfl)
        | trap =>
          unfold tCodeBigE at hcode
          have htrp := (bTrapE_poly_isTrap hcode (fun _ _ _ => rfl)
            (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1
          exact False.elim (evalExprN_of_isTrapExpr htrp ev)
    intro fid retR vm jenv nz offs loaded c st st' e ρ J locals h r h' hSafe
      _ _ hretEq hrepRet hretCore hCodeOk hnf hcpNd hbigOk hvmCore hvmRep hjCore hcode hdemLp hflLp
      hlocVm hlocJ hlocOffs hlocLoaded hLifted hEnvOk henv hjenv hnz hoffs hloaded ev hBelow
    exact bySize c.size c rfl fid retR vm jenv nz offs loaded st st' e ρ J locals h r h'
      hretEq hrepRet hretCore hCodeOk hnf hcpNd hbigOk hvmCore hvmRep hjCore hcode hdemLp hflLp
      hlocVm hlocJ hlocOffs hlocLoaded hLifted hEnvOk henv hjenv hnz hoffs hloaded ev hBelow hSafe

theorem eval_tCodeBigE_sound_N_cap {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true)
    {oH : Option (Heap F)} {oB : Option (Nat × Nat)} {maxDepth : Nat}
    (hbud : BigPtrEqClockBudgetOn P cert sched plan oH oB)
    (hBound : BigBoundHookCap P cert plan world boundFids oB maxDepth) :
    ∀ d ≤ maxDepth, BCodeSoundAt P cert sched lp plan world ps oH oB d := by
  intro d hd fid rr vm je nz offs ld c st st' e ρ J loc a b c'
  exact eval_tCodeBigE_sound_N_guarded fc lw ps hbc hbud (.unrestricted P)
    (fun g hg gd gf gs n hn xs ys a b c rep valid ev _ =>
      hBound g hg gd gf gs n hn xs ys a b c rep valid ev)
    d hd fid rr vm je nz offs ld c st st' e ρ J loc a b c' trivial

/-- **Master Backward Simulation Theorem for `BigNatLower.tCodeBigE`** across all call depths `d`,
parameterized by ambient heap `oH`, relative Fir clock bound `oB`, and external bound precompiles
`boundFids`. -/
theorem eval_tCodeBigE_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true)
    {oH : Option (Heap F)} {oB : Option (Nat × Nat)}
    (hbud : BigPtrEqClockBudgetOn P cert sched plan oH oB)
    (hBound : BigBoundHook P cert plan world boundFids oB) :
    ∀ d : Nat, BCodeSoundAt P cert sched lp plan world ps oH oB d :=
  fun d => eval_tCodeBigE_sound_N_cap fc lw ps hbc hbud
    (fun f hf fd hfun hsz d' _ => hBound f hf fd hfun hsz d') d (Nat.le_refl d)

end MainBigProof

/-! ## Section 7: Headline Whole-Program & Certified Circuit Soundness + Axiom Fences -/

section BigHeadline

/-! ### Empty-Plan `bigCoreProgram → natCoreProgram` and `BTVR → TVR` Bridges -/

mutual

private theorem codeNatCoreReps_of_codeBigOk {P : Program} {cert : ShapeCert}
    {feat : Features} {fast : FastRepEnv} {fsh : FunShapes} :
    ∀ c, codeBigOk P cert feat fast fsh c = true →
      TypedBackward.codeNatCoreReps P cert feat fsh c = true
  | .bind _ _ k, h => by
    simp only [codeBigOk, TypedBackward.codeNatCoreReps, Bool.and_eq_true] at h ⊢
    exact ⟨h.1.2, codeNatCoreReps_of_codeBigOk k h.2⟩
  | .jp _ ps _ b k, h => by
    simp only [codeBigOk, TypedBackward.codeNatCoreReps, Bool.and_eq_true] at h ⊢
    refine ⟨⟨List.all_eq_true.mpr fun p hp => ?_, codeNatCoreReps_of_codeBigOk b h.1.2⟩,
      codeNatCoreReps_of_codeBigOk k h.2⟩
    have h1 := List.all_eq_true.mp h.1.1 p hp
    simp only [Bool.and_eq_true] at h1
    exact h1.2
  | .jmp _ _, _ | .ret _, _ | .tcall _ _, _ | .trap, _ => rfl
  | .case _ alts d, h => by
    simp only [codeBigOk, TypedBackward.codeNatCoreReps, Bool.and_eq_true] at h ⊢
    exact ⟨altsNatCoreReps_of_altsBigOk alts h.1, optNatCoreReps_of_optBigOk d h.2⟩

private theorem altsNatCoreReps_of_altsBigOk {P : Program} {cert : ShapeCert}
    {feat : Features} {fast : FastRepEnv} {fsh : FunShapes} :
    ∀ alts, altsBigOk P cert feat fast fsh alts = true →
      TypedBackward.altsNatCoreReps P cert feat fsh alts = true
  | [], _ => rfl
  | .mk _ b :: tl, h => by
    simp only [altsBigOk, TypedBackward.altsNatCoreReps, Bool.and_eq_true] at h ⊢
    exact ⟨codeNatCoreReps_of_codeBigOk b h.1.2, altsNatCoreReps_of_altsBigOk tl h.2⟩

private theorem optNatCoreReps_of_optBigOk {P : Program} {cert : ShapeCert}
    {feat : Features} {fast : FastRepEnv} {fsh : FunShapes} :
    ∀ d, optBigOk P cert feat fast fsh d = true →
      TypedBackward.optNatCoreReps P cert feat fsh d = true
  | none, _ => rfl
  | some c, h => codeNatCoreReps_of_codeBigOk c h

end

theorem coreProgram_of_bigCoreProgram_empty {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan}
    (hbc : bigCoreProgram P cert plan = true)
    (hEmpty : plan.isEmpty = true) :
    coreProgram P cert = true := by
  have hfok := bigCoreProgram_fastOk hbc
  simp only [bigCoreProgram, hEmpty, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hbc
  obtain ⟨⟨⟨⟨⟨⟨⟨hchk, hnnb⟩, hpnd⟩, hnpd⟩, hnw32⟩, _⟩, hfuns⟩, ⟨hnw, _⟩⟩ := hbc
  simp only [coreProgram, natCoreRepsOk, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hchk, hpnd⟩, hnpd⟩, hnw⟩, hnw32⟩,
    fastRepEnvOk_datasNatCoreReps hfok, List.all_eq_true.mpr fun p hp => ?_⟩, hnnb⟩
  rcases p with ⟨f, fd⟩
  have hf := List.all_eq_true.mp hfuns (f, fd) hp
  simp only [Bool.and_eq_true] at hf ⊢
  refine ⟨⟨hf.1.2, List.all_eq_true.mpr fun x hx => ?_⟩,
    codeNatCoreReps_of_codeBigOk fd.body hf.2⟩
  obtain ⟨⟨x', σ⟩, hmem, rfl⟩ := List.mem_map.mp hx
  have hx1 := List.all_eq_true.mp hf.1.1.1 (x', σ) hmem
  simp only [Bool.and_eq_true] at hx1
  exact hx1.2

theorem natCoreProgram_of_bigCoreProgram_empty {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan}
    (hbc : bigCoreProgram P cert plan = true)
    (hEmpty : plan.isEmpty = true)
    (hexpOk : exportParamsOk P cert = true) :
    natCoreProgram P cert = true := by
  simp only [natCoreProgram, Bool.and_eq_true]
  exact ⟨coreProgram_of_bigCoreProgram_empty hbc hEmpty, hexpOk⟩

theorem fastPtrMatch_of_bigCoreProgram_empty {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} (hbc : bigCoreProgram P cert plan = true) (hEmpty : plan.isEmpty = true) :
    fastPtrMatch P cert (scanFeatures P) plan (bigFast P cert) = true := by
  simp only [bigCoreProgram, hEmpty, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hbc
  exact hbc.2.2

variable {F : Type}

mutual

/-- Decidable check that a `SourceValue F` contains no `Obj::BN` constructor. -/
def noObjBNVal : SourceValue F → Bool
  | .field _ | .ptr _ _ => true
  | .tuple vs => noObjBNVals vs
  | .construct e c vs => !(e == objQName && c == "BN") && noObjBNVals vs

/-- List lifting of `noObjBNVal`. -/
def noObjBNVals : List (SourceValue F) → Bool
  | [] => true
  | v :: vs => noObjBNVal v && noObjBNVals vs

end

/-- Decidable check that every heap cell in `h` satisfies `noObjBNVal`. -/
def noObjBNHeap (h : Heap F) : Bool := noObjBNVals h

private theorem noObjBNHeap_getElem? {h : Heap F} {addr : Nat} {w : SourceValue F}
    (hh : noObjBNHeap h = true) (hat : h[addr]? = some w) : noObjBNVal w = true := by
  unfold noObjBNHeap at hh
  induction h generalizing addr with
  | nil => cases hat
  | cons hd tl ih =>
    simp only [noObjBNVals, Bool.and_eq_true] at hh
    cases addr with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hat; subst hat; exact hh.1
    | succ a' => simp only [List.getElem?_cons_succ] at hat; exact ih hh.2 hat

variable [Field F]

mutual

theorem BVR.toVR {P : Program} {h : Heap F} (hh : noObjBNHeap h = true) :
    ∀ {v : Fir.Val} {w : SourceValue F},
      noObjBNVal w = true →
      BVR P objQName bytesQName h v w →
      VR P objQName bytesQName h v w
  | _, _, _, .erased => .erased
  | _, _, _, .nat hs => .nat hs
  | _, _, hno, .natBig _ => by simp [noObjBNVal] at hno
  | _, _, _, .str hbs => .str hbs
  | _, _, hno, .ctor hi hk ha hfs => by
    simp only [noObjBNVal, Bool.and_eq_true] at hno
    exact .ctor hi hk ha (BVRs.toVRs hh hno.2 hfs)

theorem BVRs.toVRs {P : Program} {h : Heap F} (hh : noObjBNHeap h = true) :
    ∀ {vs : List Fir.Val} {ps : List (SourceValue F)},
      noObjBNVals ps = true →
      BVRs P objQName bytesQName h vs ps →
      VRs P objQName bytesQName h vs ps
  | _, _, _, .nil => .nil
  | _, _, hno, .cons hat hd tl => by
    simp only [noObjBNVals, Bool.and_eq_true] at hno
    exact .cons hat (BVR.toVR hh (noObjBNHeap_getElem? hh hat) hd) (BVRs.toVRs hh hno.2 tl)

end

mutual

/-- Lower `BTVR` back to `TypedBackward.TVR` on the empty-plan fast path when `w` and `h`
contain no `Obj::BN` constructors. -/
theorem BTVR.toTVR {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hfok : fastRepEnvOk P cert feat fast = true)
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
      (BTVRDataFields.toTVR hfok hpm hh hD hci (fi := 0) (by simp) hno.2 hfs)
  | .data d, _, _, _, .dataPtrVal hp hat hD hci hi hk ha hfl hfs => by
    have hnoNode := noObjBNHeap_getElem? hh hat
    simp only [noObjBNVal, Bool.and_eq_true] at hnoNode
    have hp' : dataIsPtr P cert feat d = true := (fastPtrMatch_isPtrData hpm hD).symm.trans hp
    exact .dataPtrVal hp' hat hD (List.mem_of_getElem? hci) hi hk ha hfl
      (BTVRDataFields.toTVR hfok hpm hh hD hci (fi := 0) (by simp) hnoNode.2 hfs)
  | _, _, _, hno, .obj hbvr => .obj (BVR.toVR hh hno hbvr)

theorem BTVRDataFields.toTVR {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hfok : fastRepEnvOk P cert feat fast = true)
    (hpm : fastPtrMatch P cert feat plan fast = true)
    (hh : noObjBNHeap h = true)
    {d ci : Nat} {D : DataDecl CtorKey} {k : CtorKey} {flAll : List Shape}
    (hD : cert.data? d = some D) (hci : D.ctors[ci]? = some (k, flAll)) :
    ∀ {fl : List Shape} {fi : Nat}, flAll.drop fi = fl →
      {vs : List Fir.Val} → {ws : List (SourceValue F)} →
      noObjBNVals ws = true →
      BTVRDataFields P cert plan fast h d ci fi fl vs ws →
      TVRDataFields P cert feat h d fl vs ws
  | [], fi, _, _, _, _, .nil => .nil
  | sh :: sht, fi, hdrop, _, _, hno, .consInline hnp hd tl => by
    simp only [noObjBNVals, Bool.and_eq_true] at hno
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
    have hct : (k, flAll) ∈ D.ctors := List.mem_of_getElem? hci
    have hrep := ((fastRepEnvOk_dataField hfok hD hct).2 sh (List.mem_of_getElem? hfi)).1
    obtain ⟨hnotBig, hneeds⟩ := fastPtrMatch_dataField hpm hD hci hfi
    have hbr : bigDataFieldRep plan fast d ci fi sh = .base (repOf P cert feat sh) := by
      unfold bigDataFieldRep; rw [hrep]
      cases repOf P cert feat sh <;> simp [hnotBig]
    have hnp' : dataFieldNeedsPtr P cert feat d (repOf P cert feat sh) = false := by
      rw [← hneeds, hrep]
      rw [hbr] at hnp; exact hnp
    exact .consInline hnp' (BTVR.toTVR hfok hpm hh hno.1 (hbr ▸ hd))
      (BTVRDataFields.toTVR hfok hpm hh hD hci hdrop' hno.2 tl)
  | sh :: sht, fi, hdrop, _, _, hno, .consPtr hp hat hd tl => by
    simp only [noObjBNVals, Bool.and_eq_true] at hno
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by rw [← List.tail_drop, hdrop]; rfl
    have hct : (k, flAll) ∈ D.ctors := List.mem_of_getElem? hci
    have hrep := ((fastRepEnvOk_dataField hfok hD hct).2 sh (List.mem_of_getElem? hfi)).1
    obtain ⟨hnotBig, hneeds⟩ := fastPtrMatch_dataField hpm hD hci hfi
    have hbr : bigDataFieldRep plan fast d ci fi sh = .base (repOf P cert feat sh) := by
      unfold bigDataFieldRep; rw [hrep]
      cases repOf P cert feat sh <;> simp [hnotBig]
    have hp' : dataFieldNeedsPtr P cert feat d (repOf P cert feat sh) = true := by
      rw [← hneeds, hrep]
      rw [hbr] at hp; exact hp
    exact .consPtr hp' hat (BTVR.toTVR hfok hpm hh (noObjBNHeap_getElem? hh hat) (hbr ▸ hd))
      (BTVRDataFields.toTVR hfok hpm hh hD hci hdrop' hno.2 tl)

end

theorem BTVRs.toTVRs {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hfok : fastRepEnvOk P cert feat fast = true)
    (hpm : fastPtrMatch P cert feat plan fast = true)
    (hh : noObjBNHeap h = true) :
    ∀ {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      noObjBNVals ws = true →
      BTVRs P cert plan fast h (rs.map BigRep.base) vs ws →
      TVRs P cert feat h rs vs ws
  | [], _, _, _, .nil => .nil
  | _ :: _, _, _, hno, .cons hd tl => by
    simp only [noObjBNVals, Bool.and_eq_true] at hno
    exact .cons (BTVR.toTVR hfok hpm hh hno.1 hd) (BTVRs.toTVRs hfok hpm hh hno.2 tl)

variable [DecidableEq F]

/-! ### Headline Function-Level Soundness Theorems -/

/-- **Full BigNat Whole-Program Backward Simulation Theorem (Non-Empty Plan, Internal Functions):**
Every `EvalFn` derivation of a `BigNatLower`-lowered Fir function `Prog::f<f>` (including
`KernelPrim::Limbs` slots, `Obj::BN`, per-`(d, ci, fi)` `BigNat` data fields, pointer-boxed
`&D<d>`, `ptrEq` wrappers, and `Peephole.rewriteFn`) on `BTVRs`-related, shape-valid arguments
yields a terminating `Fir.run P k f vs = .ok v` whose result `v` satisfies `BTVR` at
`retBigRep cert plan (bigFast P cert) f`. Does NOT require `exportParamsOk`. -/
theorem typed_backward_sound_big_nonempty {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world)
    (hne : plan.isEmpty = false)
    (hbc : bigCoreProgram P cert plan = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (ev : EvalFn world (qualified (funName f)) ws h r h') :
    ∃ k v, Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hne
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  have hbud := bigPtrEqClockBudgetOn_none P cert sched plan (none : Option (Heap F))
  have hBound := bigBoundHook_nil P cert plan world none
  obtain ⟨k, v, _, hcall, hbtvr⟩ :=
    bFunSoundN_of_bCodeSound fc lw ps hbc hbud hBound
      (fun d' _ => eval_tCodeBigE_sound_N fc lw ps hbc hbud hBound d')
      d (Nat.lt_succ_self d) f fd hfun hsz vs ws h r h' hbtvrs hvsOk evN (HeapBelow.none _)
  exact ⟨k, v, by rw [Fir.run_eq]; exact hcall, hbtvr⟩

/-- **Depth-Capped Bound-Precompile BigNat Backward Simulation (`S5-02`):**
For any non-empty `BigNatPlan` and any call depth `d < maxDepth`, composes
`bFunSoundN_of_bCodeSound_cap` and `eval_tCodeBigE_sound_N_cap` under `BigBoundHookCap ... maxDepth`
(definitionally equal to `CodecBytesBoundSound.BigBoundHookBelow`), yielding
`RelClockBound oB (d + 1) k`, `Fir.evalCall P k f vs = .ok v`, and `BTVR` on the return value. -/
theorem typed_backward_sound_big_bound_cap {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (hne : plan.isEmpty = false)
    (hbc : bigCoreProgram P cert plan = true)
    {oH : Option (Heap F)} {oB : Option (Nat × Nat)} {maxDepth d : Nat}
    (hbud : BigPtrEqClockBudgetOn P cert sched plan oH oB)
    (hBound : BigBoundHookCap P cert plan world boundFids oB maxDepth)
    (hd : d < maxDepth)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hBelow : HeapBelow oH h')
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h') :
    ∃ k v, RelClockBound oB (d + 1) k ∧ Fir.evalCall P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hne
  exact bFunSoundN_of_bCodeSound_cap fc lw ps hbc hbud hBound (Nat.le_refl maxDepth)
    (fun d' hd' => eval_tCodeBigE_sound_N_cap fc lw ps hbc hbud hBound d' (Nat.le_of_lt hd'))
    d hd f fd hfun hsz vs ws h r h' hbtvrs hvsOk evN hBelow

/-- **Unified BigNat Whole-Program Backward Simulation Theorem (Empty + Non-Empty Plans):**
Covers both `plan.isEmpty = false` (direct BigNat simulation, no `exportParamsOk` required)
and `plan.isEmpty = true` (delegates to `TypedBackward.typed_backward_sound` via
`BTVRs.toTVRs` / `BTVR.ofTVR`). -/
theorem typed_backward_sound_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world)
    (hbc : bigCoreProgram P cert plan = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hEmpty : plan.isEmpty = true →
      exportParamsOk P cert = true ∧ noObjBNHeap h = true ∧ noObjBNVals ws = true)
    (hbtvrs : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (ev : EvalFn world (qualified (funName f)) ws h r h') :
    ∃ k v, Fir.run P k f vs = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  cases hemp : plan.isEmpty with
  | false =>
    exact typed_backward_sound_big_nonempty fc lw hemp hbc hfun hsz hbtvrs hvsOk ev
  | true =>
    obtain ⟨hexpOk, hnoH, hnoW⟩ := hEmpty hemp
    have hfok := bigCoreProgram_fastOk hbc
    have hpm := fastPtrMatch_of_bigCoreProgram_empty hbc hemp
    have hnc := natCoreProgram_of_bigCoreProgram_empty hbc hemp hexpOk
    obtain ⟨_, _, hparamInfo, hrepRet, _, _⟩ := bigCoreProgram_funInfo hbc hfun hsz
    obtain ⟨hretNotBig, hparamNotBig⟩ := fastPtrMatch_fun hpm hfun hsz
    have hparamEq : paramBigReps cert plan (bigFast P cert) f fd =
        ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)).map BigRep.base := by
      have h1 : ∀ (ps : List Var),
          (∀ p ∈ ps, (bigFast P cert).repOf ((cert.fn f).var p) = repOf P cert (scanFeatures P) ((cert.fn f).var p)) →
          (∀ p ∈ ps, plan.isBigVar f p = false) →
          ps.map (varBigRep cert plan (bigFast P cert) f) =
            (ps.map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)).map BigRep.base := by
        intro ps; induction ps with
        | nil => intro _ _; rfl
        | cons p pt ih =>
          intro hr hnb
          simp only [List.map_cons]
          refine congrArg₂ List.cons ?_ (ih (fun q hq => hr q (List.mem_cons_of_mem _ hq))
            (fun q hq => hnb q (List.mem_cons_of_mem _ hq)))
          unfold varBigRep; rw [hr p List.mem_cons_self]
          cases repOf P cert (scanFeatures P) ((cert.fn f).var p) <;> simp [hnb p List.mem_cons_self]
      exact h1 (fd.params.map Prod.fst) (fun p hp => (hparamInfo p hp).1) hparamNotBig
    have hretEq : retBigRep cert plan (bigFast P cert) f =
        .base (repOf P cert (scanFeatures P) (cert.fn f).ret) := by
      unfold retBigRep; rw [hrepRet]
      cases repOf P cert (scanFeatures P) (cert.fn f).ret <;> simp [hretNotBig]
    have htvrs := BTVRs.toTVRs hfok hpm hnoH hnoW (hparamEq ▸ hbtvrs)
    obtain ⟨k, v, hrun, htvr⟩ :=
      typed_backward_sound fc (lw.toTypedLoweredWorld hemp) (natCoreProgram_coreProgram hnc)
        hfun hsz htvrs hvsOk ev
    exact ⟨k, v, hrun, hretEq ▸ BTVR.ofTVR hfok hpm htvr⟩

/-! ### Entrypoint (`Prog::main<i>`) Backward Simulation -/

omit [Field F] [DecidableEq F] in
theorem isCleanNoU32_entryBigArgs {cx : BigCx}
    (hdatas : datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true) :
    ∀ {ls : List (Nat × BigRep)} {s0 s1 : BState} {es : List Lower.Expr},
      (∀ p ∈ ls, isBigCoreRep p.2 = true) →
      (ls.mapM (m := BLowerM) fun (j, pr) =>
        coerceBigE cx (.base (.nat natLimit)) pr
          (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) s0 =
        .ok (es, s1) →
      BStateLe s0 s1 ∧ isCleanNoU32List es = true
  | [], s0, s1, es, _, h => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨BStateLe.refl _, rfl⟩
  | (j, pr) :: tl, s0, s1, es, hcore, h => by
    rw [List.mapM_cons] at h
    obtain ⟨e1, sm, hco, h⟩ := bBind_step_inv h
    obtain ⟨es2, s2, htl, h⟩ := bBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hle1, hcl1⟩ := coerceBigE_spec hco
    obtain ⟨hle2, hcl2⟩ := isCleanNoU32_entryBigArgs hdatas
      (fun p hp => hcore p (List.mem_cons_of_mem _ hp)) htl
    have hchkClean : isCleanNoU32
        (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j))) = true := by
      simp [seqE, callE, vE, isCleanNoU32, isCleanNoU32List, isSimplePat, isPeepholeU32Name]
    exact ⟨hle1.trans hle2, by
      simp [isCleanNoU32List, hcl1 rfl (hcore _ List.mem_cons_self) hdatas hchkClean, hcl2]⟩

theorem eval_tEntryBig_args_aux {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {f : FunId} {d : Nat} {locals : Environment F Nat} :
    ∀ {items : List (Nat × Var)} {st1 st2 : BState} {argEs : List Lower.Expr}
      {h h' : Heap F} {ws : List (SourceValue F)},
      (items ≠ [] → lp.demand.needCheckU56 = true) →
      (∀ p ∈ items,
        (Shape.natLt natLimit).le ((cert.fn f).var p.2) = true ∧
        (bigFast P cert).repOf ((cert.fn f).var p.2) =
          repOf P cert (scanFeatures P) ((cert.fn f).var p.2) ∧
        isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn f).var p.2)) = true) →
      ((items.map fun (j, v) => (j, varBigRep cert plan (bigFast P cert) f v)).mapM (m := BLowerM)
        fun (j, pr) =>
          coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
            (.base (.nat natLimit)) pr
            (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) st1 =
        .ok (argEs, st2) →
      DemandLe st2.base.demand lp.demand →
      BFlagsLe st2 ps.stFinal →
      EvalArgsN world d [] locals (argEs.map (qualifyExprF F)) h ws h' →
      ∃ ns : List Nat,
        (∀ n ∈ ns, n < natLimit) ∧
        List.Forall₂ (fun (p : Nat × Var) (n : Nat) => locals.find? (·.1 == entryParamName p.1) =
          some (entryParamName p.1, .field (n : F))) items ns ∧
        ValsOk cert dummyEnc (items.map fun p => (cert.fn f).var p.2) (ns.map fun n => .lit (.nat n)) ∧
        BTVRs P cert plan (bigFast P cert) h'
          (items.map fun p => varBigRep cert plan (bigFast P cert) f p.2)
          (ns.map fun n => .lit (.nat n)) ws ∧
        Heap.Extends h h'
  | [], st1, st2, argEs, h, h', ws, _, _, hmap, _, _, ev => by
    simp only [List.map_nil, List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    cases ev
    exact ⟨[], by simp, .nil, .nil, .nil, Heap.Extends.refl _⟩
  | (j, vVar) :: rest, st1, st2, argEs, h, h', ws, hchk56, hall, hmap, hdem, hfl, ev => by
    simp only [List.map_cons] at hmap
    rw [List.mapM_cons] at hmap
    obtain ⟨e1, sm, hco, hmap⟩ := bBind_step_inv hmap
    obtain ⟨esRest, s2, hrest, hmap⟩ := bBind_step_inv hmap
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    simp only [List.map_cons] at ev
    cases ev with
    | cons ev1 evRest =>
      rename_i w1 hm wsRest
      obtain ⟨hleV, hrepV, hcoreBaseV⟩ := hall (j, vVar) List.mem_cons_self
      have hcoreV : isBigCoreRep (varBigRep cert plan (bigFast P cert) f vVar) = true :=
        isBigCoreRep_varBigRep hrepV hcoreBaseV
      have h56 : lp.demand.needCheckU56 = true := hchk56 (by simp)
      have hneNone : lp.tier ≠ .none := ps.tier_ne_none_of_usesRangeCheck (by simp [h56])
      have hdatas := fastRepEnvOk_datasNatCoreReps (bigCoreProgram_fastOk hbc)
      have hleRest := (isCleanNoU32_entryBigArgs hdatas (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have ⟨_, hrq, hcq⟩ := hall q (List.mem_cons_of_mem _ hq)
        exact isBigCoreRep_varBigRep hrq hcq) hrest).1
      obtain ⟨v1, ⟨n1, hn1, rfl, hloc1⟩, hbtvr1, ext1⟩ :=
        eval_coerceBigE fc lw ps hbc hwf hco rfl hcoreV
          (hleRest.base.demand.trans hdem) (hleRest.flags.trans hfl) ev1
          (Q := fun v => ∃ n, n < natLimit ∧ v = .lit (.nat n) ∧
            locals.find? (·.1 == entryParamName j) = some (entryParamName j, .field (n : F)))
          (fun w0 hm0 evSeq => by
            simp only [seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              TypedGadgets.qualifyName_check_u56, Option.map_some, Aiur.Generic.Expr.map,
              Aiur.Generic.Pattern.map, List.map] at evSeq
            obtain ⟨_, _, evCall, evVar2⟩ := evalExprN_let_wildcard_inv evSeq
            obtain ⟨_, vx1, _, _, evVar1, hcal⟩ := evalExprN_call1_inv evCall
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evVar1
            obtain ⟨_, rfl, n0, hn0, rfl⟩ :=
              eval_check_u56 (lw.byteCheck hneNone) (ps.hasCheckU56 lw (Or.inl h56)) hcal.toEvalFn
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evVar2
            rw [hl1, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            exact ⟨.lit (.nat n0), ⟨n0, hn0, rfl, hl1⟩,
              .nat (Nat.lt_min.mpr ⟨hn0, hn0⟩), Heap.Extends.refl _⟩)
          (fun _ ⟨n0, hn0, hvEq, _⟩ => by
            subst hvEq
            exact BCoerceTargetOk.of_valOk_var
              (Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hleV (.natLt hn0)) hrepV)
      obtain ⟨nsRest, hnsRest, hlocsRest, hvalsRest, hbtvrsRest, ext2⟩ :=
        eval_tEntryBig_args_aux fc lw ps hbc hwf
          (fun _ => h56)
          (fun p hp => hall p (List.mem_cons_of_mem _ hp))
          hrest hdem hfl evRest
      refine ⟨n1 :: nsRest, ?_, .cons hloc1 hlocsRest,
        .cons (Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hleV (.natLt hn1)) hvalsRest,
        .cons (hbtvr1.extend ext2) hbtvrsRest, ext1.trans ext2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hn1
      · exact hnsRest x htl

omit [Field F] [DecidableEq F] in
private theorem find?_zip_entryParams_b {args : List (SourceValue F)} :
    ∀ {k n : Nat} (hk : k < n) (hlen : args.length = n),
      (((List.range n).map entryParamName).zip args).find? (·.1 == entryParamName k) =
        some (entryParamName k, args[k]'(by omega)) := by
  intro k n hk hlen
  have hnd : ((List.range n).map entryParamName).Nodup :=
    List.Nodup.map (fun _ _ heq => entryParamName_inj heq) List.nodup_range
  have hget : (((List.range n).map entryParamName).zip args)[k]? =
      some (entryParamName k, args[k]'(by omega)) := by
    have hkZip : k < (((List.range n).map entryParamName).zip args).length := by simp [hlen, hk]
    rw [List.getElem?_eq_getElem hkZip]; simp [List.getElem_zip]
  exact find?_zip_of_nodup hnd (List.mem_of_getElem? hget)

omit [DecidableEq F] in
theorem args_eq_map_field_of_forall2_b {args : List (SourceValue F)} {vs : List Var}
    {ns : List Nat} (hlenA : args.length = vs.length)
    (hfa : List.Forall₂ (fun (p : Nat × Var) (n : Nat) =>
      (((List.range vs.length).map entryParamName).zip args).find? (·.1 == entryParamName p.1) =
        some (entryParamName p.1, .field (n : F)))
      ((List.range vs.length).zip vs) ns) :
    args = ns.map (fun n => .field (n : F)) := by
  have hlenNs : ns.length = vs.length := by
    have h1 := hfa.length_eq
    simp only [List.length_zip, List.length_range, Nat.min_self] at h1
    exact h1.symm
  apply List.ext_getElem (by simp [hlenA, hlenNs])
  intro k hk1 hk2
  have hkLt : k < vs.length := by omega
  have hgetRel : ∀ {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β},
      List.Forall₂ R l1 l2 → ∀ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i] := by
    intro _ _ _ l1 l2 h; induction h with
    | nil => intro _ h1 _; simp at h1
    | cons hd _ ih => intro i h1 h2; cases i with | zero => exact hd | succ i' => exact ih i' _ _
  have hrel := hgetRel hfa k (by simp [hkLt]) (by omega)
  have hzipGet : ((List.range vs.length).zip vs)[k]'(by simp [hkLt]) = (k, vs[k]'hkLt) := by simp
  rw [hzipGet] at hrel
  rw [find?_zip_entryParams_b hkLt hlenA, Option.some.injEq, Prod.mk.injEq] at hrel
  simpa using hrel.2

omit [Field F] [DecidableEq F] in
theorem exportParam_le_of_exportParamsOk {P : Program} {cert : ShapeCert}
    (hexpOk : exportParamsOk P cert = true)
    {i : Nat} {f : FunId} {fd : Fun} (hexp : P.exports[i]? = some f) (hfun : P.fun? f = some fd) :
    ∀ p ∈ fd.params.map Prod.fst, (Shape.natLt natLimit).le ((cert.fn f).var p) = true := by
  have hfMem : f ∈ P.exports := List.mem_of_getElem? hexp
  have h1 := List.all_eq_true.mp hexpOk f hfMem
  simp only [hfun] at h1
  exact List.all_eq_true.mp h1

/-- **Unified BigNat Entrypoint Backward Simulation Theorem (`Prog::main<i>`):**
Covers both `plan.isEmpty = false` and `plan.isEmpty = true`. Every `EvalFn` derivation
of `Prog::main<i>` on raw `Field` inputs proves all inputs are `< 2^56` field casts and
yields a terminating `Fir.run P k f (ns.map (.lit ∘ .nat)) = .ok v` whose result `v`
satisfies `BTVR` at `retBigRep cert plan (bigFast P cert) f`. -/
theorem typed_entry_backward_sound_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world)
    (hbc : bigCoreProgram P cert plan = true)
    (hexpOk : exportParamsOk P cert = true)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert plan (bigFast P cert) f).toBaseRep ∧
      BTVR P cert plan (bigFast P cert) h' (retBigRep cert plan (bigFast P cert) f) v r := by
  cases hemp : plan.isEmpty with
  | true =>
    have hfok := bigCoreProgram_fastOk hbc
    have hpm := fastPtrMatch_of_bigCoreProgram_empty hbc hemp
    have hnc := natCoreProgram_of_bigCoreProgram_empty hbc hemp hexpOk
    obtain ⟨ns, k, v, hns, hargs, hrun, hrepGet, htvr⟩ :=
      typed_entry_backward_sound fc (lw.toTypedLoweredWorld hemp) hnc hexp ev
    have ⟨fd, hfun, hsz⟩ : ∃ fd, P.fun? f = some fd ∧ f < P.size := by
      have h1 := (lw.toTypedLoweredWorld hemp).hasEntry hexp
      obtain ⟨fd, _, _, _, hfun, hsz, _, _, _, _, _⟩ := h1
      exact ⟨fd, hfun, hsz⟩
    obtain ⟨_, _, _, hrepRet, _, _⟩ := bigCoreProgram_funInfo hbc hfun hsz
    obtain ⟨hretNotBig, _⟩ := fastPtrMatch_fun hpm hfun hsz
    have hretEq : retBigRep cert plan (bigFast P cert) f =
        .base (repOf P cert (scanFeatures P) (cert.fn f).ret) := by
      unfold retBigRep; rw [hrepRet]
      cases repOf P cert (scanFeatures P) (cert.fn f).ret <;> simp [hretNotBig]
    exact ⟨ns, k, v, hns, hargs, hrun, by rw [hretEq]; exact hrepGet, hretEq ▸ BTVR.ofTVR hfok hpm htvr⟩
  | false =>
    obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hemp
    have hchk := bigCoreProgram_checked hbc
    have hwf := hchk.wf
    have hdatas := fastRepEnvOk_datasNatCoreReps (bigCoreProgram_fastOk hbc)
    obtain ⟨fd, st1, st2, argEs, hfun, hsz, hrepGet, hchk56, hmap, hdem2, hfl2, hwfEnt⟩ :=
      ps.hasEntry lw hexp
    obtain ⟨_, _, hparamInfo, _, _, _⟩ := bigCoreProgram_funInfo hbc hfun hsz
    obtain ⟨hpsOk, _⟩ := hchk.funs f fd hfun
    have hparamsEq : (cert.fn f).params = (fd.params.map Prod.fst).map (cert.fn f).var :=
      paramsOk_eq_map_b hpsOk
    have hcleanArgs : isCleanNoU32List argEs = true :=
      (isCleanNoU32_entryBigArgs hdatas (fun p hp => by
        obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
        rw [← hqEq]
        exact isBigCoreRep_varBigRep (hparamInfo q hq).1 (hparamInfo q hq).2) hmap).2
    have hnotU32Fun : isPeepholeU32Name (funName f) = false := isPeepholeU32Name_funName_b f
    have hplain : isPlainExpr (qualifyExprF F (callE (funName f) argEs)) = true := by
      rw [Lower.isPlainExpr_qualifyExprF]
      exact isPlainExpr_of_isCleanNoU32 (by simp [callE, isCleanNoU32, hnotU32Fun, hcleanArgs])
    obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
    obtain ⟨hlen, evBody⟩ := evalFnN_plain_inv hwfEnt hplain evN
    simp only [callE, qualifyExprF, qualifyExpr, Lower.qualifyName_funName, Option.map_some,
      Aiur.Generic.Expr.map, List.map_map] at evBody
    obtain ⟨d', ws, hm, _, hargsEv, hcal⟩ := evalExprN_call_inv evBody
    have hargsEv' : EvalArgsN world d [] (((List.range fd.params.length).map entryParamName).zip args)
        (argEs.map (qualifyExprF F)) [] ws hm := hargsEv
    set pVars := fd.params.map Prod.fst
    have hlenPV : pVars.length = fd.params.length := by simp [pVars]
    have hitemsMap :
        (((List.range fd.params.length).zip pVars).map fun (j, v) => (j, varBigRep cert plan (bigFast P cert) f v)) =
        (List.range fd.params.length).zip (pVars.map fun p => varBigRep cert plan (bigFast P cert) f p) := by
      have hzipMap : ∀ {α β γ : Type} (l1 : List α) (l2 : List β) (g : β → γ),
          (l1.zip l2).map (fun (a, b) => (a, g b)) = l1.zip (l2.map g) := by
        intro _ _ _ l1; induction l1 with
        | nil => intro _ _; rfl
        | cons _ tl ih => intro l2 g; cases l2 with | nil => rfl | cons _ tl2 => simp [ih]
      exact hzipMap _ _ _
    have hmap' : ((((List.range fd.params.length).zip pVars).map
        fun (j, v) => (j, varBigRep cert plan (bigFast P cert) f v)).mapM (m := BLowerM)
        fun (j, pr) =>
          coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
            (.base (.nat natLimit)) pr
            (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) st1 =
        .ok (argEs, st2) := by
      rw [hitemsMap]; exact hmap
    have hchk56Items : ((List.range fd.params.length).zip pVars) ≠ [] → lp.demand.needCheckU56 = true := by
      intro hne; apply hchk56
      cases hlen0 : fd.params.length with
      | zero => simp [hlen0] at hne
      | succ _ => omega
    have hallItems : ∀ p ∈ (List.range fd.params.length).zip pVars,
        (Shape.natLt natLimit).le ((cert.fn f).var p.2) = true ∧
        (bigFast P cert).repOf ((cert.fn f).var p.2) =
          repOf P cert (scanFeatures P) ((cert.fn f).var p.2) ∧
        isNatCoreRep (repOf P cert (scanFeatures P) ((cert.fn f).var p.2)) = true := by
      intro p hp
      have hpMem : p.2 ∈ pVars := (List.of_mem_zip hp).2
      exact ⟨exportParam_le_of_exportParamsOk hexpOk hexp hfun p.2 hpMem,
        (hparamInfo p.2 hpMem).1, (hparamInfo p.2 hpMem).2⟩
    obtain ⟨ns, hns, hlocs, hvalsOk, hbtvrs, _⟩ :=
      eval_tEntryBig_args_aux fc lw ps hbc hwf hchk56Items hallItems hmap' hdem2 hfl2 hargsEv'
    have hlenA : args.length = pVars.length := by
      simp only [List.length_map, List.length_range] at hlen; omega
    have hargsEq : args = ns.map (fun n => .field (n : F)) := by
      have hlocs' : List.Forall₂ (fun (p : Nat × Var) (n : Nat) =>
          (((List.range pVars.length).map entryParamName).zip args).find? (·.1 == entryParamName p.1) =
            some (entryParamName p.1, .field (n : F)))
          ((List.range pVars.length).zip pVars) ns := by
        rw [hlenPV]; exact hlocs
      exact args_eq_map_field_of_forall2_b hlenA hlocs'
    have hmapSnd : ((List.range fd.params.length).zip pVars).map Prod.snd = pVars :=
      List.map_snd_zip (by simp [hlenPV])
    have hvalsOk' : ValsOk cert dummyEnc (cert.fn f).params (ns.map fun n => .lit (.nat n)) := by
      have hmapV : (((List.range fd.params.length).zip pVars).map fun p => (cert.fn f).var p.2) =
          pVars.map (cert.fn f).var := by
        have : (((List.range fd.params.length).zip pVars).map fun p => (cert.fn f).var p.2) =
            (((List.range fd.params.length).zip pVars).map Prod.snd).map (cert.fn f).var := by
          rw [List.map_map]; rfl
        rw [this, hmapSnd]
      rw [hparamsEq, ← hmapV]; exact hvalsOk
    have hbtvrs' : BTVRs P cert plan (bigFast P cert) hm
        (paramBigReps cert plan (bigFast P cert) f fd) (ns.map fun n => .lit (.nat n)) ws := by
      have hmapR : (((List.range fd.params.length).zip pVars).map
          fun p => varBigRep cert plan (bigFast P cert) f p.2) =
          paramBigReps cert plan (bigFast P cert) f fd := by
        have : (((List.range fd.params.length).zip pVars).map
            fun p => varBigRep cert plan (bigFast P cert) f p.2) =
            (((List.range fd.params.length).zip pVars).map Prod.snd).map (varBigRep cert plan (bigFast P cert) f) := by
          rw [List.map_map]; rfl
        rw [this, hmapSnd]; rfl
      rwa [← hmapR]
    obtain ⟨k, v, hrun, hbtvr⟩ :=
      typed_backward_sound_big_nonempty fc lw hemp hbc hfun hsz hbtvrs' hvalsOk' hcal.toEvalFn
    exact ⟨ns, k, v, hns, hargsEq, hrun, hrepGet, hbtvr⟩

/-- **End-to-End Certified BigNat Circuit Soundness (General `FieldCompatible64 F`):**
Composes `typed_entry_backward_sound_big` (both empty and non-empty `BigNatPlan`) with
`Aiur.Modules.Prepared.depth_grouped_activated_heap_sound`. -/
theorem typed_circuit_sound_big {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan} {moduleProg : Aiur.Modules.Program F}
    {id : String → Except String Nat}
    (fc : FieldCompatible64 F)
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P cert sched lp bigPlan prepared.environment.source.world)
    (hbc : bigCoreProgram P cert bigPlan = true)
    (hexpOk : exportParamsOk P cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : P.exports[i]? = some f)
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} (bound : rows.length ≤ 2 ^ 39)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : F) ≠ 0)
    (checked : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ (value : SourceValue F) (heap : Heap F) (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P cert) f).toBaseRep ∧
      BTVR P cert bigPlan (bigFast P cert) heap (retBigRep cert bigPlan (bigFast P cert) f) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  obtain ⟨value, heap, hevalMod, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound compiled physical certified bits plan activated
      selected valid signed rooted outside bound characteristic checked arguments decoded
  obtain ⟨entry', hsel', hevalFn⟩ := hevalMod
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [hname] at hevalFn
  obtain ⟨ns, k, v, hns, hargs, hrun, hrepGet, hbtvr⟩ :=
    typed_entry_backward_sound_big fc lw hbc hexpOk hexp hevalFn
  exact ⟨value, heap, ns, k, v, hns, hargs, hrun, hrepGet, hbtvr, hrep⟩

/-- **End-to-End Certified BigNat Circuit Soundness over Goldilocks (`U32.Goldilocks.F`):**
Discharges both `FieldCompatible64` (`fieldCompatible64_goldilocks`) and the depth-pass
characteristic bound (`Aiur.Optimized.Depth.goldilocks_characteristic`). -/
theorem typed_circuit_sound_big_goldilocks {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P cert sched lp bigPlan prepared.environment.source.world)
    (hbc : bigCoreProgram P cert bigPlan = true)
    (hexpOk : exportParamsOk P cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : P.exports[i]? = some f)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F) (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P cert) f).toBaseRep ∧
      BTVR P cert bigPlan (bigFast P cert) heap (retBigRep cert bigPlan (bigFast P cert) f) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result :=
  typed_circuit_sound_big fieldCompatible64_goldilocks prepared lw hbc hexpOk compiled physical
    certified bits plan activated selected hname hexp valid signed rooted outside bound
    Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded

end BigHeadline

/-! ## Axiom Fences -/

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.bigLoweredWorld_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigLoweredWorld_of_check

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.bigLoweredWorld_of_linkedCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigLoweredWorld_of_linkedCheck

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.typed_backward_sound_big_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_backward_sound_big_nonempty

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.typed_backward_sound_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_backward_sound_big

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.typed_entry_backward_sound_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_entry_backward_sound_big

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.typed_circuit_sound_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.typed_circuit_sound_big_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_goldilocks

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.firValCtorDepth_eq_ctorDepth' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms firValCtorDepth_eq_ctorDepth

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.bigPtrEqClockBudgetRelative_of_checkReflEq_cands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigPtrEqClockBudgetRelative_of_checkReflEq_cands

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.bigPtrEqClockBudgetRelative_of_checkReflEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigPtrEqClockBudgetRelative_of_checkReflEq

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.bigPtrEqClockBudgetRelative_of_checkReflEq_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigPtrEqClockBudgetRelative_of_checkReflEq_simple

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.bigPtrEqClockBudgetRelative_of_checkReflEq_active_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigPtrEqClockBudgetRelative_of_checkReflEq_active_simple

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.eval_bigPtrEqWrapperBody_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_bigPtrEqWrapperBody_fwd

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.evalFn_bigPtrEqWrapper_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFn_bigPtrEqWrapper_fwd

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.typed_backward_sound_big_bound_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_backward_sound_big_bound_cap

end IxCC.AiurBackend.BigNatWholeProof
