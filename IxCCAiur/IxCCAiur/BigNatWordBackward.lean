import IxCCAiur.BigNatWordSafe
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

open private bBind_inv bFreshLocal_stateLe bLift_throw_false markBigRep_stateLe forIn_markBigRep_stateLe tRhsBigE_stateLe tCodeBigE_stateLe tAltsBigE_stateLe tOptBigE_stateLe mapM_stateLe_B mem_of_lookup_eq_some_w varBigRep_eq_base_inv_w repOf_eq_data_inv_w from IxCCAiur.BigNatWordCore
open private BEnvRel.cons_unused from IxCCAiur.BigNatWordPrim
open private bTrapE_poly_isTrap_w from IxCCAiur.BigNatWordRhsCase
open private takesU32Args_of_head_w jpFunName_head_w peepInv_tRhsBigE_w collectBigJpCaptures_sub_w bFreshLocals_inv_w bBindVm_poly_w bBindVmPub_mem_w retBigRep_eq_base_inv_w from IxCCAiur.BigNatWordPeep
open private tAltsBigE_find_sound_word tOptBigE_none_inv_w tOptBigE_some_inv_w evalExprSplit_load_ptr_data_w AllLocalLt_loaded_filter_w AllLocalLt_loaded_insert_w AllLocalLt_offs_update_w argsOk_getElem?_w evalCall_valOk_w bU32CodeSafeAt_step from IxCCAiur.BigNatWordSafe

/-! ## Section 8: Master BigNat Word-Capable & Active-Peephole Backward Simulation Theorems -/

section BigWordWholeProgram

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Helper Lemmas -/

omit [Field F] [DecidableEq F] in
private theorem bBindVmPub_lookup_rep_w {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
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
      · simp only [List.lookup, beq_false_of_ne hzx] at h0
        exact hvm z nz rz h0
    exact bBindVmPub_lookup_rep_w (Nat.succ.inj hlen) hvm1
      (fun p hp => hps p (List.mem_cons_of_mem _ hp)) y ny ry hl

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_bBindVmPub_w {n m : Nat} {vm : BVarMap} {ps : List Var}
    {nrs : List (String × BigRep)}
    (hvm : AllLocalLt n (vm.map fun p => p.2.1))
    (hpns : AllLocalLt m (nrs.map Prod.fst))
    (hle : n ≤ m) :
    AllLocalLt m ((bBindVmPub vm ps nrs).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  rcases bBindVmPub_mem_w hp with h1 | ⟨_, nr, hnr, rfl⟩
  · exact hvm.mono hle _ (List.mem_map.mpr ⟨p, h1, rfl⟩)
  · exact hpns _ (List.mem_map.mpr ⟨nr, (List.of_mem_zip hnr).2, rfl⟩)

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_initBigOffs_w {m : Nat} {ps : List Var} {pns : List String} {rs : List BigRep}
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
private theorem buildPtrEqWraps_mem_inv_w {P : Program} {cert : ShapeCert}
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

private theorem bigBoundHook_weaken_none {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {boundFids : List FunId} {oB : Option (Nat × Nat)}
    (h : BigBoundHook P cert plan world boundFids oB) :
    BigBoundHook P cert plan world boundFids none := by
  intro f hf fd hfun hsz d' vs ws h0 r h' hbtvrs hvsOk evFn
  obtain ⟨k, v, _, hcall, hbtvr⟩ := h f hf fd hfun hsz d' vs ws h0 r h' hbtvrs hvsOk evFn
  exact ⟨k, v, trivial, hcall, hbtvr⟩

omit [Field F] [DecidableEq F] in
private theorem valsOk_of_evalArgs_w {cert : ShapeCert} {fsh : FunShapes} {ρ : Env}
    (hEnvOk : EnvOk cert dummyEnc fsh ρ) :
    ∀ {as : List Arg} {σs : List Shape} {vs : List Fir.Val},
      Fir.Shape.ArgsOk fsh as σs → Fir.evalArgs ρ as = some vs → ValsOk cert dummyEnc σs vs
  | [], _, _, .nil, h => by simp [Fir.evalArgs] at h; subst h; exact .nil
  | a :: at_, σ :: σt, vs, .cons ha htl, h => by
    rw [Fir.evalArgs_cons] at h
    cases hva : a.eval ρ with
    | none => simp [hva] at h
    | some v =>
      simp only [hva] at h
      cases hvt : Fir.evalArgs ρ at_ with
      | none => simp [hvt] at h
      | some vt =>
        simp only [hvt, Option.bind_some, Option.map_some, Option.some.injEq] at h; subst h
        exact .cons (Fir.Proof.Shape.argSound hEnvOk ha hva) (valsOk_of_evalArgs_w hEnvOk htl hvt)

/-- Membership-scoped version of `eval_tArgBigEs_word` (allows discharging `hu32Tier` via
`r ∈ rs` when `programUsesW32Any P cert = false`). -/
private theorem eval_tArgBigEs_word_mem {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat} :
    ∀ {as : List Arg} {rs : List BigRep} {st st' : BState} {es : List Lower.Expr}
      {h h' : Heap F} {ws : List (SourceValue F)},
      (∀ (a : Arg) (r : BigRep), r ∈ rs →
        ((∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ r = .base .w32) →
        lp.tier = .u32 ∨ lp.tier = .u64) →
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
      ∃ vs, Fir.evalArgs ρ as = some vs ∧
        BTVRs P cert plan (bigFast P cert) h' rs vs ws ∧ Heap.Extends h h' := by
  intro as
  induction as with
  | nil =>
    intro rs st st' es h h' ws _ hlen hmap _ _ _ evs _
    cases rs with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.zip_nil_left, List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      cases evs
      exact ⟨[], rfl, .nil, Heap.Extends.refl _⟩
  | cons a at_ ih =>
    intro rs st st' es h h' ws hu32 hlen hmap hdem hfl henv evs hT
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
        obtain ⟨va, hva, hbtvrA, ext1⟩ := eval_tArgBigE_word fc ww ps hbw hwf
          (hu32 a r List.mem_cons_self) ha
          (hleTl.base.demand.trans hdem) (hleTl.flags.trans hfl) henv evA
          (fun v hv => hT 0 a r v rfl rfl hv)
        obtain ⟨vt, hvt, hbtvrTl, ext2⟩ := ih
          (fun a' r' hm' => hu32 a' r' (List.mem_cons_of_mem _ hm'))
          (by simpa using hlen) ht hdem hfl (henv.extend ext1) evTl
          (fun i a' r' v ha' hr' hv => hT (i + 1) a' r' v ha' hr' hv)
        exact ⟨va :: vt, by rw [Fir.evalArgs_cons, hva, hvt]; rfl, .cons (hbtvrA.extend ext2) hbtvrTl, ext1.trans ext2⟩

/-- Extract the scrutinee binding `locals.find? (·.1 == nx) = some (nx, w)` from an
`EvalExprSplit` derivation of `BigNatLower.tCaseBigE` across ALL 10 `BigRep`s (including
`.w32` and `.w64`). -/
private theorem eval_tCaseBigE_scrut_loc_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {world : World F} {u : Nat} {nx : String} {rx retR : BigRep}
    {altEs : List (CtorKey × Lower.Expr)} {dE : Option Lower.Expr}
    {st st' : BState} {res : Lower.Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hcase : tCaseBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      nx rx retR altEs dE st = .ok (res, st'))
    (ev : EvalExprSplit world isUserOrJpName u locals (qualifyExprF F res) h r h') :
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
    | some _ => obtain ⟨fb, sFb, _, h2⟩ := bBind_inv h0; exact ⟨fb, sFb, h2⟩
    | none => obtain ⟨fb, sFb, _, h2⟩ := bBind_inv h0; exact ⟨fb, sFb, h2⟩
  obtain ⟨fb, sFb, hcase⟩ := hExtract hcase
  dsimp +zetaHave only at hcase
  cases rx with
  | bigNat =>
    obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
    obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
    obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
    simp only [matchE, callE, vE, qualifyExprF, qualifyExpr,
      show qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" from rfl,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨_, _, _, _, evZ, _, _⟩ := evalExprSplit_match_inv ev
    obtain ⟨w, _, evX, _⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evZ
    obtain ⟨hlx, _⟩ := evalExprSplit_var_inv evX
    exact ⟨w, hlx⟩
  | base rb =>
    cases rb with
    | irr =>
      dsimp only at hcase
      exact False.elim (evalExprSplit_of_isTrapExpr (bTrapE_poly_isTrap_w hcase (fun _ _ _ => ⟨_, rfl, rfl⟩)).1 ev)
    | nat _ | w8 | w16 =>
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
      simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprSplit_match_inv ev
      obtain ⟨hlx, _⟩ := evalExprSplit_var_inv evX
      exact ⟨w, hlx⟩
    | w32 =>
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
      simp only [matchE, callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
        show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, _, _, _, evCF, _, _⟩ := evalExprSplit_match_inv ev
      obtain ⟨_, _, evC, _⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evCF
      obtain ⟨w, _, evX, _⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evC
      obtain ⟨hlx, _⟩ := evalExprSplit_var_inv evX
      exact ⟨w, hlx⟩
    | w64 =>
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
      simp only [matchE, callE, vE, qualifyExprF, qualifyExpr,
        show qualifyName "UInt64::is_zero" = "UInt64::is_zero" from rfl,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, _, _, _, evZ, _, _⟩ := evalExprSplit_match_inv ev
      obtain ⟨w, _, evX, _⟩ := evalExprSplit_callOther1_inv (isUser := isUserOrJpName) (by decide) evZ
      obtain ⟨hlx, _⟩ := evalExprSplit_var_inv evX
      exact ⟨w, hlx⟩
    | «enum» ind =>
      cases hE : cert.enum? ind with
      | none => simp only [hE] at hcase; exact False.elim (bLift_throw_false hcase (fun _ _ => rfl))
      | some ks =>
        simp only [hE] at hcase
        obtain ⟨arms, s1, _, hcase⟩ := bBind_inv hcase
        have hIte : ∀ {c : Bool} {a b : BLowerM Lower.Expr} {s0 s' : BState} {e0 : Lower.Expr},
            (if c then a else b) s0 = .ok (e0, s') → a s0 = .ok (e0, s') ∨ b s0 = .ok (e0, s') :=
          fun h => by split at h <;> simp [h]
        rcases hIte hcase with hcase | hcase
        · exact False.elim (evalExprSplit_of_isTrapExpr (bTrapE_poly_isTrap_w hcase (fun _ _ _ => ⟨_, rfl, rfl⟩)).1 ev)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
          simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprSplit_match_inv ev
          obtain ⟨hlx, _⟩ := evalExprSplit_var_inv evX
          exact ⟨w, hlx⟩
    | data did =>
      cases hD0 : (bigFast P cert).datasArr[did]? with
      | none => simp only [hD0] at hcase; exact False.elim (bLift_throw_false hcase (fun _ _ => rfl))
      | some D =>
        simp only [hD0] at hcase
        obtain ⟨arms, s1, _, hcase⟩ := bBind_inv hcase
        have hIte : ∀ {c : Bool} {a b : BLowerM Lower.Expr} {s0 s' : BState} {e0 : Lower.Expr},
            (if c then a else b) s0 = .ok (e0, s') → a s0 = .ok (e0, s') ∨ b s0 = .ok (e0, s') :=
          fun h => by split at h <;> simp [h]
        rcases hIte hcase with hcase | hcase
        · exact False.elim (evalExprSplit_of_isTrapExpr (bTrapE_poly_isTrap_w hcase (fun _ _ _ => ⟨_, rfl, rfl⟩)).1 ev)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
          simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprSplit_match_inv ev
          obtain ⟨hlx, _⟩ := evalExprSplit_var_inv evX
          exact ⟨w, hlx⟩
    | obj =>
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
      split at hcase
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprSplit_match_inv ev
        obtain ⟨hlx, _⟩ := evalExprSplit_var_inv evX
        exact ⟨w, hlx⟩
      · obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
        obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
        obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
        obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
        obtain ⟨_, _, _, hcase⟩ := bBind_inv hcase
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcase)
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprSplit_match_inv ev
        obtain ⟨hlx, _⟩ := evalExprSplit_var_inv evX
        exact ⟨w, hlx⟩

/-! ### `BCodeSoundWordAt` & `bFunSoundN_word_of_bCodeSound` -/

/-- Depth-indexed inductive invariant for word-capable, active-peephole `BigNatLower.tCodeBigE`
backward simulation over `EvalExprSplit` (ZERO `isBigCoreRep`, ZERO `isCleanNoU32`!), with
optional ambient heap `oH` and relative Fir clock bound `oB`, for code that is narrow-free
(`codeNarrowFree`: no branch narrowing after a `Nat` bound test), as the gate
`noNatBoundNarrowing` guarantees for every function body. -/
def BCodeSoundWordAt (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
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
    Fir.Shape.CodeOk P cert (cert.fn fid) c →
    codeNarrowFree P cert (cert.fn fid) c = true →
    TypedBackward.codeParamsNodup c = true →
    codeBigWordOk P cert feat fast (cert.fn fid) c = true →
    (programUsesW32Any P cert = false →
      retR ≠ .base .w32 ∧
      codeUsesW32 P cert feat (cert.fn fid) c = false ∧
      (∀ p ∈ vm, p.2.2 ≠ .base .w32) ∧
      (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, pr ≠ .base .w32)) →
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
    (∀ g ∈ st'.base.lifted,
      FnPeepInv (!programUsesW32Any P cert) (g.params.map Prod.fst) g.body ∧
      WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
        (qualifyExprF F (Peephole.rewriteExpr g.body))) →
    EnvOk cert dummyEnc (cert.fn fid) ρ →
    BEnvRel P cert plan fast h vm ρ locals →
    BJEnvRel P cert plan fast world oH oB d h fid jenv J locals →
    NzRel ρ nz →
    OffsRel ρ locals offs →
    BLoadedRel P cert plan fast h ρ vm locals loaded →
    EvalExprSplit world isUserOrJpName d locals (qualifyExprF F e) h r h' →
    HeapBelow oH h' →
    ∃ k v, RelClockBound oB d k ∧ Fir.eval P k ρ J c = .ok v ∧
      BTVR P cert plan fast h' retR v r

/-- Derive `BFunSoundN` at depth `d` for word-capable BigNat programs with active
`Peephole.rewriteExpr` from `∀ d' < d, BU32CodeSafeAt ... d'` and
`∀ d' < d, BCodeSoundWordAt ... oH oB d'`. -/
private theorem bFunSoundN_word_of_bCodeSound {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true)
    (hPeep : programUsesW32Any P cert = true → ∃ dU32, Peephole.PeepholeContracts world dU32)
    {oH : Option (Heap F)} {oB : Option (Nat × Nat)}
    (hbud : BigPtrEqClockBudgetOn P cert sched plan oH oB)
    (hBound : BigBoundHook P cert plan world boundFids oB) {d : Nat}
    (hSafe : ∀ d' < d, BU32CodeSafeAt P cert sched lp plan world ps d')
    (hCode : ∀ d' < d, BCodeSoundWordAt P cert sched lp plan world ps oH oB d') :
    BFunSoundN P cert plan (bigFast P cert) world oH oB d := by
  intro d' hd' f fd hfun hsz vs ws h r h' hbtvrs hvsOk evFn hBelow
  by_cases hb : f ∈ boundFids
  · exact hBound f hb fd hfun hsz d' vs ws h r h' hbtvrs hvsOk evFn
  · have hchk := bigWordCoreProgram_checked hbw
    have hfok := bigWordCoreProgram_fastOk hbw
    have hdn := fastRepEnvWordOk_dataCtorsNodup hfok
    obtain ⟨hpsOk, hbodyOk⟩ := hchk.funs f fd hfun
    obtain ⟨hpsNodup, hcodeNd, hparamInfo, hrepRet, hcodeWordOk⟩ :=
      bigWordCoreProgram_funInfo hbw hfun hsz
    obtain ⟨baseIdx, stIn, stOut, body, hnl, _, hcode, hdemLp, hflLp, hBodyPeep, hwfMain, hwfLifted⟩ :=
      BigProgramState.hasFun_word ww.lw ps hbw hfun hsz hb
    set feat := scanFeatures P
    set fast := bigFast P cert
    set fsh := cert.fn f
    set psNames := fd.params.map Prod.fst
    set paramReps := paramBigReps cert plan fast f fd
    set pns := (List.range fd.params.length).map (fun k => localName (baseIdx + k))
    set initOffs : OffMap :=
      (psNames.zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
        match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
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
    have hvmRep : ∀ y ny ry, (bBindVmPub [] psNames (pns.zip paramReps)).lookup y = some (ny, ry) →
        ry = varBigRep cert plan fast f y ∧
        fast.repOf (fsh.var y) = repOf P cert feat (fsh.var y) :=
      bBindVmPub_lookup_rep_w hpnsLen (fun _ _ _ h0 => by cases h0) hparamInfo
    have hvmValid : ∀ p ∈ bBindVmPub [] psNames (pns.zip paramReps), ∀ d0,
        p.2.2 = .base (.data d0) → validData P cert d0 = true := by
      intro p hp d0 hd0
      rcases bBindVmPub_mem_w hp with h1 | ⟨_, ⟨nm, pr⟩, hnr, rfl⟩
      · cases h1
      · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip (List.of_mem_zip hnr).2).2
        rw [← hqEq] at hd0
        exact (repOf_eq_data_inv_w ((hparamInfo q hq).symm.trans (varBigRep_eq_base_inv_w hd0))).2
    have hpnsLt : AllLocalLt stIn.base.nextLocal pns := by
      intro s hs
      simp only [pns, List.mem_map, List.mem_range] at hs
      obtain ⟨k, hk, rfl⟩ := hs
      exact ⟨baseIdx + k, by omega, rfl⟩
    have hlocVm : AllLocalLt stIn.base.nextLocal
        ((bBindVmPub [] psNames (pns.zip paramReps)).map fun p => p.2.1) := by
      apply AllLocalLt_bBindVmPub_w (n := 0) (by intro s hs; cases hs) _ (Nat.zero_le _)
      intro s hs
      obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp hs
      exact hpnsLt _ (List.of_mem_zip hnr).1
    have hlocJ : AllLocalLt stIn.base.nextLocal
        (([] : List BJEntry).flatMap fun je => je.capVars.map Prod.fst) := by
      intro s hs; simp at hs
    have hlocOffs : AllLocalLt stIn.base.nextLocal (initOffs.map fun p => p.2.1) :=
      AllLocalLt_initBigOffs_w hpnsLt
    have hlocLoaded : AllLocalLt stIn.base.nextLocal (([] : LoadedMap).map fun p => p.2.1) := by
      intro s hs; simp at hs
    have hoffs256 : ∀ p ∈ initOffs, p.2.2 ≤ 256 := by
      intro p hp
      obtain ⟨⟨q, nm, rp⟩, _, hfm⟩ := List.mem_filterMap.mp hp
      cases rp with
      | bigNat => simp at hfm
      | base rb => cases rb <;> simp at hfm; subst hfm; exact Nat.zero_le _
    have hEnvOk : EnvOk cert dummyEnc fsh (Fir.bindAll .leaf psNames vs) :=
      Fir.Proof.Shape.envOk_bindAll psNames fsh.params vs .leaf
        (Fir.Proof.Shape.envOk_leaf cert dummyEnc fsh) hpsOk hvsOk
    have hoffs : OffsRel (Fir.bindAll .leaf psNames vs) (pns.zip ws) initOffs := by
      have h0 := OffsRel.of_initBigOffs (ρ := .leaf) (base := ([] : Environment F Nat))
        hpsNodup hpnsLen hpnsNodup (by simp) (hprepsEq ▸ hbtvrs)
      rw [List.nil_append] at h0
      have hEq : ((psNames.zip (pns.zip (psNames.map (BigNatWholeProof.varBigRep cert plan fast f)))).filterMap
          fun (p, nm, r) => match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none) = initOffs := by
        dsimp only [initOffs, paramReps, paramBigReps, psNames]
        congr 1
      exact hEq ▸ h0
    have hnz : NzRel (Fir.bindAll .leaf psNames vs) [] := fun _ hx => by cases hx
    have hNo32Body : programUsesW32Any P cert = false →
        retBigRep cert plan fast f ≠ .base .w32 ∧
        codeUsesW32 P cert feat fsh fd.body = false ∧
        (∀ p ∈ bBindVmPub [] psNames (pns.zip paramReps), p.2.2 ≠ .base .w32) ∧
        (∀ ji ∈ ([] : List BJEntry), ∀ pr ∈ ji.paramReps, pr ≠ .base .w32) := by
      intro hno
      refine ⟨?_, ?_, ?_, fun _ hm => by cases hm⟩
      · intro h32
        have hT := programUsesW32Any_of_fun hfun hsz (Or.inl (hrepRet.symm.trans (retBigRep_eq_base_inv_w h32)))
        rw [hno] at hT; cases hT
      · cases hcu : codeUsesW32 P cert feat fsh fd.body with
        | false => rfl
        | true =>
          have hT := programUsesW32Any_of_fun hfun hsz (Or.inr (Or.inr hcu))
          rw [hno] at hT; cases hT
      · intro p hp h32
        rcases bBindVmPub_mem_w hp with h1 | ⟨_, ⟨nm, pr⟩, hnr, rfl⟩
        · cases h1
        · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip (List.of_mem_zip hnr).2).2
          rw [← hqEq] at h32
          have hT := programUsesW32Any_of_fun hfun hsz
            (Or.inr (Or.inl ⟨q, hq, (hparamInfo q hq).symm.trans (varBigRep_eq_base_inv_w h32)⟩))
          rw [hno] at hT; cases hT
    have hInvBody : ∀ {nm : String} {dM : Nat},
        dM < d →
        WorldHasFn world nm pns (qualifyExprF F (Peephole.rewriteExpr body)) →
        EvalFnN world dM nm ws h r h' →
        EvalExprSplit world isUserOrJpName dM (pns.zip ws) (qualifyExprF F body) h r h' := by
      intro nm dM hdM hwfM evM
      by_cases hUses : programUsesW32Any P cert = true
      · obtain ⟨dU32, C⟩ := hPeep hUses
        exact (evalFnN_rewritten_split_inv C hwfM hBodyPeep.simple hBodyPeep.lits
          hBodyPeep.noShadow hBodyPeep.noPoly hBodyPeep.argsClean
          (fun _ => hSafe dM hdM hUses f (retBigRep cert plan fast f)
            (bBindVmPub [] psNames (pns.zip paramReps)) [] [] initOffs [] fd.body stIn stOut body
            (Fir.bindAll .leaf psNames vs) (pns.zip ws) h rfl hrepRet hbodyOk (bigWordCoreProgram_codeNarrowFree hbw hfun hsz) hcodeNd hcodeWordOk
            hvmRep hvmValid hcode hdemLp hflLp hlocVm hlocJ hlocOffs hlocLoaded hoffs256
            (fun _ hm => by cases hm) hEnvOk henv hnz hoffs .nil) evM).2
      · have hno : programUsesW32Any P cert = false := Bool.eq_false_iff.mpr hUses
        have hClean : isCleanNoU32 body = true := hBodyPeep.clean (by simp [hno])
        obtain ⟨_, evBodyN⟩ := evalFnN_rewritten_clean_inv hwfM hClean evM
        have hplain : isPlainExpr (qualifyExprF F body) = true := by
          rw [isPlainExpr_qualifyExprF]
          exact Peephole.isPlainExpr_of_isSimpleExpr hBodyPeep.simple
        exact EvalExprSplit.ofEvalExprN (isUser := isUserOrJpName) hplain evBodyN
    have hRunBody : ∀ (dBody : Nat), dBody < d →
        EvalExprSplit world isUserOrJpName dBody (pns.zip ws) (qualifyExprF F body) h r h' →
        HeapBelow oH h' →
        ∃ k v, RelClockBound oB (dBody + 1) k ∧ Fir.evalCall P k f vs = .ok v ∧
          BTVR P cert plan fast h' (retBigRep cert plan fast f) v r := by
      intro dBody hdBody evBody hBelowBody
      obtain ⟨k, v, hk, heval, hbtvr⟩ := hCode dBody hdBody f (retBigRep cert plan fast f)
        (bBindVmPub [] psNames (pns.zip paramReps)) [] [] initOffs [] fd.body stIn stOut body
        (Fir.bindAll .leaf psNames vs) [] (pns.zip ws) h r h'
        rfl hrepRet hbodyOk (bigWordCoreProgram_codeNarrowFree hbw hfun hsz) hcodeNd hcodeWordOk hNo32Body hvmRep hvmValid
        hcode hdemLp hflLp hlocVm hlocJ hlocOffs hlocLoaded hoffs256 (fun _ hm => by cases hm)
        hwfLifted hEnvOk henv .nil hnz hoffs .nil evBody hBelowBody
      refine ⟨k + 1, v, hk.succ, ?_, hbtvr⟩
      rw [Fir.evalCall_of P (k + 1) hfun]
      simp only [Fir.callFun, hvslen, ↓reduceIte, Sem.later]
      exact heval
    rcases hwfMain with hwfDirect | ⟨w, p0, p1, _, hpnsDrop, hwMem, hwFid, hwfWrap, hwfSlow⟩
    · exact hRunBody d' hd' (hInvBody hd' hwfDirect evFn) hBelow
    · obtain ⟨_, evWrap⟩ :=
        evalFnN_rewritten_clean_inv hwfWrap (isCleanNoU32_ptrEqWrapperBody w pns p0 p1) evFn
      obtain ⟨cand, fd', pa, pb, _, _, _, _, hfun', hlen', hdrop', hra, hrb, hrr, _, _, _, _, _,
        hwFid', _, _, _, hwPfx⟩ := buildPtrEqWraps_mem_inv_w hwMem
      have hfdEq : fd' = fd := by rw [← hwFid', hwFid, hfun] at hfun'; exact Option.some.inj hfun'.symm
      subst hfdEq
      have hpsDrop : psNames.drop w.prefixLen = [pa, pb] := by rw [hwPfx]; exact hdrop'
      have hvarA : varBigRep cert plan fast f pa = .base (.data w.dataId) := by
        unfold BigNatWholeProof.varBigRep; rw [← hwFid, hwFid', hra]
      have hvarB : varBigRep cert plan fast f pb = .base (.data w.dataId) := by
        unfold BigNatWholeProof.varBigRep; rw [← hwFid, hwFid', hrb]
      have hretW : retBigRep cert plan fast f = .base (.enum w.retEnumId) := by
        unfold BigNatWholeProof.retBigRep; rw [← hwFid, hwFid', hrr]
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
            have evBody := hInvBody (Nat.lt_trans hd'' hd') hwfSlow (hwFid ▸ evSlow)
            obtain ⟨k, v, hk, hcall, hbtvrRet⟩ := hRunBody d'' (Nat.lt_trans hd'' hd') evBody hBelow
            exact ⟨k, v, hk.mono_bound (by omega), hcall, hbtvrRet⟩

/-! ### Master Joint Induction & `eval_tCodeBigE_sound_word_N` -/

private theorem eval_tCodeBigE_sound_word_joint_N {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true)
    (hPeep : programUsesW32Any P cert = true → ∃ dU32, Peephole.PeepholeContracts world dU32)
    {oH : Option (Heap F)} {oB : Option (Nat × Nat)}
    (hbud : BigPtrEqClockBudgetOn P cert sched plan oH oB)
    (hBound : BigBoundHook P cert plan world boundFids oB) :
    ∀ d : Nat,
      BU32CodeSafeAt P cert sched lp plan world ps d ∧
      BCodeSoundWordAt P cert sched lp plan world ps oH oB d ∧
      BCodeSoundWordAt P cert sched lp plan world ps none none d := by
  have hchk := bigWordCoreProgram_checked hbw
  have hwf := hchk.wf
  have hfok := bigWordCoreProgram_fastOk hbw
  have hw32Ok := bigWordCoreProgram_w32TierOk hbw
  have hnp := bigWordCoreProgram_natPinsDistinct hbw
  have hTierOfUses : programUsesW32Any P cert = true → lp.tier = .u32 ∨ lp.tier = .u64 :=
    tier_u32_or_u64_of_w32TierOk_big ps hw32Ok
  set feat := scanFeatures P
  set fast := bigFast P cert
  set cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  have hStep : ∀ (d : Nat) (oH0 : Option (Heap F)) (oB0 : Option (Nat × Nat)),
      BFunSoundN P cert plan fast world oH0 oB0 d →
      (∀ m < d, BU32CodeSafeAt P cert sched lp plan world ps m) →
      (∀ m < d, BCodeSoundWordAt P cert sched lp plan world ps oH0 oB0 m) →
      BCodeSoundWordAt P cert sched lp plan world ps oH0 oB0 d := by
    intro d oH0 oB0 hFunSound hSafeD hCodeD
    have bySize : ∀ (n : Nat) (c : Code), c.size = n →
        ∀ fid retR vm jenv nz offs loaded st st' e ρ J locals h r h',
          retR = retBigRep cert plan fast fid →
          fast.repOf (cert.fn fid).ret = repOf P cert feat (cert.fn fid).ret →
          Fir.Shape.CodeOk P cert (cert.fn fid) c →
          codeNarrowFree P cert (cert.fn fid) c = true →
          TypedBackward.codeParamsNodup c = true →
          codeBigWordOk P cert feat fast (cert.fn fid) c = true →
          (programUsesW32Any P cert = false →
            retR ≠ .base .w32 ∧
            codeUsesW32 P cert feat (cert.fn fid) c = false ∧
            (∀ p ∈ vm, p.2.2 ≠ .base .w32) ∧
            (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, pr ≠ .base .w32)) →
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
          (∀ g ∈ st'.base.lifted,
            FnPeepInv (!programUsesW32Any P cert) (g.params.map Prod.fst) g.body ∧
            WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
              (qualifyExprF F (Peephole.rewriteExpr g.body))) →
          EnvOk cert dummyEnc (cert.fn fid) ρ →
          BEnvRel P cert plan fast h vm ρ locals →
          BJEnvRel P cert plan fast world oH0 oB0 d h fid jenv J locals →
          NzRel ρ nz →
          OffsRel ρ locals offs →
          BLoadedRel P cert plan fast h ρ vm locals loaded →
          EvalExprSplit world isUserOrJpName d locals (qualifyExprF F e) h r h' →
          HeapBelow oH0 h' →
          ∃ k v, RelClockBound oB0 d k ∧ Fir.eval P k ρ J c = .ok v ∧
            BTVR P cert plan fast h' retR v r := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ihS =>
        intro c hcsz fid retR vm jenv nz offs loaded st st' e ρ J locals h r h'
          hretEq hrepRet hCodeOk hnf hcpNd hwordC hNo32 hvmRep hvmValid hcode hdemLp hflLp
          hlocVm hlocJ hlocOffs hlocLoaded hoffs256 hjNm hLifted hEnvOk henv hjenv hnz hoffs hloaded ev hBelow
        have hTierVm : (∃ p ∈ vm, p.2.2 = .base .w32) → lp.tier = .u32 ∨ lp.tier = .u64 := by
          intro ⟨p, hp, h32⟩
          cases hU : programUsesW32Any P cert with
          | true => exact hTierOfUses hU
          | false => exact False.elim ((hNo32 hU).2.2.1 p hp h32)
        have hTierRet : retR = .base .w32 → lp.tier = .u32 ∨ lp.tier = .u64 := by
          intro h32
          cases hU : programUsesW32Any P cert with
          | true => exact hTierOfUses hU
          | false => exact False.elim ((hNo32 hU).1 h32)
        cases c with
        | bind x rhs k =>
          cases codeOk_bind_inv_of_narrowFree hCodeOk hnf with
          | intro hrhsOk hkOk =>
            simp only [TypedBackward.codeParamsNodup, codeBigWordOk, Bool.and_eq_true, beq_iff_eq] at hcpNd hwordC
            obtain ⟨⟨hrAllow, hrepBind⟩, hkWord⟩ := hwordC
            have hNo32Bind : programUsesW32Any P cert = false →
                varBigRep cert plan fast fid x ≠ .base .w32 ∧
                (∀ w wop as, rhs = .prim (.word w wop) as → w ≠ .w32 ∧ wop.resultWidth w ≠ .w32) ∧
                codeUsesW32 P cert feat (cert.fn fid) k = false := by
              intro hno
              have h0 := (hNo32 hno).2.1
              simp only [codeUsesW32, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
              refine ⟨fun h32 => h0.1.1 (hrepBind.symm.trans (varBigRep_eq_base_inv_w h32)), ?_, h0.2⟩
              intro w wop as hrEq
              have h1 := h0.1.2
              rw [hrEq] at h1
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1
              exact h1
            have hTierX : varBigRep cert plan fast fid x = .base .w32 → lp.tier = .u32 ∨ lp.tier = .u64 := by
              intro h32
              cases hU : programUsesW32Any P cert with
              | true => exact hTierOfUses hU
              | false => exact False.elim ((hNo32Bind hU).1 h32)
            have hkSize : k.size < n := by rw [← hcsz]; simp [Code.size]
            unfold tCodeBigE at hcode
            obtain ⟨_, s1, hmr, hcode⟩ := bBind_inv hcode
            obtain ⟨_, _, hle1⟩ := markBigRep_stateLe hmr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)
            have hBindCore :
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
                  BJEnvRel P cert plan fast world oH0 oB0 d h fid jenv J loc0 →
                  OffsRel ρ loc0 offs →
                  BLoadedRel P cert plan fast h ρ vm loc0 ld0 →
                  EvalExprSplit world isUserOrJpName d loc0 (qualifyExprF F (letE (localName s2.base.nextLocal) re ke)) h r h' →
                  ∃ k' v', RelClockBound oB0 d k' ∧ Fir.eval P k' ρ J (.bind x rhs k) = .ok v' ∧
                    BTVR P cert plan fast h' retR v' r := by
              intro sPre loc0 ld0 re xOff? s2 s4 ke hrhs hk hs4Eq
                hlocVm0 hlocJ0 hlocOffs0 hlocLoaded0 henv0 hjenv0 hoffs0 hloaded0 evLet
              subst hs4Eq
              have hle2 := tRhsBigE_stateLe hrhs
              have hle4 := tCodeBigE_stateLe hk
              have hle3 : BStateLe s2 { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + 1 } } :=
                ⟨⟨Nat.le_succ _, le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
              have hdemS2 : DemandLe s2.base.demand lp.demand := (hle3.base.demand.trans hle4.base.demand).trans hdemLp
              have hflS2 : BFlagsLe s2 ps.stFinal := (hle3.flags.trans hle4.flags).trans hflLp
              have hPreLeS2 : sPre.base.nextLocal ≤ s2.base.nextLocal := hle2.base.nextLocal
              have hfreshVm : localName s2.base.nextLocal ∉ vm.map (fun p => p.2.1) := (hlocVm0.mono hPreLeS2).not_mem (le_refl _)
              have hfreshJ : localName s2.base.nextLocal ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) := (hlocJ0.mono hPreLeS2).not_mem (le_refl _)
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
              have hNo32K : programUsesW32Any P cert = false →
                  retR ≠ .base .w32 ∧ codeUsesW32 P cert feat (cert.fn fid) k = false ∧
                  (∀ p ∈ ((x, localName s2.base.nextLocal, cx.varRep fid x) :: vm), p.2.2 ≠ .base .w32) ∧
                  (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, pr ≠ .base .w32) := by
                intro hno
                refine ⟨(hNo32 hno).1, (hNo32Bind hno).2.2, ?_, (hNo32 hno).2.2.2⟩
                intro p hp
                rcases List.mem_cons.mp hp with rfl | htl
                · exact (hNo32Bind hno).1
                · exact (hNo32 hno).2.2.1 p htl
              obtain ⟨_, _, hoffR256, _⟩ := peepInv_tRhsBigE_w (noW32 := false) (fsh := cert.fn fid) hfok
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
              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                Aiur.Generic.Pattern.map] at evLet
              obtain ⟨w1, hm, evRhs, evK⟩ := evalExprSplit_let_bind_inv evLet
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
                      obtain ⟨eCo, s2b, hco, hret⟩ := bBind_inv hrhs
                      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                      obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv dummyEnc hrhsOk
                      obtain ⟨hgParamsOk, _⟩ := hchk.funs g gd hfun
                      have hgParamsEq : (cert.fn g).params = (gd.params.map Prod.fst).map (cert.fn g).var := paramsOk_eq_map_b hgParamsOk
                      obtain ⟨_, _, hgParamInfo, hgRepRet, _⟩ := bigWordCoreProgram_funInfo hbw hfun hsz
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
                      have hTierCo : (retBigRep cert plan fast g = .base .w32 ∨ varBigRep cert plan fast fid x = .base .w32) →
                          lp.tier = .u32 ∨ lp.tier = .u64 := by
                        intro hdisj
                        rcases hdisj with h1 | h2
                        · exact hTierOfUses (programUsesW32Any_of_fun hfun hsz (Or.inl (hgRepRet.symm.trans (retBigRep_eq_base_inv_w h1))))
                        · exact hTierX h2
                      have hTierArgs : ∀ (a : Arg) (pr : BigRep), pr ∈ paramBigReps cert plan fast g gd →
                          ((∃ y ny, a = .var y ∧ vm.lookup y = some (ny, .base .w32)) ∨ pr = .base .w32) →
                          lp.tier = .u32 ∨ lp.tier = .u64 := by
                        intro a pr hpr hdisj
                        rcases hdisj with ⟨y, ny, _, hlu⟩ | hpr32
                        · exact hTierVm ⟨(y, ny, .base .w32), mem_of_lookup_eq_some_w hlu, rfl⟩
                        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpr
                          exact hTierOfUses (programUsesW32Any_of_fun hfun hsz
                            (Or.inr (Or.inl ⟨q, hq, (hgParamInfo q hq).symm.trans (varBigRep_eq_base_inv_w hpr32)⟩)))
                      obtain ⟨v1, ⟨vs, hvs, k1, hk1, hcall1, hv1Ok⟩, hbtvr1, ext12⟩ :=
                        eval_coerceBigE_word_split fc ww ps hbw hwf hTierCo hco hdemS2 hflS2 evRhs
                          (Q := fun v => ∃ vs, Fir.evalArgs ρ as = some vs ∧
                            ∃ k1, RelClockBound oB0 d k1 ∧ Fir.evalCall P k1 g vs = .ok v ∧
                              ValOk cert dummyEnc ((cert.fn fid).var x) v)
                          (fun w0 hm0 extHm0Hm evCall => by
                            simp only [callE, qualifyExprF, qualifyExpr, Lower.qualifyName_funName,
                              Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evCall
                            obtain ⟨d', ws, hm1, hd', hargsEv, hcal⟩ :=
                              evalExprSplit_callUser_inv (isUser := isUserOrJpName)
                                (by simpa [instanceName, Instance.symbol] using isUserOrJpName_funName g) evCall
                            obtain ⟨_, hargsN⟩ := hargsEv.toEvalArgsN
                            obtain ⟨vs, hvs, hbtvrs, ext1⟩ :=
                              eval_tArgBigEs_word_mem fc ww ps hbw hwf hTierArgs hrsLen hmap
                                (hleCo.base.demand.trans hdemS2) (hleCo.flags.trans hflS2) henv0 hargsN hrsTarget
                            have hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs :=
                              valsOk_of_evalArgs_w hEnvOk hArgsOk hvs
                            obtain ⟨k1, v1, hk1, hcall1, hbtvr1⟩ :=
                              hFunSound d' hd' g gd hfun hsz vs ws hm1 w0 hm0 hbtvrs hvsOk hcal
                                (hBelow.of_extends (extHm0Hm.trans evK.heap_extends))
                            have hv1Ok := hRetImp v1 (evalCall_valOk_w hchk hsz hvsOk hcall1)
                            exact ⟨v1, ⟨vs, hvs, k1, hk1.mono_bound hd', hcall1, hv1Ok⟩, hbtvr1,
                              ext1.trans hcal.heap_extends⟩)
                          (fun _ ⟨_, _, _, _, _, hvOk⟩ => BCoerceTargetOkWord.of_valOk_var hvOk hrepBind)
                      have henv' := (henv0.extend ext12).cons_fresh (x := x) hfreshVm hbtvr1
                      have hjenv' := (hjenv0.extend ext12).cons_unused (wx := w1) hfreshJ
                      have hnz' := hnz.filter_ne x v1
                      have hoffs' := hoffs0.update (x := x) (nx := localName s2b.base.nextLocal) (v := v1)
                        (w1 := w1) (xOff? := none) hfreshOffs (fun _ _ h0 => by cases h0)
                      have hloaded' := (hloaded0.extend ext12).filter_bind (x := x) (nx := localName s2b.base.nextLocal)
                        (rx := cx.varRep fid x) (v := v1) (w1 := w1) hfreshLoaded
                      have hlocOffs' := AllLocalLt_offs_update_w (m := s2b.base.nextLocal + 1) hlocVm0 hlocOffs0
                        (x := x) (xOff? := none) (fun _ _ h0 => by cases h0) (by omega)
                      have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk hv1Ok
                      obtain ⟨k2, v2, hk2, heval2, hbtvr2⟩ :=
                        ihS k.size hkSize k rfl fid retR _ jenv _ _ _ _ s4 ke
                          (ρ.insert x v1) J ((localName s2b.base.nextLocal, w1) :: loc0) hm r h'
                          hretEq hrepRet hkOk (codeNarrowFree_bind hnf) hcpNd hkWord hNo32K hvmRep' hvmValid' hk hdemLp hflLp
                          hlocVm' hlocJ' hlocOffs' hlocLoaded' hoffs256' hjNm hLifted hEnvOk'
                          henv' hjenv' hnz' hoffs' hloaded' evK hBelow
                      refine ⟨max k1 k2, v2, hk1.max hk2, ?_, hbtvr2⟩
                      rw [Fir.eval_bindCall, hvs]
                      simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                      rw [FirFacts.evalCall_mono P hcall1 (Nat.le_max_left k1 k2)]
                      simp only [Sem.Result.bind_ok]
                      exact FirFacts.eval_mono P heval2 (Nat.le_max_right k1 k2)
                    · simp only [har, Bool.false_eq_true, ↓reduceIte] at hrhs
                      obtain ⟨_, _, h1, _⟩ := bBind_inv hrhs; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
                  · simp only [hsz, ↓reduceIte] at hrhs
                    obtain ⟨_, _, h1, _⟩ := bBind_inv hrhs; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
              · have hnotCall : ∀ g as, rhs ≠ .call g as := fun g as heq => hcall ⟨g, as, heq⟩
                obtain ⟨_, evRhsN⟩ := evRhs.toEvalExprN
                obtain ⟨v1, hEvalRhs, hv1Ok, hbtvr1, ext1, hxOff⟩ :=
                  eval_tRhsBigE_word_noncall fc ww ps hbw hwf hrAllow hrhsOk hEnvOk hvmRep
                    hlocVm0 hrepBind
                    (fun hno => ⟨(hNo32Bind hno).1, (hNo32Bind hno).2.1, (hNo32 hno).2.2.1⟩)
                    hrhs hdemS2 hflS2 henv0 hnz hoffs0 hloaded0 hnotCall evRhsN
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
                have hloaded' := (hloaded0.extend ext1).filter_bind (x := x) (nx := localName s2.base.nextLocal)
                  (rx := cx.varRep fid x) (v := v1) (w1 := w1) hfreshLoaded
                have hlocOffs' := AllLocalLt_offs_update_w (m := s2.base.nextLocal + 1) hlocVm0 hlocOffs0
                  (x := x) (xOff? := xOff?) (fun baseNm d0 ho => (hxOff baseNm d0 ho).1) (by omega)
                have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk hv1Ok
                cases xOff? <;>
                  (obtain ⟨k2, v2, hk2, heval2, hbtvr2⟩ :=
                    ihS k.size hkSize k rfl fid retR _ jenv _ _ _ _ s4 ke
                      (ρ.insert x v1) J ((localName s2.base.nextLocal, w1) :: loc0) hm r h'
                      hretEq hrepRet hkOk (codeNarrowFree_bind hnf) hcpNd hkWord hNo32K hvmRep' hvmValid' hk hdemLp hflLp
                      hlocVm' hlocJ' hlocOffs' hlocLoaded' hoffs256' hjNm hLifted hEnvOk'
                      henv' hjenv' hnz' hoffs' hloaded' evK hBelow;
                   refine ⟨k2, v2, hk2, ?_, hbtvr2⟩;
                   rw [Fir.eval_bindRhs P k2 ρ J x rhs k hnotCall, hEvalRhs];
                   exact heval2)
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
              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                Aiur.Generic.Pattern.map] at ev
              obtain ⟨wNode, hm0, evLoad, evInner⟩ := evalExprSplit_let_bind_inv ev
              obtain ⟨hlookZ, hptrZ⟩ := BigNatProof.preloadBigProj?_some hpre
              obtain ⟨rfl, vz, hρz, hnodeZ⟩ := evalExprSplit_load_ptr_data_w hlookZ hptrZ henv
                (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad)
              have hle1Nl : st.base.nextLocal ≤ s1.base.nextLocal := hle1.base.nextLocal
              have hle1Succ : st.base.nextLocal ≤ s1.base.nextLocal + 1 := Nat.le_trans hle1Nl (Nat.le_succ _)
              have hfreshVm0 : localName s1.base.nextLocal ∉ vm.map (fun p => p.2.1) := (hlocVm.mono hle1Nl).not_mem (le_refl _)
              have hfreshJ0 : localName s1.base.nextLocal ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) := (hlocJ.mono hle1Nl).not_mem (le_refl _)
              have hfreshOffs0 : localName s1.base.nextLocal ∉ offs.map (fun p => p.2.1) := (hlocOffs.mono hle1Nl).not_mem (le_refl _)
              have hfreshLoaded0 : localName s1.base.nextLocal ∉ loaded.map (fun p => p.2.1) := (hlocLoaded.mono hle1Nl).not_mem (le_refl _)
              exact hBindCore { s1 with base := { s1.base with nextLocal := s1.base.nextLocal + 1 } }
                ((localName s1.base.nextLocal, wNode) :: locals)
                ((z, (localName s1.base.nextLocal, dZ)) :: loaded.filter (·.1 != z))
                re xOff? s2 s4 ke hrhs hk rfl
                (hlocVm.mono hle1Succ) (hlocJ.mono hle1Succ) (hlocOffs.mono hle1Succ)
                (AllLocalLt_loaded_insert_w hlocLoaded (Nat.lt_succ_self _) hle1Succ)
                (henv.cons_unused hfreshVm0) (hjenv.cons_unused hfreshJ0)
                (hoffs.cons_unused hfreshOffs0)
                (hloaded.insert hlookZ hptrZ hρz hnodeZ hfreshLoaded0)
                (by simpa only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                  Aiur.Generic.Pattern.map] using evInner)
            | none =>
              simp only [hpre] at hcode
              obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := bBind_inv hcode
              obtain ⟨nx, s3, hnx, hcode⟩ := bBind_inv hcode
              obtain ⟨ke, s4, hk, hret⟩ := bBind_inv hcode
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
              obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe hnx (fun _ => rfl)
              exact hBindCore s1 locals loaded re xOff? s2 s4 ke hrhs hk rfl
                (hlocVm.mono hle1.base.nextLocal) (hlocJ.mono hle1.base.nextLocal)
                (hlocOffs.mono hle1.base.nextLocal) (hlocLoaded.mono hle1.base.nextLocal)
                henv hjenv hoffs hloaded ev
        | jp j psVars isRec body k =>
          cases hCodeOk with
          | jp hpsOk hbodyOk hkOk =>
            simp only [TypedBackward.codeParamsNodup, codeBigWordOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcpNd hwordC
            obtain ⟨⟨hpsRep, hbodyWord⟩, hkWord⟩ := hwordC
            have hpsNodup : psVars.Nodup := (Lower.allDistinct_iff_nodup psVars).mp hcpNd.1.1
            have hNo32Jp : programUsesW32Any P cert = false →
                (∀ p ∈ psVars, repOf P cert feat ((cert.fn fid).var p) ≠ .w32) ∧
                codeUsesW32 P cert feat (cert.fn fid) body = false ∧
                codeUsesW32 P cert feat (cert.fn fid) k = false := by
              intro hno
              have h0 := (hNo32 hno).2.1
              simp only [codeUsesW32, Bool.or_eq_false_iff, List.any_eq_false] at h0
              exact ⟨fun p hp heq => h0.1.1 p hp (beq_iff_eq.mpr heq), h0.1.2, h0.2⟩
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
            obtain ⟨_, s7, hemit, hk⟩ := bBind_inv hcode
            have hle2 := (forIn_markBigRep_stateLe Prod.snd _ h2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)).2.2
            have hle3 := (forIn_markBigRep_stateLe id _ h3 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)).2.2
            obtain ⟨_, _, hle4⟩ := markBigRep_stateLe h4 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
              (fun r' _ h1 h2 h3 => by cases r' with | bigNat => exact absurd rfl h1 | base rb => cases rb with | obj => exact absurd rfl h2 | w64 => exact absurd rfl h3 | _ => rfl)
            obtain ⟨hpnsEq, hs5Eq⟩ := bFreshLocals_inv_w h5 (fun _ => rfl) (fun _ _ => rfl)
            subst hpnsEq; subst hs5Eq
            have hUidEq : uid = st.base.nextJp := hle1.1
            subst hUidEq
            have hlePre : BStateLe st s4 := ((hle1.2.2.trans hle2).trans hle3).trans hle4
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
                (∀ vm' jenv' ps' j' isRec' body' fc',
                  ((fCap vm' jenv' ps' j' isRec' body' fc').map Prod.fst).Nodup ∧
                  ∀ p ∈ fCap vm' jenv' ps' j' isRec' body' fc',
                    p ∈ (vm'.map fun q : Var × String × BigRep => q.2) ++ jenv'.flatMap BJEntry.capVars) →
                (∀ vm' ps' nrs', fBV vm' ps' nrs' = bBindVmPub vm' ps' nrs') →
                (∀ g' s, fE g' s = .ok ((), { s with base := { s.base with lifted := s.base.lifted ++ [g'] } })) →
                ∃ kOut vOut, RelClockBound oB0 d kOut ∧ Fir.eval P kOut ρ J (.jp j psVars isRec body k) = .ok vOut ∧
                  BTVR P cert plan fast h' retR vOut r := by
              intro fCap fBV fE capVars jpName paramReps pns0 ji bodyVm bodyJenv bodyNz bodyOffs
                liftedFn hbody' hemit' hk' hCap hBV hEmit
              have hs7Eq : s7 = { s6 with base := { s6.base with lifted := s6.base.lifted ++ [liftedFn] } } := by
                rw [hEmit] at hemit'; exact (Prod.mk.inj (Except.ok.inj hemit')).2.symm
              subst hs7Eq
              have hbodyVmEq : bodyVm = bBindVmPub vm psVars (pns0.zip paramReps) := hBV _ _ _
              obtain ⟨hcapNodup, hcapMem⟩ := hCap vm jenv psVars j isRec body cx.base.sched.filterJpCaptures
              have hle6 := tCodeBigE_stateLe hbody'
              have hle8 := tCodeBigE_stateLe hk'
              have hdem6 : DemandLe s6.base.demand lp.demand := hle8.base.demand.trans hdemLp
              have hfl6 : BFlagsLe s6 ps.stFinal := (BFlagsLe.withBase s6 _).trans (hle8.flags.trans hflLp)
              have hlocCap : AllLocalLt st.base.nextLocal (capVars.map Prod.fst) := by
                intro s hs
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
                rcases List.mem_append.mp (hcapMem p hp) with h1' | h2'
                · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp h1'
                  exact hlocVm _ (List.mem_map.mpr ⟨q, hq, congrArg Prod.fst hqEq⟩)
                · obtain ⟨je, hje, hpe⟩ := List.mem_flatMap.mp h2'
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
                  FnPeepInv (!programUsesW32Any P cert) (g.params.map Prod.fst) g.body ∧
                  WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
                    (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
                fun g hg => hLifted g (hle8.base.lifted g (List.mem_append_left _ hg))
              have hwfJpRaw := hLifted liftedFn (hle8.base.lifted liftedFn (List.mem_append_right _ List.mem_cons_self))
              have hliftedParams : liftedFn.params.map Prod.fst = capVars.map Prod.fst ++ pns0 := by
                simp only [liftedFn, List.map_append, List.map_map]
                congr 1
                have hlenZip : pns0.length = paramReps.length := by simp [pns0, paramReps]
                change (pns0.zip paramReps).map Prod.fst = pns0
                exact List.map_fst_zip (Nat.le_of_eq hlenZip)
              have hJpPeep : FnPeepInv (!programUsesW32Any P cert) (capVars.map Prod.fst ++ pns0) bodyExpr := by
                simpa [liftedFn, hliftedParams] using hwfJpRaw.1
              have hwfJp : WorldHasFn world (qualified jpName) (capVars.map Prod.fst ++ pns0)
                  (qualifyExprF F (Peephole.rewriteExpr bodyExpr)) := by
                simpa [liftedFn, hliftedParams] using hwfJpRaw.2
              have hbodyVmRep : ∀ y ny ry, bodyVm.lookup y = some (ny, ry) →
                  ry = varBigRep cert plan fast fid y ∧
                  fast.repOf ((cert.fn fid).var y) = repOf P cert feat ((cert.fn fid).var y) := by
                rw [hbodyVmEq]
                exact bBindVmPub_lookup_rep_w hpnsLen hvmRep hpsRep
              have hbodyVmValid : ∀ p ∈ bodyVm, ∀ d0, p.2.2 = .base (.data d0) → validData P cert d0 = true := by
                rw [hbodyVmEq]
                intro p hp d0 hd0
                rcases bBindVmPub_mem_w hp with h1' | ⟨_, ⟨nm, pr⟩, hnr, rfl⟩
                · exact hvmValid p h1' d0 hd0
                · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip (List.of_mem_zip hnr).2).2
                  rw [← hqEq] at hd0
                  exact (repOf_eq_data_inv_w ((hpsRep q hq).symm.trans (varBigRep_eq_base_inv_w hd0))).2
              have hNo32ParamReps : programUsesW32Any P cert = false → ∀ pr ∈ paramReps, pr ≠ .base .w32 := by
                intro hno pr hpr h32
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpr
                exact (hNo32Jp hno).1 q hq ((hpsRep q hq).symm.trans (varBigRep_eq_base_inv_w h32))
              have hNo32JCons : programUsesW32Any P cert = false →
                  ∀ ji' ∈ (ji :: jenv), ∀ pr ∈ ji'.paramReps, pr ≠ .base .w32 := by
                intro hno ji' hji'
                rcases List.mem_cons.mp hji' with rfl | htl
                · exact hNo32ParamReps hno
                · exact (hNo32 hno).2.2.2 ji' htl
              have hNo32Body : programUsesW32Any P cert = false →
                  retR ≠ .base .w32 ∧ codeUsesW32 P cert feat (cert.fn fid) body = false ∧
                  (∀ p ∈ bodyVm, p.2.2 ≠ .base .w32) ∧
                  (∀ ji' ∈ bodyJenv, ∀ pr ∈ ji'.paramReps, pr ≠ .base .w32) := by
                intro hno
                refine ⟨(hNo32 hno).1, (hNo32Jp hno).2.1, ?_, ?_⟩
                · rw [hbodyVmEq]
                  intro p hp
                  rcases bBindVmPub_mem_w hp with h1' | ⟨_, ⟨nm, pr⟩, hnr, rfl⟩
                  · exact (hNo32 hno).2.2.1 p h1'
                  · exact hNo32ParamReps hno pr (List.of_mem_zip (List.of_mem_zip hnr).2).2
                · dsimp only [bodyJenv]
                  cases isRec
                  · exact (hNo32 hno).2.2.2
                  · exact hNo32JCons hno
              have hNo32K : programUsesW32Any P cert = false →
                  retR ≠ .base .w32 ∧ codeUsesW32 P cert feat (cert.fn fid) k = false ∧
                  (∀ p ∈ vm, p.2.2 ≠ .base .w32) ∧
                  (∀ ji' ∈ (ji :: jenv), ∀ pr ∈ ji'.paramReps, pr ≠ .base .w32) :=
                fun hno => ⟨(hNo32 hno).1, (hNo32Jp hno).2.2, (hNo32 hno).2.2.1, hNo32JCons hno⟩
              have hjNmCons : ∀ ji' ∈ (ji :: jenv),
                  Peephole.takesU32Args ji'.fnName = false ∧ isUserOrJpName (qualified ji'.fnName) = true := by
                intro ji' hji'; rcases List.mem_cons.mp hji' with rfl | htl
                · exact ⟨(takesU32Args_of_head_w (jpFunName_head_w fid st.base.nextJp) (by decide) (by decide) (by decide)).1,
                    isUserOrJpName_jpFunName fid st.base.nextJp⟩
                · exact hjNm ji' htl
              have hjNmBody : ∀ ji' ∈ bodyJenv,
                  Peephole.takesU32Args ji'.fnName = false ∧ isUserOrJpName (qualified ji'.fnName) = true := by
                dsimp only [bodyJenv]; cases isRec
                · exact hjNm
                · exact hjNmCons
              have hlePreNl : st.base.nextLocal ≤ s4.base.nextLocal := hlePre.base.nextLocal
              have hlocVmBody : AllLocalLt (s4.base.nextLocal + psVars.length) (bodyVm.map fun p => p.2.1) := by
                rw [hbodyVmEq]
                apply AllLocalLt_bBindVmPub_w hlocVm _ (by omega)
                intro s hs
                obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp hs
                exact hpnsLt _ (List.of_mem_zip hnr).1
              have hlocJBody : AllLocalLt (s4.base.nextLocal + psVars.length)
                  (bodyJenv.flatMap fun je => je.capVars.map Prod.fst) := by
                dsimp only [bodyJenv]
                cases isRec
                · exact hlocJ.mono (by omega)
                · intro s hs
                  rcases List.mem_append.mp hs with h1' | h2'
                  · exact hlocCap.mono (by omega) s h1'
                  · exact hlocJ.mono (by omega) s h2'
              have hlocOffsBody : AllLocalLt (s4.base.nextLocal + psVars.length) (bodyOffs.map fun p => p.2.1) :=
                AllLocalLt_initBigOffs_w hpnsLt
              have hoffs256Body : ∀ p ∈ bodyOffs, p.2.2 ≤ 256 := by
                intro p hp
                obtain ⟨⟨q, nm, rp⟩, _, hfm⟩ := List.mem_filterMap.mp hp
                cases rp with
                | bigNat => simp at hfm
                | base rb => cases rb <;> simp at hfm; subst hfm; exact Nat.zero_le _
              set je : Fir.JEntry := { id := j, charged := false, env := ρ, params := psVars, body := body, isRec := isRec }
              have jiSound : ∀ m < d, ∀ h1, Heap.Extends h h1 →
                  ∀ capWs vs ws r1 h2,
                    Backward.EvalCapArgs locals (ji.capVars.map Prod.fst) capWs →
                    BTVRs P cert plan fast h1 ji.paramReps vs ws →
                    ValsOk cert dummyEnc ((cert.fn fid).join j) vs →
                    EvalFnN world m (qualified ji.fnName) (capWs ++ ws) h1 r1 h2 →
                    HeapBelow oH0 h2 →
                    ∃ k' v', RelClockBound oB0 m k' ∧
                      Fir.eval P k' (Fir.bindAll ρ psVars vs) (je.after J) body = .ok v' ∧
                      BTVR P cert plan fast h2 (retBigRep cert plan fast fid) v' r1 := by
                intro m
                induction m using Nat.strongRecOn with
                | _ m ihM =>
                  intro hmLt h1 ext1 capWs vs ws r1 h2 hcapDef hbtvrs hvsOk evJp hBelow2
                  have hcapLen : capWs.length = (capVars.map Prod.fst).length := hcapDef.length_eq
                  have hzipEq : (capVars.map Prod.fst ++ pns0).zip (capWs ++ ws) =
                      (capVars.map Prod.fst).zip capWs ++ pns0.zip ws :=
                    List.zip_append (by omega)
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
                  have hjenvBase : BJEnvRel P cert plan fast world oH0 oB0 m h1 fid jenv J
                      ((capVars.map Prod.fst).zip capWs ++ pns0.zip ws) :=
                    (((hjenv.extend ext1).mono_depth (Nat.le_of_lt hmLt)).of_capZip hcapNodup hcapDef).append_right
                      hdisjJExtra
                  have hjenvBody : BJEnvRel P cert plan fast world oH0 oB0 m h1 fid bodyJenv (je.after J)
                      ((capVars.map Prod.fst).zip capWs ++ pns0.zip ws) := by
                    dsimp only [bodyJenv]
                    cases hrec : isRec with
                    | false => simpa [je, Fir.JEntry.after, hrec] using hjenvBase
                    | true =>
                      simp only [je, Fir.JEntry.after, hrec, ↓reduceIte]
                      have hcaRec : TypedBackward.CapAgree (ji.capVars.map Prod.fst) locals
                          ((capVars.map Prod.fst).zip capWs ++ pns0.zip ws) :=
                        ((TypedBackward.CapAgree.refl (capVars.map Prod.fst) locals).of_capZip hcapNodup hcapDef).append_right
                          (fun p hp => hpnsNotInCap p.1 (List.of_mem_zip hp).1)
                      refine .cons rfl (Lower.qualifyName_jpFunName fid st.base.nextJp) hpsOk
                        hpsRep rfl hretEq hcaRec ?_ hjenvBase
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
                  have evBody : EvalExprSplit world isUserOrJpName m
                      ((capVars.map Prod.fst).zip capWs ++ pns0.zip ws) (qualifyExprF F bodyExpr) h1 r1 h2 := by
                    rw [← hzipEq]
                    by_cases hUses : programUsesW32Any P cert = true
                    · obtain ⟨dU32, C⟩ := hPeep hUses
                      exact (evalFnN_rewritten_split_inv C hwfJp hJpPeep.simple hJpPeep.lits
                        hJpPeep.noShadow hJpPeep.noPoly hJpPeep.argsClean
                        (fun _ => by
                          rw [hzipEq]
                          exact hSafeD m hmLt hUses fid retR bodyVm bodyJenv bodyNz bodyOffs [] body _ s6 bodyExpr
                            (Fir.bindAll ρ psVars vs) ((capVars.map Prod.fst).zip capWs ++ pns0.zip ws) h1
                            hretEq hrepRet hbodyOk (codeNarrowFree_jp hnf).1 hcpNd.1.2 hbodyWord hbodyVmRep hbodyVmValid hbody' hdem6 hfl6
                            hlocVmBody hlocJBody hlocOffsBody hlocLoadedBody hoffs256Body hjNmBody
                            hEnvOkBody henvBody hnzBody hoffsBody .nil) evJp).2
                    · have hno : programUsesW32Any P cert = false := Bool.eq_false_iff.mpr hUses
                      have hClean : isCleanNoU32 bodyExpr = true := hJpPeep.clean (by simp [hno])
                      obtain ⟨_, evBodyN⟩ := evalFnN_rewritten_clean_inv hwfJp hClean evJp
                      have hplain : isPlainExpr (qualifyExprF F bodyExpr) = true := by
                        rw [isPlainExpr_qualifyExprF]
                        exact Peephole.isPlainExpr_of_isSimpleExpr hJpPeep.simple
                      exact EvalExprSplit.ofEvalExprN (isUser := isUserOrJpName) hplain evBodyN
                  obtain ⟨k', v', hk', hevB, hbtvrB⟩ := hCodeD m hmLt fid retR bodyVm bodyJenv bodyNz bodyOffs []
                    body _ s6 bodyExpr (Fir.bindAll ρ psVars vs) (je.after J)
                    ((capVars.map Prod.fst).zip capWs ++ pns0.zip ws) h1 r1 h2
                    hretEq hrepRet hbodyOk (codeNarrowFree_jp hnf).1 hcpNd.1.2 hbodyWord hNo32Body hbodyVmRep hbodyVmValid
                    hbody' hdem6 hfl6 hlocVmBody hlocJBody hlocOffsBody hlocLoadedBody hoffs256Body hjNmBody
                    hwfLiftedBody hEnvOkBody henvBody hjenvBody hnzBody hoffsBody .nil evBody hBelow2
                  exact ⟨k', v', hk', hevB, hretEq ▸ hbtvrB⟩
              have hst6Ge : st.base.nextLocal ≤ s6.base.nextLocal :=
                Nat.le_trans (Nat.le_trans hlePre.base.nextLocal (Nat.le_add_right _ _)) hle6.base.nextLocal
              have hlocVmK : AllLocalLt s6.base.nextLocal (vm.map fun p => p.2.1) := hlocVm.mono hst6Ge
              have hlocJK : AllLocalLt s6.base.nextLocal ((ji :: jenv).flatMap fun je => je.capVars.map Prod.fst) := by
                intro s hs
                simp only [List.flatMap_cons, List.mem_append] at hs
                rcases hs with h1' | h2'
                · exact hlocCap.mono hst6Ge s h1'
                · exact hlocJ.mono hst6Ge s h2'
              have hlocOffsK : AllLocalLt s6.base.nextLocal (offs.map fun p => p.2.1) := hlocOffs.mono hst6Ge
              have hlocLoadedK : AllLocalLt s6.base.nextLocal (loaded.map fun p => p.2.1) := hlocLoaded.mono hst6Ge
              have hjenvK : BJEnvRel P cert plan fast world oH0 oB0 d h fid (ji :: jenv) (je :: J) locals :=
                .cons rfl (Lower.qualifyName_jpFunName fid st.base.nextJp) hpsOk
                  hpsRep rfl hretEq (TypedBackward.CapAgree.refl _ locals) jiSound hjenv
              have hkSize : k.size < n := by rw [← hcsz]; simp [Code.size]
              obtain ⟨kOut, vOut, hkOut, hevalK, hbtvrOut⟩ := ihS k.size hkSize k rfl fid retR vm
                (ji :: jenv) nz offs loaded _ st' e ρ (je :: J) locals h r h'
                hretEq hrepRet hkOk (codeNarrowFree_jp hnf).2 hcpNd.2 hkWord hNo32K hvmRep hvmValid
                hk' hdemLp hflLp hlocVmK hlocJK hlocOffsK hlocLoadedK hoffs256 hjNmCons hLifted
                hEnvOk henv hjenvK hnz hoffs hloaded ev hBelow
              exact ⟨kOut, vOut, hkOut, by rw [Fir.eval_jp]; exact hevalK, hbtvrOut⟩
            refine hCapSpec hbody hemit hk ?_ ?_ (fun _ _ => rfl)
            · exact collectBigJpCaptures_sub_w _ fun _ _ _ _ _ _ _ => ⟨_, rfl⟩
            · exact bBindVm_poly_w _ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
        | jmp j as =>
          cases hCodeOk with
          | jmp hArgsOk =>
            unfold tCodeBigE at hcode
            cases hf : jenv.find? (·.id == j) with
            | none => simp only [hf] at hcode; exact False.elim (bLift_throw_false hcode (fun _ _ => rfl))
            | some ji =>
              simp only [hf] at hcode
              by_cases har : (as.length == ji.paramReps.length) = true
              · simp only [har, ↓reduceIte] at hcode
                obtain ⟨argEs, s1, hmap, hret⟩ := bBind_inv hcode
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                obtain ⟨je, Jrest, localsDef, hlookJ, hqual, hParamsOk, hParamsRep, hRepsEq, hCapAgree, hJSound⟩ :=
                  hjenv.find_lookup hf
                have hJoinEq : (cert.fn fid).join j = je.params.map (cert.fn fid).var :=
                  paramsOk_eq_map_b hParamsOk
                have hrsLen : as.length = ji.paramReps.length := beq_iff_eq.mp har
                have hjiMem : ji ∈ jenv := List.mem_of_find?_eq_some hf
                have hTierJpArgs : ∀ (a : Arg) (pr : BigRep), pr ∈ ji.paramReps →
                    ((∃ y ny, a = .var y ∧ vm.lookup y = some (ny, .base .w32)) ∨ pr = .base .w32) →
                    lp.tier = .u32 ∨ lp.tier = .u64 := by
                  intro a pr hpr hdisj
                  rcases hdisj with ⟨y, ny, _, hlu⟩ | hpr32
                  · exact hTierVm ⟨(y, ny, .base .w32), mem_of_lookup_eq_some_w hlu, rfl⟩
                  · cases hU : programUsesW32Any P cert with
                    | true => exact hTierOfUses hU
                    | false => exact False.elim ((hNo32 hU).2.2.2 ji hjiMem pr hpr hpr32)
                have hrsTarget : ∀ (idx : Nat) (a : Arg) (pr : BigRep) (v : Fir.Val),
                    as[idx]? = some a → ji.paramReps[idx]? = some pr → a.eval ρ = some v →
                    BCoerceTargetOkWord P cert feat pr v := by
                  intro idx a pr v haGet hprGet hav
                  rw [hRepsEq, List.getElem?_map] at hprGet
                  cases hpGet : je.params[idx]? with
                  | none => simp [hpGet] at hprGet
                  | some p =>
                    rw [hpGet, Option.map_some, Option.some.injEq] at hprGet; subst hprGet
                    have hvOk : ValOk cert dummyEnc ((cert.fn fid).var p) v := by
                      have h1 := argsOk_getElem?_w hArgsOk haGet (by rw [hJoinEq, List.getElem?_map, hpGet]; rfl)
                      exact Fir.Proof.Shape.argSound hEnvOk h1 hav
                    exact BCoerceTargetOkWord.of_valOk_var hvOk (hParamsRep p (List.mem_of_getElem? hpGet))
                have husrJp : isUserOrJpName (qualified ji.fnName) = true := (hjNm ji hjiMem).2
                simp only [callE, qualifyExprF, qualifyExpr, hqual, Option.map_some,
                  Aiur.Generic.Expr.map, List.map_append, List.map_map] at ev
                obtain ⟨d', allWs, hm, hd', hargsEv, hcal⟩ :=
                  evalExprSplit_callUser_inv (isUser := isUserOrJpName)
                    (by simpa [instanceName, Instance.symbol] using husrJp) ev
                obtain ⟨capWs, argWs, hm1, rfl, hcapEv, hargEv⟩ := evalArgsSplit_append_inv hargsEv
                have hcapEv' : EvalArgsSplit world isUserOrJpName d locals
                    ((ji.capVars.map Prod.fst).map fun nm => qualifyExprF F (vE nm)) h capWs hm1 := by
                  simpa [qualifyExprF, List.map_map, Function.comp_def] using hcapEv
                obtain ⟨hcapLoc, hm1Eq⟩ := eval_capNames_split hcapEv'
                rw [hm1Eq] at hargEv
                have hcapDef := TypedBackward.evalCapArgs_of_capAgree hCapAgree hcapLoc
                obtain ⟨_, hargN⟩ := hargEv.toEvalArgsN
                obtain ⟨vs, hvs, hbtvrs, ext1⟩ :=
                  eval_tArgBigEs_word_mem fc ww ps hbw hwf hTierJpArgs hrsLen hmap hdemLp hflLp henv hargN hrsTarget
                have hvsOk : ValsOk cert dummyEnc ((cert.fn fid).join j) vs :=
                  valsOk_of_evalArgs_w hEnvOk hArgsOk hvs
                have hvslen : vs.length = je.params.length := by
                  have h1 := hbtvrs.length_eq
                  rw [hRepsEq, List.length_map] at h1; omega
                obtain ⟨k1, v1, hk1, heval1, hbtvr1⟩ :=
                  hJSound d' hd' hm ext1 capWs vs argWs r h' hcapDef hbtvrs hvsOk hcal hBelow
                refine ⟨k1 + 1, v1, hk1.succ_of_lt hd', ?_, hretEq ▸ hbtvr1⟩
                rw [Fir.eval_jmp, hlookJ, hvs]
                simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.jumpTo, hvslen, ↓reduceIte]
                cases je.charged
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact FirFacts.eval_mono P heval1 (Nat.le_succ k1)
                · simp [Sem.later, heval1]
              · simp only [har, Bool.false_eq_true, ↓reduceIte] at hcode
                obtain ⟨_, _, h1, _⟩ := bBind_inv hcode; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
        | case x alts dOpt =>
          cases hCodeOk with
          | case hAltsOk hOptOk =>
            simp only [TypedBackward.codeParamsNodup, codeBigWordOk, Bool.and_eq_true] at hcpNd hwordC
            have hNo32Case : programUsesW32Any P cert = false →
                altsUsesW32 P cert feat (cert.fn fid) alts = false ∧
                optUsesW32 P cert feat (cert.fn fid) dOpt = false := by
              intro hno
              have h0 := (hNo32 hno).2.1
              simp only [codeUsesW32, Bool.or_eq_false_iff] at h0; exact h0
            unfold tCodeBigE at hcode
            cases hlook : vm.lookup x with
            | none => simp only [hlook] at hcode; exact False.elim (bLift_throw_false hcode (fun _ _ => rfl))
            | some nr =>
              rcases nr with ⟨nx, rx⟩; simp only [hlook] at hcode
              have hTierRx : rx = .base .w32 → lp.tier = .u32 ∨ lp.tier = .u64 := fun h32 =>
                hTierVm ⟨(x, nx, rx), mem_of_lookup_eq_some_w hlook, h32⟩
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
                    BJEnvRel P cert plan fast world oH0 oB0 d h fid jenv J loc0 →
                    OffsRel ρ loc0 offs →
                    BLoadedRel P cert plan fast h ρ vm loc0 ld0 →
                    EvalExprSplit world isUserOrJpName d loc0 (qualifyExprF F ce) h r h' →
                    ∃ k' v', RelClockBound oB0 d k' ∧ Fir.eval P k' ρ J (.case x alts dOpt) = .ok v' ∧
                      BTVR P cert plan fast h' retR v' r := by
                intro scrutNm ld0 s0 s1 s2 altEs dE ce loc0 wx vx
                  halts hdOpt hcase hρx hlocx hbtvrX
                  hlocVm0 hlocJ0 hlocOffs0 hlocLoaded0 henv0 hjenv0 hoffs0 hloaded0 evCase
                have hleAlts := tAltsBigE_stateLe halts
                have hleOpt := tOptBigE_stateLe hdOpt
                have hleCase := (tCaseBigE_spec hcase).1
                obtain ⟨ck, fs, be, loc', hasCtor, hbranch, evBe, hlocRel⟩ :=
                  eval_tCaseBigE_word fc ww ps hbw hTierRx hcase hdemLp hlocx hbtvrX evCase
                have hdemS2 : DemandLe s2.base.demand lp.demand := hleCase.base.demand.trans hdemLp
                have hdemS1 : DemandLe s1.base.demand lp.demand := hleOpt.base.demand.trans hdemS2
                have hflS2 : BFlagsLe s2 ps.stFinal := hleCase.flags.trans hflLp
                have hflS1 : BFlagsLe s1 ps.stFinal := hleOpt.flags.trans hflS2
                have hlifS2 : ∀ g ∈ s2.base.lifted,
                    FnPeepInv (!programUsesW32Any P cert) (g.params.map Prod.fst) g.body ∧
                    WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
                      (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
                  fun g hg => hLifted g (hleCase.base.lifted ▸ hg)
                have hlifS1 : ∀ g ∈ s1.base.lifted,
                    FnPeepInv (!programUsesW32Any P cert) (g.params.map Prod.fst) g.body ∧
                    WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
                      (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
                  fun g hg => hlifS2 g (hleOpt.base.lifted g hg)
                have hLocPres :
                    BEnvRel P cert plan fast h vm ρ loc' ∧
                    BJEnvRel P cert plan fast world oH0 oB0 d h fid jenv J loc' ∧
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
                obtain ⟨hSome, hNone, _⟩ := tAltsBigE_find_sound_word (k := ck) halts
                rcases hbranch with hfindSome | ⟨hfindNone, hdEq⟩
                · obtain ⟨b, stA, stB, hbSz, hbCode, hleA, hlifB, hdemB, hflB, hbOk, hbNf, hbNd, hbWord, hbU32, hevAlts⟩ :=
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
                            simp [natPinsDistinct, hkz, hks] at hnp
                        | succ m0 => exact ⟨m0 + 1, rfl, Nat.succ_pos m0⟩
                      obtain ⟨n0, rfl, hn0Pos⟩ := hpos
                      split
                      · exact hnz
                      · exact hnz.cons hρx hn0Pos
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hnz
                  have hNo32B : programUsesW32Any P cert = false →
                      retR ≠ .base .w32 ∧ codeUsesW32 P cert feat (cert.fn fid) b = false ∧
                      (∀ p ∈ vm, p.2.2 ≠ .base .w32) ∧ (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, pr ≠ .base .w32) :=
                    fun hno => ⟨(hNo32 hno).1, hbU32 (hNo32Case hno).1, (hNo32 hno).2.2.1, (hNo32 hno).2.2.2⟩
                  have hbLt : b.size < n := by rw [← hcsz]; simp only [Code.size]; omega
                  obtain ⟨k1, v1, hk1, hevalB, hbtvr1⟩ := ihS b.size hbLt b rfl fid retR vm jenv _ offs ld0
                    stA stB be ρ J loc' h r h'
                    hretEq hrepRet (hbOk hAltsOk) (hbNf (codeNarrowFree_case hnf).1) (hbNd hcpNd.1) (hbWord hwordC.1) hNo32B hvmRep hvmValid
                    hbCode (hdemB.trans hdemS1) (hflB.trans hflS1) (hlocVm0.mono hleA) (hlocJ0.mono hleA)
                    (hlocOffs0.mono hleA) (hlocLoaded0.mono hleA) hoffs256 hjNm (fun g hg => hlifS1 g (hlifB g hg))
                    hEnvOk henv' hjenv' hnzB hoffs' hloaded' evBe hBelow
                  refine ⟨k1, v1, hk1, ?_, hbtvr1⟩
                  rw [Fir.eval_case, hρx]
                  simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasCtor]
                  rw [hevAlts k1 ρ J dOpt]; exact hevalB
                · cases dOpt with
                  | none =>
                    obtain ⟨hdNone, _⟩ := tOptBigE_none_inv_w hdOpt
                    rw [hdNone] at hdEq; cases hdEq
                  | some dc =>
                    obtain ⟨de, hcodeD, hdSome⟩ := tOptBigE_some_inv_w hdOpt
                    rw [hdSome, Option.some.injEq] at hdEq; subst hdEq
                    cases hOptOk with
                    | present hdcOk =>
                      have hNo32D : programUsesW32Any P cert = false →
                          retR ≠ .base .w32 ∧ codeUsesW32 P cert feat (cert.fn fid) dc = false ∧
                          (∀ p ∈ vm, p.2.2 ≠ .base .w32) ∧ (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, pr ≠ .base .w32) :=
                        fun hno => ⟨(hNo32 hno).1, (hNo32Case hno).2, (hNo32 hno).2.2.1, (hNo32 hno).2.2.2⟩
                      have hdcLt : dc.size < n := by rw [← hcsz]; simp only [Code.size, Code.optSize]; omega
                      obtain ⟨k1, v1, hk1, hevalD, hbtvr1⟩ := ihS dc.size hdcLt dc rfl fid retR vm jenv
                        nz offs ld0 s1 s2 de ρ J loc' h r h'
                        hretEq hrepRet hdcOk (codeNarrowFree_case hnf).2 hcpNd.2 hwordC.2 hNo32D hvmRep hvmValid hcodeD hdemS2 hflS2
                        (hlocVm0.mono hleAlts.base.nextLocal) (hlocJ0.mono hleAlts.base.nextLocal)
                        (hlocOffs0.mono hleAlts.base.nextLocal) (hlocLoaded0.mono hleAlts.base.nextLocal)
                        hoffs256 hjNm hlifS2 hEnvOk henv' hjenv' hnz hoffs' hloaded' evBe hBelow
                      refine ⟨k1, v1, hk1, ?_, hbtvr1⟩
                      rw [Fir.eval_case, hρx]
                      simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasCtor]
                      rw [hNone hfindNone k1 ρ J (some dc)]; exact hevalD
              cases rx with
              | bigNat =>
                obtain ⟨altEs, s1, halts, hcode⟩ := bBind_inv hcode
                obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_inv hcode
                obtain ⟨wx, hlocx⟩ := eval_tCaseBigE_scrut_loc_word hcase ev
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
                      obtain ⟨altEs, s1, halts, hcode⟩ := bBind_inv hcode
                      obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_inv hcode
                      obtain ⟨_, vxFir, nd0, _, _, hρx, hlocVx, hnd0⟩ :=
                        hloaded x vx did (lookupLoaded_eq_some hll)
                      exact hCaseCore vx loaded st s1 s2 altEs dE e locals nd0 vxFir
                        halts hdOpt hcase hρx hlocVx hnd0
                        hlocVm hlocJ hlocOffs hlocLoaded henv hjenv hoffs hloaded ev
                    | none =>
                      simp only [hll] at hcode
                      obtain ⟨vx, s0, hvx, hcode⟩ := bBind_inv hcode
                      obtain ⟨altEs, s1, halts, hcode⟩ := bBind_inv hcode
                      obtain ⟨dE, s2, hdOpt, hcode⟩ := bBind_inv hcode
                      obtain ⟨ce, s3, hcase, hret⟩ := bBind_inv hcode
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hret)
                      obtain ⟨rfl, rfl, _⟩ := bFreshLocal_stateLe hvx (fun _ => rfl)
                      simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                        Aiur.Generic.Pattern.map] at ev
                      obtain ⟨wNode, hm0, evLoad, evCase⟩ := evalExprSplit_let_bind_inv ev
                      obtain ⟨rfl, vxFir, hρx, hnd0⟩ := evalExprSplit_load_ptr_data_w hlook hptr henv
                        (by simpa only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad)
                      have hfreshVm0 : localName st.base.nextLocal ∉ vm.map (fun p => p.2.1) := hlocVm.not_mem (le_refl _)
                      have hfreshJ0 : localName st.base.nextLocal ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) := hlocJ.not_mem (le_refl _)
                      have hfreshOffs0 : localName st.base.nextLocal ∉ offs.map (fun p => p.2.1) := hlocOffs.not_mem (le_refl _)
                      have hfreshLoaded0 : localName st.base.nextLocal ∉ loaded.map (fun p => p.2.1) := hlocLoaded.not_mem (le_refl _)
                      exact hCaseCore (localName st.base.nextLocal)
                        ((x, (localName st.base.nextLocal, did)) :: loaded.filter (·.1 != x))
                        { st with base := { st.base with nextLocal := st.base.nextLocal + 1 } }
                        s1 s2 altEs dE ce ((localName st.base.nextLocal, wNode) :: locals) wNode vxFir
                        halts hdOpt hcase hρx (by simp) hnd0
                        (hlocVm.mono (Nat.le_succ _)) (hlocJ.mono (Nat.le_succ _))
                        (hlocOffs.mono (Nat.le_succ _))
                        (AllLocalLt_loaded_insert_w hlocLoaded (Nat.lt_succ_self _) (Nat.le_succ _))
                        (henv.cons_unused hfreshVm0) (hjenv.cons_unused hfreshJ0)
                        (hoffs.cons_unused hfreshOffs0)
                        (hloaded.insert hlook hptr hρx hnd0 hfreshLoaded0) evCase
                  · have hptrf : fast.isPtrData did = false := Bool.eq_false_iff.mpr hptr
                    simp only [cx, BigCx.isPtrData, hptrf, Bool.false_eq_true, ↓reduceIte] at hcode
                    obtain ⟨altEs, s1, halts, hcode⟩ := bBind_inv hcode
                    obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_inv hcode
                    obtain ⟨wx, hlocx⟩ := eval_tCaseBigE_scrut_loc_word hcase ev
                    obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx (.base (.data did)) wx hlook hlocx
                    exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
                      halts hdOpt hcase hρx hlocx (BTVR_data_noPtr_inv hptrf hbtvrX)
                      hlocVm hlocJ hlocOffs hlocLoaded henv hjenv hoffs hloaded ev
                | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
                  obtain ⟨altEs, s1, halts, hcode⟩ := bBind_inv hcode
                  obtain ⟨dE, s2, hdOpt, hcase⟩ := bBind_inv hcode
                  obtain ⟨wx, hlocx⟩ := eval_tCaseBigE_scrut_loc_word hcase ev
                  obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx _ wx hlook hlocx
                  exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
                    halts hdOpt hcase hρx hlocx hbtvrX
                    hlocVm hlocJ hlocOffs hlocLoaded henv hjenv hoffs hloaded ev
        | ret a =>
          cases hCodeOk with
          | ret hArgOk =>
            unfold tCodeBigE at hcode
            have hu32Ret : ((∃ x nx, a = .var x ∧ vm.lookup x = some (nx, .base .w32)) ∨ retR = .base .w32) →
                lp.tier = .u32 ∨ lp.tier = .u64 := by
              intro hdisj
              rcases hdisj with ⟨x, nx, _, hlu⟩ | h32
              · exact hTierVm ⟨(x, nx, .base .w32), mem_of_lookup_eq_some_w hlu, rfl⟩
              · exact hTierRet h32
            obtain ⟨v1, haEv, hbtvr1, _⟩ :=
              eval_tArgBigE_word_split fc ww ps hbw hwf hu32Ret hcode hdemLp hflLp henv ev
                (fun v hv => hretEq ▸ BCoerceTargetOkWord.of_valOk_ret (Fir.Proof.Shape.argSound hEnvOk hArgOk hv) hrepRet)
            exact ⟨0, v1, RelClockBound.zero, by simp [Fir.eval_ret, haEv, Sem.Result.ofOption], hbtvr1⟩
        | tcall g as =>
          cases hCodeOk with
          | tcall hArgsOk hRetLe =>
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
                  obtain ⟨hgParamsOk, _⟩ := hchk.funs g gd hfun
                  have hgParamsEq : (cert.fn g).params = (gd.params.map Prod.fst).map (cert.fn g).var :=
                    paramsOk_eq_map_b hgParamsOk
                  obtain ⟨_, _, hgParamInfo, hgRepRet, _⟩ := bigWordCoreProgram_funInfo hbw hfun hsz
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
                  have hTierCo : (retBigRep cert plan fast g = .base .w32 ∨ retR = .base .w32) →
                      lp.tier = .u32 ∨ lp.tier = .u64 := by
                    intro hdisj
                    rcases hdisj with h1 | h2
                    · exact hTierOfUses (programUsesW32Any_of_fun hfun hsz (Or.inl (hgRepRet.symm.trans (retBigRep_eq_base_inv_w h1))))
                    · exact hTierRet h2
                  have hTierArgs : ∀ (a : Arg) (pr : BigRep), pr ∈ paramBigReps cert plan fast g gd →
                      ((∃ y ny, a = .var y ∧ vm.lookup y = some (ny, .base .w32)) ∨ pr = .base .w32) →
                      lp.tier = .u32 ∨ lp.tier = .u64 := by
                    intro a pr hpr hdisj
                    rcases hdisj with ⟨y, ny, _, hlu⟩ | hpr32
                    · exact hTierVm ⟨(y, ny, .base .w32), mem_of_lookup_eq_some_w hlu, rfl⟩
                    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpr
                      exact hTierOfUses (programUsesW32Any_of_fun hfun hsz
                        (Or.inr (Or.inl ⟨q, hq, (hgParamInfo q hq).symm.trans (varBigRep_eq_base_inv_w hpr32)⟩)))
                  obtain ⟨v1, ⟨vs, hvs, k1, hk1, hcall1, hv1Ok⟩, hbtvr1, _⟩ :=
                    eval_coerceBigE_word_split fc ww ps hbw hwf hTierCo hco hdemLp hflLp ev
                      (Q := fun v => ∃ vs, Fir.evalArgs ρ as = some vs ∧
                        ∃ k1, RelClockBound oB0 d k1 ∧ Fir.evalCall P k1 g vs = .ok v ∧
                          ValOk cert dummyEnc (cert.fn fid).ret v)
                      (fun w0 hm0 extHm0 evCall => by
                        simp only [callE, qualifyExprF, qualifyExpr, Lower.qualifyName_funName,
                          Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evCall
                        obtain ⟨d', ws, hm1, hd', hargsEv, hcal⟩ :=
                          evalExprSplit_callUser_inv (isUser := isUserOrJpName)
                            (by simpa [instanceName, Instance.symbol] using isUserOrJpName_funName g) evCall
                        obtain ⟨_, hargsN⟩ := hargsEv.toEvalArgsN
                        obtain ⟨vs, hvs, hbtvrs, ext1⟩ :=
                          eval_tArgBigEs_word_mem fc ww ps hbw hwf hTierArgs hrsLen hmap
                            (hleCo.base.demand.trans hdemLp) (hleCo.flags.trans hflLp) henv hargsN hrsTarget
                        have hvsOk : ValsOk cert dummyEnc (cert.fn g).params vs :=
                          valsOk_of_evalArgs_w hEnvOk hArgsOk hvs
                        obtain ⟨k1, v1, hk1, hcall1, hbtvr1⟩ :=
                          hFunSound d' hd' g gd hfun hsz vs ws hm1 w0 hm0 hbtvrs hvsOk hcal
                            (hBelow.of_extends extHm0)
                        have hv1Ok := Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hRetLe
                          (evalCall_valOk_w hchk hsz hvsOk hcall1)
                        exact ⟨v1, ⟨vs, hvs, k1, hk1.mono_bound hd', hcall1, hv1Ok⟩, hbtvr1,
                          ext1.trans hcal.heap_extends⟩)
                      (fun _ ⟨_, _, _, _, _, hvOk⟩ => hretEq ▸ BCoerceTargetOkWord.of_valOk_ret hvOk hrepRet)
                  refine ⟨k1, v1, hk1, ?_, hbtvr1⟩
                  rw [Fir.eval_tcall, hvs]
                  simpa [Sem.Result.ofOption, Fir.run_eq] using hcall1
                · simp only [har, Bool.false_eq_true, ↓reduceIte] at hcode
                  obtain ⟨_, _, h1, _⟩ := bBind_inv hcode; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
              · simp only [hsz, ↓reduceIte] at hcode
                obtain ⟨_, _, h1, _⟩ := bBind_inv hcode; exact False.elim (bLift_throw_false h1 (fun _ _ => rfl))
        | trap =>
          unfold tCodeBigE at hcode
          exact False.elim (evalExprSplit_of_isTrapExpr (bTrapE_poly_isTrap_w hcode (fun _ _ _ => ⟨_, rfl, rfl⟩)).1 ev)
    intro fid retR vm jenv nz offs loaded c st st' e ρ J locals h r h'
    exact bySize c.size c rfl fid retR vm jenv nz offs loaded st st' e ρ J locals h r h'
  intro d
  induction d using Nat.strongRecOn with
  | _ d ihD =>
    have hFunNone : BFunSoundN P cert plan fast world none none d :=
      bFunSoundN_word_of_bCodeSound fc ww ps hbw hPeep
        (bigPtrEqClockBudgetOn_none P cert sched plan (none : Option (Heap F)))
        (bigBoundHook_weaken_none hBound)
        (fun m hm => (ihD m hm).1) (fun m hm => (ihD m hm).2.2)
    have hFunMain : BFunSoundN P cert plan fast world oH oB d :=
      bFunSoundN_word_of_bCodeSound fc ww ps hbw hPeep hbud hBound
        (fun m hm => (ihD m hm).1) (fun m hm => (ihD m hm).2.1)
    exact ⟨bU32CodeSafeAt_step fc ww ps hbw hFunNone,
      hStep d oH oB hFunMain (fun m hm => (ihD m hm).1) (fun m hm => (ihD m hm).2.1),
      hStep d none none hFunNone (fun m hm => (ihD m hm).1) (fun m hm => (ihD m hm).2.2)⟩

/-- **Master Word-Capable Active-Peephole Backward Simulation Theorem for `BigNatLower.tCodeBigE`**
across all call depths `d`, covering ALL 10 `BigRep`s (including `.w8`/`.w16`/`.w32`/`.w64`),
ALL 62 fixed-width word ops, `.w32`/`.w64` `case` lowering, and active `Peephole.rewriteExpr`
via `EvalExprSplit` (ZERO `isBigCoreRep` and ZERO `isCleanNoU32` restrictions!), with optional
ambient heap `oH`, relative Fir clock bound `oB`, and external bound precompiles `boundFids`. -/
theorem eval_tCodeBigE_sound_word_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbw : bigWordCoreProgram P cert plan = true)
    (hPeep : programUsesW32Any P cert = true → ∃ dU32, Peephole.PeepholeContracts world dU32)
    {oH : Option (Heap F)} {oB : Option (Nat × Nat)}
    (hbud : BigPtrEqClockBudgetOn P cert sched plan oH oB)
    (hBound : BigBoundHook P cert plan world boundFids oB) :
    ∀ d : Nat, BCodeSoundWordAt P cert sched lp plan world ps oH oB d :=
  fun d => (eval_tCodeBigE_sound_word_joint_N fc ww ps hbw hPeep hbud hBound d).2.1

/-! ### Headline Function-Level Word-Capable BigNat Backward Soundness Theorems -/

/-- **Clock-Bounded Word-Capable Active-Peephole BigNat Backward Simulation (Empty + Non-Empty Plans):**
Covers BOTH:
- `plan.isEmpty = false`: full BigNat + word-op + active-peephole backward simulation over
  `BigWordWorld` (all 10 `BigRep`s, all 62 word ops, `.w32`/`.w64` `case`, `ptrEq` wrappers,
  ZERO `isCleanNoU32` restriction!), AND
- `plan.isEmpty = true`: delegates directly to `TypedBackward.typed_backward_sound_word_N` via
  `wordCoreProgram_of_bigWordCoreProgram`, `BTVRs.toTVRs_word`, and `BTVR.ofTVR_word`! -/
theorem typed_backward_sound_big_word_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world)
    (hbw : bigWordCoreProgram P cert plan = true)
    (hPeep : programUsesW32Any P cert = true → ∃ dU32, Peephole.PeepholeContracts world dU32)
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
    obtain ⟨ps⟩ := bigProgramState_of_lowered ww.lw.lowered hemp
    have hbud := hNonEmpty hemp
    have hBound := bigBoundHook_nil P cert plan world (some (0, B))
    have hJoint := eval_tCodeBigE_sound_word_joint_N fc ww ps hbw hPeep hbud hBound
    obtain ⟨k, v, hkRel, hcall, hbtvr⟩ :=
      bFunSoundN_word_of_bCodeSound fc ww ps hbw hPeep hbud hBound
        (fun d' _ => (hJoint d').1) (fun d' _ => (hJoint d').2.1)
        d (Nat.lt_succ_self d) f fd hfun hsz vs ws h r h' hbtvrs hvsOk evN (HeapBelow.refl h')
    simp only [RelClockBound, Nat.zero_add, Nat.one_mul] at hkRel
    exact ⟨k, v, hkRel, by rw [Fir.run_eq]; exact hcall, hbtvr⟩
  | true =>
    obtain ⟨hbud, hnoH, hnoW⟩ := hEmpty hemp
    have hfok := bigWordCoreProgram_fastOk hbw
    have hpm := bigWordCoreProgram_fastPtrMatch_empty hbw hemp
    have hword := wordCoreProgram_of_bigWordCoreProgram hbw
    obtain ⟨_, _, hparamInfo, hrepRet, _⟩ := bigWordCoreProgram_funInfo hbw hfun hsz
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
      exact h1 (fd.params.map Prod.fst) hparamInfo hparamNotBig
    have hretEq : BigNatWholeProof.retBigRep cert plan (bigFast P cert) f =
        .base (repOf P cert (scanFeatures P) (cert.fn f).ret) := by
      unfold BigNatWholeProof.retBigRep; rw [hrepRet]
      cases repOf P cert (scanFeatures P) (cert.fn f).ret <;> simp [hretNotBig]
    have htvrs := BTVRs.toTVRs_word hfok hpm hnoH hnoW (hparamEq ▸ hbtvrs)
    obtain ⟨k, v, hk, hrun, htvr⟩ :=
      typed_backward_sound_word_N fc (ww.toTypedWordWorld hemp) hword hPeep
        hfun hsz hbud htvrs hvsOk evN
    exact ⟨k, v, hk, hrun, hretEq ▸ BTVR.ofTVR_word hfok hpm htvr⟩

/-- **Unconditional Word-Capable Active-Peephole BigNat Backward Simulation (Empty + Non-Empty Plans):**
Every `EvalFn` derivation of a lowered Fir function `Prog::f<f>` under `bigWordCoreProgram P cert plan = true`
(covering all 10 `BigRep`s, all 62 fixed-width word ops, `.w32`/`.w64` `case`, active `Peephole.rewriteExpr`,
`KernelPrim::Limbs`, `Obj::BN`, `ptrEq` wrappers, and ZERO `isCleanNoU32` restriction!) yields a
terminating `Fir.run P k f vs = .ok v` with `BTVR`-related result. -/
theorem typed_backward_sound_big_word {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F}
    (fc : FieldCompatible64 F) (ww : BigWordWorld P cert sched lp plan world)
    (hbw : bigWordCoreProgram P cert plan = true)
    (hPeep : programUsesW32Any P cert = true → ∃ dU32, Peephole.PeepholeContracts world dU32)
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
    obtain ⟨ps⟩ := bigProgramState_of_lowered ww.lw.lowered hemp
    obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
    have hbud := bigPtrEqClockBudgetOn_none P cert sched plan (none : Option (Heap F))
    have hBound := bigBoundHook_nil P cert plan world none
    have hJoint := eval_tCodeBigE_sound_word_joint_N fc ww ps hbw hPeep hbud hBound
    obtain ⟨k, v, _, hcall, hbtvr⟩ :=
      bFunSoundN_word_of_bCodeSound fc ww ps hbw hPeep hbud hBound
        (fun d' _ => (hJoint d').1) (fun d' _ => (hJoint d').2.1)
        d (Nat.lt_succ_self d) f fd hfun hsz vs ws h r h' hbtvrs hvsOk evN (HeapBelow.none _)
    exact ⟨k, v, by rw [Fir.run_eq]; exact hcall, hbtvr⟩
  | true =>
    obtain ⟨hnoH, hnoW⟩ := hEmpty hemp
    have hfok := bigWordCoreProgram_fastOk hbw
    have hpm := bigWordCoreProgram_fastPtrMatch_empty hbw hemp
    have hword := wordCoreProgram_of_bigWordCoreProgram hbw
    obtain ⟨_, _, hparamInfo, hrepRet, _⟩ := bigWordCoreProgram_funInfo hbw hfun hsz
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
      exact h1 (fd.params.map Prod.fst) hparamInfo hparamNotBig
    have hretEq : BigNatWholeProof.retBigRep cert plan (bigFast P cert) f =
        .base (repOf P cert (scanFeatures P) (cert.fn f).ret) := by
      unfold BigNatWholeProof.retBigRep; rw [hrepRet]
      cases repOf P cert (scanFeatures P) (cert.fn f).ret <;> simp [hretNotBig]
    have htvrs := BTVRs.toTVRs_word hfok hpm hnoH hnoW (hparamEq ▸ hbtvrs)
    obtain ⟨k, v, hrun, htvr⟩ :=
      typed_backward_sound_word fc (ww.toTypedWordWorld hemp) hword hPeep
        hfun hsz htvrs hvsOk ev
    exact ⟨k, v, hrun, hretEq ▸ BTVR.ofTVR_word hfok hpm htvr⟩

end BigWordWholeProgram

end IxCC.AiurBackend.BigNatWordBackward

/-! ## Axiom Cleanliness Fences -/

/-- info: 'IxCC.AiurBackend.BigNatWordBackward.typed_backward_sound_big_relaxed_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.BigNatWordBackward.typed_backward_sound_big_relaxed_N

/-- info: 'IxCC.AiurBackend.BigNatWordBackward.typed_backward_sound_big_relaxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.BigNatWordBackward.typed_backward_sound_big_relaxed

/-- info: 'IxCC.AiurBackend.BigNatWordBackward.eval_tCodeBigE_sound_word_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.BigNatWordBackward.eval_tCodeBigE_sound_word_N

/-- info: 'IxCC.AiurBackend.BigNatWordBackward.typed_backward_sound_big_word_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.BigNatWordBackward.typed_backward_sound_big_word_N

/-- info: 'IxCC.AiurBackend.BigNatWordBackward.typed_backward_sound_big_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.BigNatWordBackward.typed_backward_sound_big_word







