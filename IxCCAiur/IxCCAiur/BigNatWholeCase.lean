import IxCCAiur.BigNatWholeEnv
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
   isPlainExpr_of_isCleanNoU32 evalExprN_localsAgree evalArgsN_localsAgree
   evalExprN_assert01_elim evalExprN_tuple0_inv evalExprN_project_inv
   evalExprN_call1_inv evalExprN_call2_inv evalExprN_match_inv
   evalExprN_match_lit_wild_inv evalExprN_constSubMatch evalExprN_constCmpExpr
   isTrapExpr evalExprN_of_isTrapExpr
   heapValueEq_field_inv heapValueEq_tuple_inv heapValueEq_construct_inv heapValueEq_ptr_inv
   isU32Val_heapValueEq_unique isU64Val_heapValueEq_unique
   dummyEnc isNatCoreRep exportParamsOk paramsNodup natPinsDistinct noWordPrims
   datasNatCoreReps natCoreRepsOk coreProgram natCoreProgram natCoreProgram_coreProgram
   funList_mem_of_fun? ClockBound
   valOk_nat_bound valOk_w8_bound valOk_w16_bound valOk_irr_inv
   valOk_enum_inv valOk_data_inv valOk_fieldNat_bound
   NzRel OffsRel CapAgree evalCapArgs_of_capAgree
   find?_zip_of_nodup map_qualifyExprF_vE evalArgsN_map_var lookupLoaded_eq_some)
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

open private objCtorNames_idx_inj from IxCCAiur.BigNatWholeCore
open private dataCtorIdx_poly bBind_step_inv except_err_elim ite_blower_inv bFreshLocal_poly filterMapM_pure_stateT_B bLiftPub bMarkPub bMarkBigNatPub bTrapE_ok_inv bMarkDemLe_inv from IxCCAiur.BigNatWholeState
open private matchListWith_attach_eq_b from IxCCAiur.BigNatWholeHelpers
open private matchListWith_proj_b eval_projE_b from IxCCAiur.BigNatWholeEnv

/-! ### Section 5d: `eval_stepDownBigNat`, `eval_tRhsBigE_noncall`, and `eval_tCaseBigE` -/

section BigRhsAndCaseSim

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (k', v') :: tl, k, v, h => by
    simp only [List.lookup_cons] at h
    by_cases heq : (k == k') = true
    · simp only [heq, Option.some.injEq] at h
      subst h
      rw [beq_iff_eq.mp heq]
      exact List.mem_cons_self
    · have hf : (k == k') = false := Bool.eq_false_iff.mpr heq
      simp only [hf] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

private theorem varBigRep_eq_base_inv {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {fid : FunId} {x : Var} {rb : Rep}
    (h : varBigRep cert plan fast fid x = .base rb) :
    fast.repOf ((cert.fn fid).var x) = rb := by
  unfold varBigRep at h
  cases hr : fast.repOf ((cert.fn fid).var x) with
  | nat _ =>
    rw [hr] at h
    by_cases hb : plan.isBigVar fid x = true
    · simp [hb] at h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, BigRep.base.injEq] at h
      exact h
  | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
    rw [hr] at h; cases h; rfl

private theorem shape_le_data_inv_b {σ : Shape} {d : Nat} (hle : σ.le (.data d) = true) :
    σ = .data d := by
  cases σ <;> simp [Shape.le] at hle
  subst hle; rfl

private theorem shape_le_enum_inv_b {σ : Shape} {ind : Src.CId} (hle : σ.le (.enum ind) = true) :
    σ = .enum ind := by
  cases σ <;> simp [Shape.le] at hle
  subst hle; rfl

private theorem repOf_eq_data_inv_b {P : Program} {cert : ShapeCert} {feat : Features}
    {σ : Shape} {d : Nat} (h : repOf P cert feat σ = .data d) :
    σ = .data d ∧ validData P cert d = true := by
  cases σ with
  | data d' =>
    simp only [repOf] at h
    split at h
    · cases h; exact ⟨rfl, ‹_›⟩
    · cases h
  | natLt _ =>
    simp only [repOf] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  | «enum» _ => simp only [repOf] at h; split at h <;> cases h
  | word w => cases w <;> cases h
  | any | irr | nat | «fn» _ _ | inter _ _ | arr _ _ => cases h

private theorem repOf_eq_enum_inv_b {P : Program} {cert : ShapeCert} {feat : Features}
    {σ : Shape} {ind : Src.CId} (h : repOf P cert feat σ = .enum ind) :
    σ = .enum ind ∧ validEnum P cert ind = true := by
  cases σ with
  | «enum» ind' =>
    simp only [repOf] at h
    split at h
    · cases h; exact ⟨rfl, ‹_›⟩
    · cases h
  | natLt _ =>
    simp only [repOf] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  | data _ => simp only [repOf] at h; split at h <;> cases h
  | word w => cases w <;> cases h
  | any | irr | nat | «fn» _ _ | inter _ _ | arr _ _ => cases h

private theorem rhsOk_ctor_data_inv_b {P : Program} {cert : ShapeCert} {fsh : FunShapes}
    {c : CtorInfo} {as : List Arg} {d : Nat}
    (h : Fir.Shape.RhsOk P cert fsh (.ctor c as) (.data d)) :
    ∃ D fl, cert.data? d = some D ∧ (c.key, fl) ∈ D.ctors ∧ Fir.Shape.ArgsOk fsh as fl := by
  generalize hr : Rhs.ctor c as = r at h
  generalize hτ : Shape.data d = τ at h
  induction h with
  | ctorData hD hmem hargs => cases hr; cases hτ; exact ⟨_, _, hD, hmem, hargs⟩
  | weaken _ hle ih => subst hτ; exact ih hr (shape_le_data_inv_b hle).symm
  | _ => cases hr <;> cases hτ

private theorem rhsOk_ctor_enum_inv_b {P : Program} {cert : ShapeCert} {fsh : FunShapes}
    {c : CtorInfo} {as : List Arg} {ind : Src.CId}
    (h : Fir.Shape.RhsOk P cert fsh (.ctor c as) (.enum ind)) :
    ∃ ks, as = [] ∧ cert.enum? ind = some ks ∧ c.key ∈ ks := by
  generalize hr : Rhs.ctor c as = r at h
  generalize hτ : Shape.enum ind = τ at h
  induction h with
  | ctorEnum hE hmem => cases hr; cases hτ; exact ⟨_, rfl, hE, hmem⟩
  | weaken _ hle ih => subst hτ; exact ih hr (shape_le_enum_inv_b hle).symm
  | _ => cases hr <;> cases hτ

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] in
private theorem selectArm_append_inv_b {world : World F} {h : Heap F} {v : SourceValue F}
    {l1 l2 : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {b : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : SourceSemantics.selectArm world [] h v (l1 ++ l2) = .ok (some (b, body))) :
    SourceSemantics.selectArm world [] h v l1 = .ok (some (b, body)) ∨
    (SourceSemantics.selectArm world [] h v l1 = .ok none ∧
     SourceSemantics.selectArm world [] h v l2 = .ok (some (b, body))) := by
  induction l1 with
  | nil => exact Or.inr ⟨rfl, hsel⟩
  | cons arm rest ih =>
    rcases arm with ⟨pat, armBody⟩
    simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind] at hsel ⊢
    cases hm : world.matchPattern [] h pat v with
    | error _ => simp [hm] at hsel
    | ok res =>
      cases res with
      | some bs => simp only [hm, pure, Except.pure] at hsel ⊢; exact Or.inl hsel
      | none => simp only [hm] at hsel ⊢; exact ih hsel

omit [Field F] in
private theorem selectArm_append_of_none_b {world : World F} {h : Heap F} {v : SourceValue F}
    {l1 l2 : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {res : Except EvalError (Option (Environment F Nat × Aiur.Generic.Expr F))}
    (h1 : SourceSemantics.selectArm world [] h v l1 = .ok none)
    (h2 : SourceSemantics.selectArm world [] h v l2 = res) :
    SourceSemantics.selectArm world [] h v (l1 ++ l2) = res := by
  induction l1 with
  | nil => exact h2
  | cons a1 tl1 ih1 =>
    simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind] at h1 ⊢
    cases hm0 : world.matchPattern [] h a1.1 v with
    | error _ => simp [hm0] at h1
    | ok o => cases o with
      | some _ => simp [hm0, pure, Except.pure] at h1
      | none => simp only [hm0] at h1 ⊢; exact ih1 h1

omit [Field F] in
private theorem selectArm_append_none_inv_b {world : World F} {h : Heap F} {v : SourceValue F}
    {l1 l2 : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    (h0 : SourceSemantics.selectArm world [] h v (l1 ++ l2) = .ok none) :
    SourceSemantics.selectArm world [] h v l1 = .ok none ∧
    SourceSemantics.selectArm world [] h v l2 = .ok none := by
  induction l1 with
  | nil => exact ⟨rfl, h0⟩
  | cons a1 tl1 ih1 =>
    simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind] at h0 ⊢
    cases hm0 : world.matchPattern [] h a1.1 v with
    | error _ => simp [hm0] at h0
    | ok o => cases o with
      | some _ => simp [hm0, pure, Except.pure] at h0
      | none => simp only [hm0] at h0 ⊢; exact ih1 h0

omit [Field F] in
private theorem matchListWith_replicate_wildcard_b {world : World F} {h : Heap F} :
    ∀ (n : Nat) (ps : List (SourceValue F)),
      ps.length = n →
      matchListWith (World.matchPattern world [] h) (List.replicate n .wildcard) ps = .ok (some [])
  | 0, [], _ => rfl
  | 0, _ :: _, hlen => by simp at hlen
  | _ + 1, [], hlen => by simp at hlen
  | n + 1, _ :: ps, hlen => by
    have hlen' : ps.length = n := by simpa using hlen
    simp only [List.replicate_succ, matchListWith, bind, Except.bind, pure, Except.pure]
    have hw : world.matchPattern [] h .wildcard ‹_› = .ok (some []) := by
      simp [World.matchPattern, matchPatternWith, pure, Except.pure]
    rw [hw, matchListWith_replicate_wildcard_b n ps hlen']
    rfl

omit [Field F] [DecidableEq F] in
private theorem ctorEntry?_eq_of_nodup_b {P : Program} (hkeys : (P.ctors.map (·.key)).Nodup)
    {idx0 : Nat} {entry0 : Lam.CtorInfo} {k0 : CtorKey}
    (hget0 : P.ctors[idx0]? = some entry0) (hkey0 : entry0.key = k0) :
    Lower.ctorEntry? P k0 = some (idx0, entry0) := by
  rw [← hkey0]
  exact Lower.ctorEntry?_complete hkeys hget0

omit [Field F] [DecidableEq F] in
private theorem bTrapE_poly_isTrap {cx : BigCx}
    {fTrap : BigCx → BigRep → String → BLowerM Lower.Expr}
    {fDummy : Nat → BigCx → BigRep → BLowerM Lower.Expr}
    {r0 : BigRep} {msg : String} {s0 s1 : BState} {e0 : Lower.Expr}
    (h : fTrap cx r0 msg s0 = .ok (e0, s1))
    (hTrapDef : ∀ r' m' st0, fTrap cx r' m' st0 =
      (do let dv ← fDummy (cx.base.cert.datas.length + 2) cx r'
          return seqE (.builtin (.assertEq (Lower.assertion m')) [litE 0, litE 1]) dv) st0)
    (hDummyDef : ∀ fuel r' st0, fDummy fuel cx r' st0 =
      ((match r' with
       | .bigNat => do
         bMarkBigNatPub
         return callE "KernelPrim::klimbs_nil" []
       | .base .irr => pure (.tuple [])
       | .base (.nat _) | .base .w8 | .base .w16 => pure (litE 0)
       | .base .w32 => pure (callE "UInt32::from_field" [litE 0])
       | .base .w64 => do
         bMarkPub fun d => { d with needU64Bitwise := true }
         pure (callE "UInt64::from_field" [litE 0])
       | .base (.enum ind) => do
         let some (k :: _) := cx.base.cert.enum? ind | bLiftPub (throw s!"dummy: empty enum {ind}")
         let some (idx, e) := cx.fast.ctorEntry? cx.base.P k | bLiftPub (throw "dummy: missing enum ctor")
         return .construct (enumName ind) (some []) (ctorNameOf idx e.key) []
       | .base (.data d) =>
         match fuel with
         | 0 => bLiftPub (throw s!"dummy: data {d} exceeded depth")
         | fuel' + 1 => do
           let some D := cx.fast.datasArr[d]? | bLiftPub (throw s!"dummy: missing data {d}")
           let indexed : List ((CtorKey × List Shape) × Nat) := D.ctors.zipIdx
           let basePick :=
             indexed.find? (fun (((_, fl), _) : (CtorKey × List Shape) × Nat) =>
               fl.all fun s => match cx.fast.repOf s with | .data _ => false | _ => true)
             |>.orElse fun _ =>
               indexed.find? (fun (((_, fl), _) : (CtorKey × List Shape) × Nat) => fl.all fun s => cx.fast.repOf s != Rep.data d)
           let some ((k, fl), ci) := basePick
             | bLiftPub (throw s!"dummy: data {d} has no base constructor")
           let some (idx, e) := cx.fast.ctorEntry? cx.base.P k | bLiftPub (throw "dummy: missing data ctor")
           let args ← fl.zipIdx.mapM fun (s, fi) => do
             let fr := cx.dataFieldRep d ci fi s
             let dv ← fDummy fuel' cx fr
             return if cx.dataFieldNeedsPtr d fr then (Aiur.Generic.Expr.store dv) else dv
           let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx e.key) args
           return if cx.isPtrData d then Aiur.Generic.Expr.store node else node
       | .base .obj => do
         bMarkPub fun d => { d with needObj := true }
         pure erasedE) : BLowerM Lower.Expr) st0) :
    isTrapExpr e0 ∧ BStateLe s0 s1 :=
  let ⟨htrp, hle, _⟩ := bTrapE_ok_inv h hTrapDef hDummyDef
  ⟨htrp, hle⟩

private theorem selectArm_ctorArms_miss_b {P : Program} {world : World F} {h : Heap F}
    {cname : String} {ps : List (SourceValue F)}
    (hmiss : ∀ idx k, ctorNameOf idx k ≠ cname) :
    ∀ (xs : List (CtorKey × Lower.Expr)),
      SourceSemantics.selectArm world [] h (.construct objQName cname ps)
        ((Lower.ctorArms ⟨P⟩ xs).map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none
  | [] => rfl
  | (k, body) :: rest => by
    unfold Lower.ctorArms
    cases hc : (Lower.Cx.mk P).ctorEntry? k with
    | none => exact selectArm_ctorArms_miss_b hmiss rest
    | some p =>
      rcases p with ⟨idx, entry⟩
      have hne : cname ≠ ctorNameOf idx entry.key := Ne.symm (hmiss idx entry.key)
      have hbne : (cname != ctorNameOf idx entry.key) = true := bne_iff_ne.mpr hne
      simp only [List.map_cons, pC, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
        qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol, hbne,
        Bool.or_true, Bool.true_or, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      exact selectArm_ctorArms_miss_b hmiss rest

private theorem selectArm_ctorArms_ctor_b {P : Program} {world : World F} {h : Heap F}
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
      have hc : (Lower.Cx.mk P).ctorEntry? entry.key = some (idx, entry) :=
        Lower.ctorEntry?_complete hkeys atIdx
      simp only [hc, List.map_cons, List.find?_cons, beq_self_eq_true, Option.map_some]
      have hrepMap :
          List.map (Aiur.Generic.Pattern.map Nat.cast)
            (List.map qualifyPat (List.replicate entry.arity (Aiur.Generic.Pattern.wildcard : Lower.Pat))) =
          List.replicate entry.arity (Aiur.Generic.Pattern.wildcard : Aiur.Generic.Pattern F) := by
        simp [List.map_replicate, qualifyPat, Aiur.Generic.Pattern.map]
      simp only [pC, SourceSemantics.selectArm, qualifyPatF, qualifyPat, qualifyTy, objTy,
        Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
        constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
        ↓reduceIte, hrepMap, List.length_replicate, hlen, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
      rw [matchListWith_attach_eq_b, matchListWith_replicate_wildcard_b entry.arity ps hlen]
    · have hbeq : (k == entry.key) = false := beq_false_of_ne hk
      simp only [List.find?_cons, hbeq]
      cases hc : (Lower.Cx.mk P).ctorEntry? k with
      | none => exact selectArm_ctorArms_ctor_b hnd hkeys atIdx hlen rest
      | some p =>
        rcases p with ⟨idx', entry'⟩
        obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hc
        have hneName : ctorNameOf idx entry.key ≠ ctorNameOf idx' entry'.key := by
          intro heq
          have ⟨_, hkEq⟩ := objCtorNames_idx_inj hnd atIdx hget' rfl rfl heq
          exact hk (hkey'.symm.trans hkEq.symm)
        have hbne : (ctorNameOf idx entry.key != ctorNameOf idx' entry'.key) = true :=
          bne_iff_ne.mpr hneName
        simp only [List.map_cons, pC, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol, hbne,
          Bool.or_true, Bool.true_or, ↓reduceIte, bind, Except.bind, pure, Except.pure]
        exact selectArm_ctorArms_ctor_b hnd hkeys atIdx hlen rest

private theorem selectArm_enumCase_b {P : Program} {cert : ShapeCert} {fast : FastRepEnv}
    {world : World F} {h : Heap F}
    (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hfok : fastRepEnvOk P cert (scanFeatures P) fast = true)
    {ind : Src.CId} {ks : List CtorKey} {k0 : CtorKey} {idx0 : Nat} {entry0 : Lam.CtorInfo}
    (hE : cert.enum? ind = some ks) (hk0Mem : k0 ∈ ks)
    (hget0 : P.ctors[idx0]? = some entry0) (hkey0 : entry0.key = k0) :
    ∀ (xs : List (CtorKey × Lower.Expr)) (sA sB : BState)
      (arms : List (Lower.Pat × Lower.Expr)),
      (xs.filterMapM (m := BLowerM) fun (k, body) => do
        if ks.contains k then
          match fast.ctorEntry? P k with
          | some (idx, entry) =>
            pure (some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body))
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
      | some (idx, entry) =>
        some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body)
      | none => none
    else none
  have hfm : (xs.filterMapM (m := BLowerM) fun (k, body) =>
      if ks.contains k then
        match fast.ctorEntry? P k with
        | some (idx, entry) =>
          pure (some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body))
        | none => pure none
      else pure none) sA = .ok (xs.filterMap armFn, sA) := by
    have heqFn : (fun ((k, body) : CtorKey × Lower.Expr) =>
        if ks.contains k then
          match fast.ctorEntry? P k with
          | some (idx, entry) =>
            (pure (some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body)) : BLowerM _)
          | none => pure none
        else pure none) = (fun p => pure (armFn p)) := by
      funext ⟨k, body⟩; dsimp only [armFn]
      split
      · cases fast.ctorEntry? P k <;> rfl
      · rfl
    rw [heqFn]; exact filterMapM_pure_stateT_B armFn xs sA
  rw [hfm, Except.ok.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  clear hfm
  induction xs with
  | nil => exact ⟨(fun _ _ hs => by cases hs), (fun _ => rfl)⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, be⟩
    by_cases hEqK : k = k0
    · subst hEqK
      have hceFast : fast.ctorEntry? P k = some (idx0, entry0) := by
        rw [fastRepEnvOk_enumCtor hfok hE hk0Mem]
        exact ctorEntry?_eq_of_nodup_b hkeys hget0 hkey0
      have hfa : armFn (k, be) = some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx0 entry0.key) [], be) := by
        simp [armFn, hk0Mem, hceFast]
      simp only [List.filterMap_cons, hfa]
      constructor
      · intro bs body hs
        simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
          List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, hkey0, bne_self_eq_false,
          Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨be, by simp, rfl, rfl⟩
      · intro hs
        simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
          List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, hkey0, bne_self_eq_false,
          Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure] at hs
        cases hs
    · have hneB : (k == k0) = false := beq_false_of_ne hEqK
      cases hfa : armFn (k, be) with
      | none =>
        simp only [List.filterMap_cons, hfa]
        exact ⟨fun bs body hs => by
          obtain ⟨be', hf, rfl, rfl⟩ := ih.1 bs body hs
          exact ⟨be', by simp [hneB, hf], rfl, rfl⟩,
          fun hs => by simp [hneB, ih.2 hs]⟩
      | some pa =>
        have hfa0 := hfa
        simp only [armFn] at hfa
        split at hfa
        · rename_i hkCont
          have hkMem : k ∈ ks := List.contains_iff_mem.mp hkCont
          cases hce : fast.ctorEntry? P k with
          | none => simp [hce] at hfa
          | some ie =>
            rcases ie with ⟨idx', entry'⟩
            simp only [hce, Option.some.injEq] at hfa
            subst hfa
            rw [fastRepEnvOk_enumCtor hfok hE hkMem] at hce
            obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
            have hnmNe : ctorNameOf idx0 k0 ≠ ctorNameOf idx' entry'.key := fun heq => by
              have ⟨_, hkEq⟩ := objCtorNames_idx_inj hnd hget0 hget' hkey0 rfl heq
              exact hEqK (hkey'.symm.trans hkEq.symm)
            have hnmNeB : (ctorNameOf idx0 k0 != ctorNameOf idx' entry'.key) = true := bne_iff_ne.mpr hnmNe
            simp only [List.filterMap_cons, hfa0]
            constructor
            · intro bs body hs
              simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map, World.matchPattern,
                matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, bne_self_eq_false,
                Bool.false_or, Bool.or_false, hnmNeB, bind, Except.bind, pure, Except.pure] at hs
              obtain ⟨be', hf, rfl, rfl⟩ := ih.1 bs body hs
              exact ⟨be', by simp [hneB, hf], rfl, rfl⟩
            · intro hs
              simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map, World.matchPattern,
                matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, bne_self_eq_false,
                Bool.false_or, Bool.or_false, hnmNeB, bind, Except.bind, pure, Except.pure] at hs
              simp [hneB, ih.2 hs]
        · cases hfa

private theorem selectArm_dataCase_b {P : Program} {cert : ShapeCert} {fast : FastRepEnv}
    {world : World F} {h : Heap F}
    (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hfok : fastRepEnvOk P cert (scanFeatures P) fast = true)
    {did : Nat} {D D2 : DataDecl CtorKey} {k0 : CtorKey} {fl0 : List Shape}
    {idx0 : Nat} {entry0 : Lam.CtorInfo} {ws : List (SourceValue F)}
    (hD2 : cert.data? did = some D2) (hctEq : D.ctors = D2.ctors)
    (hk0Mem : (k0, fl0) ∈ D2.ctors) (hget0 : P.ctors[idx0]? = some entry0)
    (hkey0 : entry0.key = k0) (hwsLen : ws.length = entry0.arity) :
    ∀ (xs : List (CtorKey × Lower.Expr)) (sA sB : BState)
      (arms : List (Lower.Pat × Lower.Expr)),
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
      List.map (Aiur.Generic.Pattern.map Nat.cast)
        (List.map qualifyPat (List.replicate n (Aiur.Generic.Pattern.wildcard : Lower.Pat))) =
      List.replicate n (Aiur.Generic.Pattern.wildcard : Aiur.Generic.Pattern F) := by
    intro n; induction n with
    | zero => rfl
    | succ _ _ => simp [List.replicate_succ, qualifyPat, Aiur.Generic.Pattern.map]
  let armFn : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
    if D.ctors.any (·.1 == k) then
      match fast.ctorEntry? P k with
      | some (idx, entry) =>
        some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
          (List.replicate entry.arity .wildcard), body)
      | none => none
    else none
  have hfm : (xs.filterMapM (m := BLowerM) fun (k, body) =>
      if D.ctors.any (·.1 == k) then
        match fast.ctorEntry? P k with
        | some (idx, entry) =>
          pure (some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
            (List.replicate entry.arity .wildcard), body))
        | none => pure none
      else pure none) sA = .ok (xs.filterMap armFn, sA) := by
    have heqFn : (fun ((k, body) : CtorKey × Lower.Expr) =>
        if D.ctors.any (·.1 == k) then
          match fast.ctorEntry? P k with
          | some (idx, entry) =>
            (pure (some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
              (List.replicate entry.arity .wildcard), body)) : BLowerM _)
          | none => pure none
        else pure none) = (fun p => pure (armFn p)) := by
      funext ⟨k, body⟩; dsimp only [armFn]
      split
      · cases fast.ctorEntry? P k <;> rfl
      · rfl
    rw [heqFn]; exact filterMapM_pure_stateT_B armFn xs sA
  rw [hfm, Except.ok.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  clear hfm
  induction xs with
  | nil => exact ⟨(fun _ _ hs => by cases hs), (fun _ => rfl)⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, be⟩
    by_cases hEqK : k = k0
    · subst hEqK
      have hany : D.ctors.any (·.1 == k) = true :=
        List.any_eq_true.mpr ⟨(k, fl0), hctEq ▸ hk0Mem, beq_self_eq_true k⟩
      have hceFast : fast.ctorEntry? P k = some (idx0, entry0) := by
        rw [(fastRepEnvOk_dataField hfok hD2 hk0Mem).1]
        exact ctorEntry?_eq_of_nodup_b hkeys hget0 hkey0
      have hfa : armFn (k, be) = some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx0 entry0.key)
          (List.replicate entry0.arity .wildcard), be) := by
        simp only [armFn, hany, ↓reduceIte, hceFast]
      simp only [List.filterMap_cons, hfa]
      constructor
      · intro bs body hs
        simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
          List.map_nil, List.isEmpty_nil, ↓reduceIte, hrepWild, List.length_replicate,
          hkey0, hwsLen, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
          bind, Except.bind, pure, Except.pure] at hs
        rw [matchListWith_attach_eq_b, matchListWith_replicate_wildcard_b entry0.arity ws hwsLen] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨be, by simp, rfl, rfl⟩
      · intro hs
        simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
          List.map_nil, List.isEmpty_nil, ↓reduceIte, hrepWild, List.length_replicate,
          hkey0, hwsLen, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
          bind, Except.bind, pure, Except.pure] at hs
        rw [matchListWith_attach_eq_b, matchListWith_replicate_wildcard_b entry0.arity ws hwsLen] at hs
        cases hs
    · have hneB : (k == k0) = false := beq_false_of_ne hEqK
      cases hfa : armFn (k, be) with
      | none =>
        simp only [List.filterMap_cons, hfa]
        exact ⟨fun bs body hs => by
          obtain ⟨be', hf, rfl, rfl⟩ := ih.1 bs body hs
          exact ⟨be', by simp [hneB, hf], rfl, rfl⟩,
          fun hs => by simp [hneB, ih.2 hs]⟩
      | some pa =>
        have hfa0 := hfa
        simp only [armFn] at hfa
        split at hfa
        · rename_i hanyK
          obtain ⟨⟨k', fl'⟩, hk'Mem, hk'Eq⟩ := List.any_eq_true.mp hanyK
          have hkEq : k' = k := beq_iff_eq.mp hk'Eq
          subst hkEq
          have hkMem2 : (k', fl') ∈ D2.ctors := hctEq ▸ hk'Mem
          cases hce : fast.ctorEntry? P k' with
          | none => simp [hce] at hfa
          | some ie =>
            rcases ie with ⟨idx', entry'⟩
            simp only [hce, Option.some.injEq] at hfa
            subst hfa
            rw [(fastRepEnvOk_dataField hfok hD2 hkMem2).1] at hce
            obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
            have hnmNe : ctorNameOf idx0 k0 ≠ ctorNameOf idx' entry'.key := fun heq => by
              have ⟨_, hkEq2⟩ := objCtorNames_idx_inj hnd hget0 hget' hkey0 rfl heq
              exact hEqK (hkey'.symm.trans hkEq2.symm)
            have hnmNeB : (ctorNameOf idx0 k0 != ctorNameOf idx' entry'.key) = true := bne_iff_ne.mpr hnmNe
            simp only [List.filterMap_cons, hfa0]
            constructor
            · intro bs body hs
              simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
                matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                List.map_nil, List.isEmpty_nil, ↓reduceIte, hrepWild, List.length_replicate,
                bne_self_eq_false, Bool.false_or, hnmNeB, Bool.true_or, bind, Except.bind,
                pure, Except.pure] at hs
              obtain ⟨be', hf, rfl, rfl⟩ := ih.1 bs body hs
              exact ⟨be', by simp [hneB, hf], rfl, rfl⟩
            · intro hs
              simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
                matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                List.map_nil, List.isEmpty_nil, ↓reduceIte, hrepWild, List.length_replicate,
                bne_self_eq_false, Bool.false_or, hnmNeB, Bool.true_or, bind, Except.bind,
                pure, Except.pure] at hs
              simp [hneB, ih.2 hs]
        · cases hfa

/-- Backward simulation of `BigNatLower.stepDownBigNat` (countdown predecessor fast path). -/
private theorem eval_stepDownBigNat_poly {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {fS : BigCx → OffMap → Var → String → BigRep → BigRep → BLowerM (Lower.Expr × Option (String × Nat))}
    {dDepth : Nat} {fsh : FunShapes} {vm : BVarMap} {offs : OffMap}
    {x : Var} {nx : String} {rx target : BigRep} {n : Nat}
    {st st' : BState} {res : Lower.Expr} {off? : Option (String × Nat)}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hsd : fS { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      offs x nx rx target st = .ok ((res, off?), st'))
    (hdef : ∀ cx offs x nx rx target s, fS cx offs x nx rx target s =
      (match offs.lookup x with
       | some (baseNm, d) =>
         if d < 256 then do
           let e ← coerceBigE cx (.base (.nat rx.fieldBound)) target (subE (vE baseNm) (litE (d + 1)))
           let off? := match target with | .base (.nat _) => some (baseNm, d + 1) | _ => none
           pure (e, off?)
         else do
           let e ← coerceBigE cx (.base (.nat rx.fieldBound)) target (subE (vE nx) (litE 1))
           let off? := match target with | .base (.nat _) => some (nx, 1) | _ => none
           pure (e, off?)
       | none => do
         let e ← coerceBigE cx (.base (.nat rx.fieldBound)) target (subE (vE nx) (litE 1))
         let off? := match target with | .base (.nat _) => some (nx, 1) | _ => none
         pure (e, off?)) s)
    (hlook : vm.lookup x = some (nx, rx))
    (hrxFn : rx.isFieldNat = true)
    (hrepX : ∀ rb, rx = .base rb → repOf P cert (scanFeatures P) (fsh.var x) = rb)
    (hEnvOk : Fir.Shape.EnvOk cert dummyEnc fsh ρ)
    (htCore : isBigCoreRep target = true)
    (hdem : DemandLe st'.base.demand lp.demand)
    (hfl : BFlagsLe st' ps.stFinal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hoffs : OffsRel ρ locals offs)
    (hρx : ρ.get? x = some (.lit (.nat n))) (hpos : 0 < n)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : BCoerceTargetOk P cert (scanFeatures P) target (.lit (.nat (n - 1)))) :
    n < natLimit ∧
    BTVR P cert plan (bigFast P cert) h' target (.lit (.nat (n - 1))) r ∧
    Heap.Extends h h' ∧
    (∀ baseNm d, off? = some (baseNm, d) →
      (baseNm = nx ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
      ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
        (n - 1) + d < natLimit ∧ w = .field (((n - 1) + d : Nat) : F)) := by
  let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  rw [hdef] at hsd
  have hvokX : Fir.Shape.ValOk cert dummyEnc (fsh.var x) (.lit (.nat n)) := hEnvOk x (.lit (.nat n)) hρx
  have hfbOfLim : n < natLimit → n < rx.fieldBound := by
    intro hnLim
    cases rx with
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
      n < natLimit ∧
      BTVR P cert plan (bigFast P cert) h' target (.lit (.nat (n - 1))) r ∧
      Heap.Extends h h' ∧
      (∀ w, locals.find? (·.1 == nx) = some (nx, w) →
        (n - 1) + 1 < natLimit ∧ w = .field (((n - 1) + 1 : Nat) : F)) := by
    intro e1 hco ev1
    obtain ⟨v', ⟨hv'Eq, hnLim⟩, hbtvr', ext'⟩ :=
      eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev1
        (Q := fun v => v = .lit (.nat (n - 1)) ∧ n < natLimit)
        (fun w0 hm evSub => by
          simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
          obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evSub
          obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evL
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
          obtain ⟨v0, hρ0, hbtvr0⟩ := henv.rel x nx rx vl hlook hloc
          rw [hρx, Option.some.injEq] at hρ0; subst hρ0
          obtain ⟨n0, hfb0, hnLim0, hEq0, rfl⟩ := hbtvr0.fieldNat_inv hrxFn
          cases hEq0
          simp only [evalBinOp, Except.ok.injEq] at hsub
          rw [← hsub, ← Nat.cast_sub hpos]
          exact ⟨.lit (.nat (n - 1)), ⟨rfl, hnLim0⟩,
            .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), Heap.Extends.refl _⟩)
        (fun _ ⟨heq, _⟩ => heq ▸ hTarget)
    subst hv'Eq
    refine ⟨hnLim, hbtvr', ext', fun w hloc => ?_⟩
    obtain ⟨v0, hρ0, hbtvr0⟩ := henv.rel x nx rx w hlook hloc
    rw [hρx, Option.some.injEq] at hρ0; subst hρ0
    obtain ⟨n0, _, _, hEq0, hwEq⟩ := hbtvr0.fieldNat_inv hrxFn
    cases hEq0
    exact ⟨by omega, by rw [hwEq, Nat.sub_add_cancel hpos]⟩
  cases hl : offs.lookup x with
  | none =>
    simp only [hl] at hsd
    obtain ⟨e1, s1, hco, hsd⟩ := bBind_step_inv hsd
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hsd
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsd
    obtain ⟨hnLim, hbtvr', ext', hwNx⟩ := hnx hco ev
    refine ⟨hnLim, hbtvr', ext', fun baseNm d ho => ?_⟩
    cases target with
    | bigNat => simp at ho
    | base rb =>
      cases rb <;> simp at ho
      obtain ⟨rfl, rfl⟩ := ho
      exact ⟨Or.inl rfl, hwNx⟩
  | some bd =>
    rcases bd with ⟨base0, d0⟩
    simp only [hl] at hsd
    by_cases hlt : d0 < 256
    · simp only [hlt, ↓reduceIte] at hsd
      obtain ⟨e1, s1, hco, hsd⟩ := bBind_step_inv hsd
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hsd
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsd
      obtain ⟨n', hρ', hnLim, hbase⟩ := hoffs x base0 d0 hl
      rw [hρx, Option.some.injEq] at hρ'; cases hρ'
      have hnFb : n < rx.fieldBound := hfbOfLim hnLim
      obtain ⟨v', hv'Eq, hbtvr', ext'⟩ :=
        eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
          (Q := fun v => v = .lit (.nat (n - 1)))
          (fun w0 hm evSub => by
            simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
            obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evSub
            obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evL
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
            obtain ⟨hndLt, rfl⟩ := hbase vl hloc
            simp only [evalBinOp, Except.ok.injEq] at hsub
            rw [← hsub]
            have hle : d0 + 1 ≤ n + d0 := by omega
            rw [← Nat.cast_sub hle]
            have hsubEq : n + d0 - (d0 + 1) = n - 1 := by omega
            rw [hsubEq]
            exact ⟨.lit (.nat (n - 1)), rfl, .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), Heap.Extends.refl _⟩)
          (fun _ heq => heq ▸ hTarget)
      subst hv'Eq
      refine ⟨hnLim, hbtvr', ext', fun baseNm d ho => ?_⟩
      cases target with
      | bigNat => simp at ho
      | base rb =>
        cases rb <;> simp at ho
        obtain ⟨rfl, rfl⟩ := ho
        refine ⟨Or.inr (List.mem_map.mpr ⟨(x, (base0, d0)), mem_of_lookup_eq_some hl, rfl⟩), fun w hloc => ?_⟩
        obtain ⟨hndLt, hwEq⟩ := hbase w hloc
        have haddEq : n - 1 + (d0 + 1) = n + d0 := by omega
        exact ⟨by omega, by rw [haddEq]; exact hwEq⟩
    · simp only [hlt, ↓reduceIte] at hsd
      obtain ⟨e1, s1, hco, hsd⟩ := bBind_step_inv hsd
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hsd
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsd
      obtain ⟨hnLim, hbtvr', ext', hwNx⟩ := hnx hco ev
      refine ⟨hnLim, hbtvr', ext', fun baseNm d ho => ?_⟩
      cases target with
      | bigNat => simp at ho
      | base rb =>
        cases rb <;> simp at ho
        obtain ⟨rfl, rfl⟩ := ho
        exact ⟨Or.inl rfl, hwNx⟩

/-- Evaluating `.load (vE nx)` for a pointer-boxed `.base (.data d)` local dereferences
to its unboxed `D<d>` node (`BTVRDataNode`) at the unchanged heap `h`. -/
private theorem evalExprN_load_ptr_data_b {world : World F} {dDepth : Nat}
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
  simp [loadValue, hatA, htyEq] at hload
  subst hload
  exact ⟨rfl, v, hρx, hnd0⟩

omit [Field F] [DecidableEq F] in
private theorem tRhsBigE_proj_obj_inv {cx : BigCx} {vm : BVarMap} {nz : List Var} {offs : OffMap}
    {loaded : LoadedMap} {x : Var} {c : CtorKey} {i : Nat} {target : BigRep}
    {st st' : BState} {res : Lower.Expr} {xOff? : Option (String × Nat)} {nx : String}
    (hlook : vm.lookup x = some (nx, .base .obj))
    (hrhs : tRhsBigE cx vm nz offs loaded (.proj x c i) target st = .ok ((res, xOff?), st')) :
    (cx.base.P.known.natSucc = some c ∧ i = 0 ∧
      ∃ (s5 : BState) (qn qbn : String) (tr : Lower.Expr),
        s5.needKlimbsToObj = true ∧
        isTrapExpr tr ∧
        coerceBigE cx (.base .obj) target
          (matchE (vE nx)
            [(pN (.bind qn),
              matchE (vE qn) [(.literal 0, tr), (.wildcard, natE (subE (vE qn) (litE 1)))]),
             (pC "BN" [.bind qbn],
              matchE (callE "KernelPrim::klimbs_is_zero" [vE qbn])
                [(.literal 0, callE "klimbs_to_obj" [callE "KernelPrim::klimbs_dec" [vE qbn]]), (.wildcard, tr)]),
             (.wildcard, tr)]) s5 = .ok (res, st') ∧
        xOff? = none) ∨
    ((cx.base.P.known.natSucc == some c && i == 0) = false ∧
      ∃ (s1 : BState),
        coerceBigE cx (.base .obj) target (Lower.projE ⟨cx.base.P⟩ nx c i) s1 = .ok (res, st') ∧
        xOff? = none) := by
  unfold tRhsBigE at hrhs
  simp only [hlook] at hrhs
  obtain ⟨_, s1, _, hrhs⟩ := bBind_step_inv hrhs
  split at hrhs
  · rename_i hsc
    obtain ⟨_, s2, hm2, hrhs⟩ := bBind_step_inv hrhs
    obtain ⟨qn, s3, hqn, hrhs⟩ := bBind_step_inv hrhs
    obtain ⟨qbn, s4, hqbn, hrhs⟩ := bBind_step_inv hrhs
    obtain ⟨tr, s5, htr, hrhs⟩ := bBind_step_inv hrhs
    obtain ⟨e1, s6, hco, hrhs⟩ := bBind_step_inv hrhs
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
    obtain ⟨htrp, htrLe⟩ := bTrapE_poly_isTrap htr (fun _ _ _ => rfl)
      (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
    obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hqn (fun _ => rfl)
    obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hqbn (fun _ => rfl)
    have hs2 : s2.needKlimbsToObj = true := by
      have aux : ∀ (fM : BLowerM Unit), fM s1 = .ok ((), s2) →
          (∀ s, fM s = .ok ((), { s with
            needBigNat := true, needKlimbsToObj := true,
            base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
          s2.needKlimbsToObj = true := fun fM hf hd => by
        rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
      exact aux _ hm2 (fun _ => rfl)
    simp only [Bool.and_eq_true, beq_iff_eq] at hsc
    exact Or.inl ⟨hsc.1, hsc.2, s5, _, _, tr, htrLe.flags.needKlimbsToObj hs2, htrp, hco, rfl⟩
  · rename_i hsc
    obtain ⟨e1, s2, hco, hrhs⟩ := bBind_step_inv hrhs
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
    exact Or.inr ⟨Bool.eq_false_iff.mpr hsc, s1, hco, rfl⟩

/-- Backward simulation of `BigNatLower.tRhsBigE` for non-call right-hand sides
(`.arg`, `.ctor`, `.proj`, `.prim`), together with `ValOk` and the `OffsRel` witness for `xOff?`. -/
theorem eval_tRhsBigE_noncall {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {fid : FunId} {xBind : Var}
    {vm : BVarMap} {nz : List Var} {offs : OffMap} {loaded : LoadedMap} {rhs : Rhs}
    {st st' : BState} {res : Lower.Expr} {xOff? : Option (String × Nat)}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hallow : bigAllowedRhs P (bigFast P cert) rhs = true)
    (hRhsOk : Fir.Shape.RhsOk P cert (cert.fn fid) rhs ((cert.fn fid).var xBind))
    (hEnvOk : Fir.Shape.EnvOk cert dummyEnc (cert.fn fid) ρ)
    (hvmCore : ∀ p ∈ vm, isBigCoreRep p.2.2 = true)
    (hvmRep : ∀ y ny ry, vm.lookup y = some (ny, ry) →
      ry = varBigRep cert plan (bigFast P cert) fid y ∧
      (bigFast P cert).repOf ((cert.fn fid).var y) =
        repOf P cert (scanFeatures P) ((cert.fn fid).var y))
    (_hlocVm : AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1))
    (hrepBind : (bigFast P cert).repOf ((cert.fn fid).var xBind) =
      repOf P cert (scanFeatures P) ((cert.fn fid).var xBind))
    (htCore : isBigCoreRep (varBigRep cert plan (bigFast P cert) fid xBind) = true)
    (hrhs : tRhsBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm nz offs loaded rhs (varBigRep cert plan (bigFast P cert) fid xBind) st = .ok ((res, xOff?), st'))
    (hdem : DemandLe st'.base.demand lp.demand)
    (hfl : BFlagsLe st' ps.stFinal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hnz : NzRel ρ nz)
    (hoffs : OffsRel ρ locals offs)
    (hloaded : BLoadedRel P cert plan (bigFast P cert) h ρ vm locals loaded)
    (hnotCall : ∀ f as, rhs ≠ .call f as)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hPrim : ∀ {op : Prim} {as : List Arg},
      rhs = .prim op as →
      bigAllowedPrim op = true →
      tPrimBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
        vm op as (varBigRep cert plan (bigFast P cert) fid xBind) st = .ok (res, st') →
      (∀ v, Fir.evalRhs P ρ (.prim op as) = .ok v →
        BCoerceTargetOk P cert (scanFeatures P) (varBigRep cert plan (bigFast P cert) fid xBind) v) →
      ∃ v, Fir.evalRhs P ρ (.prim op as) = .ok v ∧
        BTVR P cert plan (bigFast P cert) h' (varBigRep cert plan (bigFast P cert) fid xBind) v r ∧
        Heap.Extends h h') :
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
  have hfok := bigCoreProgram_fastOk hbc
  have hdn := fastRepEnvOk_dataCtorsNodup hfok
  have hnd := ps.namesNd
  have kp : KernelPrimContracts world := lw.kprim ps.planNe
  have hTargetOfRhs : ∀ v, Fir.evalRhs P ρ rhs = .ok v → BCoerceTargetOk P cert feat target v :=
    fun v hv => BCoerceTargetOk.of_valOk_var (Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hv) hrepBind
  change tRhsBigE cx vm nz offs loaded rhs target st = .ok ((res, xOff?), st') at hrhs
  cases rhs with
  | call f as => exact False.elim (hnotCall f as rfl)
  | arg a =>
    unfold tRhsBigE at hrhs
    obtain ⟨e1, s1, ha, hrhs⟩ := bBind_step_inv hrhs
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
    obtain ⟨v, haEv, hbtvr, ext⟩ :=
      eval_tArgBigE fc lw ps hbc hwf ha hvmCore htCore hdem hfl henv ev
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
          simp only [Arg.eval] at haEv
          rw [hρx, Option.some.injEq] at haEv; subst haEv
          exact ⟨Or.inr (List.mem_map.mpr ⟨(x, (baseNm, d)), mem_of_lookup_eq_some ho, rfl⟩),
            n, rfl, hn, hbase⟩
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => simp [htg] at ho
  | ctor c as =>
    have hceEq : fast.ctorEntry? P c.key = ctorEntry? P c.key := by
      simpa [bigAllowedRhs, beq_iff_eq] using hallow
    unfold tRhsBigE at hrhs
    cases hce : cx.fast.ctorEntry? cx.base.P c.key with
    | none => simp only [hce] at hrhs; exact False.elim (except_err_elim hrhs rfl)
    | some ie =>
      rcases ie with ⟨idx, entry⟩
      simp only [hce] at hrhs
      by_cases har : (as.length == entry.arity && c.arity == entry.arity) = true
      · simp only [har, ↓reduceIte] at hrhs
        simp only [Bool.and_eq_true, beq_iff_eq] at har
        obtain ⟨hasLen, hcAr⟩ := har
        have hceStd : ctorEntry? P c.key = some (idx, entry) := hceEq.symm.trans hce
        obtain ⟨hget, hkey⟩ := ctorEntry?_sound hceStd
        cases htg : target with
        | base rb =>
          cases rb with
          | «enum» ind =>
            simp only [htg, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
            have hrepEnum : repOf P cert feat ((cert.fn fid).var xBind) = .enum ind :=
              hrepBind.symm.trans (varBigRep_eq_base_inv htg)
            have ⟨hσEq, _⟩ := repOf_eq_enum_inv_b hrepEnum
            rw [hσEq] at hRhsOk
            obtain ⟨ks, rfl, hE, hcMem⟩ := rhsOk_ctor_enum_inv_b hRhsOk
            simp only [qualifyExprF, qualifyExpr, qualifyName_enumName, Option.map_some,
              Aiur.Generic.Expr.map, List.map_nil] at ev
            obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
            cases hargs
            have har0 : entry.arity = 0 := by simpa using hasLen.symm
            have hEval : Fir.evalRhs P ρ (.ctor c []) = .ok (.ctor c []) := by
              simp [Fir.evalRhs, Fir.evalArgs, hcAr, har0]
            refine ⟨.ctor c [], hEval, hσEq ▸ Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
              ?_, Heap.Extends.refl _, fun _ _ ho => by cases ho⟩
            change BTVR P cert plan fast h target (.ctor c []) (.construct (enumQName ind) (ctorNameOf idx entry.key) [])
            rw [htg, hkey]
            exact .enumVal hE hcMem hget hkey har0
          | data d =>
            simp only [htg] at hrhs
            cases hD : cx.fast.datasArr[d]? with
            | none =>
              simp only [hD] at hrhs
              exact False.elim (except_err_elim hrhs rfl)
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
                    dataCtorIdxPub D c.key = some (ci, fl) ∧
                    ((as.zip fl).zipIdx.mapM (m := BLowerM) fun ((a, sh), fi) => do
                      let fr := cx.dataFieldRep d ci fi sh
                      let ae ← tArgBigE cx vm a fr
                      pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae else ae)) st = .ok (fes, st') ∧
                    res = (if cx.isPtrData d then Aiur.Generic.Expr.store (.construct (dataName d) (some []) (ctorNameOf idx entry.key) fes)
                           else .construct (dataName d) (some []) (ctorNameOf idx entry.key) fes) ∧
                    xOff? = none := by
                intro fD errM mkRes h0 hfD ⟨msg, herr⟩ hmk
                rw [hfD] at h0
                cases hci : dataCtorIdxPub D c.key with
                | none =>
                  simp only [hci] at h0
                  rw [herr] at h0; cases h0
                | some cifl =>
                  rcases cifl with ⟨ci, fl⟩
                  simp only [hci] at h0
                  obtain ⟨fes, sF, hmap, h0⟩ := bBind_step_inv h0
                  rw [hmk] at h0
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h0
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
                  exact ⟨ci, fl, fes, rfl, hmap, rfl, rfl⟩
              obtain ⟨ci, fl, fes, hci, hmap, rfl, rfl⟩ :=
                hStepData hrhs
                  (dataCtorIdx_poly _ fun _ _ => ⟨_, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩)
                  ⟨_, rfl⟩ (fun _ _ => rfl)
              obtain ⟨D2, hD2, hctEq⟩ := fastRepEnvOk_datasArr_some_inv hfok hD
              have hciGet : D2.ctors[ci]? = some (c.key, fl) := hctEq ▸ dataCtorIdxPub_sound hci
              have hflMem : (c.key, fl) ∈ D2.ctors := List.mem_of_getElem? hciGet
              have hrepData : repOf P cert feat ((cert.fn fid).var xBind) = .data d :=
                hrepBind.symm.trans (varBigRep_eq_base_inv htg)
              have ⟨hσEq, _⟩ := repOf_eq_data_inv_b hrepData
              rw [hσEq] at hRhsOk
              obtain ⟨D', fl', hD', hcMem', hargsOk⟩ := rhsOk_ctor_data_inv_b hRhsOk
              rw [hD2, Option.some.injEq] at hD'; subst hD'
              have hflEq : fl' = fl := hwf d D2 hD2 c.key fl' fl hcMem' hflMem
              subst fl'
              have ⟨hPre, ws, hargsEv, hwrap⟩ : ∃ hPre ws,
                  EvalArgsN world dDepth [] locals (fes.map (qualifyExprF F)) h ws hPre ∧
                  ((fast.isPtrData d = false ∧ h' = hPre ∧
                      r = .construct (dataQName d) (ctorNameOf idx entry.key) ws) ∨
                   (fast.isPtrData d = true ∧
                      h' = hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) ws] ∧
                      r = .ptr (.enum (dataQName d)) hPre.length)) := by
                cases hptr : fast.isPtrData d with
                | false =>
                  simp only [cx, BigCx.isPtrData, hptr, Bool.false_eq_true, ↓reduceIte, qualifyExprF,
                    qualifyExpr, qualifyName_dataName, Option.map_some, Aiur.Generic.Expr.map, List.map_map] at ev
                  obtain ⟨ws, hargsEv, rfl⟩ := evalExprN_construct_inv ev
                  exact ⟨h', ws, hargsEv, Or.inl ⟨rfl, rfl, rfl⟩⟩
                | true =>
                  simp only [cx, BigCx.isPtrData, hptr, ↓reduceIte, qualifyExprF, qualifyExpr,
                    qualifyName_dataName, Option.map_some, Aiur.Generic.Expr.map, List.map_map] at ev
                  obtain ⟨wNode, hPre, evNode, rfl, rfl⟩ := evalExprN_store_inv ev
                  obtain ⟨ws, hargsEv, rfl⟩ := evalExprN_construct_inv evNode
                  exact ⟨hPre, ws, hargsEv, Or.inr ⟨rfl, rfl, by simp only [Value.type]⟩⟩
              have hfieldEv :
                  ∀ (as' : List Arg) (fl0 : List Shape) (start : Nat) (sA sB : BState)
                    (es' : List Lower.Expr) (hA hB : Heap F) (ws' : List (SourceValue F)),
                    (∀ sh ∈ fl0, sh ∈ fl) →
                    Fir.Shape.ArgsOk (cert.fn fid) as' fl0 →
                    (((as'.zip fl0).zipIdx start).mapM (m := BLowerM) fun ((a0, sh), fi) => do
                      let fr := cx.dataFieldRep d ci fi sh
                      let ae ← tArgBigE cx vm a0 fr
                      pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae else ae)) sA =
                      .ok (es', sB) →
                    DemandLe sB.base.demand lp.demand →
                    BFlagsLe sB ps.stFinal →
                    BEnvRel P cert plan fast hA vm ρ locals →
                    EvalArgsN world dDepth [] locals (es'.map (qualifyExprF F)) hA ws' hB →
                    ∃ vs', Fir.evalArgs ρ as' = some vs' ∧
                      BTVRDataFields P cert plan fast hB d ci start fl0 vs' ws' ∧ Heap.Extends hA hB := by
                intro as'; induction as' with
                | nil =>
                  intro fl0 start sA sB es' hA hB ws' _ haOk hm0 _ _ _ evA
                  cases haOk
                  simp only [List.zip_nil_left, List.zipIdx_nil, List.mapM, List.mapM.loop, pure,
                    StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
                  obtain ⟨rfl, rfl⟩ := hm0
                  cases evA
                  exact ⟨[], rfl, .nil, Heap.Extends.refl _⟩
                | cons a0 at_ iha =>
                  intro fl0 start sA sB es' hA hB ws' hsub haOk hm0 hdemB hflB henvA evA
                  cases haOk with | @cons _ sh _ sht ha1 haRest =>
                  simp only [List.zip_cons_cons, List.zipIdx_cons, List.mapM_cons] at hm0
                  obtain ⟨fe1, sMid, hfe1, hm0⟩ := bBind_step_inv hm0
                  obtain ⟨fet, sEnd, hfet, hm0⟩ := bBind_step_inv hm0
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
                  obtain ⟨rfl, rfl⟩ := hm0
                  obtain ⟨ae, sMid', hae, hfe1⟩ := bBind_step_inv hfe1
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfe1
                  obtain ⟨rfl, rfl⟩ := hfe1
                  have hleRest : BStateLe sMid' sEnd := by
                    have aux : ∀ (prs : List ((Arg × Shape) × Nat)) (x0 x1 : BState) (es0 : List Lower.Expr),
                        (prs.mapM (m := BLowerM) fun ((a1, sh1), fi1) => do
                          let fr := cx.dataFieldRep d ci fi1 sh1
                          let ae1 ← tArgBigE cx vm a1 fr
                          pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae1 else ae1)) x0 =
                          .ok (es0, x1) → BStateLe x0 x1 := by
                      intro prs; induction prs with
                      | nil =>
                        intro x0 x1 es0 hm'; simp only [List.mapM, List.mapM.loop, pure, StateT.pure,
                          Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'
                        obtain ⟨_, rfl⟩ := hm'; exact BStateLe.refl _
                      | cons p0 pt0 ihp0 =>
                        intro x0 x1 es0 hm'; rw [List.mapM_cons] at hm'
                        obtain ⟨_, xa, hxa, hm'⟩ := bBind_step_inv hm'
                        obtain ⟨_, xb, hxb, hm'⟩ := bBind_step_inv hm'
                        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'
                        obtain ⟨_, rfl⟩ := hm'
                        obtain ⟨_, xa', hae', hxa⟩ := bBind_step_inv hxa
                        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hxa
                        obtain ⟨_, rfl⟩ := hxa
                        exact (tArgBigE_spec hae').1.trans (ihp0 xa' xb _ hxb)
                    exact aux _ sMid' sEnd fet hfet
                  simp only [List.map_cons] at evA
                  cases evA with | cons ev1 evRest =>
                  rename_i w1 hMid wsRest
                  obtain ⟨hrepSh, hcoreSh⟩ :=
                    (fastRepEnvOk_dataField hfok hD2 hflMem).2 sh (hsub sh List.mem_cons_self)
                  have hcoreFr : isBigCoreRep (bigDataFieldRep plan fast d ci start sh) = true := by
                    unfold bigDataFieldRep; rw [hrepSh]
                    cases hrc : repOf P cert feat sh with
                    | nat _ =>
                      by_cases hb : plan.isBigDataField d ci start = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
                    | _ => rw [hrc] at hcoreSh; exact hcoreSh
                  have hfrEq : cx.dataFieldRep d ci start sh = bigDataFieldRep plan fast d ci start sh := rfl
                  have hptrEq : cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci start sh) =
                      bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci start sh) := by
                    rw [hfrEq]; unfold BigCx.dataFieldNeedsPtr bigDataFieldNeedsPtr
                    cases bigDataFieldRep plan fast d ci start sh <;> rfl
                  cases hp : bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci start sh) with
                  | false =>
                    rw [hptrEq, hp] at ev1
                    simp only [Bool.false_eq_true, ↓reduceIte] at ev1
                    obtain ⟨v1, hv1Ev, hbtvr1, ext1⟩ :=
                      eval_tArgBigE fc lw ps hbc hwf hae hvmCore hcoreFr
                        (hleRest.base.demand.trans hdemB) (hleRest.flags.trans hflB) henvA ev1
                        (fun v hv => BCoerceTargetOk.of_valOk_field (Fir.Proof.Shape.argSound hEnvOk ha1 hv) hrepSh)
                    obtain ⟨vsRest, hvsRest, hdfRest, extRest⟩ :=
                      iha sht (start + 1) sMid' sEnd fet hMid hB wsRest
                        (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs'))
                        haRest hfet hdemB hflB (henvA.extend ext1) evRest
                    refine ⟨v1 :: vsRest, ?_, .consInline hp (hbtvr1.extend extRest) hdfRest, ext1.trans extRest⟩
                    rw [Fir.evalArgs_cons, hv1Ev, hvsRest]; rfl
                  | true =>
                    rw [hptrEq, hp] at ev1
                    simp only [↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev1
                    obtain ⟨wTyped, hPre1, evTy, rfl, rfl⟩ := evalExprN_store_inv ev1
                    obtain ⟨v1, hv1Ev, hbtvr1, ext1⟩ :=
                      eval_tArgBigE fc lw ps hbc hwf hae hvmCore hcoreFr
                        (hleRest.base.demand.trans hdemB) (hleRest.flags.trans hflB) henvA evTy
                        (fun v hv => BCoerceTargetOk.of_valOk_field (Fir.Proof.Shape.argSound hEnvOk ha1 hv) hrepSh)
                    have extSt : Heap.Extends hA (hPre1 ++ [wTyped]) :=
                      ext1.trans (Heap.Extends.append_right hPre1 [wTyped])
                    obtain ⟨vsRest, hvsRest, hdfRest, extRest⟩ :=
                      iha sht (start + 1) sMid' sEnd fet (hPre1 ++ [wTyped]) hB wsRest
                        (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs'))
                        haRest hfet hdemB hflB (henvA.extend extSt) evRest
                    have hatAddr : hB[hPre1.length]? = some wTyped := extRest.getElem?_eq (by simp)
                    refine ⟨v1 :: vsRest, ?_,
                      .consPtr hp hatAddr (hbtvr1.extend ((Heap.Extends.append_right hPre1 [wTyped]).trans extRest)) hdfRest,
                      extSt.trans extRest⟩
                    rw [Fir.evalArgs_cons, hv1Ev, hvsRest]; rfl
              obtain ⟨vs, hvsEv, hdf, ext⟩ :=
                hfieldEv as fl 0 st st' fes h hPre ws (fun _ hx => hx) hargsOk hmap hdem hfl henv hargsEv
              have ⟨hvsFl, _⟩ := hdf.length_eq
              have hvsLen : vs.length = as.length := by
                have auxLen : ∀ (as0 : List Arg) (vs0 : List Fir.Val), Fir.evalArgs ρ as0 = some vs0 → vs0.length = as0.length := by
                  intro as0; induction as0 with
                  | nil => intro vs0 h0; cases h0; rfl
                  | cons a0 at0 iha0 =>
                    intro vs0 h0; simp only [Fir.evalArgs] at h0
                    cases ha0 : a0.eval ρ <;> cases htl : Fir.evalArgs ρ at0 <;> simp [ha0, htl] at h0
                    subst h0; simp [iha0 _ htl]
                exact auxLen as vs hvsEv
              have hEval : Fir.evalRhs P ρ (.ctor c as) = .ok (.ctor c vs) := by
                simp [Fir.evalRhs, hvsEv, hvsLen, hasLen, hcAr]
              rcases hwrap with ⟨hnp, rfl, rfl⟩ | ⟨hp, rfl, rfl⟩
              · refine ⟨.ctor c vs, hEval, hσEq ▸ Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
                  ?_, ext, fun _ _ ho => by cases ho⟩
                change BTVR P cert plan fast _ target _ _
                rw [htg, hkey]
                exact .dataVal hnp hD2 hciGet hget hkey (by omega) (by omega) hdf
              · have extSt : Heap.Extends hPre (hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) ws]) :=
                  Heap.Extends.append_right hPre _
                have hat : (hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) ws])[hPre.length]? =
                    some (.construct (dataQName d) (ctorNameOf idx entry.key) ws) := by simp
                refine ⟨.ctor c vs, hEval, hσEq ▸ Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
                  ?_, ext.trans extSt, fun _ _ ho => by cases ho⟩
                change BTVR P cert plan fast _ target _ _
                rw [htg]
                exact .dataPtrVal hp (by rw [← hkey]; exact hat) hD2 hciGet hget hkey
                  (by omega) (by omega) (hdf.extend extSt)
          | irr | nat _ | w8 | w16 | w32 | w64 | obj =>
            simp only [htg] at hrhs
            obtain ⟨_, sM, _, hrhs⟩ := bBind_step_inv hrhs
            obtain ⟨argEs, sA, hmap, hrhs⟩ := bBind_step_inv hrhs
            obtain ⟨e0, sE, hco, hrhs⟩ := bBind_step_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
            have hleCo := (coerceBigE_spec hco).1
            have hObjEv :
                ∀ (as' : List Arg) (s0 s1 : BState) (es' : List Lower.Expr)
                  (hA hB : Heap F) (ps0 : List (SourceValue F)),
                  (as'.mapM (m := BLowerM) fun a0 => do
                    pure (Aiur.Generic.Expr.store (← tArgBigE cx vm a0 (.base .obj)))) s0 = .ok (es', s1) →
                  DemandLe s1.base.demand lp.demand →
                  BFlagsLe s1 ps.stFinal →
                  BEnvRel P cert plan fast hA vm ρ locals →
                  EvalArgsN world dDepth [] locals (es'.map (qualifyExprF F)) hA ps0 hB →
                  ∃ vs', Fir.evalArgs ρ as' = some vs' ∧
                    BVRs P objQName bytesQName hB vs' ps0 ∧ Heap.Extends hA hB := by
              intro as'; induction as' with
              | nil =>
                intro s0 s1 es' hA hB ps0 hm0 _ _ _ evA
                simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at hm0
                obtain ⟨rfl, rfl⟩ := hm0; cases evA; exact ⟨[], rfl, .nil, Heap.Extends.refl _⟩
              | cons a0 at_ iha =>
                intro s0 s1 es' hA hB ps0 hm0 hdem1 hfl1 henvA evA
                rw [List.mapM_cons] at hm0
                obtain ⟨e1, sMid, h1, hm0⟩ := bBind_step_inv hm0
                obtain ⟨et, sEnd, h2, hm0⟩ := bBind_step_inv hm0
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
                obtain ⟨rfl, rfl⟩ := hm0
                obtain ⟨ae, sMid', hae, h1⟩ := bBind_step_inv h1
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
                obtain ⟨rfl, rfl⟩ := h1
                have hleRest : BStateLe sMid' sEnd := by
                  have aux : ∀ (l0 : List Arg) (x0 x1 : BState) (es0 : List Lower.Expr),
                      (l0.mapM (m := BLowerM) fun a1 => do
                        pure (Aiur.Generic.Expr.store (← tArgBigE cx vm a1 (.base .obj)))) x0 = .ok (es0, x1) →
                      BStateLe x0 x1 := by
                    intro l0; induction l0 with
                    | nil =>
                      intro x0 x1 es0 hm'; simp only [List.mapM, List.mapM.loop, pure, StateT.pure,
                        Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'
                      obtain ⟨_, rfl⟩ := hm'; exact BStateLe.refl _
                    | cons a1 at1 ih1 =>
                      intro x0 x1 es0 hm'; rw [List.mapM_cons] at hm'
                      obtain ⟨_, xa, hxa, hm'⟩ := bBind_step_inv hm'
                      obtain ⟨_, xb, hxb, hm'⟩ := bBind_step_inv hm'
                      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'
                      obtain ⟨_, rfl⟩ := hm'
                      obtain ⟨_, xa', hae', hxa⟩ := bBind_step_inv hxa
                      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hxa
                      obtain ⟨_, rfl⟩ := hxa
                      exact (tArgBigE_spec hae').1.trans (ih1 xa' xb _ hxb)
                  exact aux at_ sMid' sEnd et h2
                simp only [List.map_cons] at evA
                cases evA with | cons evSt evRest =>
                rename_i p1 hMid psRest
                simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSt
                obtain ⟨wObj, hPre, evObj, rfl, rfl⟩ := evalExprN_store_inv evSt
                obtain ⟨v1, hv1Ev, hbtvr1, ext1⟩ :=
                  eval_tArgBigE fc lw ps hbc hwf hae hvmCore rfl
                    (hleRest.base.demand.trans hdem1) (hleRest.flags.trans hfl1) henvA evObj (fun _ _ => trivial)
                have hvr1 := BTVR_obj_inv hbtvr1
                have extSt : Heap.Extends hA (hPre ++ [wObj]) :=
                  ext1.trans (Heap.Extends.append_right hPre [wObj])
                obtain ⟨vsRest, hvsRest, hvrsRest, extRest⟩ :=
                  iha sMid' sEnd et (hPre ++ [wObj]) hB psRest h2 hdem1 hfl1 (henvA.extend extSt) evRest
                have htype : wObj.type = .enum objQName := hvr1.type_eq
                have hatAddr : hB[hPre.length]? = some wObj := extRest.getElem?_eq (by simp)
                refine ⟨v1 :: vsRest, ?_, ?_, extSt.trans extRest⟩
                · rw [Fir.evalArgs_cons, hv1Ev, hvsRest]; rfl
                · rw [htype]
                  exact .cons hatAddr (hvr1.extend ((Heap.Extends.append_right hPre [wObj]).trans extRest)) hvrsRest
            obtain ⟨v, hvEval, hbtvr, ext⟩ :=
              eval_coerceBigE fc lw ps hbc hwf hco rfl (htg ▸ htCore) hdem hfl ev
                (Q := fun v => Fir.evalRhs P ρ (.ctor c as) = .ok v)
                (fun w0 hm evMk => by
                  simp only [mk, qualifyExprF, qualifyExpr, Lower.qualifyName_obj, Option.map_some,
                    Aiur.Generic.Expr.map, List.map_map] at evMk
                  obtain ⟨ps0, hargsEv, rfl⟩ := evalExprN_construct_inv evMk
                  obtain ⟨vs, hvsEv, hvrs, ext1⟩ :=
                    hObjEv as sM sA argEs h hm ps0 hmap (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv hargsEv
                  have hvsLen : vs.length = as.length := by
                    have auxLen : ∀ (as0 : List Arg) (vs0 : List Fir.Val), Fir.evalArgs ρ as0 = some vs0 → vs0.length = as0.length := by
                      intro as0; induction as0 with
                      | nil => intro vs0 h0; cases h0; rfl
                      | cons a0 at0 iha0 =>
                        intro vs0 h0; simp only [Fir.evalArgs] at h0
                        cases ha0 : a0.eval ρ <;> cases htl : Fir.evalArgs ρ at0 <;> simp [ha0, htl] at h0
                        subst h0; simp [iha0 _ htl]
                    exact auxLen as vs hvsEv
                  have hEval : Fir.evalRhs P ρ (.ctor c as) = .ok (.ctor c vs) := by
                    simp [Fir.evalRhs, hvsEv, hvsLen, hasLen, hcAr]
                  rw [hkey]
                  exact ⟨.ctor c vs, hEval, .obj (.ctor hget hkey (by rw [hvsLen, hasLen]) hvrs), ext1⟩)
                (fun v hv => htg ▸ hTargetOfRhs v hv)
            exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval,
              (by change BTVR P cert plan fast _ target _ _; rw [htg]; exact hbtvr), ext,
              fun _ _ ho => by cases ho⟩
        | bigNat =>
          simp only [htg] at hrhs
          obtain ⟨_, sM, _, hrhs⟩ := bBind_step_inv hrhs
          obtain ⟨argEs, sA, hmap, hrhs⟩ := bBind_step_inv hrhs
          obtain ⟨e0, sE, hco, hrhs⟩ := bBind_step_inv hrhs
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
          have hleCo := (coerceBigE_spec hco).1
          have hObjEv :
              ∀ (as' : List Arg) (s0 s1 : BState) (es' : List Lower.Expr)
                (hA hB : Heap F) (ps0 : List (SourceValue F)),
                (as'.mapM (m := BLowerM) fun a0 => do
                  pure (Aiur.Generic.Expr.store (← tArgBigE cx vm a0 (.base .obj)))) s0 = .ok (es', s1) →
                DemandLe s1.base.demand lp.demand →
                BFlagsLe s1 ps.stFinal →
                BEnvRel P cert plan fast hA vm ρ locals →
                EvalArgsN world dDepth [] locals (es'.map (qualifyExprF F)) hA ps0 hB →
                ∃ vs', Fir.evalArgs ρ as' = some vs' ∧
                  BVRs P objQName bytesQName hB vs' ps0 ∧ Heap.Extends hA hB := by
            intro as'; induction as' with
            | nil =>
              intro s0 s1 es' hA hB ps0 hm0 _ _ _ evA
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at hm0
              obtain ⟨rfl, rfl⟩ := hm0; cases evA; exact ⟨[], rfl, .nil, Heap.Extends.refl _⟩
            | cons a0 at_ iha =>
              intro s0 s1 es' hA hB ps0 hm0 hdem1 hfl1 henvA evA
              rw [List.mapM_cons] at hm0
              obtain ⟨e1, sMid, h1, hm0⟩ := bBind_step_inv hm0
              obtain ⟨et, sEnd, h2, hm0⟩ := bBind_step_inv hm0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
              obtain ⟨rfl, rfl⟩ := hm0
              obtain ⟨ae, sMid', hae, h1⟩ := bBind_step_inv h1
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              have hleRest : BStateLe sMid' sEnd := by
                have aux : ∀ (l0 : List Arg) (x0 x1 : BState) (es0 : List Lower.Expr),
                    (l0.mapM (m := BLowerM) fun a1 => do
                      pure (Aiur.Generic.Expr.store (← tArgBigE cx vm a1 (.base .obj)))) x0 = .ok (es0, x1) →
                    BStateLe x0 x1 := by
                  intro l0; induction l0 with
                  | nil =>
                    intro x0 x1 es0 hm'; simp only [List.mapM, List.mapM.loop, pure, StateT.pure,
                      Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'
                    obtain ⟨_, rfl⟩ := hm'; exact BStateLe.refl _
                  | cons a1 at1 ih1 =>
                    intro x0 x1 es0 hm'; rw [List.mapM_cons] at hm'
                    obtain ⟨_, xa, hxa, hm'⟩ := bBind_step_inv hm'
                    obtain ⟨_, xb, hxb, hm'⟩ := bBind_step_inv hm'
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'
                    obtain ⟨_, rfl⟩ := hm'
                    obtain ⟨_, xa', hae', hxa⟩ := bBind_step_inv hxa
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hxa
                    obtain ⟨_, rfl⟩ := hxa
                    exact (tArgBigE_spec hae').1.trans (ih1 xa' xb _ hxb)
                exact aux at_ sMid' sEnd et h2
              simp only [List.map_cons] at evA
              cases evA with | cons evSt evRest =>
              rename_i p1 hMid psRest
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSt
              obtain ⟨wObj, hPre, evObj, rfl, rfl⟩ := evalExprN_store_inv evSt
              obtain ⟨v1, hv1Ev, hbtvr1, ext1⟩ :=
                eval_tArgBigE fc lw ps hbc hwf hae hvmCore rfl
                  (hleRest.base.demand.trans hdem1) (hleRest.flags.trans hfl1) henvA evObj (fun _ _ => trivial)
              have hvr1 := BTVR_obj_inv hbtvr1
              have extSt : Heap.Extends hA (hPre ++ [wObj]) :=
                ext1.trans (Heap.Extends.append_right hPre [wObj])
              obtain ⟨vsRest, hvsRest, hvrsRest, extRest⟩ :=
                iha sMid' sEnd et (hPre ++ [wObj]) hB psRest h2 hdem1 hfl1 (henvA.extend extSt) evRest
              have htype : wObj.type = .enum objQName := hvr1.type_eq
              have hatAddr : hB[hPre.length]? = some wObj := extRest.getElem?_eq (by simp)
              refine ⟨v1 :: vsRest, ?_, ?_, extSt.trans extRest⟩
              · rw [Fir.evalArgs_cons, hv1Ev, hvsRest]; rfl
              · rw [htype]
                exact .cons hatAddr (hvr1.extend ((Heap.Extends.append_right hPre [wObj]).trans extRest)) hvrsRest
          obtain ⟨v, hvEval, hbtvr, ext⟩ :=
            eval_coerceBigE fc lw ps hbc hwf hco rfl rfl hdem hfl ev
              (Q := fun v => Fir.evalRhs P ρ (.ctor c as) = .ok v)
              (fun w0 hm evMk => by
                simp only [mk, qualifyExprF, qualifyExpr, Lower.qualifyName_obj, Option.map_some,
                  Aiur.Generic.Expr.map, List.map_map] at evMk
                obtain ⟨ps0, hargsEv, rfl⟩ := evalExprN_construct_inv evMk
                obtain ⟨vs, hvsEv, hvrs, ext1⟩ :=
                  hObjEv as sM sA argEs h hm ps0 hmap (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv hargsEv
                have hvsLen : vs.length = as.length := by
                  have auxLen : ∀ (as0 : List Arg) (vs0 : List Fir.Val), Fir.evalArgs ρ as0 = some vs0 → vs0.length = as0.length := by
                    intro as0; induction as0 with
                    | nil => intro vs0 h0; cases h0; rfl
                    | cons a0 at0 iha0 =>
                      intro vs0 h0; simp only [Fir.evalArgs] at h0
                      cases ha0 : a0.eval ρ <;> cases htl : Fir.evalArgs ρ at0 <;> simp [ha0, htl] at h0
                      subst h0; simp [iha0 _ htl]
                  exact auxLen as vs hvsEv
                have hEval : Fir.evalRhs P ρ (.ctor c as) = .ok (.ctor c vs) := by
                  simp [Fir.evalRhs, hvsEv, hvsLen, hasLen, hcAr]
                rw [hkey]
                exact ⟨.ctor c vs, hEval, .obj (.ctor hget hkey (by rw [hvsLen, hasLen]) hvrs), ext1⟩)
              (fun _ _ => trivial)
          exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval,
            (by change BTVR P cert plan fast _ target _ _; rw [htg]; exact hbtvr), ext,
            fun _ _ ho => by cases ho⟩
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at hrhs
        obtain ⟨_, _, h1, _⟩ := bBind_step_inv hrhs
        exact False.elim (except_err_elim h1 rfl)
  | proj x c i =>
    have hceEq : fast.ctorEntry? P c = ctorEntry? P c := by
      simpa [bigAllowedRhs, beq_iff_eq] using hallow
    have hrhs0 := hrhs
    unfold tRhsBigE at hrhs
    cases hlook : vm.lookup x with
    | none => simp only [hlook] at hrhs; exact False.elim (except_err_elim hrhs rfl)
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hlook] at hrhs
      have hrxCore : isBigCoreRep rx = true := hvmCore (x, nx, rx) (mem_of_lookup_eq_some hlook)
      have ⟨hrxVar, hrepXFast⟩ := hvmRep x nx rx hlook
      cases rx with
      | bigNat =>
        by_cases hsc : (cx.base.P.known.natSucc == some c && i == 0) = true
        · simp only [hsc, ↓reduceIte] at hrhs
          simp only [Bool.and_eq_true, beq_iff_eq] at hsc
          obtain ⟨hns, rfl⟩ := hsc
          dsimp only [cx] at hns
          obtain ⟨_, s1, _, hrhs⟩ := bBind_step_inv hrhs
          by_cases hnzx : nz.contains x = true
          · simp only [hnzx, ↓reduceIte] at hrhs
            obtain ⟨e1, s2, hco, hrhs⟩ := bBind_step_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
            obtain ⟨n, hρx, hpos⟩ := hnz x (List.contains_iff_mem.mp hnzx)
            have hEval : Fir.evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat (n - 1))) := by
              cases n with
              | zero => omega
              | succ m => simp [Fir.evalRhs, hρx, Fir.Val.asCtor, hns, Sem.Result.ofOption]
            obtain ⟨v, hvEval, hbtvr, ext⟩ :=
              eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
                (Q := fun v => Fir.evalRhs P ρ (.proj x c 0) = .ok v)
                (fun w0 hm evDec => by
                  have hq : qualifyName "KernelPrim::klimbs_dec" = "KernelPrim::klimbs_dec" := rfl
                  simp only [callE, vE, qualifyExprF, qualifyExpr, hq, Option.map_some,
                    Aiur.Generic.Expr.map, List.map] at evDec
                  obtain ⟨_, vp, hm1, _, evV, hcal⟩ := evalExprN_call1_inv evDec
                  obtain ⟨hloc, _⟩ := evalExprN_var_inv evV
                  subst hm1
                  obtain ⟨v0, hρ0, hb0⟩ := henv.rel x nx .bigNat vp hlook hloc
                  rw [hρx, Option.some.injEq] at hρ0; subst hρ0
                  obtain ⟨n0, hEq0, hp0⟩ := BTVR_bigNat_inv hb0
                  cases hEq0
                  obtain ⟨ext1, hres⟩ := kp.nat_pred n vp h _ _ hp0 hcal.toEvalFn
                  exact ⟨.lit (.nat (n - 1)), hEval, .bigNat hres.toRepLimbs, ext1⟩)
                hTargetOfRhs
            exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, hbtvr, ext,
              fun _ _ ho => by cases ho⟩
          · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs
            obtain ⟨tr, s2, htr, hrhs⟩ := bBind_step_inv hrhs
            obtain ⟨e1, s3, hco, hrhs⟩ := bBind_step_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
            have htrp := (bTrapE_poly_isTrap htr (fun _ _ _ => rfl)
              (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1
            obtain ⟨v, hvEval, hbtvr, ext⟩ :=
              eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
                (Q := fun v => Fir.evalRhs P ρ (.proj x c 0) = .ok v)
                (fun w0 hm evMatch => by
                  obtain ⟨vz, hm1, evZ, hbr⟩ := evalExprN_match_lit_wild_inv evMatch
                  have hqZ : qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" := rfl
                  simp only [callE, vE, qualifyExprF, qualifyExpr, hqZ, Option.map_some,
                    Aiur.Generic.Expr.map, List.map] at evZ
                  obtain ⟨_, vp, hm0, _, evV, hcalZ⟩ := evalExprN_call1_inv evZ
                  obtain ⟨hloc, _⟩ := evalExprN_var_inv evV
                  subst hm0
                  obtain ⟨v0, hρx, hb0⟩ := henv.rel x nx .bigNat vp hlook hloc
                  obtain ⟨n, rfl, hp0⟩ := BTVR_bigNat_inv hb0
                  obtain ⟨rfl, _⟩ := kp.nat_is_zero n vp h _ _ hp0 hcalZ.toEvalFn
                  subst hm1
                  rcases hbr with ⟨hz0, evDec⟩ | ⟨_, evTr⟩
                  · have hpos : 0 < n := by
                      cases n with
                      | zero => simp at hz0
                      | succ _ => exact Nat.succ_pos _
                    have hqD : qualifyName "KernelPrim::klimbs_dec" = "KernelPrim::klimbs_dec" := rfl
                    simp only [callE, vE, qualifyExprF, qualifyExpr, hqD, Option.map_some,
                      Aiur.Generic.Expr.map, List.map] at evDec
                    obtain ⟨_, vp', hm0', _, evV', hcalD⟩ := evalExprN_call1_inv evDec
                    obtain ⟨hloc', _⟩ := evalExprN_var_inv evV'
                    subst hm0'
                    rw [hloc, Option.some.injEq, Prod.mk.injEq] at hloc'
                    obtain ⟨_, rfl⟩ := hloc'
                    obtain ⟨ext1, hres⟩ := kp.nat_pred n vp h _ _ hp0 hcalD.toEvalFn
                    have hEval : Fir.evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat (n - 1))) := by
                      cases n with
                      | zero => omega
                      | succ m => simp [Fir.evalRhs, hρx, Fir.Val.asCtor, hns, Sem.Result.ofOption]
                    exact ⟨.lit (.nat (n - 1)), hEval, .bigNat hres.toRepLimbs, ext1⟩
                  · exact False.elim (evalExprN_of_isTrapExpr htrp evTr))
                hTargetOfRhs
            exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, hbtvr, ext,
              fun _ _ ho => by cases ho⟩
        · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hrhs
          obtain ⟨tr, s1, htr, hrhs⟩ := bBind_step_inv hrhs
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
          have htrp := (bTrapE_poly_isTrap htr (fun _ _ _ => rfl)
            (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1
          exact False.elim (evalExprN_of_isTrapExpr htrp ev)
      | base rb =>
        cases rb with
        | w32 | w64 => simp [isBigCoreRep, isNatCoreRep] at hrxCore
        | irr | «enum» _ =>
          obtain ⟨tr, s1, htr, hrhs⟩ := bBind_step_inv hrhs
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
          have htrp := (bTrapE_poly_isTrap htr (fun _ _ _ => rfl)
            (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1
          exact False.elim (evalExprN_of_isTrapExpr htrp ev)
        | nat b | w8 | w16 =>
          by_cases hsc : (cx.base.P.known.natSucc == some c && i == 0) = true
          · simp only [hsc, ↓reduceIte] at hrhs
            simp only [Bool.and_eq_true, beq_iff_eq] at hsc
            obtain ⟨hns, rfl⟩ := hsc
            dsimp only [cx] at hns
            by_cases hnzx : nz.contains x = true
            · simp only [hnzx, ↓reduceIte] at hrhs
              obtain ⟨n, hρx, hpos⟩ := hnz x (List.contains_iff_mem.mp hnzx)
              have hEval : Fir.evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat (n - 1))) := by
                cases n with
                | zero => omega
                | succ m => simp [Fir.evalRhs, hρx, Fir.Val.asCtor, hns, Sem.Result.ofOption]
              obtain ⟨hnLim, hbtvr, ext, hoffW⟩ :=
                eval_stepDownBigNat_poly fc lw ps hbc hwf hrhs (fun _ _ _ _ _ _ _ => rfl)
                  hlook rfl (fun rb0 hrb0 => by
                    cases hrb0
                    exact hrepXFast.symm.trans (varBigRep_eq_base_inv hrxVar.symm))
                  hEnvOk htCore hdem hfl henv hoffs hρx hpos ev (hTargetOfRhs _ hEval)
              refine ⟨.lit (.nat (n - 1)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
                hbtvr, ext, fun baseNm d ho => ?_⟩
              obtain ⟨hmemBase, hbase⟩ := hoffW baseNm d ho
              refine ⟨?_, n - 1, rfl, by omega, hbase⟩
              rcases hmemBase with rfl | hmemO
              · exact Or.inl (List.mem_map.mpr ⟨(x, baseNm, _), mem_of_lookup_eq_some hlook, rfl⟩)
              · exact Or.inr hmemO
            · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs
              obtain ⟨tr, s1, htr, hrhs⟩ := bBind_step_inv hrhs
              obtain ⟨e1, s2, hco, hrhs⟩ := bBind_step_inv hrhs
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
              have htrp := (bTrapE_poly_isTrap htr (fun _ _ _ => rfl)
                (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1
              obtain ⟨v, hvEval, hbtvr, ext⟩ :=
                eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
                  (Q := fun v => Fir.evalRhs P ρ (.proj x c 0) = .ok v)
                  (fun w0 hm evMatch => by
                    obtain ⟨vx, hm1, evV, hbr⟩ := evalExprN_match_lit_wild_inv evMatch
                    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evV
                    obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evV
                    obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx _ vx hlook hloc
                    obtain ⟨n, hfb, hnLim, rfl, rfl⟩ := hbtvrX.fieldNat_inv rfl
                    rcases hbr with ⟨_, evTr⟩ | ⟨hne0, evSub⟩
                    · exact False.elim (evalExprN_of_isTrapExpr htrp evTr)
                    · have hpos : 0 < n := by
                        by_contra hle; have hn0 : n = 0 := by omega
                        exact hne0 (by simp [hn0])
                      simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
                      obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evSub
                      obtain ⟨hll, rfl⟩ := evalExprN_var_inv evL
                      rw [hloc, Option.some.injEq, Prod.mk.injEq] at hll
                      obtain ⟨_, rfl⟩ := hll
                      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
                      simp only [evalBinOp, Except.ok.injEq] at hsub
                      rw [← hsub, ← Nat.cast_sub hpos]
                      have hEval : Fir.evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat (n - 1))) := by
                        cases n with
                        | zero => omega
                        | succ m => simp [Fir.evalRhs, hρx, Fir.Val.asCtor, hns, Sem.Result.ofOption]
                      exact ⟨.lit (.nat (n - 1)), hEval,
                        .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), Heap.Extends.refl _⟩)
                  hTargetOfRhs
              exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, hbtvr, ext,
                fun _ _ ho => by cases ho⟩
          · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hrhs
            obtain ⟨tr, s1, htr, hrhs⟩ := bBind_step_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
            have htrp := (bTrapE_poly_isTrap htr (fun _ _ _ => rfl)
              (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1
            exact False.elim (evalExprN_of_isTrapExpr htrp ev)
        | data d =>
          cases hD : cx.fast.datasArr[d]? with
          | none => simp only [hD] at hrhs; exact False.elim (except_err_elim hrhs rfl)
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
                       if cx.isPtrData d then
                         match lookupLoaded loaded x d with
                         | some vx => vE vx
                         | none => .load (vE nx)
                       else vE nx
                     let pats := (List.range entry.arity).map fun j => if j = i then Aiur.Generic.Pattern.bind q else .wildcard
                     pure (matchE scrut [(.construct (.named (dataName d) []) nm pats, body)], (none : Option (String × Nat)))
                   | _, _ => do pure (← fT cx target "projection of missing data field", none)
                 | none => do pure (← fT cx target "projection of missing data ctor", none)) st = .ok ((res, xOff?), st') →
                (∀ D0 k0, fD D0 k0 = dataCtorIdxPub D0 k0) →
                (∀ s, fF s = .ok (localName s.base.nextLocal, { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })) →
                (∀ r' m' s0 e0 s1, fT cx r' m' s0 = .ok (e0, s1) → isTrapExpr e0) →
                ∃ ci fl idx entry sh q sQ body,
                  dataCtorIdxPub D c = some (ci, fl) ∧
                  cx.fast.ctorEntry? cx.base.P c = some (idx, entry) ∧
                  fl[i]? = some sh ∧
                  coerceBigE cx (cx.dataFieldRep d ci i sh) target
                    (if cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci i sh) then .load (vE q) else vE q) sQ = .ok (body, st') ∧
                  res = matchE (if cx.isPtrData d then match lookupLoaded loaded x d with | some vx => vE vx | none => .load (vE nx) else vE nx)
                    [(.construct (.named (dataName d) []) (ctorNameOf idx entry.key)
                      ((List.range entry.arity).map fun j => if j = i then .bind q else .wildcard), body)] ∧
                  xOff? = none := by
              intro fD fF fT h0 hfD hfF hfT
              rw [hfD] at h0
              cases hci : dataCtorIdxPub D c with
              | none =>
                simp only [hci] at h0
                obtain ⟨tr, _, htr, h0⟩ := bBind_step_inv h0
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
                obtain ⟨⟨rfl, _⟩, _⟩ := h0
                exact False.elim (evalExprN_of_isTrapExpr (hfT _ _ _ _ _ htr) ev)
              | some cifl =>
                rcases cifl with ⟨ci, fl⟩
                simp only [hci] at h0
                cases hce : cx.fast.ctorEntry? cx.base.P c with
                | none =>
                  simp only [hce] at h0
                  obtain ⟨tr, _, htr, h0⟩ := bBind_step_inv h0
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
                  obtain ⟨⟨rfl, _⟩, _⟩ := h0
                  exact False.elim (evalExprN_of_isTrapExpr (hfT _ _ _ _ _ htr) ev)
                | some ie =>
                  rcases ie with ⟨idx, entry⟩
                  cases hfli : fl[i]? with
                  | none =>
                    simp only [hce, hfli] at h0
                    obtain ⟨tr, _, htr, h0⟩ := bBind_step_inv h0
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
                    obtain ⟨⟨rfl, _⟩, _⟩ := h0
                    exact False.elim (evalExprN_of_isTrapExpr (hfT _ _ _ _ _ htr) ev)
                  | some sh =>
                    simp only [hce, hfli] at h0
                    obtain ⟨q, sQ, hq, h0⟩ := bBind_step_inv h0
                    obtain ⟨body, sB, hco, h0⟩ := bBind_step_inv h0
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
                    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
                    exact ⟨ci, fl, idx, entry, sh, q, sQ, body, rfl, rfl, hfli, hco, rfl, rfl⟩
            obtain ⟨ci, fl, idx, entry, sh, q, sQ, body, hci, hce, hfli, hco, rfl, rfl⟩ :=
              hStepProj hrhs
                (dataCtorIdx_poly _ fun _ _ => ⟨_, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩)
                (fun _ => rfl)
                (fun _ _ _ _ _ htr => (bTrapE_poly_isTrap htr (fun _ _ _ => rfl)
                  (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1)
            obtain ⟨D2, hD2, hctEq⟩ := fastRepEnvOk_datasArr_some_inv hfok hD
            have hciGet : D2.ctors[ci]? = some (c, fl) := hctEq ▸ dataCtorIdxPub_sound hci
            have hflMem : (c, fl) ∈ D2.ctors := List.mem_of_getElem? hciGet
            simp only [matchE, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
              qualifyName_dataName, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨wx, hm, bs, armB, evX, hsel, evB⟩ := evalExprN_match_inv ev
            have ⟨hmEq, vxFir, hρx, hnode⟩ : hm = h ∧ ∃ vxFir, ρ.get? x = some vxFir ∧
                BTVRDataNode P cert plan fast h d vxFir wx := by
              cases hptr : fast.isPtrData d with
              | false =>
                simp only [cx, BigCx.isPtrData, hptr, Bool.false_eq_true, ↓reduceIte, vE, qualifyExpr,
                  Aiur.Generic.Expr.map] at evX
                obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evX
                obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx (.base (.data d)) wx hlook hloc
                exact ⟨rfl, vxFir, hρx, BTVR_data_noPtr_inv hptr hbtvrX⟩
              | true =>
                simp only [cx, BigCx.isPtrData, hptr, ↓reduceIte] at evX
                cases hll : lookupLoaded loaded x d with
                | some vx =>
                  simp only [hll, vE, qualifyExpr, Aiur.Generic.Expr.map] at evX
                  obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evX
                  obtain ⟨_, vxFir, nd0, _, _, hρx, hloc0, hnd0⟩ :=
                    hloaded x vx d (lookupLoaded_eq_some hll)
                  rw [hloc0, Option.some.injEq, Prod.mk.injEq] at hloc
                  obtain ⟨_, rfl⟩ := hloc
                  exact ⟨rfl, vxFir, hρx, hnd0⟩
                | none =>
                  simp only [hll] at evX
                  exact evalExprN_load_ptr_data_b hlook hptr henv evX
            subst hm
            obtain ⟨ci', D', c', fl', idx', entry', fs, ws, hD', hci'Get, hget', hkey', hflen, hfllen, hfields, rfl, rfl⟩ :=
              hnode
            rw [hD2, Option.some.injEq] at hD'; subst hD'
            have hpatMap :
                List.map (Aiur.Generic.Pattern.map Nat.cast)
                  (List.map qualifyPat
                    (List.map (fun j => if j = i then (Aiur.Generic.Pattern.bind q : Lower.Pat) else .wildcard)
                      (List.range entry.arity))) =
                (List.range entry.arity).map fun j =>
                  if 0 + j = i then (Aiur.Generic.Pattern.bind q : Aiur.Generic.Pattern F) else .wildcard := by
              rw [List.map_map, List.map_map]
              apply List.map_congr_left
              intro j _; simp only [Function.comp_def, Nat.zero_add]
              split <;> simp [qualifyPat, Aiur.Generic.Pattern.map]
            simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
              List.isEmpty_nil, ↓reduceIte, hpatMap, List.length_map, List.length_range,
              bne_self_eq_false, Bool.false_or, bind, Except.bind, pure, Except.pure] at hsel
            by_cases hcond : (ctorNameOf idx' c'.key != ctorNameOf idx entry.key || entry.arity != ws.length) = true
            · simp [hcond] at hsel
            · have hcf0 : (ctorNameOf idx' c'.key != ctorNameOf idx entry.key || entry.arity != ws.length) = false :=
                Bool.eq_false_iff.mpr hcond
              rw [hcf0] at hsel
              simp only [Bool.false_eq_true, ↓reduceIte, matchListWith_attach_eq_b] at hsel
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
              obtain ⟨hnmEq, harEq⟩ := hcf0
              have hceStd : ctorEntry? P c = some (idx, entry) := hceEq.symm.trans hce
              obtain ⟨hget, hkey⟩ := ctorEntry?_sound hceStd
              obtain ⟨rfl, hc'KeyEq⟩ := objCtorNames_idx_inj hnd hget' hget hkey' rfl hnmEq
              have hc'c : c'.key = c := hc'KeyEq.trans hkey
              rw [hget', Option.some.injEq] at hget; subst hget
              obtain ⟨rfl, rfl⟩ := dataCtorsNodup_idx_eq hdn hD2 (hc'c ▸ hci'Get) hciGet
              have hiLt : i < entry'.arity := by
                have := (List.getElem?_eq_some_iff.mp hfli).1; omega
              cases hml : matchListWith (fun p v0 => world.matchPattern [] h p v0)
                  ((List.range entry'.arity).map fun j =>
                    if 0 + j = i then (Aiur.Generic.Pattern.bind q : Aiur.Generic.Pattern F) else .wildcard) ws with
              | error _ => rw [hml] at hsel; cases hsel
              | ok o => cases o with
                | none => rw [hml] at hsel; cases hsel
                | some bs0 =>
                  simp only [hml, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  obtain ⟨wRaw, hwsi, rfl⟩ :=
                    (matchListWith_proj_b q entry'.arity 0 i ws bs0 harEq.symm hml).2 (Nat.zero_le i) (by omega)
                  simp only [Nat.sub_zero] at hwsi
                  obtain ⟨fi, hfsi, hfieldRel⟩ := hfields.getElem?_some hfli hwsi
                  simp only [Nat.zero_add] at hfieldRel
                  have hEval : Fir.evalRhs P ρ (.proj x c i) = .ok fi := by
                    simp [Fir.evalRhs, hρx, Fir.Val.asCtor, hc'c, hfsi, Sem.Result.ofOption]
                  obtain ⟨hrepSh, hcoreSh⟩ :=
                    (fastRepEnvOk_dataField hfok hD2 hflMem).2 sh (List.mem_of_getElem? hfli)
                  have hcoreFr : isBigCoreRep (cx.dataFieldRep d ci' i sh) = true := by
                    change isBigCoreRep (bigDataFieldRep plan fast d ci' i sh) = true
                    unfold bigDataFieldRep; rw [hrepSh]
                    cases hrc : repOf P cert feat sh with
                    | nat _ => by_cases hb : plan.isBigDataField d ci' i = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
                    | _ => rw [hrc] at hcoreSh; exact hcoreSh
                  have hptrEq : cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci' i sh) =
                      bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci' i sh) := by
                    change BigCx.dataFieldNeedsPtr cx d (bigDataFieldRep plan fast d ci' i sh) = _
                    unfold BigCx.dataFieldNeedsPtr bigDataFieldNeedsPtr
                    cases bigDataFieldRep plan fast d ci' i sh <;> rfl
                  obtain ⟨vOut, hvOutEq, hbtvrOut, extOut⟩ :=
                    eval_coerceBigE fc lw ps hbc hwf hco hcoreFr htCore hdem hfl evB
                      (Q := fun v => v = fi)
                      (fun w0 hm0 evRaw => by
                        rw [hptrEq] at evRaw
                        rcases hfieldRel with ⟨hnp, hbtvrF⟩ | ⟨hp, addr, wDeref, rfl, hatA, hbtvrF⟩
                        · simp only [hnp, Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF,
                            qualifyExpr, Aiur.Generic.Expr.map] at evRaw
                          obtain ⟨hlq, rfl⟩ := evalExprN_var_inv evRaw
                          simp only [List.cons_append, List.nil_append, List.find?_cons,
                            beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlq
                          obtain ⟨_, rfl⟩ := hlq
                          exact ⟨fi, rfl, hbtvrF, Heap.Extends.refl _⟩
                        · simp only [hp, ↓reduceIte, vE, qualifyExprF, qualifyExpr,
                            Aiur.Generic.Expr.map] at evRaw
                          obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv evRaw
                          obtain ⟨hlq, rfl⟩ := evalExprN_var_inv evV
                          simp only [List.cons_append, List.nil_append, List.find?_cons,
                            beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlq
                          obtain ⟨_, rfl⟩ := hlq
                          simp [loadValue, hatA] at hload
                          subst hload
                          exact ⟨fi, rfl, hbtvrF, Heap.Extends.refl _⟩)
                      (fun _ heq => heq ▸ hTargetOfRhs fi hEval)
                  rcases hvOutEq with rfl
                  exact ⟨vOut, hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval, hbtvrOut, extOut,
                    fun _ _ ho => by cases ho⟩
        | obj =>
          rcases tRhsBigE_proj_obj_inv hlook hrhs0 with
            ⟨hns, rfl, s5, qn, qbn, tr, hs5, htrp, hco, rfl⟩ | ⟨hnotSucc, s1, hco, rfl⟩
          · dsimp only [cx] at hns
            have hleCo := (coerceBigE_spec hco).1
            have hneedK2O : ps.stFinal.needKlimbsToObj = true :=
              hfl.needKlimbsToObj (hleCo.flags.needKlimbsToObj hs5)
            obtain ⟨v, hvEval, hbtvr, ext⟩ :=
              eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
                (Q := fun v => Fir.evalRhs P ρ (.proj x c 0) = .ok v)
                (fun w0 hm evMatch => by
                  simp only [matchE, pN, pC, vE, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
                    Lower.qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evMatch
                  obtain ⟨wx, hm1, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv evMatch
                  obtain ⟨hloc, _⟩ := evalExprN_var_inv evX
                  subst hm1
                  obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx (.base .obj) wx hlook hloc
                  have hvr := BTVR_obj_inv hbtvrX
                  cases hvr with
                  | @nat n hn =>
                    simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                      constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
                      List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil,
                      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, bind, Except.bind,
                      pure, Except.pure] at hsel
                    simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure] at hsel
                    obtain ⟨rfl, rfl⟩ := hsel
                    have evB' : EvalExprN world dDepth [] ([(qn, .field (n : F))] ++ locals)
                        (qualifyExprF F (matchE (vE qn) [(.literal 0, tr), (.wildcard, natE (subE (vE qn) (litE 1)))]))
                        h w0 hm := by
                      simpa only [matchE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                        Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] using evB
                    obtain ⟨vq, hm2, evQ, hbr⟩ := evalExprN_match_lit_wild_inv evB'
                    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evQ
                    obtain ⟨hlq, rfl⟩ := evalExprN_var_inv evQ
                    simp only [List.cons_append, List.find?_cons, beq_self_eq_true,
                      Option.some.injEq, Prod.mk.injEq] at hlq
                    obtain ⟨_, rfl⟩ := hlq
                    rcases hbr with ⟨_, evTr⟩ | ⟨hne0, evSubN⟩
                    · exact False.elim (evalExprN_of_isTrapExpr htrp evTr)
                    · have hpos : 0 < n := by
                        by_contra hle; have hn0 : n = 0 := by omega
                        exact hne0 (by simp [hn0])
                      simp only [natE, mk, subE, vE, litE, qualifyExprF, qualifyExpr,
                        Lower.qualifyName_obj, Option.map_some, Aiur.Generic.Expr.map, List.map] at evSubN
                      obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evSubN
                      cases hargs with | cons evS htl =>
                      cases htl
                      obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evS
                      obtain ⟨hll, rfl⟩ := evalExprN_var_inv evL
                      simp only [List.cons_append, List.find?_cons, beq_self_eq_true,
                        Option.some.injEq, Prod.mk.injEq] at hll
                      obtain ⟨_, rfl⟩ := hll
                      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
                      simp only [evalBinOp, Except.ok.injEq] at hsub
                      rw [← hsub, ← Nat.cast_sub hpos]
                      have hEval : Fir.evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat (n - 1))) := by
                        cases n with
                        | zero => omega
                        | succ m => simp [Fir.evalRhs, hρx, Fir.Val.asCtor, hns, Sem.Result.ofOption]
                      exact ⟨.lit (.nat (n - 1)), hEval, .obj (.nat (by omega)), Heap.Extends.refl _⟩
                  | @natBig n p hp =>
                    have hBNN : ("BN" != "N") = true := by decide
                    simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                      constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
                      List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, hBNN,
                      bne_self_eq_false, Bool.false_or, Bool.true_or, Bool.or_self, Bool.false_eq_true,
                      bind, Except.bind, pure, Except.pure] at hsel
                    simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure] at hsel
                    obtain ⟨rfl, rfl⟩ := hsel
                    have evB' : EvalExprN world dDepth [] ([(qbn, p)] ++ locals)
                        (qualifyExprF F (matchE (callE "KernelPrim::klimbs_is_zero" [vE qbn])
                          [(.literal 0, callE "klimbs_to_obj" [callE "KernelPrim::klimbs_dec" [vE qbn]]), (.wildcard, tr)]))
                        h w0 hm := by
                      simpa only [matchE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                        Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] using evB
                    obtain ⟨vz, hm2, evZ, hbr⟩ := evalExprN_match_lit_wild_inv evB'
                    have hqZ : qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" := rfl
                    simp only [callE, vE, qualifyExprF, qualifyExpr, hqZ, Option.map_some,
                      Aiur.Generic.Expr.map, List.map] at evZ
                    obtain ⟨_, vp, hmQ, _, evQ, hcalZ⟩ := evalExprN_call1_inv evZ
                    obtain ⟨hlq, _⟩ := evalExprN_var_inv evQ
                    subst hmQ
                    simp only [List.cons_append, List.find?_cons, beq_self_eq_true,
                      Option.some.injEq, Prod.mk.injEq] at hlq
                    obtain ⟨_, rfl⟩ := hlq
                    obtain ⟨rfl, _⟩ := kp.nat_is_zero n p h _ _ hp hcalZ.toEvalFn
                    subst hm2
                    rcases hbr with ⟨hz0, evK2O⟩ | ⟨_, evTr⟩
                    · have hpos : 0 < n := by
                        cases n with
                        | zero => simp at hz0
                        | succ _ => exact Nat.succ_pos _
                      have hqK : qualifyName "klimbs_to_obj" = qualified "klimbs_to_obj" := rfl
                      have hqD : qualifyName "KernelPrim::klimbs_dec" = "KernelPrim::klimbs_dec" := rfl
                      simp only [callE, vE, qualifyExprF, qualifyExpr, hqK, hqD, Option.map_some,
                        Aiur.Generic.Expr.map, List.map] at evK2O
                      obtain ⟨_, vDec, hmD, _, evDec, hcalK2O⟩ := evalExprN_call1_inv evK2O
                      obtain ⟨_, vp', hmQ', _, evQ', hcalDec⟩ := evalExprN_call1_inv evDec
                      obtain ⟨hlq', _⟩ := evalExprN_var_inv evQ'
                      subst hmQ'
                      simp only [List.cons_append, List.find?_cons, beq_self_eq_true,
                        Option.some.injEq, Prod.mk.injEq] at hlq'
                      obtain ⟨_, rfl⟩ := hlq'
                      obtain ⟨ext1, hdec⟩ := kp.nat_pred n p h _ _ hp hcalDec.toEvalFn
                      obtain ⟨rfl, hbvr⟩ := eval_klimbsToObj kp
                        (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O))
                        (ps.hasKlimbsToObj lw (Or.inl hneedK2O))
                        hdec.toRepLimbs hcalK2O.toEvalFn
                      have hEval : Fir.evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat (n - 1))) := by
                        cases n with
                        | zero => omega
                        | succ m => simp [Fir.evalRhs, hρx, Fir.Val.asCtor, hns, Sem.Result.ofOption]
                      exact ⟨.lit (.nat (n - 1)), hEval, .obj hbvr, ext1⟩
                    · exact False.elim (evalExprN_of_isTrapExpr htrp evTr)
                  | erased =>
                    have hEN : ("E" != "N") = true := by decide
                    have hEBN : ("E" != "BN") = true := by decide
                    simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                      constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
                      List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, hEN, hEBN,
                      bne_self_eq_false, Bool.false_or, Bool.true_or, bind, Except.bind,
                      pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
                    obtain ⟨rfl, rfl⟩ := hsel
                    exact False.elim (evalExprN_of_isTrapExpr htrp evB)
                  | str _ =>
                    have hSN : ("S" != "N") = true := by decide
                    have hSBN : ("S" != "BN") = true := by decide
                    simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                      constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
                      List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, hSN, hSBN,
                      bne_self_eq_false, Bool.false_or, Bool.true_or, bind, Except.bind,
                      pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
                    obtain ⟨rfl, rfl⟩ := hsel
                    exact False.elim (evalExprN_of_isTrapExpr htrp evB)
                  | @ctor c0 idx0 _ _ _ _ _ _ _ =>
                    have hCN : (ctorNameOf idx0 c0.key != "N") = true := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx0 c0.key)
                    have hCBN : (ctorNameOf idx0 c0.key != "BN") = true := bne_iff_ne.mpr (ctorNameOf_ne_BN idx0 c0.key)
                    simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                      constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
                      List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, hCN, hCBN,
                      bne_self_eq_false, Bool.false_or, Bool.true_or, bind, Except.bind,
                      pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
                    obtain ⟨rfl, rfl⟩ := hsel
                    exact False.elim (evalExprN_of_isTrapExpr htrp evB))
                hTargetOfRhs
            exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, hbtvr, ext,
              fun _ _ ho => by cases ho⟩
          · dsimp only [cx] at hnotSucc
            obtain ⟨v, hvEval, hbtvr, ext⟩ :=
              eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
                (Q := fun v => Fir.evalRhs P ρ (.proj x c i) = .ok v)
                (fun w0 hm evRaw => by
                  have hlocEx : ∃ w, locals.find? (·.1 == nx) = some (nx, w) := by
                    have aux : ∀ (arms : List (Lower.Pat × Lower.Expr)),
                        EvalExprN world dDepth [] locals
                          (qualifyExprF F (if arms.isEmpty then Lower.trapE "projection of a missing field" else matchE (vE nx) arms))
                          h w0 hm →
                        ∃ w, locals.find? (·.1 == nx) = some (nx, w) := by
                      intro arms evA
                      cases hEmp : arms.isEmpty with
                      | true =>
                        simp only [hEmp, ↓reduceIte] at evA
                        exact False.elim (evalExprN_of_isTrapExpr (by simp [isTrapExpr, Lower.trapE, seqE]) evA)
                      | false =>
                        simp only [hEmp, Bool.false_eq_true, ↓reduceIte, matchE, vE, qualifyExprF,
                          qualifyExpr, Aiur.Generic.Expr.map] at evA
                        obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv evA
                        obtain ⟨hloc, _⟩ := evalExprN_var_inv evX
                        exact ⟨w, hloc⟩
                    exact aux _ evRaw
                  obtain ⟨wx, hloc⟩ := hlocEx
                  obtain ⟨vxFir, hρx, hbtvrX⟩ := henv.rel x nx (.base .obj) wx hlook hloc
                  have hvrX := BTVR_obj_inv hbtvrX
                  obtain ⟨c', fs, vi, hasC, rfl, hfsi, hbvr', rfl⟩ :=
                    eval_projE_b hnd hnotSucc hloc hvrX evRaw
                  have hEval : Fir.evalRhs P ρ (.proj x c' i) = .ok vi := by
                    simp [Fir.evalRhs, hρx, hasC, hfsi, Sem.Result.ofOption]
                  exact ⟨vi, hEval, .obj hbvr', Heap.Extends.refl _⟩)
                hTargetOfRhs
            exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, hbtvr, ext,
              fun _ _ ho => by cases ho⟩
  | prim op as =>
    have hallowP : bigAllowedPrim op = true := by
      cases op with
      | word w wop => cases w <;> cases wop <;> simp [bigAllowedRhs, bigAllowedPrim] at hallow ⊢
      | arr _ => simp [bigAllowedRhs, bigAllowedPrim] at hallow
      | _ => rfl
    have hfallback :
        tPrimBigE cx vm op as target st = .ok (res, st') → xOff? = none →
        ∃ v, Fir.evalRhs P ρ (.prim op as) = .ok v ∧
          Fir.Shape.ValOk cert dummyEnc ((cert.fn fid).var xBind) v ∧
          BTVR P cert plan fast h' target v r ∧
          Heap.Extends h h' ∧
          (∀ baseNm d, xOff? = some (baseNm, d) →
            (baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
            ∃ n, v = .lit (.nat n) ∧ n < natLimit ∧
              ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
                n + d < natLimit ∧ w = .field ((n + d : Nat) : F)) := by
      intro hp hnone
      obtain ⟨v, hvEval, hbtvr, ext⟩ :=
        hPrim rfl hallowP hp hTargetOfRhs
      exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, hbtvr, ext,
        fun _ _ ho => by rw [hnone] at ho; cases ho⟩
    unfold tRhsBigE at hrhs
    have hfallbackStep : ∀ {t : BigRep}, target = t →
        (do pure (← tPrimBigE cx vm op as t, (none : Option (String × Nat)))) st = .ok ((res, xOff?), st') →
        ∃ v, Fir.evalRhs P ρ (.prim op as) = .ok v ∧
          Fir.Shape.ValOk cert dummyEnc ((cert.fn fid).var xBind) v ∧
          BTVR P cert plan fast h' target v r ∧
          Heap.Extends h h' ∧
          (∀ baseNm d, xOff? = some (baseNm, d) →
            (baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
            ∃ n, v = .lit (.nat n) ∧ n < natLimit ∧
              ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
                n + d < natLimit ∧ w = .field ((n + d : Nat) : F)) := by
      intro t ht hf
      obtain ⟨e1, s1, hp, hf⟩ := bBind_step_inv hf
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hf
      exact hfallback (ht ▸ hp) rfl
    have haddFast : ∀ (x : Var) (k b : Nat),
        target = .base (.nat b) →
        (∀ v, Fir.evalRhs P ρ (.prim .natAdd [Arg.var x, Arg.lit (.nat k)]) = .ok v →
          Fir.evalRhs P ρ (.prim op as) = .ok v) →
        (match offs.lookup x with
         | some (baseNm, d) =>
           if k ≤ d then
             if k == d then pure (vE baseNm, some (baseNm, 0))
             else pure (subE (vE baseNm) (litE (d - k)), some (baseNm, d - k))
           else do pure (← tPrimBigE cx vm op as (.base (.nat b)), none)
         | none => do pure (← tPrimBigE cx vm op as (.base (.nat b)), none)) st = .ok ((res, xOff?), st') →
        ∃ v, Fir.evalRhs P ρ (.prim op as) = .ok v ∧
          Fir.Shape.ValOk cert dummyEnc ((cert.fn fid).var xBind) v ∧
          BTVR P cert plan fast h' target v r ∧
          Heap.Extends h h' ∧
          (∀ baseNm d, xOff? = some (baseNm, d) →
            (baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
            ∃ n, v = .lit (.nat n) ∧ n < natLimit ∧
              ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
                n + d < natLimit ∧ w = .field ((n + d : Nat) : F)) := by
      intro x k b htg hEqEval hmatch
      cases ho : offs.lookup x with
      | none => rw [ho] at hmatch; exact hfallbackStep htg hmatch
      | some bd =>
        rcases bd with ⟨baseNm, d⟩
        rw [ho] at hmatch
        by_cases hkd : k ≤ d
        · simp only [hkd, ↓reduceIte] at hmatch
          obtain ⟨n, hρx, hn, hbase⟩ := hoffs x baseNm d ho
          have hEvalAdd : Fir.evalRhs P ρ (.prim .natAdd [Arg.var x, Arg.lit (.nat k)]) = .ok (.lit (.nat (n + k))) := by
            simp [Fir.evalRhs, Fir.evalArgs, Arg.eval, hρx, Fir.primResult, Fir.natArgs]
          have hEval := hEqEval _ hEvalAdd
          have hmemBase : baseNm ∈ offs.map (fun p => p.2.1) :=
            List.mem_map.mpr ⟨(x, (baseNm, d)), mem_of_lookup_eq_some ho, rfl⟩
          by_cases hkdEq : (k == d) = true
          · simp only [hkdEq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at hmatch
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmatch
            have hkeq : k = d := beq_iff_eq.mp hkdEq
            subst hkeq
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
            obtain ⟨hloc, rfl⟩ := evalExprN_var_inv ev
            obtain ⟨hnkLt, rfl⟩ := hbase r hloc
            have hbound : n + k < min b natLimit := (htg ▸ hTargetOfRhs _ hEval).nat_bound hnkLt
            refine ⟨.lit (.nat (n + k)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
              htg.symm ▸ .nat hbound, Heap.Extends.refl _, fun bm d' ho' => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at ho'
            obtain ⟨rfl, rfl⟩ := ho'
            exact ⟨Or.inr hmemBase, n + k, rfl, hnkLt, fun w hw => by
              obtain ⟨hlt, hwEq⟩ := hbase w hw; exact ⟨by omega, by simpa using hwEq⟩⟩
          · simp only [hkdEq, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at hmatch
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmatch
            simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
            obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv ev
            obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evL
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
            obtain ⟨hndLt, rfl⟩ := hbase vl hloc
            simp only [evalBinOp, Except.ok.injEq] at hsub
            have hleSub : d - k ≤ n + d := by omega
            have hsubN : n + d - (d - k) = n + k := by omega
            have hrEq : r = .field ((n + k : Nat) : F) := by
              rw [← hsub, ← Nat.cast_sub hleSub, hsubN]
            subst hrEq
            have hnkLt : n + k < natLimit := by omega
            have hbound : n + k < min b natLimit := (htg ▸ hTargetOfRhs _ hEval).nat_bound hnkLt
            refine ⟨.lit (.nat (n + k)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
              htg.symm ▸ .nat hbound, Heap.Extends.refl _, fun bm d' ho' => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at ho'
            obtain ⟨rfl, rfl⟩ := ho'
            exact ⟨Or.inr hmemBase, n + k, rfl, hnkLt, fun w hw => by
              obtain ⟨hlt, hwEq⟩ := hbase w hw
              have hsum : n + k + (d - k) = n + d := by omega
              exact ⟨by omega, by rw [hsum]; exact hwEq⟩⟩
        · simp only [hkd, ↓reduceIte] at hmatch
          exact hfallbackStep htg hmatch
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
                  rcases nr with ⟨nx, rx⟩
                  simp only [hlook] at hrhs
                  by_cases hfn : rx.isFieldNat = true
                  · simp only [hfn, ↓reduceIte] at hrhs
                    obtain ⟨n, hρx, hpos⟩ := hnz x (List.contains_iff_mem.mp hnzx)
                    have ⟨hrxVar, hrepXFast⟩ := hvmRep x nx rx hlook
                    have hEval : Fir.evalRhs P ρ (.prim .natPred [.var x]) = .ok (.lit (.nat (n - 1))) := by
                      simp [Fir.evalRhs, Fir.evalArgs, Arg.eval, hρx, Fir.primResult, Fir.natArgs]
                    obtain ⟨hnLim, hbtvr, ext, hoffW⟩ :=
                      eval_stepDownBigNat_poly fc lw ps hbc hwf hrhs (fun _ _ _ _ _ _ _ => rfl)
                        hlook hfn (fun rb0 hrb0 => by
                          subst hrb0
                          exact hrepXFast.symm.trans (varBigRep_eq_base_inv hrxVar.symm))
                        hEnvOk (htg ▸ htCore) hdem hfl henv hoffs hρx hpos ev (htg ▸ hTargetOfRhs _ hEval)
                    refine ⟨.lit (.nat (n - 1)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
                      (by change BTVR P cert plan fast _ target _ _; rw [htg]; exact hbtvr), ext, fun baseNm d ho => ?_⟩
                    obtain ⟨hmemBase, hbase⟩ := hoffW baseNm d ho
                    refine ⟨?_, n - 1, rfl, by omega, hbase⟩
                    rcases hmemBase with rfl | hmemO
                    · exact Or.inl (List.mem_map.mpr ⟨(x, baseNm, rx), mem_of_lookup_eq_some hlook, rfl⟩)
                    · exact Or.inr hmemO
                  · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hrhs
                    exact hfallbackStep htg hrhs
              · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs
                exact hfallbackStep htg hrhs
            | lit _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
          · exact hfallbackStep htg (by simpa [htg] using hrhs)
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
          exact hfallbackStep htg (by simpa [htg] using hrhs)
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
                  cases k with
                  | succ k' =>
                    cases k' with
                    | zero =>
                      simp only [htg] at hrhs
                      by_cases hnzx : nz.contains x = true
                      · simp only [hnzx, ↓reduceIte] at hrhs
                        cases hlook : vm.lookup x with
                        | none => simp only [hlook] at hrhs; exact hfallbackStep htg hrhs
                        | some nr =>
                          rcases nr with ⟨nx, rx⟩
                          simp only [hlook] at hrhs
                          by_cases hfn : rx.isFieldNat = true
                          · simp only [hfn, ↓reduceIte] at hrhs
                            obtain ⟨n, hρx, hpos⟩ := hnz x (List.contains_iff_mem.mp hnzx)
                            have ⟨hrxVar, hrepXFast⟩ := hvmRep x nx rx hlook
                            have hEval : Fir.evalRhs P ρ (.prim .natSub [.var x, .lit (.nat 1)]) = .ok (.lit (.nat (n - 1))) := by
                              simp [Fir.evalRhs, Fir.evalArgs, Arg.eval, hρx, Fir.primResult, Fir.natArgs]
                            obtain ⟨hnLim, hbtvr, ext, hoffW⟩ :=
                              eval_stepDownBigNat_poly fc lw ps hbc hwf hrhs (fun _ _ _ _ _ _ _ => rfl)
                                hlook hfn (fun rb0 hrb0 => by
                                  subst hrb0
                                  exact hrepXFast.symm.trans (varBigRep_eq_base_inv hrxVar.symm))
                                hEnvOk (htg ▸ htCore) hdem hfl henv hoffs hρx hpos ev (htg ▸ hTargetOfRhs _ hEval)
                            refine ⟨.lit (.nat (n - 1)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
                              (by change BTVR P cert plan fast _ target _ _; rw [htg]; exact hbtvr), ext, fun baseNm d ho => ?_⟩
                            obtain ⟨hmemBase, hbase⟩ := hoffW baseNm d ho
                            refine ⟨?_, n - 1, rfl, by omega, hbase⟩
                            rcases hmemBase with rfl | hmemO
                            · exact Or.inl (List.mem_map.mpr ⟨(x, baseNm, rx), mem_of_lookup_eq_some hlook, rfl⟩)
                            · exact Or.inr hmemO
                          · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hrhs
                            exact hfallbackStep htg hrhs
                      · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs
                        exact hfallbackStep htg hrhs
                    | succ _ => exact hfallbackStep htg (by simpa [htg] using hrhs)
                  | zero => exact hfallbackStep htg (by simpa [htg] using hrhs)
                | str _ => exact hfallbackStep htg (by simpa [htg] using hrhs)
              | var _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
            | lit _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
          · exact hfallbackStep htg (by simpa [htg] using hrhs)
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
          exact hfallbackStep htg (by simpa [htg] using hrhs)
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
                | nat k =>
                  simp only [htg] at hrhs
                  exact haddFast x k b htg (fun _ hv => hv) hrhs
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
                          Option.map_some, Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hv ⊢
                        rw [Nat.add_comm]; exact hv
                      | str _ => simp [Fir.evalRhs, Fir.evalArgs, Arg.eval, hx, Fir.primResult, Fir.natArgs, Fir.arrResult] at hv
                    | ctor _ _ | erased => simp [Fir.evalRhs, Fir.evalArgs, Arg.eval, hx, Fir.primResult, Fir.natArgs, Fir.arrResult] at hv
                | lit _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
              | str _ => exact hfallbackStep htg (by simpa [htg] using hrhs)
            | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
          · exact hfallbackStep htg (by simpa [htg] using hrhs)
        | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
          exact hfallbackStep htg (by simpa [htg] using hrhs)
    | natMul | natDiv | natMod | natPow | natGcd | natShl | natShr
    | natBeq | natBle | natBlt | natLand | natLor | natXor | word _ _ | arr _ =>
      exact hfallbackStep rfl hrhs

/-- Backward simulation of `BigNatLower.tCaseBigE` across `.bigNat`, `.nat`/`.w8`/`.w16`,
`.enum`, `.data`, `.obj` (both `skipObjNatArm` paths, covering `Obj::N` and `Obj::BN`), and `.irr`. -/
theorem eval_tCaseBigE {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true)
    {dDepth : Nat} {nx : String} {rx retR : BigRep}
    {altEs : List (CtorKey × Lower.Expr)} {dE : Option Lower.Expr}
    {st st' : BState} {res : Lower.Expr}
    {v : Fir.Val} {w : SourceValue F} {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F}
    (hrxCore : isBigCoreRep rx = true)
    (hcase : tCaseBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      nx rx retR altEs dE st = .ok (res, st'))
    (hloc : locals.find? (·.1 == nx) = some (nx, w))
    (hbtvr : BTVRScrut P cert plan (bigFast P cert) h rx v w)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ k fs be loc',
      v.asCtor P.known = some (k, fs) ∧
      ((altEs.find? (·.1 == k) = some (k, be)) ∨
       (altEs.find? (·.1 == k) = none ∧ dE = some be)) ∧
      EvalExprN world dDepth [] loc' (qualifyExprF F be) h r h' ∧
      (loc' = locals ∨
        (rx = .base .obj ∧ ∃ kq wq, st.base.nextLocal ≤ kq ∧ loc' = (localName kq, wq) :: locals)) := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  have hfok := bigCoreProgram_fastOk hbc
  have hkeys := ps.keysNd
  have hnd := ps.namesNd
  have kp : KernelPrimContracts world := lw.kprim ps.planNe
  set firsts := Lower.firstPerKey [] altEs
  change tCaseBigE cx nx rx retR altEs dE st = .ok (res, st') at hcase
  unfold tCaseBigE at hcase
  have hExtract : ∀ {α : Type} {g : BLowerM Lower.Expr} {f : Lower.Expr → BLowerM α}
      {r0 : α} {s' : BState},
      (match dE with
       | some e => (pure e : BLowerM Lower.Expr) >>= f
       | none => g >>= f) st = .ok (r0, s') →
      ∃ fb sFb,
        ((∃ e, dE = some e ∧ fb = e ∧ sFb = st) ∨ (dE = none ∧ g st = .ok (fb, sFb))) ∧
        f fb sFb = .ok (r0, s') := by
    intro α g f r0 s' h0
    cases dE with
    | some e =>
      obtain ⟨fb, sFb, h1, h2⟩ := bBind_step_inv h0
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨hfbEq, hsEq⟩ := h1; subst hfbEq; subst hsEq
      exact ⟨e, st, Or.inl ⟨e, rfl, rfl, rfl⟩, h2⟩
    | none =>
      obtain ⟨fb, sFb, h1, h2⟩ := bBind_step_inv h0
      exact ⟨fb, sFb, Or.inr ⟨rfl, h1⟩, h2⟩
  obtain ⟨fb, sFb, hfbRaw, hcase⟩ := hExtract hcase
  have hfbSpec : BStateLe st sFb ∧
      ((∃ e, dE = some e ∧ fb = e) ∨ (dE = none ∧ isTrapExpr fb)) := by
    rcases hfbRaw with ⟨e, hdEq, hfe, hse⟩ | ⟨hdEq, hfb⟩
    · subst hfe; subst hse; exact ⟨BStateLe.refl _, Or.inl ⟨fb, hdEq, rfl⟩⟩
    · obtain ⟨htrp, hle⟩ := bTrapE_poly_isTrap hfb (fun _ _ _ => rfl)
        (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
      exact ⟨hle, Or.inr ⟨hdEq, htrp⟩⟩
  have hpickSome : ∀ (k : CtorKey) {loc' : Environment F Nat},
      EvalExprN world dDepth [] loc' (qualifyExprF F (((firsts.find? (·.1 == k)).map (·.2)).getD fb)) h r h' →
      (altEs.find? (·.1 == k) = some (k, ((firsts.find? (·.1 == k)).map (·.2)).getD fb)) ∨
      (altEs.find? (·.1 == k) = none ∧ dE = some (((firsts.find? (·.1 == k)).map (·.2)).getD fb)) := by
    intro k loc' evB
    cases hf : altEs.find? (·.1 == k) with
    | some kb =>
      rcases kb with ⟨k', b'⟩
      have hk'Eq : k' = k := beq_iff_eq.mp (by simpa using List.find?_some hf)
      rcases hk'Eq with rfl
      have hff : firsts.find? (·.1 == k') = some (k', b') := by
        dsimp only [firsts]; rw [firstPerKey_nil_find?]; exact hf
      rw [hff]; simp
    | none =>
      have hff : firsts.find? (·.1 == k) = none := by
        dsimp only [firsts]; rw [firstPerKey_nil_find?]; exact hf
      simp only [hff, Option.map_none, Option.getD_none] at evB ⊢
      rcases hfbSpec.2 with ⟨e, rfl, rfl⟩ | ⟨rfl, htrp⟩
      · exact Or.inr ⟨trivial, rfl⟩
      · exact False.elim (evalExprN_of_isTrapExpr htrp evB)
  cases rx with
  | bigNat =>
    obtain ⟨_, sB, _, hcase⟩ := bBind_step_inv hcase
    obtain ⟨zBody, sZ, hz, hcase⟩ := bBind_step_inv hcase
    obtain ⟨sBody, sS, hs, hcase⟩ := bBind_step_inv hcase
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
    obtain ⟨rfl, rfl⟩ := hcase
    obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hbtvr
    obtain ⟨vz, hm, evZ, hbr⟩ := evalExprN_match_lit_wild_inv ev
    have hqZ : qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" := rfl
    simp only [callE, vE, qualifyExprF, qualifyExpr, hqZ, Option.map_some,
      Aiur.Generic.Expr.map, List.map] at evZ
    obtain ⟨_, vp, hmX, _, evX, hcalZ⟩ := evalExprN_call1_inv evZ
    obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
    subst hmX
    rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx
    obtain ⟨_, rfl⟩ := hlx
    obtain ⟨rfl, _⟩ := kp.nat_is_zero n w h _ _ hp hcalZ.toEvalFn
    subst hm
    rcases hbr with ⟨hz0, evS⟩ | ⟨hzNe, evZ'⟩
    · cases n with
      | zero => simp at hz0
      | succ m =>
        cases hks : P.known.natSucc with
        | none =>
          dsimp only [cx] at hs; simp only [hks] at hs
          exact False.elim (evalExprN_of_isTrapExpr
            (bTrapE_poly_isTrap hs (fun _ _ _ => rfl)
              (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1 evS)
        | some ks =>
          dsimp only [cx] at hs
          simp only [hks, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          exact ⟨ks, [.lit (.nat m)], _, locals, by simp [Fir.Val.asCtor, hks], hpickSome ks evS, evS, Or.inl rfl⟩
    · cases n with
      | zero =>
        cases hkz : P.known.natZero with
        | none =>
          dsimp only [cx] at hz; simp only [hkz] at hz
          exact False.elim (evalExprN_of_isTrapExpr
            (bTrapE_poly_isTrap hz (fun _ _ _ => rfl)
              (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1 evZ')
        | some kz =>
          dsimp only [cx] at hz
          simp only [hkz, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hz
          obtain ⟨rfl, rfl⟩ := hz
          exact ⟨kz, [], _, locals, by simp [Fir.Val.asCtor, hkz], hpickSome kz evZ', evZ', Or.inl rfl⟩
      | succ _ => exact False.elim (hzNe (by simp))
  | base rb =>
    cases rb with
    | w32 | w64 => simp [isBigCoreRep, isNatCoreRep] at hrxCore
    | irr =>
      dsimp only at hcase
      have htrp := (bTrapE_poly_isTrap hcase (fun _ _ _ => rfl)
        (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1
      exact False.elim (evalExprN_of_isTrapExpr htrp ev)
    | nat b | w8 | w16 =>
      obtain ⟨zBody, sZ, hz, hcase⟩ := bBind_step_inv hcase
      obtain ⟨sBody, sS, hs, hcase⟩ := bBind_step_inv hcase
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      obtain ⟨n, _, hnLim, rfl, rfl⟩ := BTVR.fieldNat_inv rfl hbtvr
      obtain ⟨vx, hm, evX, hbr⟩ := evalExprN_match_lit_wild_inv ev
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evX
      obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
      rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx
      obtain ⟨_, rfl⟩ := hlx
      rcases hbr with ⟨hn0F, evZ⟩ | ⟨hnNeF, evS⟩
      · have hn0 : n = 0 := fc.natCast_inj56 hnLim (by unfold natLimit; omega) (by simpa using Value.field.inj hn0F)
        subst hn0
        cases hkz : P.known.natZero with
        | none =>
          dsimp only [cx] at hz; simp only [hkz] at hz
          exact False.elim (evalExprN_of_isTrapExpr
            (bTrapE_poly_isTrap hz (fun _ _ _ => rfl)
              (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1 evZ)
        | some kz =>
          dsimp only [cx] at hz
          simp only [hkz, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hz
          obtain ⟨rfl, rfl⟩ := hz
          exact ⟨kz, [], _, locals, by simp [Fir.Val.asCtor, hkz], hpickSome kz evZ, evZ, Or.inl rfl⟩
      · cases n with
        | zero => exact False.elim (hnNeF (by simp))
        | succ m =>
          cases hks : P.known.natSucc with
          | none =>
            dsimp only [cx] at hs; simp only [hks] at hs
            exact False.elim (evalExprN_of_isTrapExpr
              (bTrapE_poly_isTrap hs (fun _ _ _ => rfl)
                (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1 evS)
          | some ks =>
            dsimp only [cx] at hs
            simp only [hks, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact ⟨ks, [.lit (.nat m)], _, locals, by simp [Fir.Val.asCtor, hks], hpickSome ks evS, evS, Or.inl rfl⟩
    | «enum» ind =>
      cases hE : cx.base.cert.enum? ind with
      | none => simp only [hE] at hcase; exact False.elim (except_err_elim hcase rfl)
      | some ks =>
        simp only [hE] at hcase
        obtain ⟨arms, sA, hmap, hcase⟩ := bBind_step_inv hcase
        rcases ite_blower_inv hcase with hcase | hcase
        · have htrp := (bTrapE_poly_isTrap hcase (fun _ _ _ => rfl)
            (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1
          exact False.elim (evalExprN_of_isTrapExpr htrp ev)
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
          obtain ⟨rfl, rfl⟩ := hcase
          obtain ⟨ks', c, idx, entry, hE', hcMem, hget, hkey, har, rfl, rfl⟩ := BTVR_enum_inv hbtvr
          rw [hE, Option.some.injEq] at hE'; subst hE'
          simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨wx, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
          rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx
          obtain ⟨_, rfl⟩ := hlx
          have hmapApp :
              List.map (fun arm => (Aiur.Generic.Pattern.map Nat.cast arm.1, Aiur.Generic.Expr.map Nat.cast arm.2))
                (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2))
                  (arms ++ match dE with | some e => [(.wildcard, e)] | none => [])) =
              (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
                (match dE with | some e => [(.wildcard, qualifyExprF F e)] | none => []) := by
            rw [List.map_append, List.map_append]
            congr 1
            · rw [List.map_map]; rfl
            · cases dE <;> simp [qualifyPat, Aiur.Generic.Pattern.map, qualifyExprF]
          have hsel := hmapApp ▸ hsel
          obtain ⟨hHit, hMiss⟩ :=
            selectArm_enumCase_b (world := world) (h := hm) hkeys hnd hfok hE hcMem hget hkey firsts sFb sA arms hmap
          rcases selectArm_append_inv_b hsel with h1 | ⟨h1, h2⟩
          · obtain ⟨be, hff, rfl, rfl⟩ := hHit bs body h1
            rw [firstPerKey_nil_find?] at hff
            exact ⟨c.key, [], be, locals, rfl, Or.inl hff, evB, Or.inl rfl⟩
          · have hffNone := hMiss h1
            rw [firstPerKey_nil_find?] at hffNone
            cases hd : dE with
            | none => rw [hd] at h2; cases h2
            | some de =>
              rw [hd] at h2
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h2
              obtain ⟨rfl, rfl⟩ := h2
              exact ⟨c.key, [], de, locals, rfl, Or.inr ⟨hffNone, rfl⟩, evB, Or.inl rfl⟩
    | data did =>
      cases hD : cx.fast.datasArr[did]? with
      | none => simp only [hD] at hcase; exact False.elim (except_err_elim hcase rfl)
      | some D =>
        simp only [hD] at hcase
        obtain ⟨arms, sA, hmap, hcase⟩ := bBind_step_inv hcase
        rcases ite_blower_inv hcase with hcase | hcase
        · have htrp := (bTrapE_poly_isTrap hcase (fun _ _ _ => rfl)
            (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1
          exact False.elim (evalExprN_of_isTrapExpr htrp ev)
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
          obtain ⟨rfl, rfl⟩ := hcase
          obtain ⟨D2, hD2, hctEq⟩ := fastRepEnvOk_datasArr_some_inv hfok hD
          obtain ⟨ci, D', c, fl, idx, entry, fs, ws, hD', hciGet, hget, hkey, hflen, hfllen, hfields, rfl, rfl⟩ :=
            hbtvr
          rw [hD2, Option.some.injEq] at hD'; subst hD'
          have hwsLen : ws.length = entry.arity := by have ⟨_, h2⟩ := hfields.length_eq; omega
          simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨wx, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
          rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx
          obtain ⟨_, rfl⟩ := hlx
          have hmapApp :
              List.map (fun arm => (Aiur.Generic.Pattern.map Nat.cast arm.1, Aiur.Generic.Expr.map Nat.cast arm.2))
                (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2))
                  (arms ++ match dE with | some e => [(.wildcard, e)] | none => [])) =
              (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
                (match dE with | some e => [(.wildcard, qualifyExprF F e)] | none => []) := by
            rw [List.map_append, List.map_append]
            congr 1
            · rw [List.map_map]; rfl
            · cases dE <;> simp [qualifyPat, Aiur.Generic.Pattern.map, qualifyExprF]
          have hsel := hmapApp ▸ hsel
          obtain ⟨hHit, hMiss⟩ :=
            selectArm_dataCase_b (world := world) (h := hm) hkeys hnd hfok hD2 hctEq
              (List.mem_of_getElem? hciGet) hget hkey hwsLen firsts sFb sA arms hmap
          rcases selectArm_append_inv_b hsel with h1 | ⟨h1, h2⟩
          · obtain ⟨be, hff, rfl, rfl⟩ := hHit bs body h1
            rw [firstPerKey_nil_find?] at hff
            exact ⟨c.key, fs, be, locals, rfl, Or.inl hff, evB, Or.inl rfl⟩
          · have hffNone := hMiss h1
            rw [firstPerKey_nil_find?] at hffNone
            cases hd : dE with
            | none => rw [hd] at h2; cases h2
            | some de =>
              rw [hd] at h2
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h2
              obtain ⟨rfl, rfl⟩ := h2
              exact ⟨c.key, fs, de, locals, rfl, Or.inr ⟨hffNone, rfl⟩, evB, Or.inl rfl⟩
    | obj =>
      obtain ⟨⟨⟩, sM, hmM, hcase⟩ := bBind_step_inv hcase
      have hleM : BStateLe sFb sM :=
        bMarkDemLe_inv hmM (fun _ _ => rfl) (by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨erTr, sE, herTr, hcase⟩ := bBind_step_inv hcase
      obtain ⟨stTr, sSt, hstTr, hcase⟩ := bBind_step_inv hcase
      obtain ⟨herTrap, hleE⟩ := bTrapE_poly_isTrap herTr (fun _ _ _ => rfl)
        (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
      obtain ⟨hstTrap, hleSt⟩ := bTrapE_poly_isTrap hstTr (fun _ _ _ => rfl)
        (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
      have hvr := BTVR_obj_inv hbtvr
      set arms := Lower.ctorArms ⟨P⟩ firsts
      set erasedArm : Lower.Pat × Lower.Expr := (pC "E" [], erTr)
      set strArm : Lower.Pat × Lower.Expr := (pC "S" [.wildcard], stTr)
      cases hskip : skipObjNatArm cx.base.P (Lower.firstPerKey [] altEs) with
      | true =>
        simp only [hskip, ↓reduceIte] at hcase
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨wx, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv ev
        obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
        rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx
        obtain ⟨_, rfl⟩ := hlx
        have hmapApp :
            List.map (fun arm => (Aiur.Generic.Pattern.map Nat.cast arm.1, Aiur.Generic.Expr.map Nat.cast arm.2))
              (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2))
                (arms ++ [erasedArm, strArm] ++ match dE with | some e => [(.wildcard, e)] | none => [])) =
            (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
              ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
              (match dE with | some e => [(.wildcard, qualifyExprF F e)] | none => []) := by
          rw [List.map_append, List.map_append, List.map_append, List.map_append]
          congr 1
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
              obtain ⟨hfindZ, hfindS⟩ := hskip
              rw [firstPerKey_nil_find?] at hfindZ hfindS
              have hmissArms := selectArm_ctorArms_miss_b (P := P) (world := world) (h := hm) (ps := [.field (n : F)]) Lower.ctorNameOf_ne_N firsts
              have hmissMid : SourceSemantics.selectArm world [] hm (.construct objQName "N" [.field (n : F)])
                  ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none := by
                have hNE : ("N" != "E") = true := by decide
                have hNS : ("N" != "S") = true := by decide
                simp only [erasedArm, strArm, List.map_cons, List.map_nil, SourceSemantics.selectArm, pC,
                  qualifyPatF, qualifyPat, qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map,
                  World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
                  Instance.symbol, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil,
                  bne_self_eq_false, Bool.false_or, hNE, hNS, Bool.true_or, bind, Except.bind, pure, Except.pure]
              rcases selectArm_append_inv_b hsel with h12 | ⟨_, h3⟩
              · rcases selectArm_append_inv_b h12 with h1 | ⟨_, h2⟩
                · rw [hmissArms] at h1; cases h1
                · rw [hmissMid] at h2; cases h2
              · cases hd : dE with
                | none => rw [hd] at h3; cases h3
                | some de =>
                  rw [hd] at h3
                  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h3
                  obtain ⟨rfl, rfl⟩ := h3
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
              obtain ⟨hfindZ, hfindS⟩ := hskip
              rw [firstPerKey_nil_find?] at hfindZ hfindS
              have hmissArms := selectArm_ctorArms_miss_b (P := P) (world := world) (h := hm) (ps := [p]) ctorNameOf_ne_BN firsts
              have hmissMid : SourceSemantics.selectArm world [] hm (.construct objQName "BN" [p])
                  ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none := by
                have hBNE : ("BN" != "E") = true := by decide
                have hBNS : ("BN" != "S") = true := by decide
                simp only [erasedArm, strArm, List.map_cons, List.map_nil, SourceSemantics.selectArm, pC,
                  qualifyPatF, qualifyPat, qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map,
                  World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
                  Instance.symbol, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil,
                  bne_self_eq_false, Bool.false_or, hBNE, hBNS, Bool.true_or, bind, Except.bind, pure, Except.pure]
              rcases selectArm_append_inv_b hsel with h12 | ⟨_, h3⟩
              · rcases selectArm_append_inv_b h12 with h1 | ⟨_, h2⟩
                · rw [hmissArms] at h1; cases h1
                · rw [hmissMid] at h2; cases h2
              · cases hd : dE with
                | none => rw [hd] at h3; cases h3
                | some de =>
                  rw [hd] at h3
                  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h3
                  obtain ⟨rfl, rfl⟩ := h3
                  cases n with
                  | zero => exact ⟨kz, [], de, locals, by simp [Fir.Val.asCtor, hkz], Or.inr ⟨hfindZ, rfl⟩, evB, Or.inl rfl⟩
                  | succ m => exact ⟨ks, [.lit (.nat m)], de, locals, by simp [Fir.Val.asCtor, hks], Or.inr ⟨hfindS, rfl⟩, evB, Or.inl rfl⟩
        | erased =>
          have hmissArms := selectArm_ctorArms_miss_b (P := P) (world := world) (h := hm) (ps := []) Lower.ctorNameOf_ne_E firsts
          have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "E" [])
              ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
              .ok (some ([], qualifyExprF F erTr)) := by
            simp only [erasedArm, List.map_cons, SourceSemantics.selectArm, pC,
              qualifyPatF, qualifyPat, qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map,
              World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
              Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil,
              bne_self_eq_false, Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
            simp [matchListWith, pure, Except.pure]
          have hsel12 := selectArm_append_of_none_b hmissArms hselMid
          rcases selectArm_append_inv_b hsel with h12 | ⟨h12, _⟩
          · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12
            obtain ⟨rfl, rfl⟩ := h12; exact False.elim (evalExprN_of_isTrapExpr herTrap evB)
          · rw [hsel12] at h12; cases h12
        | @str s bw _ =>
          have hmissArms := selectArm_ctorArms_miss_b (P := P) (world := world) (h := hm) (ps := [bw]) Lower.ctorNameOf_ne_S firsts
          have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw])
              ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
              .ok (some ([], qualifyExprF F stTr)) := by
            have hSE : ("S" != "E") = true := by decide
            simp only [erasedArm, strArm, List.map_cons, SourceSemantics.selectArm, pC,
              qualifyPatF, qualifyPat, qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map,
              World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
              Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons,
              List.length_nil, bne_self_eq_false, Bool.false_or, Bool.or_self, Bool.false_eq_true,
              hSE, Bool.true_or, bind, Except.bind, pure, Except.pure]
            simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure]
          have hsel12 := selectArm_append_of_none_b hmissArms hselMid
          rcases selectArm_append_inv_b hsel with h12 | ⟨h12, _⟩
          · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12
            obtain ⟨rfl, rfl⟩ := h12; exact False.elim (evalExprN_of_isTrapExpr hstTrap evB)
          · rw [hsel12] at h12; cases h12
        | @ctor ci idx entry fs ps hget hkey hflen hvrs =>
          have hpsLen : ps.length = entry.arity := by have := hvrs.length_eq; omega
          have hctorSel := selectArm_ctorArms_ctor_b (world := world) (h := hm) hnd hkeys hget hpsLen firsts
          rw [firstPerKey_nil_find?, hkey] at hctorSel
          have hmissMid : SourceSemantics.selectArm world [] hm (.construct objQName (ctorNameOf idx ci.key) ps)
              ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none := by
            have hE := bne_iff_ne.mpr (Lower.ctorNameOf_ne_E idx ci.key)
            have hS := bne_iff_ne.mpr (Lower.ctorNameOf_ne_S idx ci.key)
            simp only [erasedArm, strArm, List.map_cons, List.map_nil, SourceSemantics.selectArm,
              pC, qualifyPatF, qualifyPat, qualifyTy, objTy, Lower.qualifyName_obj,
              Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName,
              Ty.subst, Ty.toCore, Instance.symbol, List.isEmpty_nil, ↓reduceIte, List.length_cons,
              List.length_nil, bne_self_eq_false, Bool.false_or, hE, hS, Bool.true_or,
              bind, Except.bind, pure, Except.pure]
          cases hf : altEs.find? (·.1 == ci.key) with
          | some kb =>
            rcases kb with ⟨k', be⟩
            have hk'Eq : k' = ci.key := beq_iff_eq.mp (by simpa using List.find?_some hf)
            subst hk'Eq
            rw [hf, Option.map_some] at hctorSel
            rcases selectArm_append_inv_b hsel with h12 | ⟨h12, _⟩
            · rcases selectArm_append_inv_b h12 with h1 | ⟨h1, _⟩
              · rw [hctorSel, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h1
                obtain ⟨rfl, rfl⟩ := h1
                exact ⟨ci.key, fs, be, locals, rfl, Or.inl hf, evB, Or.inl rfl⟩
              · rw [hctorSel] at h1; cases h1
            · have := (selectArm_append_none_inv_b h12).1; rw [hctorSel] at this; cases this
          | none =>
            rw [hf, Option.map_none] at hctorSel
            rcases selectArm_append_inv_b hsel with h12 | ⟨_, h3⟩
            · rcases selectArm_append_inv_b h12 with h1 | ⟨_, h2⟩
              · rw [hctorSel] at h1; cases h1
              · rw [hmissMid] at h2; cases h2
            · cases hd : dE with
              | none => rw [hd] at h3; cases h3
              | some de =>
                rw [hd] at h3
                simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h3
                obtain ⟨rfl, rfl⟩ := h3
                exact ⟨ci.key, fs, de, locals, rfl, Or.inr ⟨hf, rfl⟩, evB, Or.inl rfl⟩
      | false =>
        simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hcase
        obtain ⟨_, sB, hmB, hcase⟩ := bBind_step_inv hcase
        have hnlB : sB.base.nextLocal = sSt.base.nextLocal := by
          have aux : ∀ (fM : BLowerM Unit), fM sSt = .ok ((), sB) →
              (∀ s, fM s = .ok ((), { s with
                needBigNat := true,
                base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
              sB.base.nextLocal = sSt.base.nextLocal := fun fM hf hd => by
            rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
          exact aux _ hmB (fun _ => rfl)
        obtain ⟨q, sQ, hq, hcase⟩ := bBind_step_inv hcase
        obtain ⟨qbn, sQbn, hqbn, hcase⟩ := bBind_step_inv hcase
        obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hq (fun _ => rfl)
        obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hqbn (fun _ => rfl)
        obtain ⟨zBody, sZ, hz, hcase⟩ := bBind_step_inv hcase
        obtain ⟨sBody, sS, hs, hcase⟩ := bBind_step_inv hcase
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨wx, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv ev
        obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
        rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx
        obtain ⟨_, rfl⟩ := hlx
        set natArm : Lower.Pat × Lower.Expr :=
          (pN (.bind (localName sB.base.nextLocal)),
            matchE (vE (localName sB.base.nextLocal)) [(.literal 0, zBody), (.wildcard, sBody)])
        set bigNatArm : Lower.Pat × Lower.Expr :=
          (pC "BN" [.bind (localName (sB.base.nextLocal + 1))],
            matchE (callE "KernelPrim::klimbs_is_zero" [vE (localName (sB.base.nextLocal + 1))])
              [(.literal 0, sBody), (.wildcard, zBody)])
        have hmapApp :
            List.map (fun arm => (Aiur.Generic.Pattern.map Nat.cast arm.1, Aiur.Generic.Expr.map Nat.cast arm.2))
              (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2))
                (arms ++ [natArm, bigNatArm, erasedArm, strArm] ++ match dE with | some e => [(.wildcard, e)] | none => [])) =
            (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
              ([natArm, bigNatArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
              (match dE with | some e => [(.wildcard, qualifyExprF F e)] | none => []) := by
          rw [List.map_append, List.map_append, List.map_append, List.map_append]
          congr 1
          · congr 1; rw [List.map_map]; rfl
          · cases dE <;> simp [qualifyPat, Aiur.Generic.Pattern.map, qualifyExprF]
        have hsel := hmapApp ▸ hsel
        have hleStM : st.base.nextLocal ≤ sB.base.nextLocal := by
          rw [hnlB]; exact (((hfbSpec.1.trans hleM).trans hleE).trans hleSt).base.nextLocal
        cases hvr with
        | @nat n hn =>
          have hmissArms := selectArm_ctorArms_miss_b (P := P) (world := world) (h := hm) (ps := [.field (n : F)]) Lower.ctorNameOf_ne_N firsts
          have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "N" [.field (n : F)])
              ([natArm, bigNatArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
              .ok (some ([(localName sB.base.nextLocal, .field (n : F))],
                qualifyExprF F (matchE (vE (localName sB.base.nextLocal)) [(.literal 0, zBody), (.wildcard, sBody)]))) := by
            simp only [natArm, List.map_cons, SourceSemantics.selectArm, pN, qualifyPatF, qualifyPat,
              qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
              List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil,
              bne_self_eq_false, Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
            simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure]
          have hsel12 := selectArm_append_of_none_b hmissArms hselMid
          rcases selectArm_append_inv_b hsel with h12 | ⟨h12, _⟩
          · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12
            obtain ⟨rfl, rfl⟩ := h12
            obtain ⟨vq, hm1, evQ, hbr⟩ := evalExprN_match_lit_wild_inv evB
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evQ
            obtain ⟨hlq, rfl⟩ := evalExprN_var_inv evQ
            simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq] at hlq
            obtain ⟨_, rfl⟩ := hlq
            rcases hbr with ⟨hn0F, evZ⟩ | ⟨hnNeF, evS⟩
            · have hn0 : n = 0 := fc.natCast_inj56 hn (by unfold natLimit; omega) (by simpa using Value.field.inj hn0F)
              subst hn0
              cases hkz : P.known.natZero with
              | none =>
                dsimp only [cx] at hz; simp only [hkz] at hz
                exact False.elim (evalExprN_of_isTrapExpr
                  (bTrapE_poly_isTrap hz (fun _ _ _ => rfl)
                    (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1 evZ)
              | some kz =>
                dsimp only [cx] at hz
                simp only [hkz, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hz
                obtain ⟨rfl, rfl⟩ := hz
                simp only [List.cons_append, List.nil_append] at evZ
                exact ⟨kz, [], _, (localName sB.base.nextLocal, .field ((0 : Nat) : F)) :: locals,
                  by simp [Fir.Val.asCtor, hkz], hpickSome kz evZ, evZ,
                  Or.inr ⟨rfl, sB.base.nextLocal, .field ((0 : Nat) : F), hleStM, rfl⟩⟩
            · cases n with
              | zero => exact False.elim (hnNeF (by simp))
              | succ m =>
                cases hks : P.known.natSucc with
                | none =>
                  dsimp only [cx] at hs; simp only [hks] at hs
                  exact False.elim (evalExprN_of_isTrapExpr
                    (bTrapE_poly_isTrap hs (fun _ _ _ => rfl)
                      (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1 evS)
                | some ks =>
                  dsimp only [cx] at hs
                  simp only [hks, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
                  obtain ⟨rfl, rfl⟩ := hs
                  simp only [List.cons_append, List.nil_append] at evS
                  exact ⟨ks, [.lit (.nat m)], _, (localName sB.base.nextLocal, .field ((m + 1 : Nat) : F)) :: locals,
                    by simp [Fir.Val.asCtor, hks], hpickSome ks evS, evS,
                    Or.inr ⟨rfl, sB.base.nextLocal, .field ((m + 1 : Nat) : F), hleStM, rfl⟩⟩
          · rw [hsel12] at h12; cases h12
        | @natBig n p hp =>
          have hmissArms := selectArm_ctorArms_miss_b (P := P) (world := world) (h := hm) (ps := [p]) ctorNameOf_ne_BN firsts
          have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "BN" [p])
              ([natArm, bigNatArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
              .ok (some ([(localName (sB.base.nextLocal + 1), p)],
                qualifyExprF F (matchE (callE "KernelPrim::klimbs_is_zero" [vE (localName (sB.base.nextLocal + 1))])
                  [(.literal 0, sBody), (.wildcard, zBody)]))) := by
            have hBNN : ("BN" != "N") = true := by decide
            simp only [natArm, bigNatArm, List.map_cons, SourceSemantics.selectArm, pN, pC,
              qualifyPatF, qualifyPat, qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map,
              World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
              Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons,
              List.length_nil, hBNN, bne_self_eq_false, Bool.false_or, Bool.true_or, Bool.or_self,
              Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
            simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure]
          have hsel12 := selectArm_append_of_none_b hmissArms hselMid
          rcases selectArm_append_inv_b hsel with h12 | ⟨h12, _⟩
          · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12
            obtain ⟨rfl, rfl⟩ := h12
            obtain ⟨vz, hm1, evZ, hbr⟩ := evalExprN_match_lit_wild_inv evB
            have hqZ : qualifyName "KernelPrim::klimbs_is_zero" = "KernelPrim::klimbs_is_zero" := rfl
            simp only [callE, vE, qualifyExprF, qualifyExpr, hqZ, Option.map_some,
              Aiur.Generic.Expr.map, List.map] at evZ
            obtain ⟨_, vp, hmQ, _, evQ, hcalZ⟩ := evalExprN_call1_inv evZ
            obtain ⟨hlq, _⟩ := evalExprN_var_inv evQ
            subst hmQ
            simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq] at hlq
            obtain ⟨_, rfl⟩ := hlq
            obtain ⟨rfl, _⟩ := kp.nat_is_zero n p hm _ _ hp hcalZ.toEvalFn
            subst hm1
            rcases hbr with ⟨hz0, evS⟩ | ⟨hzNe, evZ'⟩
            · cases n with
              | zero => simp at hz0
              | succ m =>
                cases hks : P.known.natSucc with
                | none =>
                  dsimp only [cx] at hs; simp only [hks] at hs
                  exact False.elim (evalExprN_of_isTrapExpr
                    (bTrapE_poly_isTrap hs (fun _ _ _ => rfl)
                      (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1 evS)
                | some ks =>
                  dsimp only [cx] at hs
                  simp only [hks, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
                  obtain ⟨rfl, rfl⟩ := hs
                  simp only [List.cons_append, List.nil_append] at evS
                  exact ⟨ks, [.lit (.nat m)], _, (localName (sB.base.nextLocal + 1), p) :: locals,
                    by simp [Fir.Val.asCtor, hks], hpickSome ks evS, evS,
                    Or.inr ⟨rfl, sB.base.nextLocal + 1, p, Nat.le_trans hleStM (Nat.le_succ _), rfl⟩⟩
            · cases n with
              | zero =>
                cases hkz : P.known.natZero with
                | none =>
                  dsimp only [cx] at hz; simp only [hkz] at hz
                  exact False.elim (evalExprN_of_isTrapExpr
                    (bTrapE_poly_isTrap hz (fun _ _ _ => rfl)
                      (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)).1 evZ')
                | some kz =>
                  dsimp only [cx] at hz
                  simp only [hkz, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hz
                  obtain ⟨rfl, rfl⟩ := hz
                  simp only [List.cons_append, List.nil_append] at evZ'
                  exact ⟨kz, [], _, (localName (sB.base.nextLocal + 1), p) :: locals,
                    by simp [Fir.Val.asCtor, hkz], hpickSome kz evZ', evZ',
                    Or.inr ⟨rfl, sB.base.nextLocal + 1, p, Nat.le_trans hleStM (Nat.le_succ _), rfl⟩⟩
              | succ _ => exact False.elim (hzNe (by simp))
          · rw [hsel12] at h12; cases h12
        | erased =>
          have hmissArms := selectArm_ctorArms_miss_b (P := P) (world := world) (h := hm) (ps := []) Lower.ctorNameOf_ne_E firsts
          have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "E" [])
              ([natArm, bigNatArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
              .ok (some ([], qualifyExprF F erTr)) := by
            have hEN : ("E" != "N") = true := by decide
            have hEBN : ("E" != "BN") = true := by decide
            simp only [natArm, bigNatArm, erasedArm, List.map_cons, SourceSemantics.selectArm, pN, pC,
              qualifyPatF, qualifyPat, qualifyTy, objTy, Lower.qualifyName_obj, Aiur.Generic.Pattern.map,
              World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
              Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons,
              List.length_nil, bne_self_eq_false, Bool.false_or, Bool.or_self, Bool.false_eq_true,
              hEN, hEBN, Bool.true_or, bind, Except.bind, pure, Except.pure]
            simp [matchListWith, pure, Except.pure]
          have hsel12 := selectArm_append_of_none_b hmissArms hselMid
          rcases selectArm_append_inv_b hsel with h12 | ⟨h12, _⟩
          · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12
            obtain ⟨rfl, rfl⟩ := h12; exact False.elim (evalExprN_of_isTrapExpr herTrap evB)
          · rw [hsel12] at h12; cases h12
        | @str s bw _ =>
          have hmissArms := selectArm_ctorArms_miss_b (P := P) (world := world) (h := hm) (ps := [bw]) Lower.ctorNameOf_ne_S firsts
          have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw])
              ([natArm, bigNatArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
              .ok (some ([], qualifyExprF F stTr)) := by
            have hSN : ("S" != "N") = true := by decide
            have hSBN : ("S" != "BN") = true := by decide
            have hSE : ("S" != "E") = true := by decide
            simp only [natArm, bigNatArm, erasedArm, strArm, List.map_cons, SourceSemantics.selectArm,
              pN, pC, qualifyPatF, qualifyPat, qualifyTy, objTy, Lower.qualifyName_obj,
              Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName,
              Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte,
              List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_or, Bool.or_self,
              Bool.false_eq_true, hSN, hSBN, hSE, Bool.true_or, bind, Except.bind, pure, Except.pure]
            simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure]
          have hsel12 := selectArm_append_of_none_b hmissArms hselMid
          rcases selectArm_append_inv_b hsel with h12 | ⟨h12, _⟩
          · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12
            obtain ⟨rfl, rfl⟩ := h12; exact False.elim (evalExprN_of_isTrapExpr hstTrap evB)
          · rw [hsel12] at h12; cases h12
        | @ctor ci idx entry fs ps hget hkey hflen hvrs =>
          have hpsLen : ps.length = entry.arity := by have := hvrs.length_eq; omega
          have hctorSel := selectArm_ctorArms_ctor_b (world := world) (h := hm) hnd hkeys hget hpsLen firsts
          rw [firstPerKey_nil_find?, hkey] at hctorSel
          have hmissMid : SourceSemantics.selectArm world [] hm (.construct objQName (ctorNameOf idx ci.key) ps)
              ([natArm, bigNatArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none := by
            have hN := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx ci.key)
            have hBN := bne_iff_ne.mpr (ctorNameOf_ne_BN idx ci.key)
            have hE := bne_iff_ne.mpr (Lower.ctorNameOf_ne_E idx ci.key)
            have hS := bne_iff_ne.mpr (Lower.ctorNameOf_ne_S idx ci.key)
            simp only [natArm, bigNatArm, erasedArm, strArm, List.map_cons, List.map_nil,
              SourceSemantics.selectArm, pN, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
              Lower.qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
              constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.isEmpty_nil, ↓reduceIte,
              List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_or, hN, hBN, hE, hS,
              Bool.true_or, bind, Except.bind, pure, Except.pure]
          cases hf : altEs.find? (·.1 == ci.key) with
          | some kb =>
            rcases kb with ⟨k', be⟩
            have hk'Eq : k' = ci.key := beq_iff_eq.mp (by simpa using List.find?_some hf)
            subst hk'Eq
            rw [hf, Option.map_some] at hctorSel
            rcases selectArm_append_inv_b hsel with h12 | ⟨h12, _⟩
            · rcases selectArm_append_inv_b h12 with h1 | ⟨h1, _⟩
              · rw [hctorSel, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h1
                obtain ⟨rfl, rfl⟩ := h1
                exact ⟨ci.key, fs, be, locals, rfl, Or.inl hf, evB, Or.inl rfl⟩
              · rw [hctorSel] at h1; cases h1
            · have := (selectArm_append_none_inv_b h12).1; rw [hctorSel] at this; cases this
          | none =>
            rw [hf, Option.map_none] at hctorSel
            rcases selectArm_append_inv_b hsel with h12 | ⟨_, h3⟩
            · rcases selectArm_append_inv_b h12 with h1 | ⟨_, h2⟩
              · rw [hctorSel] at h1; cases h1
              · rw [hmissMid] at h2; cases h2
            · cases hd : dE with
              | none => rw [hd] at h3; cases h3
              | some de =>
                rw [hd] at h3
                simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h3
                obtain ⟨rfl, rfl⟩ := h3
                exact ⟨ci.key, fs, de, locals, rfl, Or.inr ⟨hf, rfl⟩, evB, Or.inl rfl⟩

end BigRhsAndCaseSim


end IxCC.AiurBackend.BigNatWholeProof
