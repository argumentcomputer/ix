import IxCCAiur.BigNatWholeEnv
import IxCCAiur.TypedBackward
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

open private bBind_step_inv except_err_elim liftBase_ok_inv ite_blower_inv bFreshLocal_poly bFreshLocalPub tPrimE_w8_spec wrapBigBool_ok_inv withUnboxedWordArgs_w8_false_inv bMarkStLe_inv from IxCCAiur.BigNatWholeState
open private tBind_step_inv_b from IxCCAiur.BigNatWholeEnv

/-! ### Section 5c: Backward Simulation of `TypedLower.tPrimE` (Base Fallthrough) and `BigNatLower.tPrimBigE` -/

section BigPrimSim

private theorem tMark_step_inv_b {α : Type} {fM : (Demand → Demand) → TLowerM Unit}
    {u : Demand → Demand} {k : Unit → TLowerM α} {st st' : TState} {r : α}
    (h : (fM u >>= k) st = .ok (r, st'))
    (hdef : ∀ u' s, fM u' s = .ok ((), { s with demand := u' s.demand }))
    (hle : ∀ d, DemandLe d (u d)) :
    ∃ s1, TStateLe st s1 ∧ s1.demand = u st.demand ∧ k () s1 = .ok (r, st') := by
  obtain ⟨⟨⟩, s1, hm, hk⟩ := tBind_step_inv_b h
  rw [hdef] at hm; simp only [Except.ok.injEq, Prod.mk.injEq] at hm
  obtain ⟨_, rfl⟩ := hm
  exact ⟨{ st with demand := u st.demand }, ⟨Nat.le_refl _, Nat.le_refl _, rfl, hle _⟩, rfl, hk⟩

private theorem tFreshLocal_poly_b {fF : TLowerM String} {st st' : TState} {nm : String}
    (h : fF st = .ok (nm, st'))
    (hdef : ∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) :
    nm = localName st.nextLocal ∧ st' = { st with nextLocal := st.nextLocal + 1 } := by
  rw [hdef] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem xor_lt_256_b {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 := by
  have := Nat.xor_lt_two_pow (n := 8) ha hb
  simpa using this

private theorem evalRhs_natAdd {P : Program} {ρ : Env} {a b : Arg} {n1 n2 : Nat}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2))) :
    Fir.evalRhs P ρ (.prim .natAdd [a, b]) = .ok (.lit (.nat (n1 + n2))) := by
  simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs]

private theorem evalRhs_natSub {P : Program} {ρ : Env} {a b : Arg} {n1 n2 : Nat}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2))) :
    Fir.evalRhs P ρ (.prim .natSub [a, b]) = .ok (.lit (.nat (n1 - n2))) := by
  simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs]

private theorem evalRhs_natDiv {P : Program} {ρ : Env} {a b : Arg} {n1 n2 : Nat}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2))) :
    Fir.evalRhs P ρ (.prim .natDiv [a, b]) = .ok (.lit (.nat (n1 / n2))) := by
  simp only [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs,
    Option.map_some, Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2]
  cases n2 <;> simp

private theorem evalRhs_natMod {P : Program} {ρ : Env} {a b : Arg} {n1 n2 : Nat}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2))) :
    Fir.evalRhs P ρ (.prim .natMod [a, b]) = .ok (.lit (.nat (n1 % n2))) := by
  simp only [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs,
    Option.map_some, Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2]
  cases n2 <;> simp

private theorem evalRhs_natShl {P : Program} {ρ : Env} {a b : Arg} {n1 n2 : Nat}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2))) :
    Fir.evalRhs P ρ (.prim .natShl [a, b]) = .ok (.lit (.nat (n1 <<< n2))) := by
  simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs, Nat.shiftLeft_eq]

private theorem evalRhs_natShr {P : Program} {ρ : Env} {a b : Arg} {n1 n2 : Nat}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2))) :
    Fir.evalRhs P ρ (.prim .natShr [a, b]) = .ok (.lit (.nat (n1 >>> n2))) := by
  simp only [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs, Option.map_some,
    Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq, Fir.Val.lit.injEq,
    Lam.Lit.nat.injEq]
  change (if n1.log2 < n2 then 0 else n1 / 2 ^ n2) = n1 >>> n2
  rw [Nat.shiftRight_eq_div_pow]
  split
  · rename_i hlog
    cases n1 with
    | zero => simp
    | succ m => exact (Nat.div_eq_of_lt ((Nat.log2_lt (by omega)).mp hlog)).symm
  · rfl

private theorem evalRhs_natBeq {P : Program} {ρ : Env} {a b : Arg} {n1 n2 : Nat} {v : Fir.Val}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2)))
    (hv : Fir.boolVal P (n1 == n2) = some v) :
    Fir.evalRhs P ρ (.prim .natBeq [a, b]) = .ok v := by
  simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs, hv, Sem.Result.ofOption]

private theorem evalRhs_natBle {P : Program} {ρ : Env} {a b : Arg} {n1 n2 : Nat} {v : Fir.Val}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2)))
    (hv : Fir.boolVal P (decide (n1 ≤ n2)) = some v) :
    Fir.evalRhs P ρ (.prim .natBle [a, b]) = .ok v := by
  simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs, hv, Sem.Result.ofOption]

private theorem evalRhs_natBlt {P : Program} {ρ : Env} {a b : Arg} {n1 n2 : Nat} {v : Fir.Val}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2)))
    (hv : Fir.boolVal P (decide (n1 < n2)) = some v) :
    Fir.evalRhs P ρ (.prim .natBlt [a, b]) = .ok v := by
  simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs, hv, Sem.Result.ofOption]

private theorem evalRhs_w8_ofNat {P : Program} {ρ : Env} {a : Arg} {n : Nat}
    (ha : a.eval ρ = some (.lit (.nat n))) :
    Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [a]) = .ok (.lit (.nat (n % 256))) := by
  simp [Fir.evalRhs, Fir.evalArgs, ha, Fir.primResult, Fir.natArgs, Lam.Prim.sem,
    Lam.wordSem, Src.WordOp.arity, Src.WordOp.isDecision, Src.WordOp.eval,
    Src.Width.size, Src.Width.bits, Src.WordResult.val]

private theorem evalRhs_w8_toNat {P : Program} {ρ : Env} {a : Arg} {n : Nat}
    (ha : a.eval ρ = some (.lit (.nat n))) (hn : n < 256) :
    Fir.evalRhs P ρ (.prim (.word .w8 .toNat) [a]) = .ok (.lit (.nat n)) := by
  simp [Fir.evalRhs, Fir.evalArgs, ha, Fir.primResult, Fir.natArgs, Lam.Prim.sem,
    Lam.wordSem, Src.WordOp.arity, Src.WordOp.isDecision, Src.WordOp.eval,
    Src.Width.size, Src.Width.bits, Src.WordResult.val, hn]

private theorem evalRhs_w8_land {P : Program} {ρ : Env} {a b : Arg} {n1 n2 : Nat}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2)))
    (hn1 : n1 < 256) (hn2 : n2 < 256) :
    Fir.evalRhs P ρ (.prim (.word .w8 .land) [a, b]) = .ok (.lit (.nat (n1 &&& n2))) := by
  simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs, Lam.Prim.sem,
    Lam.wordSem, Src.WordOp.arity, Src.WordOp.isDecision, Src.WordOp.eval,
    Src.Width.size, Src.Width.bits, Src.WordResult.val, hn1, hn2]

private theorem evalRhs_w8_lor {P : Program} {ρ : Env} {a b : Arg} {n1 n2 : Nat}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2)))
    (hn1 : n1 < 256) (hn2 : n2 < 256) :
    Fir.evalRhs P ρ (.prim (.word .w8 .lor) [a, b]) = .ok (.lit (.nat (n1 ||| n2))) := by
  simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs, Lam.Prim.sem,
    Lam.wordSem, Src.WordOp.arity, Src.WordOp.isDecision, Src.WordOp.eval,
    Src.Width.size, Src.Width.bits, Src.WordResult.val, hn1, hn2]

private theorem evalRhs_w8_xor {P : Program} {ρ : Env} {a b : Arg} {n1 n2 : Nat}
    (ha : a.eval ρ = some (.lit (.nat n1))) (hb : b.eval ρ = some (.lit (.nat n2)))
    (hn1 : n1 < 256) (hn2 : n2 < 256) :
    Fir.evalRhs P ρ (.prim (.word .w8 .xor) [a, b]) = .ok (.lit (.nat (n1 ^^^ n2))) := by
  simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs, Lam.Prim.sem,
    Lam.wordSem, Src.WordOp.arity, Src.WordOp.isDecision, Src.WordOp.eval,
    Src.Width.size, Src.Width.bits, Src.WordResult.val, hn1, hn2]

private theorem argIsW64Var_bvmToTvmPub_false {vm : BVarMap}
    (hcore : ∀ p ∈ vm, isBigCoreRep p.2.2 = true) (a : Arg) :
    TypedLower.argIsW64Var (bvmToTvmPub vm) a = false := by
  cases a with
  | lit _ | erased => rfl
  | var x =>
    simp only [TypedLower.argIsW64Var, lookup_bvmToTvmPub]
    cases hl : vm.lookup x with
    | none => rfl
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      have hmem : (x, (nx, rx)) ∈ vm := by
        have aux : ∀ (l : BVarMap), l.lookup x = some (nx, rx) → (x, (nx, rx)) ∈ l := by
          intro l; induction l with
          | nil => intro h0; cases h0
          | cons hd tl ih =>
            intro h0; rcases hd with ⟨k, v⟩
            simp only [List.lookup_cons] at h0
            by_cases heq : (x == k) = true
            · simp only [heq, Option.some.injEq] at h0
              subst h0; rw [beq_iff_eq.mp heq]; exact List.mem_cons_self
            · have hf : (x == k) = false := Bool.eq_false_iff.mpr heq
              simp only [hf] at h0; exact List.mem_cons_of_mem _ (ih h0)
        exact aux vm hl
      have hc := hcore _ hmem
      cases rx with
      | bigNat => rfl
      | base rb => cases rb <;> simp [BigRep.toBaseRep, isBigCoreRep, isNatCoreRep] at hc ⊢

private theorem bvmToTvmPub_core {vm : BVarMap} (hcore : ∀ p ∈ vm, isBigCoreRep p.2.2 = true) :
    ∀ p ∈ bvmToTvmPub vm, isNatCoreRep p.2.2 = true := by
  intro p hp
  obtain ⟨⟨v, nm, br⟩, hm, rfl⟩ := List.mem_map.mp hp
  have hc := hcore _ hm
  cases br with
  | bigNat => rfl
  | base rb => exact hc

private theorem smallLitNat?_eq_some_b {maxK : Nat} {a : Arg} {k : Nat}
    (h : TypedLower.smallLitNat? maxK a = some k) : a = .lit (.nat k) ∧ k ≤ maxK := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [TypedLower.smallLitNat?] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, ‹_›⟩
      · cases h
    | str _ => simp [TypedLower.smallLitNat?] at h
  | var _ | erased => simp [TypedLower.smallLitNat?] at h

private theorem boolPairExpr_stateLe_b {cx : TCx} {target : Rep} {st st' : TState}
    {ttE ffE : Lower.Expr}
    (h : TypedLower.boolPairExpr cx target st = .ok ((ttE, ffE), st')) :
    TStateLe st st' ∧ (target = .obj ∨ ∃ ind, target = .enum ind) := by
  unfold TypedLower.boolPairExpr at h
  cases target with
  | «enum» ind =>
    cases hbe : cx.boolEnum? with
    | none =>
      simp only [hbe] at h
      exact False.elim (except_err_elim h rfl)
    | some p =>
      rcases p with ⟨bind_, _, _⟩
      simp only [hbe] at h
      by_cases hbi : (bind_ == ind) = true
      · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨TStateLe.refl _, Or.inr ⟨ind, rfl⟩⟩
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at h
        exact False.elim (except_err_elim h rfl)
  | obj =>
    obtain ⟨s1, hle1, _, h⟩ := tMark_step_inv_b h (fun _ _ => rfl)
      (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    cases hbn : (Lower.Cx.mk cx.P).boolNames with
    | none =>
      simp only [hbn] at h
      exact False.elim (except_err_elim h rfl)
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨hle1, Or.inl rfl⟩
  | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
    dsimp only at h
    exact False.elim (except_err_elim h rfl)

mutual

private theorem BVR_of_VR {F : Type} [Field F] {P : Program} {e be : String} {h : Heap F}
    {v : Fir.Val} {w : SourceValue F} :
    VR P e be h v w → BVR P e be h v w
  | .nat hs => .nat hs
  | .erased => .erased
  | .str hbs => .str hbs
  | .ctor hget hkey har hfs => .ctor hget hkey har (BVRs_of_VRs hfs)

private theorem BVRs_of_VRs {F : Type} [Field F] {P : Program} {e be : String} {h : Heap F}
    {vs : List Fir.Val} {ps : List (SourceValue F)} :
    VRs P e be h vs ps → BVRs P e be h vs ps
  | .nil => .nil
  | .cons ha hd tl => .cons ha (BVR_of_VR hd) (BVRs_of_VRs tl)

end

variable {F : Type} [Field F] [DecidableEq F]

private theorem eval_boolPairExpr_base {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F}
    (hkeys : (P.ctors.map (·.key)).Nodup)
    {dDepth : Nat} {locals : Environment F Nat} {ttE ffE : Lower.Expr}
    {target : Rep} {st st' : TState} {h h' : Heap F} {r : SourceValue F} {b : Bool}
    (hb : TypedLower.boolPairExpr { P, cert, feat := scanFeatures P, sched } target st = .ok ((ttE, ffE), st'))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F (if b then ttE else ffE)) h r h')
    (hTarget : ∀ v, Fir.boolVal P b = some v → BCoerceTargetOk P cert (scanFeatures P) (.base target) v) :
    ∃ v, Fir.boolVal P b = some v ∧ BTVR P cert plan fast h' (.base target) v r ∧ h' = h := by
  have htg : target = .obj ∨ ∃ ind, target = .enum ind := (boolPairExpr_stateLe_b hb).2
  have hT' : ∀ v, Fir.boolVal P b = some v → CoerceTargetOk P cert (scanFeatures P) target v := by
    intro v hv
    rcases htg with rfl | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact hTarget v hv
  obtain ⟨v, hbv, htvr, rfl⟩ := eval_boolPairExpr hkeys hb ev hT'
  refine ⟨v, hbv, ?_, rfl⟩
  rcases htg with rfl | ⟨_, rfl⟩
  · cases htvr with
    | obj hvr => exact .obj (BVR_of_VR hvr)
  · cases htvr with
    | enumVal he hm hi hk ha => exact .enumVal he hm hi hk ha

private theorem eval_tArgRaw_base {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F}
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {st st' : TState} {e : Lower.Expr} {r : Rep}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (ha : TypedLower.tArgRaw { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a st = .ok ((e, r), st'))
    (hnotBig : isBigArgPub vm a = false)
    (henv : BEnvRel P cert plan fast h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ v, a.eval ρ = some v ∧ BTVR P cert plan fast h' (.base r) v w ∧ Heap.Extends h h' := by
  cases a with
  | var x =>
    unfold TypedLower.tArgRaw at ha
    dsimp only at ha
    rw [lookup_bvmToTvmPub] at ha
    cases hl : vm.lookup x with
    | none => simp only [hl, Option.map_none] at ha; exact False.elim (except_err_elim ha rfl)
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      cases rx with
      | bigNat => simp [isBigArgPub, hl] at hnotBig
      | base rb =>
        simp only [hl, Option.map_some, BigRep.toBaseRep, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at ha
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨hloc, rfl⟩ := evalExprN_var_inv ev
        obtain ⟨v, hρ, hb⟩ := henv.rel x nx (.base rb) w hl hloc
        exact ⟨v, hρ, hb, Heap.Extends.refl _⟩
  | lit l =>
    cases l with
    | nat n =>
      unfold TypedLower.tArgRaw at ha
      by_cases hn : n < natLimit
      · simp only [hn, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
        exact ⟨.lit (.nat n), rfl, .nat (Nat.lt_min.mpr ⟨Nat.lt_succ_self _, hn⟩), Heap.Extends.refl _⟩
      · simp only [hn, ↓reduceIte] at ha; exact False.elim (except_err_elim ha rfl)
    | str s =>
      unfold TypedLower.tArgRaw at ha
      obtain ⟨_, _, _, ha⟩ := tMark_step_inv_b ha (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      have hqObj : qualifyName objName = objQName := rfl
      simp only [strE, mk, qualifyExprF, qualifyExpr, hqObj, Option.map_some,
        Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
      cases hargs with | cons evB htl =>
      cases htl
      obtain ⟨hb, ext⟩ := eval_bytesE evB
      exact ⟨.lit (.str s), rfl, .obj (.str hb), ext⟩
  | erased =>
    unfold TypedLower.tArgRaw at ha
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv ev
    exact ⟨.erased, rfl, .irr, Heap.Extends.refl _⟩

private theorem eval_tArgRaw_to_nat_base {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {vm : BVarMap} {a : Arg}
    {st0 s1 s2 st' : TState} {ea xa : Lower.Expr} {ra : Rep}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hraw : TypedLower.tArgRaw { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a st0 = .ok ((ea, ra), s1))
    (hco : TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } ra (.nat natLimit) ea s2 = .ok (xa, st'))
    (hvmCore : ∀ p ∈ vm, isBigCoreRep p.2.2 = true)
    (hnotBig : isBigArgPub vm a = false)
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F xa) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < ra.fieldBound ∧ n < natLimit ∧
      w = .field (n : F) ∧ Heap.Extends h h' := by
  have hraCore : isNatCoreRep ra = true := (tArgRaw_spec hraw).2.2 (bvmToTvmPub_core hvmCore)
  obtain ⟨v, ⟨haEv, hfb⟩, hb, ext⟩ := eval_coerceE_base fc lw ps hbc hwf hco hraCore rfl
    (fun _ => ⟨by simp, by simp⟩) hdem ev
    (Q := fun v => a.eval ρ = some v ∧ (ra.isFieldNat = true → ∀ n, v = .lit (.nat n) → n < ra.fieldBound))
    (fun w0 hm ev0 => by
      obtain ⟨v0, ha0, hb0, ext0⟩ := eval_tArgRaw_base hraw hnotBig henv ev0
      refine ⟨v0, ⟨ha0, fun hfn n hn => ?_⟩, hb0, ext0⟩
      subst hn
      cases ra with
      | nat b =>
        obtain ⟨n', hmin, hlit, _⟩ := BTVR_nat_inv hb0
        cases hlit; exact hmin
      | w8 =>
        obtain ⟨n', hn8, hlit, _⟩ := BTVR_w8_inv hb0
        cases hlit; exact hn8
      | w16 =>
        obtain ⟨n', hn16, hlit, _⟩ := BTVR_w16_inv hb0
        cases hlit; exact hn16
      | irr | w32 | w64 | «enum» _ | data _ | obj => simp [Rep.isFieldNat] at hfn)
    (fun _ _ => Or.inr (Or.inl rfl))
  obtain ⟨n, hmin, rfl, rfl⟩ := BTVR_nat_inv hb
  have hn : n < natLimit := (Nat.lt_min.mp hmin).2
  have hltBound : n < ra.fieldBound := by
    cases hfn : ra.isFieldNat with
    | true => exact hfb hfn n rfl
    | false => cases ra <;> simp [Rep.isFieldNat, Rep.fieldBound] at hfn ⊢ <;> exact hn
  exact ⟨n, haEv, hltBound, hn, rfl, ext⟩

private theorem eval_tArgE_to_nat_base {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {vm : BVarMap} {a : Arg}
    {st st' : TState} {xa : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (ha : TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a (.nat natLimit) st = .ok (xa, st'))
    (hvmCore : ∀ p ∈ vm, isBigCoreRep p.2.2 = true)
    (hnotBig : isBigArgPub vm a = false)
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F xa) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < natLimit ∧ w = .field (n : F) ∧ Heap.Extends h h' := by
  have ha' : (TypedLower.tArgRaw { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a >>=
      fun (ea, ra) => TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } ra (.nat natLimit) ea) st = .ok (xa, st') := by
    unfold TypedLower.tArgE at ha
    cases a with
    | var _ | erased => exact ha
    | lit l => cases l <;> exact ha
  obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := tBind_step_inv_b ha'
  obtain ⟨n, hev, _, hn, rfl, ext⟩ := eval_tArgRaw_to_nat_base fc lw ps hbc hwf hraw hco hvmCore hnotBig hdem henv ev
  exact ⟨n, hev, hn, rfl, ext⟩

private theorem eval_tArgE_to_w8_base {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {vm : BVarMap} {a : Arg}
    {st st' : TState} {xa : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (ha : TypedLower.tArgE { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a .w8 st = .ok (xa, st'))
    (hvmCore : ∀ p ∈ vm, isBigCoreRep p.2.2 = true)
    (hnotBig : isBigArgPub vm a = false) (hnotObj : isObjArgPub vm a = false)
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F xa) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < 256 ∧ w = .field (n : F) ∧ Heap.Extends h h' := by
  have ha' : (TypedLower.tArgRaw { P, cert, feat := scanFeatures P, sched } (bvmToTvmPub vm) a >>=
      fun (ea, ra) => TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } ra .w8 ea) st = .ok (xa, st') := by
    unfold TypedLower.tArgE at ha
    cases a with
    | var _ | erased => exact ha
    | lit l => cases l <;> exact ha
  obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := tBind_step_inv_b ha'
  have hraCore : isNatCoreRep ra = true := (tArgRaw_spec hraw).2.2 (bvmToTvmPub_core hvmCore)
  cases a with
  | lit l =>
    cases l with
    | str s =>
      unfold TypedLower.tArgRaw at hraw
      obtain ⟨_, _, _, hraw⟩ := tMark_step_inv_b hraw (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hraw
      unfold TypedLower.coerceE at hco
      have hneOW : (Rep.obj == Rep.w8) = false := rfl
      simp only [hneOW, Bool.false_eq_true, ↓reduceIte] at hco
      obtain ⟨_, _, _, hco⟩ := tMark_step_inv_b hco (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨tmp, _, htmp, hco⟩ := tBind_step_inv_b hco
      obtain ⟨rfl, rfl⟩ := tFreshLocal_poly_b htmp (fun _ => rfl)
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
      obtain ⟨rfl, rfl⟩ := hco
      have hqObj : qualifyName objName = objQName := rfl
      simp only [matchE, pN, strE, mk, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy, hqObj,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨w0, hm, bs, body, evStr, hsel, _⟩ := evalExprN_match_inv ev
      obtain ⟨ws, _, rfl⟩ := evalExprN_construct_inv evStr
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName,
        Ty.toCore, Instance.symbol] at hsel
    | nat n =>
      have hraNotObj : ra ≠ .obj := by
        unfold TypedLower.tArgRaw at hraw
        dsimp only at hraw
        split at hraw
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
          obtain ⟨⟨_, rfl⟩, _⟩ := hraw; simp
        · exact False.elim (except_err_elim hraw rfl)
      obtain ⟨v, hev, hb, ext⟩ := eval_coerceE_base fc lw ps hbc hwf hco hraCore rfl
        (fun h0 => False.elim (hraNotObj h0)) hdem ev
        (fun w0 hm ev0 => eval_tArgRaw_base hraw hnotBig henv ev0) (fun _ _ => trivial)
      obtain ⟨m, hm8, rfl, rfl⟩ := BTVR_w8_inv hb
      exact ⟨m, hev, hm8, rfl, ext⟩
  | erased =>
    have hraNotObj : ra ≠ .obj := by
      unfold TypedLower.tArgRaw at hraw
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hraw
      obtain ⟨⟨_, rfl⟩, _⟩ := hraw; simp
    obtain ⟨v, hev, hb, ext⟩ := eval_coerceE_base fc lw ps hbc hwf hco hraCore rfl
      (fun h0 => False.elim (hraNotObj h0)) hdem ev
      (fun w0 hm ev0 => eval_tArgRaw_base hraw hnotBig henv ev0) (fun _ _ => trivial)
    obtain ⟨m, hm8, rfl, rfl⟩ := BTVR_w8_inv hb
    exact ⟨m, hev, hm8, rfl, ext⟩
  | var x =>
    have hraNotObj : ra ≠ .obj := by
      unfold TypedLower.tArgRaw at hraw
      dsimp only at hraw
      rw [lookup_bvmToTvmPub] at hraw
      cases hl : vm.lookup x with
      | none => simp only [hl, Option.map_none] at hraw; exact False.elim (except_err_elim hraw rfl)
      | some nr =>
        rcases nr with ⟨nx, rx⟩
        cases rx with
        | bigNat => simp [isBigArgPub, hl] at hnotBig
        | base rb =>
          cases rb with
          | obj => simp [isObjArgPub, hl] at hnotObj
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
            simp only [hl, Option.map_some, BigRep.toBaseRep, pure, StateT.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at hraw
            obtain ⟨⟨_, rfl⟩, _⟩ := hraw; simp
    obtain ⟨v, hev, hb, ext⟩ := eval_coerceE_base fc lw ps hbc hwf hco hraCore rfl
      (fun h0 => False.elim (hraNotObj h0)) hdem ev
      (fun w0 hm ev0 => eval_tArgRaw_base hraw hnotBig henv ev0) (fun _ _ => trivial)
    obtain ⟨m, hm8, rfl, rfl⟩ := BTVR_w8_inv hb
    exact ⟨m, hev, hm8, rfl, ext⟩

private theorem eval_subBorrowFnName_b {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hneNone : lp.tier ≠ .none) (hneedSub : lp.demand.needSubBorrow56 = true)
    {ra rb : Rep} {n1 n2 : Nat} {d : Nat} {r : SourceValue F} {h h' : Heap F}
    (hfb : (n1 < ra.fieldBound ∧ n2 < rb.fieldBound) ∨ (n1 < rb.fieldBound ∧ n2 < ra.fieldBound))
    (hn1 : n1 < natLimit) (hn2 : n2 < natLimit)
    (hcal : EvalFnN world d (qualifyName (TypedLower.subBorrowFnName ra rb))
      [.field (n1 : F), .field (n2 : F)] h r h') :
    h' = h ∧
    r = .tuple [.field ((n1 - n2 : Nat) : F), .field (if n2 ≤ n1 then (1 : F) else 0)] := by
  unfold TypedLower.subBorrowFnName at hcal
  split at hcal
  · rename_i hu8
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8
    have hq : qualifyName "sub_borrow_u8" = qualified "sub_borrow_u8" := rfl
    rw [hq] at hcal
    exact eval_sub_borrow_u8 fc (lw.byteCheck hneNone) (ps.hasSubBorrowU8 lw hneedSub)
      (by rcases hfb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (by rcases hfb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) hcal.toEvalFn
  · split at hcal
    · rename_i hu16
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu16
      have hq : qualifyName "sub_borrow_u16" = qualified "sub_borrow_u16" := rfl
      rw [hq] at hcal
      exact eval_sub_borrow_u16 fc (lw.byteCheck hneNone) (ps.hasSubBorrowU16 lw hneedSub)
        (by rcases hfb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
        (by rcases hfb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) hcal.toEvalFn
    · split at hcal
      · rename_i hu32
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu32
        have hq : qualifyName "sub_borrow_u32" = qualified "sub_borrow_u32" := rfl
        rw [hq] at hcal
        exact eval_sub_borrow_u32 fc (lw.byteCheck hneNone) (ps.hasSubBorrowU32 lw hneedSub)
          (by rcases hfb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
          (by rcases hfb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) hcal.toEvalFn
      · have hq : qualifyName "sub_borrow_56" = qualified "sub_borrow_56" := rfl
        rw [hq] at hcal
        exact eval_sub_borrow_56 fc (lw.byteCheck hneNone) (ps.hasSubBorrow56 lw hneedSub)
          hn1 hn2 hcal.toEvalFn

private theorem eval_constSubMatch_poly_b {world : World F} {d : Nat} {locals : Environment F Nat}
    (fc : FieldCompatible64 F) {fCS : Lower.Expr → Nat → Lower.Expr}
    {tmp : String} {n k : Nat} {h h' : Heap F} {r : SourceValue F}
    (hn : n < natLimit) (hk : k < natLimit)
    (hloc : locals.find? (·.1 == tmp) = some (tmp, .field (n : F)))
    (ev : EvalExprN world d [] locals (qualifyExprF F (fCS (vE tmp) k)) h r h')
    (hdef : ∀ xE m, fCS xE m = TypedBackward.constSubMatchE xE m) :
    r = .field ((n - k : Nat) : F) ∧ h' = h := by
  rw [hdef] at ev; exact evalExprN_constSubMatch fc hn hk hloc ev

private theorem eval_tDivModE_base {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {vm : BVarMap} {a b : Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr} {isMod : Bool}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hvmCore : ∀ p ∈ vm, isBigCoreRep p.2.2 = true)
    (hnoBigA : isBigArgPub vm a = false) (hnoBigB : isBigArgPub vm b = false)
    (hlocVm : AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (htCore : isNatCoreRep target = true)
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (hDivMod : TypedLower.tDivModE isMod { P, cert, feat := scanFeatures P, sched }
      (bvmToTvmPub vm) a b target st = .ok (res, st'))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, Fir.evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, b]) = .ok v →
      BCoerceTargetOk P cert (scanFeatures P) (.base target) v) :
    ∃ v, Fir.evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, b]) = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (.base target) v r ∧ Heap.Extends h h' := by
  set cx : TCx := { P, cert, feat := scanFeatures P, sched }
  unfold TypedLower.tDivModE at hDivMod
  obtain ⟨⟨ea, ra⟩, s1, hrawA, h0a⟩ := tBind_step_inv_b hDivMod
  dsimp only at h0a
  obtain ⟨xa, s2, hcoA, h0⟩ := tBind_step_inv_b h0a
  have hle12 : TStateLe st s2 := (tArgRaw_spec hrawA).1.trans (coerceE_spec hcoA).1
  have hDyn :
      ∀ (fM : (Demand → Demand) → TLowerM Unit) (fF : TLowerM String)
        (pickDm : Rep → String) (outBound : Nat),
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
      (∀ rb, pickDm rb = "divmod_56" ∨
        (pickDm rb = "divmod_u8" ∧ ra.fieldBound ≤ 256 ∧ rb.fieldBound ≤ 256) ∨
        (pickDm rb = "divmod_small_56" ∧ rb.fieldBound ≤ 256)) →
      (outBound = natLimit ∨ (outBound = 256 ∧ ra.fieldBound ≤ 256)) →
      (do let (eb, rb) ← TypedLower.tArgRaw cx (bvmToTvmPub vm) b
          let xb ← TypedLower.coerceE cx rb (.nat natLimit) eb
          fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                               needCheckU24 := true, needSubBorrow56 := true }
          let tx ← fF
          let ty ← fF
          let res := letE tx xa <| letE ty xb <|
            matchE (vE ty)
              [(.literal 0, if isMod then vE tx else litE 0),
               (.wildcard, .project (callE (pickDm rb) [vE tx, vE ty]) (if isMod then 1 else 0))]
          TypedLower.coerceE cx (.nat outBound) target res) s2 = .ok (res, st') →
      ∃ v, Fir.evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, b]) = .ok v ∧
        BTVR P cert plan (bigFast P cert) h' (.base target) v r ∧ Heap.Extends h h' := by
    intro fM fF pickDm outBound hfM hfF hPick hOut hd0
    obtain ⟨⟨eb, rb⟩, s3, hrawB, hd0⟩ := tBind_step_inv_b hd0
    dsimp only at hd0
    obtain ⟨xb, s4, hcoB, hd0⟩ := tBind_step_inv_b hd0
    obtain ⟨s5, hle5, hdem5, hd0⟩ := tMark_step_inv_b hd0 hfM
      (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨tx, s6, htx, hd0⟩ := tBind_step_inv_b hd0
    obtain ⟨rfl, rfl⟩ := tFreshLocal_poly_b htx hfF
    obtain ⟨ty, s7, hty, hco⟩ := tBind_step_inv_b hd0
    obtain ⟨rfl, rfl⟩ := tFreshLocal_poly_b hty hfF
    have hle34 : TStateLe s2 s4 := (tArgRaw_spec hrawB).1.trans (coerceE_spec hcoB).1
    have hleCo := (coerceE_spec hco).1
    have hle67 : TStateLe s5 { s5 with nextLocal := s5.nextLocal + 1 + 1 } :=
      ⟨by dsimp only; omega, Nat.le_refl _, rfl, DemandLe.refl _⟩
    have hdemS5 : DemandLe s5.demand lp.demand := (hle67.trans hleCo).demand.trans hdem
    have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
    have hdemS2 : DemandLe s2.demand lp.demand := hle34.demand.trans hdemS4
    have hfreshTx : localName s5.nextLocal ∉ vm.map (fun p => p.2.1) :=
      hlocVm.not_mem ((hle12.trans hle34).trans hle5).nextLocal
    have htxNeTy : localName (s5.nextLocal + 1) ≠ localName s5.nextLocal := fun heq => by
      have := Lower.localName_inj heq; omega
    have htxNeTyB : (localName (s5.nextLocal + 1) == localName s5.nextLocal) = false :=
      beq_false_of_ne htxNeTy
    refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h0 => by cases h0) hdem ev
      (Q := fun v => Fir.evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, b]) = .ok v)
      (fun w0 hm evBody => ?_) hTarget
    simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map] at evBody
    obtain ⟨wx, hm1, evXa, evK1⟩ := evalExprN_let_bind_inv evBody
    obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
      eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnoBigA hdemS2 henv evXa
    obtain ⟨wy, hm2, evXb, evK2⟩ := evalExprN_let_bind_inv evK1
    have henv1 := (henv.extend ext1).cons_unused (nm := localName s5.nextLocal) (w := .field (n1 : F)) hfreshTx
    obtain ⟨n2, hbEv, hfb2, hn2, rfl, ext2⟩ :=
      eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnoBigB hdemS4 henv1 evXb
    obtain ⟨vy, hm3, evY, hbr⟩ := evalExprN_match_lit_wild_inv evK2
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evY
    obtain ⟨hly, rfl⟩ := evalExprN_var_inv evY
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hly
    obtain ⟨_, rfl⟩ := hly
    have hneedDm : lp.demand.needDivMod56 = true := hdemS5.needDivMod56 (by rw [hdem5])
    have hneedMul : lp.demand.needMul56 = true := hdemS5.needMul56 (by rw [hdem5])
    have hneedU56 : lp.demand.needCheckU56 = true := hdemS5.needCheckU56 (by rw [hdem5])
    have hneedU24 : lp.demand.needCheckU24 = true := hdemS5.needCheckU24 (by rw [hdem5])
    have hneedSub : lp.demand.needSubBorrow56 = true := hdemS5.needSubBorrow56 (by rw [hdem5])
    have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedDm])
    have hn1Out : n1 < min outBound natLimit := by rcases hOut with rfl | ⟨rfl, hra⟩ <;> omega
    rcases hbr with ⟨hn2zF, evZero⟩ | ⟨_, evNz⟩
    · have hn2z : n2 = 0 := fc.natCast_inj56 hn2 (by unfold natLimit; omega) (by simpa using Value.field.inj hn2zF)
      subst hn2z
      cases isMod with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, litE, qualifyExprF, qualifyExpr,
          Aiur.Generic.Expr.map] at evZero
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
        have h0Lt : 0 < min outBound natLimit := by rcases hOut with rfl | ⟨rfl, _⟩ <;> (unfold natLimit; omega)
        exact ⟨.lit (.nat 0), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
          .nat h0Lt, ext1.trans ext2⟩
      | true =>
        simp only [↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evZero
        obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evZero
        simp only [List.find?_cons, htxNeTyB, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
        obtain ⟨_, rfl⟩ := hlx
        exact ⟨.lit (.nat n1), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
          .nat hn1Out, ext1.trans ext2⟩
    · simp only [callE, vE, qualifyExprF, qualifyExpr, Option.map_some,
        Aiur.Generic.Expr.map, List.map] at evNz
      obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evNz
      obtain ⟨_, vx', vy', _, hm2', _, evVx, evVy, hcal⟩ := evalExprN_call2_inv evCall
      obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evVx
      simp only [List.find?_cons, htxNeTyB, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
      obtain ⟨_, rfl⟩ := hlx
      obtain ⟨hly', rfl⟩ := evalExprN_var_inv evVy
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hly'
      obtain ⟨_, rfl⟩ := hly'
      have hdmRes : hm = hm2' ∧ 0 < n2 ∧
          Value.tuple vt = .tuple [.field ((n1 / n2 : Nat) : F), .field ((n1 % n2 : Nat) : F)] := by
        rcases hPick rb with h56 | ⟨hu8, hra256, hrb256⟩ | ⟨hsm, hrb256⟩
        · have hq : qualifyName "divmod_56" = qualified "divmod_56" := rfl
          rw [h56, hq] at hcal
          exact eval_divmod_56 fc (lw.byteCheck hneNone) (ps.hasSplit32_24 lw hneedMul)
            (ps.hasCheckU24 lw (Or.inl hneedU24)) (ps.hasCheckU56 lw (Or.inl hneedU56))
            (ps.hasSubBorrow56 lw hneedSub) (ps.hasMul56 lw hneedMul) (ps.hasDivMod56 lw hneedDm)
            hn1 hn2 hcal.toEvalFn
        · have hq : qualifyName "divmod_u8" = qualified "divmod_u8" := rfl
          rw [hu8, hq] at hcal
          exact eval_divmod_u8 fc (lw.byteCheck hneNone) (ps.hasDivModU8 lw hneedDm)
            (lt_trans hn1 (by unfold natLimit fieldBound64; omega)) (by omega) hcal.toEvalFn
        · have hq : qualifyName "divmod_small_56" = qualified "divmod_small_56" := rfl
          rw [hsm, hq] at hcal
          exact eval_divmod_small_56 fc (lw.byteCheck hneNone) (ps.hasCheckU56 lw (Or.inl hneedU56))
            (ps.hasDivModSmall56 lw hneedDm) hn1 (by omega) hcal.toEvalFn
      obtain ⟨rfl, _, hvtEq⟩ := hdmRes
      have hvt := Value.tuple.inj hvtEq; subst hvt
      have hdivOut : n1 / n2 < min outBound natLimit := lt_of_le_of_lt (Nat.div_le_self n1 n2) hn1Out
      have hmodOut : n1 % n2 < min outBound natLimit := lt_of_le_of_lt (Nat.mod_le n1 n2) hn1Out
      cases isMod with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hproj
        subst hproj
        exact ⟨.lit (.nat (n1 / n2)), evalRhs_natDiv haEv hbEv, .nat hdivOut, ext1.trans ext2⟩
      | true =>
        simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj
        subst hproj
        exact ⟨.lit (.nat (n1 % n2)), evalRhs_natMod haEv hbEv, .nat hmodOut, ext1.trans ext2⟩
  cases b with
  | lit l =>
    cases l with
    | nat k =>
      by_cases hk : (decide (1 ≤ k) && decide (k < natLimit)) = true
      · simp only [hk, ↓reduceIte] at h0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        obtain ⟨hk1, hkLim⟩ := hk
        by_cases hkEq1 : (k == 1) = true
        · simp only [hkEq1, ↓reduceIte] at h0
          have hk1Eq : k = 1 := beq_iff_eq.mp hkEq1; subst hk1Eq
          cases isMod with
          | true =>
            simp only [↓reduceIte] at h0
            have hdemS2 : DemandLe s2.demand lp.demand := (coerceE_spec h0).1.demand.trans hdem
            refine eval_coerceE_base fc lw ps hbc hwf h0 rfl htCore (fun h => by cases h) hdem ev
              (Q := fun v => Fir.evalRhs P ρ (.prim .natMod [a, .lit (.nat 1)]) = .ok v)
              (fun w0 hm evS => ?_) hTarget
            simp only [seqE, litE, qualifyExprF, qualifyExpr, qualifyPat,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at evS
            obtain ⟨wx, hm1, evXa, ev0⟩ := evalExprN_let_wildcard_inv evS
            obtain ⟨n1, haEv, _, _, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnoBigA hdemS2 henv evXa
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
            exact ⟨.lit (.nat 0), by simpa [Nat.mod_one] using evalRhs_natMod (P := P) haEv (b := .lit (.nat 1)) rfl,
              .nat (by unfold natLimit; omega), ext1⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h0
            have hdemS2 : DemandLe s2.demand lp.demand := (coerceE_spec h0).1.demand.trans hdem
            refine eval_coerceE_base fc lw ps hbc hwf h0 rfl htCore (fun h => by cases h) hdem ev
              (Q := fun v => Fir.evalRhs P ρ (.prim .natDiv [a, .lit (.nat 1)]) = .ok v)
              (fun w0 hm evXa => ?_) hTarget
            obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnoBigA hdemS2 henv evXa
            exact ⟨.lit (.nat n1), by simpa [Nat.div_one] using evalRhs_natDiv (P := P) haEv (b := .lit (.nat 1)) rfl,
              .nat (Nat.lt_min.mpr ⟨hfb1, hn1⟩), ext1⟩
        · simp only [hkEq1, Bool.false_eq_true, ↓reduceIte] at h0
          by_cases hu8 : (ra.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (k ≤ 256)) = true
          · simp only [hu8, ↓reduceIte] at h0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8
            have hfb256 : ra.fieldBound ≤ 256 := hu8.1.2
            obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv_b h0 (fun _ _ => rfl)
              (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
            have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
            have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
            have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedDm])
            refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
              (Q := fun v => Fir.evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, .lit (.nat k)]) = .ok v)
              (fun w0 hm evProj => ?_) hTarget
            have hq : qualifyName "divmod_u8" = qualified "divmod_u8" := rfl
            simp only [callE, litE, qualifyExprF, qualifyExpr, hq, Option.map_some,
              Aiur.Generic.Expr.map, List.map] at evProj
            obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evProj
            obtain ⟨_, vx, vk, _, hm1, _, evXa, evK, hcal⟩ := evalExprN_call2_inv evCall
            obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnoBigA hdemS2 henv evXa
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evK
            obtain ⟨rfl, _, hvtEq⟩ := eval_divmod_u8 fc (lw.byteCheck hneNone) (ps.hasDivModU8 lw hneedDm)
              (lt_trans hn1 (by unfold natLimit fieldBound64; omega)) (by omega) hcal.toEvalFn
            have hvt := Value.tuple.inj hvtEq; subst hvt
            cases isMod with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hproj
              subst hproj
              have hn256 : n1 < 256 := by omega
              exact ⟨.lit (.nat (n1 / k)), evalRhs_natDiv haEv (b := .lit (.nat k)) rfl,
                .nat (Nat.lt_min.mpr ⟨lt_of_le_of_lt (Nat.div_le_self n1 k) hn256, lt_of_le_of_lt (Nat.div_le_self n1 k) hn1⟩), ext1⟩
            | true =>
              simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj
              subst hproj
              exact ⟨.lit (.nat (n1 % k)), evalRhs_natMod haEv (b := .lit (.nat k)) rfl,
                .nat (Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨Nat.mod_lt n1 (by omega), lt_of_le_of_lt (Nat.mod_le n1 k) (by omega)⟩, lt_of_le_of_lt (Nat.mod_le n1 k) hn1⟩), ext1⟩
          · simp only [hu8, Bool.false_eq_true, ↓reduceIte] at h0
            by_cases hk256 : (k == 256) = true
            · simp only [hk256, ↓reduceIte] at h0
              have hkEq256 : k = 256 := beq_iff_eq.mp hk256; subst hkEq256
              obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv_b h0 (fun _ _ => rfl)
                (fun _ => by constructor <;> first | exact id | (intro _; rfl))
              have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
              have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
              have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
              have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedDm])
              refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
                (Q := fun v => Fir.evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, .lit (.nat 256)]) = .ok v)
                (fun w0 hm evProj => ?_) hTarget
              have hq : qualifyName "divmod_256_56" = qualified "divmod_256_56" := rfl
              simp only [callE, qualifyExprF, qualifyExpr, hq, Option.map_some,
                Aiur.Generic.Expr.map, List.map] at evProj
              obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evProj
              obtain ⟨_, vx, hm1, _, evXa, hcal⟩ := evalExprN_call1_inv evCall
              obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
                eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnoBigA hdemS2 henv evXa
              obtain ⟨rfl, hvtEq⟩ := eval_divmod_256_56 fc (lw.byteCheck hneNone)
                (ps.hasDivMod256_56 lw hneedDm) hn1 hcal.toEvalFn
              have hvt := Value.tuple.inj hvtEq; subst hvt
              cases isMod with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hproj
                subst hproj
                exact ⟨.lit (.nat (n1 / 256)), evalRhs_natDiv haEv (b := .lit (.nat 256)) rfl,
                  .nat (Nat.lt_min.mpr ⟨lt_of_le_of_lt (Nat.div_le_self n1 256) hn1, lt_of_le_of_lt (Nat.div_le_self n1 256) hn1⟩), ext1⟩
              | true =>
                simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj
                subst hproj
                exact ⟨.lit (.nat (n1 % 256)), evalRhs_natMod haEv (b := .lit (.nat 256)) rfl,
                  .nat (Nat.lt_min.mpr ⟨Nat.mod_lt n1 (by decide), lt_of_le_of_lt (Nat.mod_le n1 256) hn1⟩), ext1⟩
            · simp only [hk256, Bool.false_eq_true, ↓reduceIte] at h0
              by_cases hk255 : k ≤ 255
              · simp only [hk255, ↓reduceIte] at h0
                obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv_b h0 (fun _ _ => rfl)
                  (fun _ => by constructor <;> first | exact id | (intro _; rfl))
                have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
                have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
                have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
                have hneedU56 : lp.demand.needCheckU56 = true := hdemS3.needCheckU56 (by rw [hdem3])
                have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedDm])
                refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
                  (Q := fun v => Fir.evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, .lit (.nat k)]) = .ok v)
                  (fun w0 hm evProj => ?_) hTarget
                have hq : qualifyName "divmod_small_56" = qualified "divmod_small_56" := rfl
                simp only [callE, litE, qualifyExprF, qualifyExpr, hq, Option.map_some,
                  Aiur.Generic.Expr.map, List.map] at evProj
                obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evProj
                obtain ⟨_, vx, vk, _, hm1, _, evXa, evK, hcal⟩ := evalExprN_call2_inv evCall
                obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
                  eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnoBigA hdemS2 henv evXa
                obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evK
                obtain ⟨rfl, _, hvtEq⟩ := eval_divmod_small_56 fc (lw.byteCheck hneNone)
                  (ps.hasCheckU56 lw (Or.inl hneedU56)) (ps.hasDivModSmall56 lw hneedDm) hn1 (by omega) hcal.toEvalFn
                have hvt := Value.tuple.inj hvtEq; subst hvt
                cases isMod with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hproj
                  subst hproj
                  exact ⟨.lit (.nat (n1 / k)), evalRhs_natDiv haEv (b := .lit (.nat k)) rfl,
                    .nat (Nat.lt_min.mpr ⟨lt_of_le_of_lt (Nat.div_le_self n1 k) hn1, lt_of_le_of_lt (Nat.div_le_self n1 k) hn1⟩), ext1⟩
                | true =>
                  simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj
                  subst hproj
                  exact ⟨.lit (.nat (n1 % k)), evalRhs_natMod haEv (b := .lit (.nat k)) rfl,
                    .nat (Nat.lt_min.mpr ⟨Nat.mod_lt n1 (by omega), lt_of_le_of_lt (Nat.mod_le n1 k) hn1⟩), ext1⟩
              · simp only [hk255, ↓reduceIte] at h0
                obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv_b h0 (fun _ _ => rfl)
                  (fun _ => by constructor <;> first | exact id | (intro _; rfl))
                have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
                have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
                have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
                have hneedMul : lp.demand.needMul56 = true := hdemS3.needMul56 (by rw [hdem3])
                have hneedU56 : lp.demand.needCheckU56 = true := hdemS3.needCheckU56 (by rw [hdem3])
                have hneedU24 : lp.demand.needCheckU24 = true := hdemS3.needCheckU24 (by rw [hdem3])
                have hneedSub : lp.demand.needSubBorrow56 = true := hdemS3.needSubBorrow56 (by rw [hdem3])
                have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedDm])
                refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
                  (Q := fun v => Fir.evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, .lit (.nat k)]) = .ok v)
                  (fun w0 hm evProj => ?_) hTarget
                have hq : qualifyName "divmod_56" = qualified "divmod_56" := rfl
                simp only [callE, litE, qualifyExprF, qualifyExpr, hq, Option.map_some,
                  Aiur.Generic.Expr.map, List.map] at evProj
                obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evProj
                obtain ⟨_, vx, vk, _, hm1, _, evXa, evK, hcal⟩ := evalExprN_call2_inv evCall
                obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
                  eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnoBigA hdemS2 henv evXa
                obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evK
                obtain ⟨rfl, _, hvtEq⟩ := eval_divmod_56 fc (lw.byteCheck hneNone) (ps.hasSplit32_24 lw hneedMul)
                  (ps.hasCheckU24 lw (Or.inl hneedU24)) (ps.hasCheckU56 lw (Or.inl hneedU56))
                  (ps.hasSubBorrow56 lw hneedSub) (ps.hasMul56 lw hneedMul) (ps.hasDivMod56 lw hneedDm)
                  hn1 hkLim hcal.toEvalFn
                have hvt := Value.tuple.inj hvtEq; subst hvt
                cases isMod with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hproj
                  subst hproj
                  exact ⟨.lit (.nat (n1 / k)), evalRhs_natDiv haEv (b := .lit (.nat k)) rfl,
                    .nat (Nat.lt_min.mpr ⟨lt_of_le_of_lt (Nat.div_le_self n1 k) hn1, lt_of_le_of_lt (Nat.div_le_self n1 k) hn1⟩), ext1⟩
                | true =>
                  simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj
                  subst hproj
                  exact ⟨.lit (.nat (n1 % k)), evalRhs_natMod haEv (b := .lit (.nat k)) rfl,
                    .nat (Nat.lt_min.mpr ⟨lt_of_le_of_lt (Nat.mod_le n1 k) hn1, lt_of_le_of_lt (Nat.mod_le n1 k) hn1⟩), ext1⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h0
        exact hDyn _ _ (fun _ => "divmod_56") natLimit (fun _ _ => rfl) (fun _ => rfl)
          (fun _ => Or.inl rfl) (Or.inl rfl) h0
    | str _ =>
      exact hDyn _ _
        (fun rb => if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then "divmod_u8"
          else if rb.isFieldNat && rb.fieldBound ≤ 256 then "divmod_small_56" else "divmod_56")
        (if ra.isFieldNat && ra.fieldBound ≤ 256 then 256 else natLimit)
        (fun _ _ => rfl) (fun _ => rfl)
        (fun rb => by split <;> [rename_i h1; split <;> [rename_i h2; exact Or.inl rfl]]
                      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact Or.inr (Or.inl ⟨rfl, h1.1.2, h1.2⟩)
                      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact Or.inr (Or.inr ⟨rfl, h2.2⟩))
        (by split <;> [rename_i h1; exact Or.inl rfl]
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact Or.inr ⟨rfl, h1.2⟩) h0
  | var _ | erased =>
    exact hDyn _ _
      (fun rb => if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then "divmod_u8"
        else if rb.isFieldNat && rb.fieldBound ≤ 256 then "divmod_small_56" else "divmod_56")
      (if ra.isFieldNat && ra.fieldBound ≤ 256 then 256 else natLimit)
      (fun _ _ => rfl) (fun _ => rfl)
      (fun rb => by split <;> [rename_i h1; split <;> [rename_i h2; exact Or.inl rfl]]
                    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact Or.inr (Or.inl ⟨rfl, h1.1.2, h1.2⟩)
                    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact Or.inr (Or.inr ⟨rfl, h2.2⟩))
      (by split <;> [rename_i h1; exact Or.inl rfl]
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact Or.inr ⟨rfl, h1.2⟩) h0

/-- Backward simulation of `TypedLower.tPrimE` directly on `BTVR` for all 16 `Nat` ops
plus `.word .w8 {.ofNat, .land, .lor, .xor}` when all arguments avoid `.bigNat` (and for `.word .w8`,
also avoid `.base .obj`). -/
theorem eval_tPrimE_base {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {vm : BVarMap} {op : Prim} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hallow : bigAllowedPrim op = true)
    (hnotToNat : op ≠ .word .w8 .toNat)
    (hvmCore : ∀ p ∈ vm, isBigCoreRep p.2.2 = true)
    (hnoBig : ∀ a ∈ as, isBigArgPub vm a = false)
    (hnoObjW : op.isWord = true → ∀ a ∈ as, isObjArgPub vm a = false)
    (hlocVm : AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (htCore : isNatCoreRep target = true)
    (hprim : TypedLower.tPrimE { P, cert, feat := scanFeatures P, sched }
      (bvmToTvmPub vm) op as target st = .ok (res, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, Fir.evalRhs P ρ (.prim op as) = .ok v →
      BCoerceTargetOk P cert (scanFeatures P) (.base target) v) :
    ∃ v, Fir.evalRhs P ρ (.prim op as) = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' (.base target) v r ∧ Heap.Extends h h' := by
  set cx : TCx := { P, cert, feat := scanFeatures P, sched }
  have hkeys := ps.keysNd
  have hArgLit : ∀ {k : Nat} {x : Arg} {n : Nat},
      TypedLower.isLitNat k x = true → x.eval ρ = some (.lit (.nat n)) → n = k := by
    intro k x n hlit hev
    cases x with
    | var _ | erased => simp [TypedLower.isLitNat] at hlit
    | lit l =>
      cases l with
      | str _ => simp [TypedLower.isLitNat] at hlit
      | nat m =>
        simp only [TypedLower.isLitNat, beq_iff_eq] at hlit
        simp only [Arg.eval, Option.some.injEq, Fir.Val.lit.injEq, Lam.Lit.nat.injEq] at hev
        exact hev.symm.trans hlit
  let fLT : {α : Type} → Except String α → TLowerM α := fun x s0 =>
    match x with | .ok a => .ok (a, s0) | .error e => .error e
  let fMT : (Demand → Demand) → TLowerM Unit := fun u s0 =>
    .ok ((), { s0 with demand := u s0.demand })
  have hWrapStateLe : ∀ {fW : TCx → Lower.Expr → Rep → TLowerM Lower.Expr}
      {ce res0 : Lower.Expr} {sa sb : TState},
      fW cx ce target sa = .ok (res0, sb) →
      (∀ cx' ce' tgt s, fW cx' ce' tgt s =
        (match tgt with
         | .enum ind =>
           match cx'.boolEnum? with
           | some (bind_, tt, ff) =>
             if bind_ == ind then
               pure (matchE ce'
                 [(.literal 0, .construct (enumName ind) (some []) ff []),
                  (.wildcard, .construct (enumName ind) (some []) tt [])])
             else fLT (throw "wrapBool: enum mismatch")
           | none => fLT (throw "wrapBool: Bool enum missing")
         | .obj => do
           fMT fun d => { d with needObj := true }
           let some (tt, ff) := (Lower.Cx.mk cx'.P).boolNames
             | fLT (throw "wrapBool: Bool pins missing")
           pure (matchE ce' [(.literal 0, mk ff []), (.wildcard, mk tt [])])
         | _ => fLT (throw s!"wrapBool: unexpected target rep {reprStr tgt}")) s) →
      TStateLe sa sb := by
    intro fW ce res0 sa sb hw hdef
    rw [hdef] at hw
    cases target with
    | «enum» ind =>
      cases hbe : cx.boolEnum? with
      | none => simp [hbe, fLT, throw, throwThe, MonadExceptOf.throw] at hw
      | some p =>
        simp only [hbe] at hw; split at hw
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
          obtain ⟨_, rfl⟩ := hw; exact TStateLe.refl _
        · simp [fLT, throw, throwThe, MonadExceptOf.throw] at hw
    | obj =>
      dsimp only at hw
      obtain ⟨_, s1, hm, hw⟩ := tBind_step_inv_b hw
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
      have hleM : TStateLe sa { sa with demand := { sa.demand with needObj := true } } :=
        ⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩
      cases hbn : (Lower.Cx.mk cx.P).boolNames with
      | none => simp [hbn, fLT, throw, throwThe, MonadExceptOf.throw] at hw
      | some p =>
        simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
        obtain ⟨_, rfl⟩ := hw; exact hleM
    | _ => simp [fLT, throw, throwThe, MonadExceptOf.throw] at hw
  have hWrapScrut : ∀ {fW : TCx → Lower.Expr → Rep → TLowerM Lower.Expr}
      {ce res0 : Lower.Expr} {sa sb : TState},
      fW cx ce target sa = .ok (res0, sb) →
      (∀ cx' ce' tgt s, fW cx' ce' tgt s =
        (match tgt with
         | .enum ind =>
           match cx'.boolEnum? with
           | some (bind_, tt, ff) =>
             if bind_ == ind then
               pure (matchE ce'
                 [(.literal 0, .construct (enumName ind) (some []) ff []),
                  (.wildcard, .construct (enumName ind) (some []) tt [])])
             else fLT (throw "wrapBool: enum mismatch")
           | none => fLT (throw "wrapBool: Bool enum missing")
         | .obj => do
           fMT fun d => { d with needObj := true }
           let some (tt, ff) := (Lower.Cx.mk cx'.P).boolNames
             | fLT (throw "wrapBool: Bool pins missing")
           pure (matchE ce' [(.literal 0, mk ff []), (.wildcard, mk tt [])])
         | _ => fLT (throw s!"wrapBool: unexpected target rep {reprStr tgt}")) s) →
      EvalExprN world dDepth [] locals (qualifyExprF F res0) h r h' →
      ∃ v hm, EvalExprN world dDepth [] locals (qualifyExprF F ce) h v hm := by
    intro fW ce res0 sa sb hw hdef ev0
    rw [hdef] at hw
    cases target with
    | «enum» ind =>
      cases hbe : cx.boolEnum? with
      | none => simp [hbe, fLT, throw, throwThe, MonadExceptOf.throw] at hw
      | some p =>
        simp only [hbe] at hw; split at hw
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          obtain ⟨v0, hm0, evC, _⟩ := evalExprN_match_lit_wild_inv ev0
          exact ⟨v0, hm0, evC⟩
        · simp [fLT, throw, throwThe, MonadExceptOf.throw] at hw
    | obj =>
      dsimp only at hw
      obtain ⟨_, _, _, hw⟩ := tBind_step_inv_b hw
      cases hbn : (Lower.Cx.mk cx.P).boolNames with
      | none => simp [hbn, fLT, throw, throwThe, MonadExceptOf.throw] at hw
      | some p =>
        simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        obtain ⟨v0, hm0, evC, _⟩ := evalExprN_match_lit_wild_inv ev0
        exact ⟨v0, hm0, evC⟩
    | _ => simp [fLT, throw, throwThe, MonadExceptOf.throw] at hw
  cases op with
  | arr _ => simp [bigAllowedPrim] at hallow
  | natPred =>
    unfold TypedLower.tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (except_err_elim hprim rfl)
    · obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv_b hprim
      dsimp only at hprim
      obtain ⟨xf, s2, hcoA, hprim⟩ := tBind_step_inv_b hprim
      obtain ⟨tmp, s3, htmp, hco⟩ := tBind_step_inv_b hprim
      obtain ⟨rfl, rfl⟩ := tFreshLocal_poly_b htmp (fun _ => rfl)
      have hle23 : TStateLe s2 { s2 with nextLocal := s2.nextLocal + 1 } :=
        ⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩
      have hdemS2 : DemandLe s2.demand lp.demand :=
        (hle23.trans (coerceE_spec hco).1).demand.trans hdem
      refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
        (Q := fun v => Fir.evalRhs P ρ (.prim .natPred [a]) = .ok v)
        (fun w0 hm evBody => ?_) hTarget
      simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at evBody
      obtain ⟨wx, hm1, evXf, evM⟩ := evalExprN_let_bind_inv evBody
      obtain ⟨n, haEv, hfb, hn, rfl, ext1⟩ :=
        eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore (hnoBig a List.mem_cons_self) hdemS2 henv evXf
      obtain ⟨vx, hm2, evV, hbr⟩ := evalExprN_match_lit_wild_inv evM
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evV
      obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evV
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
      obtain ⟨_, rfl⟩ := hlx
      rcases hbr with ⟨hzero, evZ⟩ | ⟨hnz, evNz⟩
      · have hn0 : n = 0 := fc.natCast_inj56 hn (by unfold natLimit; omega) (by simpa using Value.field.inj hzero)
        subst hn0
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evZ
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZ
        exact ⟨.lit (.nat 0), by simp [Fir.evalRhs, Fir.evalArgs, haEv, Fir.primResult, Fir.natArgs],
          .nat (Nat.lt_min.mpr ⟨hfb, hn⟩), ext1⟩
      · have hnPos : 1 ≤ n := by
          cases n with
          | zero => exact False.elim (hnz (by simp))
          | succ _ => omega
        simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evNz
        obtain ⟨vl, vr, hm3, evL, evR, hsub⟩ := evalExprN_binary_inv evNz
        obtain ⟨hll, rfl⟩ := evalExprN_var_inv evL
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hll
        obtain ⟨_, rfl⟩ := hll
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
        simp only [evalBinOp, Except.ok.injEq] at hsub
        rw [← hsub, ← Nat.cast_sub hnPos]
        exact ⟨.lit (.nat (n - 1)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, Fir.primResult, Fir.natArgs],
          .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), ext1⟩
    · exact False.elim (except_err_elim hprim rfl)
  | natAdd =>
    unfold TypedLower.tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (except_err_elim hprim rfl)
    · exact False.elim (except_err_elim hprim rfl)
    · obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv_b hprim
      dsimp only at hprim
      obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := tBind_step_inv_b hprim
      dsimp only at hprim
      obtain ⟨xa, s3, hcoA, hprim⟩ := tBind_step_inv_b hprim
      obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv_b hprim
      have hnbA := hnoBig a List.mem_cons_self
      have hnbB := hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)
      by_cases hfast : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound + rb.fieldBound ≤ natLimit)) = true
      · simp only [hfast, ↓reduceIte] at hprim
        have hsumBound : ra.fieldBound + rb.fieldBound ≤ natLimit := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast; exact hfast.2
        have hdemS4 : DemandLe s4.demand lp.demand := (coerceE_spec hprim).1.demand.trans hdem
        have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
        refine eval_coerceE_base fc lw ps hbc hwf hprim rfl htCore (fun h => by cases h) hdem ev
          (Q := fun v => Fir.evalRhs P ρ (.prim .natAdd [a, b]) = .ok v)
          (fun w0 hm evAdd => ?_) hTarget
        simp only [addE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evAdd
        obtain ⟨vl, vr, hm1, evL, evR, hadd⟩ := evalExprN_binary_inv evAdd
        obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
          eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv evL
        obtain ⟨n2, hbEv, hfb2, hn2, rfl, ext2⟩ :=
          eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) evR
        simp only [evalBinOp, Except.ok.injEq] at hadd
        rw [← hadd, ← Nat.cast_add]
        have hltSum : n1 + n2 < ra.fieldBound + rb.fieldBound := Nat.add_lt_add hfb1 hfb2
        exact ⟨.lit (.nat (n1 + n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
          .nat (Nat.lt_min.mpr ⟨hltSum, Nat.lt_of_lt_of_le hltSum hsumBound⟩), ext1.trans ext2⟩
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hprim
        by_cases hlit0 : (TypedLower.isLitNat 0 a || TypedLower.isLitNat 0 b) = true
        · simp only [hlit0, ↓reduceIte] at hprim
          have hdemS4 : DemandLe s4.demand lp.demand := (coerceE_spec hprim).1.demand.trans hdem
          have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
          refine eval_coerceE_base fc lw ps hbc hwf hprim rfl htCore (fun h => by cases h) hdem ev
            (Q := fun v => Fir.evalRhs P ρ (.prim .natAdd [a, b]) = .ok v)
            (fun w0 hm evAdd => ?_) hTarget
          simp only [addE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evAdd
          obtain ⟨vl, vr, hm1, evL, evR, hadd⟩ := evalExprN_binary_inv evAdd
          obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
            eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv evL
          obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
            eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) evR
          simp only [evalBinOp, Except.ok.injEq] at hadd
          rw [← hadd, ← Nat.cast_add]
          have hsumLt : n1 + n2 < natLimit := by
            simp only [Bool.or_eq_true] at hlit0
            rcases hlit0 with h0 | h0
            · have := hArgLit h0 haEv; omega
            · have := hArgLit h0 hbEv; omega
          exact ⟨.lit (.nat (n1 + n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
            .nat (Nat.lt_min.mpr ⟨hsumLt, hsumLt⟩), ext1.trans ext2⟩
        · simp only [hlit0, Bool.false_eq_true, ↓reduceIte] at hprim
          by_cases hlit1 : (TypedLower.isLitNat 1 a || TypedLower.isLitNat 1 b) = true
          · simp only [hlit1, ↓reduceIte] at hprim
            obtain ⟨tmp, s5, htmp, hco2⟩ := tBind_step_inv_b hprim
            obtain ⟨rfl, rfl⟩ := tFreshLocal_poly_b htmp (fun _ => rfl)
            have hle45 : TStateLe s4 { s4 with nextLocal := s4.nextLocal + 1 } :=
              ⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩
            have hdemS4 : DemandLe s4.demand lp.demand := (hle45.trans (coerceE_spec hco2).1).demand.trans hdem
            have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
            refine eval_coerceE_base fc lw ps hbc hwf hco2 rfl htCore (fun h => by cases h) hdem ev
              (Q := fun v => Fir.evalRhs P ρ (.prim .natAdd [a, b]) = .ok v)
              (fun w0 hm evBody => ?_) hTarget
            simp only [letE, addE, seqE, subE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at evBody
            obtain ⟨wSum, hm1, evAdd, evSeq⟩ := evalExprN_let_bind_inv evBody
            obtain ⟨vl, vr, hm0, evL, evR, hadd⟩ := evalExprN_binary_inv evAdd
            obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv evL
            obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) evR
            simp only [evalBinOp, Except.ok.injEq] at hadd
            obtain ⟨_, hm2, evDiv, evRet⟩ := evalExprN_let_wildcard_inv evSeq
            obtain ⟨vOne, vDiff, hmDiv, evOne, evDiff, hdiv⟩ := evalExprN_binary_inv evDiv
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evOne
            obtain ⟨vT, vLim, hmSub, evT, evLim, hsub⟩ := evalExprN_binary_inv evDiff
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evT
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
            obtain ⟨_, rfl⟩ := hl1
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evLim
            rw [← hadd] at hsub
            simp only [evalBinOp, Except.ok.injEq] at hsub
            rw [← hsub] at hdiv
            simp only [evalBinOp] at hdiv
            have hne0 : (n1 : F) + (n2 : F) - (natLimit : F) ≠ 0 := by intro h0; simp [h0] at hdiv
            have hsumLe : n1 + n2 ≤ natLimit := by
              simp only [Bool.or_eq_true] at hlit1
              rcases hlit1 with h1 | h1
              · have := hArgLit h1 haEv; omega
              · have := hArgLit h1 hbEv; omega
            have hsumLt : n1 + n2 < natLimit := by
              by_cases heq : n1 + n2 = natLimit
              · exfalso; apply hne0; rw [← Nat.cast_add, heq, sub_self]
              · omega
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            rw [← hadd, ← Nat.cast_add]
            exact ⟨.lit (.nat (n1 + n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
              .nat (Nat.lt_min.mpr ⟨hsumLt, hsumLt⟩), ext1.trans ext2⟩
          · simp only [hlit1, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨s5, hle5, hdem5, hprim⟩ := tMark_step_inv_b hprim (fun _ _ => rfl)
              (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨tmp, s6, htmp, hco2⟩ := tBind_step_inv_b hprim
            obtain ⟨rfl, rfl⟩ := tFreshLocal_poly_b htmp (fun _ => rfl)
            have hle56 : TStateLe s5 { s5 with nextLocal := s5.nextLocal + 1 } :=
              ⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩
            have hdemS5 : DemandLe s5.demand lp.demand := (hle56.trans (coerceE_spec hco2).1).demand.trans hdem
            have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
            have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
            have hneed56 : lp.demand.needCheckU56 = true := hdemS5.needCheckU56 (by rw [hdem5])
            have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneed56])
            refine eval_coerceE_base fc lw ps hbc hwf hco2 rfl htCore (fun h => by cases h) hdem ev
              (Q := fun v => Fir.evalRhs P ρ (.prim .natAdd [a, b]) = .ok v)
              (fun w0 hm evBody => ?_) hTarget
            have hq56 : qualifyName "check_u56" = qualified "check_u56" := rfl
            simp only [letE, addE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              hq56, Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evBody
            obtain ⟨wSum, hm1, evAdd, evSeq⟩ := evalExprN_let_bind_inv evBody
            obtain ⟨vl, vr, hm0, evL, evR, hadd⟩ := evalExprN_binary_inv evAdd
            obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv evL
            obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) evR
            simp only [evalBinOp, Except.ok.injEq] at hadd
            obtain ⟨_, hm2, evChk, evRet⟩ := evalExprN_let_wildcard_inv evSeq
            obtain ⟨_, vChk, _, _, evV1, hcal⟩ := evalExprN_call1_inv evChk
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
            obtain ⟨_, rfl⟩ := hl1
            obtain ⟨_, rfl, m, hmLt, hmEq⟩ :=
              eval_check_u56 (lw.byteCheck hneNone) (ps.hasCheckU56 lw (Or.inl hneed56)) hcal.toEvalFn
            have hsumEq : n1 + n2 = m := by
              apply fc.natCast_inj
              · unfold fieldBound64 natLimit at *; omega
              · unfold fieldBound64 natLimit at *; omega
              · rw [Nat.cast_add]; exact Value.field.inj (hadd.trans hmEq)
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            rw [hmEq, ← hsumEq]
            have hsumLt : n1 + n2 < natLimit := hsumEq ▸ hmLt
            exact ⟨.lit (.nat (n1 + n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
              .nat (Nat.lt_min.mpr ⟨hsumLt, hsumLt⟩), ext1.trans ext2⟩
    · exact False.elim (except_err_elim hprim rfl)
  | natSub =>
    unfold TypedLower.tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (except_err_elim hprim rfl)
    · exact False.elim (except_err_elim hprim rfl)
    · obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv_b hprim
      dsimp only at hprim
      obtain ⟨xa, s2, hcoA, hprim⟩ := tBind_step_inv_b hprim
      have hnbA := hnoBig a List.mem_cons_self
      have hnbB := hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hsubSlow :
          (do let (eb, rb) ← TypedLower.tArgRaw cx (bvmToTvmPub vm) b
              let xb ← TypedLower.coerceE cx rb (.nat natLimit) eb
              fMT fun d => { d with needSubBorrow56 := true }
              let sbName := TypedLower.subBorrowFnName ra rb
              TypedLower.coerceE cx (.nat ra.fieldBound) target (.project (callE sbName [xa, xb]) 0)) s2 = .ok (res, st') →
          ∃ v, Fir.evalRhs P ρ (.prim .natSub [a, b]) = .ok v ∧
            BTVR P cert plan (bigFast P cert) h' (.base target) v r ∧ Heap.Extends h h' := by
        intro h0
        obtain ⟨⟨eb, rb⟩, s3, hrawB, h0⟩ := tBind_step_inv_b h0
        dsimp only at h0
        obtain ⟨xb, s4, hcoB, h0⟩ := tBind_step_inv_b h0
        obtain ⟨_, s5, hm5, hco⟩ := tBind_step_inv_b h0
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm5)
        have hle5 : TStateLe s4 { s4 with demand := { s4.demand with needSubBorrow56 := true } } :=
          ⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩
        have hdemS5 : DemandLe ({ s4 with demand := { s4.demand with needSubBorrow56 := true } }).demand lp.demand :=
          (coerceE_spec hco).1.demand.trans hdem
        have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
        have hdemS2 : DemandLe s2.demand lp.demand := ((tArgRaw_spec hrawB).1.trans (coerceE_spec hcoB).1).demand.trans hdemS4
        have hneedSub : lp.demand.needSubBorrow56 = true := hdemS5.needSubBorrow56 rfl
        have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedSub])
        refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
          (Q := fun v => Fir.evalRhs P ρ (.prim .natSub [a, b]) = .ok v)
          (fun w0 hm evProj => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evProj
        obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evProj
        obtain ⟨_, vx, vy, _, hm1, _, evXa, evXb, hcal⟩ := evalExprN_call2_inv evCall
        obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
          eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS2 henv evXa
        obtain ⟨n2, hbEv, hfb2, hn2, rfl, ext2⟩ :=
          eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) evXb
        obtain ⟨rfl, hvtEq⟩ :=
          eval_subBorrowFnName_b fc lw ps hneNone hneedSub (Or.inl ⟨hfb1, hfb2⟩) hn1 hn2 hcal
        have hvt := Value.tuple.inj hvtEq; subst hvt
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hproj; subst hproj
        exact ⟨.lit (.nat (n1 - n2)), evalRhs_natSub haEv hbEv,
          .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), ext1.trans ext2⟩
      cases b with
      | lit l =>
        cases l with
        | nat k =>
          cases k with
          | zero =>
            have hdemS2 : DemandLe s2.demand lp.demand := (coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE_base fc lw ps hbc hwf hprim rfl htCore (fun h => by cases h) hdem ev
              (Q := fun v => Fir.evalRhs P ρ (.prim .natSub [a, .lit (.nat 0)]) = .ok v)
              (fun w0 hm evXa => ?_) hTarget
            obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS2 henv evXa
            exact ⟨.lit (.nat n1), by simpa [Nat.sub_zero] using evalRhs_natSub (P := P) haEv (b := .lit (.nat 0)) rfl,
              .nat (Nat.lt_min.mpr ⟨hfb1, hn1⟩), ext1⟩
          | succ k' =>
            by_cases hk4 : k' + 1 ≤ 4
            · simp only [hk4, ↓reduceIte] at hprim
              obtain ⟨tmp, s3, htmp, hco⟩ := tBind_step_inv_b hprim
              obtain ⟨rfl, rfl⟩ := tFreshLocal_poly_b htmp (fun _ => rfl)
              have hle23 : TStateLe s2 { s2 with nextLocal := s2.nextLocal + 1 } :=
                ⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩
              have hdemS2 : DemandLe s2.demand lp.demand :=
                (hle23.trans (coerceE_spec hco).1).demand.trans hdem
              refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
                (Q := fun v => Fir.evalRhs P ρ (.prim .natSub [a, .lit (.nat (k' + 1))]) = .ok v)
                (fun w0 hm evBody => ?_) hTarget
              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at evBody
              obtain ⟨wx, hm1, evXa, evCS⟩ := evalExprN_let_bind_inv evBody
              obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
                eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS2 henv evXa
              obtain ⟨rfl, rfl⟩ := eval_constSubMatch_poly_b fc hn1 (by unfold natLimit; omega) (by simp) evCS (fun _ _ => rfl)
              exact ⟨.lit (.nat (n1 - (k' + 1))), evalRhs_natSub haEv (b := .lit (.nat (k' + 1))) rfl,
                .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), ext1⟩
            · simp only [hk4, ↓reduceIte] at hprim; exact hsubSlow hprim
        | str _ => exact hsubSlow hprim
      | var _ | erased => exact hsubSlow hprim
    · exact False.elim (except_err_elim hprim rfl)
  | natMul =>
    unfold TypedLower.tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (except_err_elim hprim rfl)
    · exact False.elim (except_err_elim hprim rfl)
    · obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv_b hprim
      dsimp only at hprim
      obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := tBind_step_inv_b hprim
      dsimp only at hprim
      obtain ⟨xa, s3, hcoA, hprim⟩ := tBind_step_inv_b hprim
      obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv_b hprim
      have hnbA := hnoBig a List.mem_cons_self
      have hnbB := hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)
      by_cases hfast : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound * rb.fieldBound ≤ natLimit)) = true
      · simp only [hfast, ↓reduceIte] at hprim
        have hprodBound : ra.fieldBound * rb.fieldBound ≤ natLimit := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast; exact hfast.2
        have hdemS4 : DemandLe s4.demand lp.demand := (coerceE_spec hprim).1.demand.trans hdem
        have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
        refine eval_coerceE_base fc lw ps hbc hwf hprim rfl htCore (fun h => by cases h) hdem ev
          (Q := fun v => Fir.evalRhs P ρ (.prim .natMul [a, b]) = .ok v)
          (fun w0 hm evMul => ?_) hTarget
        simp only [mulE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evMul
        obtain ⟨vl, vr, hm1, evL, evR, hmul⟩ := evalExprN_binary_inv evMul
        obtain ⟨n1, haEv, hfb1, _, rfl, ext1⟩ :=
          eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv evL
        obtain ⟨n2, hbEv, hfb2, _, rfl, ext2⟩ :=
          eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) evR
        simp only [evalBinOp, Except.ok.injEq] at hmul
        rw [← hmul, ← Nat.cast_mul]
        have hltProd : n1 * n2 < ra.fieldBound * rb.fieldBound := by
          calc n1 * n2 < ra.fieldBound * n2 + ra.fieldBound := by
                have := Nat.mul_le_mul_right n2 (Nat.le_of_lt hfb1); omega
            _ = ra.fieldBound * (n2 + 1) := by rw [Nat.mul_succ]
            _ ≤ ra.fieldBound * rb.fieldBound := Nat.mul_le_mul_left _ hfb2
        exact ⟨.lit (.nat (n1 * n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
          .nat (Nat.lt_min.mpr ⟨hltProd, Nat.lt_of_lt_of_le hltProd hprodBound⟩), ext1.trans ext2⟩
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hprim
        obtain ⟨s5, hle5, hdem5, hco⟩ := tMark_step_inv_b hprim (fun _ _ => rfl)
          (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        have hdemS5 : DemandLe s5.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
        have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
        have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
        have hneedMul : lp.demand.needMul56 = true := hdemS5.needMul56 (by rw [hdem5])
        have hneedU56 : lp.demand.needCheckU56 = true := hdemS5.needCheckU56 (by rw [hdem5])
        have hneedU24 : lp.demand.needCheckU24 = true := hdemS5.needCheckU24 (by rw [hdem5])
        have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedMul])
        refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
          (Q := fun v => Fir.evalRhs P ρ (.prim .natMul [a, b]) = .ok v)
          (fun w0 hm evCall => ?_) hTarget
        have hq : qualifyName "mul_56" = qualified "mul_56" := rfl
        simp only [callE, qualifyExprF, qualifyExpr, hq, Option.map_some, Aiur.Generic.Expr.map, List.map] at evCall
        obtain ⟨_, vx, vy, _, hm1, _, evXa, evXb, hcal⟩ := evalExprN_call2_inv evCall
        obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
          eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv evXa
        obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
          eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) evXb
        obtain ⟨rfl, hprodLt, rfl⟩ := eval_mul_56 fc (lw.byteCheck hneNone)
          (ps.hasSplit32_24 lw hneedMul) (ps.hasCheckU24 lw (Or.inl hneedU24))
          (ps.hasCheckU56 lw (Or.inl hneedU56)) (ps.hasMul56 lw hneedMul) hn1 hn2 hcal.toEvalFn
        exact ⟨.lit (.nat (n1 * n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
          .nat (Nat.lt_min.mpr ⟨hprodLt, hprodLt⟩), ext1.trans ext2⟩
    · exact False.elim (except_err_elim hprim rfl)
  | natDiv =>
    unfold TypedLower.tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (except_err_elim hprim rfl)
    · exact False.elim (except_err_elim hprim rfl)
    · exact eval_tDivModE_base (isMod := false) fc lw ps hbc hwf hvmCore
        (hnoBig a List.mem_cons_self) (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self))
        hlocVm htCore hdem henv hprim ev hTarget
    · exact False.elim (except_err_elim hprim rfl)
  | natMod =>
    unfold TypedLower.tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (except_err_elim hprim rfl)
    · exact False.elim (except_err_elim hprim rfl)
    · exact eval_tDivModE_base (isMod := true) fc lw ps hbc hwf hvmCore
        (hnoBig a List.mem_cons_self) (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self))
        hlocVm htCore hdem henv hprim ev hTarget
    · exact False.elim (except_err_elim hprim rfl)
  | natPow =>
    unfold TypedLower.tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (except_err_elim hprim rfl)
    · exact False.elim (except_err_elim hprim rfl)
    · obtain ⟨xa, s1, hargA, hprim⟩ := tBind_step_inv_b hprim
      obtain ⟨xb, s2, hargB, hprim⟩ := tBind_step_inv_b hprim
      obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv_b hprim (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
      have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
      have hdemS1 : DemandLe s1.demand lp.demand := (tArgE_spec hargB).1.demand.trans hdemS2
      have hneedPow : lp.demand.needPow56 = true := hdemS3.needPow56 (by rw [hdem3])
      have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
      have hneedMul : lp.demand.needMul56 = true := hdemS3.needMul56 (by rw [hdem3])
      have hneedU56 : lp.demand.needCheckU56 = true := hdemS3.needCheckU56 (by rw [hdem3])
      have hneedU24 : lp.demand.needCheckU24 = true := hdemS3.needCheckU24 (by rw [hdem3])
      have hneedSub : lp.demand.needSubBorrow56 = true := hdemS3.needSubBorrow56 (by rw [hdem3])
      have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedDm])
      refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
        (Q := fun v => Fir.evalRhs P ρ (.prim .natPow [a, b]) = .ok v)
        (fun w0 hm evCall => ?_) hTarget
      have hq : qualifyName "pow_56" = qualified "pow_56" := rfl
      simp only [callE, qualifyExprF, qualifyExpr, hq, Option.map_some, Aiur.Generic.Expr.map, List.map] at evCall
      obtain ⟨_, vx, vy, _, hm1, _, evXa, evXb, hcal⟩ := evalExprN_call2_inv evCall
      obtain ⟨n1, haEv, hn1, rfl, ext1⟩ :=
        eval_tArgE_to_nat_base fc lw ps hbc hwf hargA hvmCore (hnoBig a List.mem_cons_self) hdemS1 henv evXa
      obtain ⟨n2, hbEv, hn2, rfl, ext2⟩ :=
        eval_tArgE_to_nat_base fc lw ps hbc hwf hargB hvmCore (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)) hdemS2 (henv.extend ext1) evXb
      obtain ⟨rfl, hpowLt, rfl⟩ := eval_pow_56 fc (lw.byteCheck hneNone)
        (ps.hasSplit32_24 lw hneedMul) (ps.hasCheckU24 lw (Or.inl hneedU24))
        (ps.hasCheckU56 lw (Or.inl hneedU56)) (ps.hasSubBorrow56 lw hneedSub)
        (ps.hasMul56 lw hneedMul) (ps.hasDivMod56 lw hneedDm)
        (ps.hasPow56Loop lw hneedPow) (ps.hasPow56 lw hneedPow) hn1 hn2 hcal.toEvalFn
      exact ⟨.lit (.nat (n1 ^ n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
        .nat (Nat.lt_min.mpr ⟨hpowLt, hpowLt⟩), ext1.trans ext2⟩
    · exact False.elim (except_err_elim hprim rfl)
  | natGcd =>
    unfold TypedLower.tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (except_err_elim hprim rfl)
    · exact False.elim (except_err_elim hprim rfl)
    · obtain ⟨xa, s1, hargA, hprim⟩ := tBind_step_inv_b hprim
      obtain ⟨xb, s2, hargB, hprim⟩ := tBind_step_inv_b hprim
      obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv_b hprim (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
      have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
      have hdemS1 : DemandLe s1.demand lp.demand := (tArgE_spec hargB).1.demand.trans hdemS2
      have hneedGcd : lp.demand.needGcd56 = true := hdemS3.needGcd56 (by rw [hdem3])
      have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
      have hneedMul : lp.demand.needMul56 = true := hdemS3.needMul56 (by rw [hdem3])
      have hneedU56 : lp.demand.needCheckU56 = true := hdemS3.needCheckU56 (by rw [hdem3])
      have hneedU24 : lp.demand.needCheckU24 = true := hdemS3.needCheckU24 (by rw [hdem3])
      have hneedSub : lp.demand.needSubBorrow56 = true := hdemS3.needSubBorrow56 (by rw [hdem3])
      have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedDm])
      refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
        (Q := fun v => Fir.evalRhs P ρ (.prim .natGcd [a, b]) = .ok v)
        (fun w0 hm evCall => ?_) hTarget
      have hq : qualifyName "gcd_56" = qualified "gcd_56" := rfl
      simp only [callE, qualifyExprF, qualifyExpr, hq, Option.map_some, Aiur.Generic.Expr.map, List.map] at evCall
      obtain ⟨_, vx, vy, _, hm1, _, evXa, evXb, hcal⟩ := evalExprN_call2_inv evCall
      obtain ⟨n1, haEv, hn1, rfl, ext1⟩ :=
        eval_tArgE_to_nat_base fc lw ps hbc hwf hargA hvmCore (hnoBig a List.mem_cons_self) hdemS1 henv evXa
      obtain ⟨n2, hbEv, hn2, rfl, ext2⟩ :=
        eval_tArgE_to_nat_base fc lw ps hbc hwf hargB hvmCore (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)) hdemS2 (henv.extend ext1) evXb
      obtain ⟨rfl, hgcdLt, rfl⟩ := eval_gcd_56 fc (lw.byteCheck hneNone)
        (ps.hasSplit32_24 lw hneedMul) (ps.hasCheckU24 lw (Or.inl hneedU24))
        (ps.hasCheckU56 lw (Or.inl hneedU56)) (ps.hasSubBorrow56 lw hneedSub)
        (ps.hasMul56 lw hneedMul) (ps.hasDivMod56 lw hneedDm)
        (ps.hasGcd56 lw hneedGcd) hn1 hn2 hcal.toEvalFn
      exact ⟨.lit (.nat (Nat.gcd n1 n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
        .nat (Nat.lt_min.mpr ⟨hgcdLt, hgcdLt⟩), ext1.trans ext2⟩
    · exact False.elim (except_err_elim hprim rfl)
  | natShl =>
    unfold TypedLower.tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (except_err_elim hprim rfl)
    · exact False.elim (except_err_elim hprim rfl)
    · obtain ⟨xa, s1, hargA, hprim⟩ := tBind_step_inv_b hprim
      obtain ⟨xb, s2, hargB, hprim⟩ := tBind_step_inv_b hprim
      obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv_b hprim (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
      have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
      have hdemS1 : DemandLe s1.demand lp.demand := (tArgE_spec hargB).1.demand.trans hdemS2
      have hneedShl : lp.demand.needShl56 = true := hdemS3.needShl56 (by rw [hdem3])
      have hneedPow : lp.demand.needPow56 = true := hdemS3.needPow56 (by rw [hdem3])
      have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
      have hneedMul : lp.demand.needMul56 = true := hdemS3.needMul56 (by rw [hdem3])
      have hneedU56 : lp.demand.needCheckU56 = true := hdemS3.needCheckU56 (by rw [hdem3])
      have hneedU24 : lp.demand.needCheckU24 = true := hdemS3.needCheckU24 (by rw [hdem3])
      have hneedSub : lp.demand.needSubBorrow56 = true := hdemS3.needSubBorrow56 (by rw [hdem3])
      have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedDm])
      refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
        (Q := fun v => Fir.evalRhs P ρ (.prim .natShl [a, b]) = .ok v)
        (fun w0 hm evCall => ?_) hTarget
      have hq : qualifyName "shl_56" = qualified "shl_56" := rfl
      simp only [callE, qualifyExprF, qualifyExpr, hq, Option.map_some, Aiur.Generic.Expr.map, List.map] at evCall
      obtain ⟨_, vx, vy, _, hm1, _, evXa, evXb, hcal⟩ := evalExprN_call2_inv evCall
      obtain ⟨n1, haEv, hn1, rfl, ext1⟩ :=
        eval_tArgE_to_nat_base fc lw ps hbc hwf hargA hvmCore (hnoBig a List.mem_cons_self) hdemS1 henv evXa
      obtain ⟨n2, hbEv, hn2, rfl, ext2⟩ :=
        eval_tArgE_to_nat_base fc lw ps hbc hwf hargB hvmCore (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)) hdemS2 (henv.extend ext1) evXb
      obtain ⟨rfl, hshlLt, rfl⟩ := eval_shl_56 fc (lw.byteCheck hneNone)
        (ps.hasSplit32_24 lw hneedMul) (ps.hasCheckU24 lw (Or.inl hneedU24))
        (ps.hasCheckU56 lw (Or.inl hneedU56)) (ps.hasSubBorrow56 lw hneedSub)
        (ps.hasMul56 lw hneedMul) (ps.hasDivMod56 lw hneedDm)
        (ps.hasPow56Loop lw hneedPow) (ps.hasPow56 lw hneedPow) (ps.hasShl56 lw hneedShl)
        hn1 hn2 hcal.toEvalFn
      exact ⟨.lit (.nat (n1 <<< n2)), evalRhs_natShl haEv hbEv,
        .nat (Nat.lt_min.mpr ⟨hshlLt, hshlLt⟩), ext1.trans ext2⟩
    · exact False.elim (except_err_elim hprim rfl)
  | natShr =>
    unfold TypedLower.tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (except_err_elim hprim rfl)
    · exact False.elim (except_err_elim hprim rfl)
    · obtain ⟨xa, s1, hargA, hprim⟩ := tBind_step_inv_b hprim
      obtain ⟨xb, s2, hargB, hprim⟩ := tBind_step_inv_b hprim
      obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv_b hprim (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
      have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
      have hdemS1 : DemandLe s1.demand lp.demand := (tArgE_spec hargB).1.demand.trans hdemS2
      have hneedShr : lp.demand.needShr56 = true := hdemS3.needShr56 (by rw [hdem3])
      have hneedPow : lp.demand.needPow56 = true := hdemS3.needPow56 (by rw [hdem3])
      have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
      have hneedMul : lp.demand.needMul56 = true := hdemS3.needMul56 (by rw [hdem3])
      have hneedU56 : lp.demand.needCheckU56 = true := hdemS3.needCheckU56 (by rw [hdem3])
      have hneedU24 : lp.demand.needCheckU24 = true := hdemS3.needCheckU24 (by rw [hdem3])
      have hneedSub : lp.demand.needSubBorrow56 = true := hdemS3.needSubBorrow56 (by rw [hdem3])
      have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedDm])
      refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
        (Q := fun v => Fir.evalRhs P ρ (.prim .natShr [a, b]) = .ok v)
        (fun w0 hm evCall => ?_) hTarget
      have hq : qualifyName "shr_56" = qualified "shr_56" := rfl
      simp only [callE, qualifyExprF, qualifyExpr, hq, Option.map_some, Aiur.Generic.Expr.map, List.map] at evCall
      obtain ⟨_, vx, vy, _, hm1, _, evXa, evXb, hcal⟩ := evalExprN_call2_inv evCall
      obtain ⟨n1, haEv, hn1, rfl, ext1⟩ :=
        eval_tArgE_to_nat_base fc lw ps hbc hwf hargA hvmCore (hnoBig a List.mem_cons_self) hdemS1 henv evXa
      obtain ⟨n2, hbEv, hn2, rfl, ext2⟩ :=
        eval_tArgE_to_nat_base fc lw ps hbc hwf hargB hvmCore (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)) hdemS2 (henv.extend ext1) evXb
      obtain ⟨rfl, hshrLt, rfl⟩ := eval_shr_56 fc (lw.byteCheck hneNone)
        (ps.hasSplit32_24 lw hneedMul) (ps.hasCheckU24 lw (Or.inl hneedU24))
        (ps.hasCheckU56 lw (Or.inl hneedU56)) (ps.hasSubBorrow56 lw hneedSub)
        (ps.hasMul56 lw hneedMul) (ps.hasDivMod56 lw hneedDm)
        (ps.hasPow56Loop lw hneedPow) (ps.hasPow56 lw hneedPow) (ps.hasShr56 lw hneedShr)
        hn1 hn2 hcal.toEvalFn
      exact ⟨.lit (.nat (n1 >>> n2)), evalRhs_natShr haEv hbEv,
        .nat (Nat.lt_min.mpr ⟨hshrLt, hshrLt⟩), ext1.trans ext2⟩
    · exact False.elim (except_err_elim hprim rfl)
  | natBeq =>
    unfold TypedLower.tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (except_err_elim hprim rfl)
    · exact False.elim (except_err_elim hprim rfl)
    · simp only [argIsW64Var_bvmToTvmPub_false hvmCore, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hprim
      obtain ⟨xa, s1, hargA, hprim⟩ := tBind_step_inv_b hprim
      obtain ⟨xb, s2, hargB, hwrap⟩ := tBind_step_inv_b hprim
      have hleW := hWrapStateLe hwrap (fun _ _ _ _ => rfl)
      have hdemS2 : DemandLe s2.demand lp.demand := hleW.demand.trans hdem
      have hdemS1 : DemandLe s1.demand lp.demand := (tArgE_spec hargB).1.demand.trans hdemS2
      obtain ⟨_, _, evScrut⟩ := hWrapScrut hwrap (fun _ _ _ _ => rfl) ev
      obtain ⟨vsub, _, evSub, _⟩ := evalExprN_match_lit_wild_inv evScrut
      simp only [subE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
      obtain ⟨_, _, _, evXa0, evXb0, _⟩ := evalExprN_binary_inv evSub
      obtain ⟨n1, haEv, hn1, _, ext10⟩ :=
        eval_tArgE_to_nat_base fc lw ps hbc hwf hargA hvmCore (hnoBig a List.mem_cons_self) hdemS1 henv evXa0
      obtain ⟨n2, hbEv, hn2, _, _⟩ :=
        eval_tArgE_to_nat_base fc lw ps hbc hwf hargB hvmCore (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)) hdemS2 (henv.extend ext10) evXb0
      have hcond : ∀ vc hm, EvalExprN world dDepth [] locals
          (qualifyExprF F (matchE (subE xa xb) [(.literal 0, litE 1), (.wildcard, litE 0)])) h vc hm →
          vc = .field (if (n1 == n2) then (1 : F) else 0) ∧ Heap.Extends h hm := by
        intro vc hm evC
        obtain ⟨vd, hmd, evD, hbr⟩ := evalExprN_match_lit_wild_inv evC
        simp only [subE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evD
        obtain ⟨vl, vr, hm1, evL, evR, hsub⟩ := evalExprN_binary_inv evD
        obtain ⟨n1', haEv', hn1', rfl, ext1⟩ :=
          eval_tArgE_to_nat_base fc lw ps hbc hwf hargA hvmCore (hnoBig a List.mem_cons_self) hdemS1 henv evL
        obtain ⟨n2', hbEv', hn2', rfl, ext2⟩ :=
          eval_tArgE_to_nat_base fc lw ps hbc hwf hargB hvmCore (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)) hdemS2 (henv.extend ext1) evR
        have h1eq : n1' = n1 := by rw [haEv] at haEv'; cases haEv'; rfl
        have h2eq : n2' = n2 := by rw [hbEv] at hbEv'; cases hbEv'; rfl
        subst n1'; subst n2'
        simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
        rcases hbr with ⟨hzero, ev1⟩ | ⟨hnz, ev0⟩
        · have heq : n1 = n2 := fc.natCast_inj56 hn1 hn2 (sub_eq_zero.mp (by simpa using Value.field.inj hzero))
          subst heq
          simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev1
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
          exact ⟨by simp, ext1.trans ext2⟩
        · have hne : n1 ≠ n2 := fun heq => hnz (by subst heq; simp)
          simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
          exact ⟨by simp [beq_false_of_ne hne], ext1.trans ext2⟩
      obtain ⟨v, hbv, hb, ext⟩ := eval_wrapBool_base hkeys hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev hcond
        (fun v hv => hTarget v (evalRhs_natBeq haEv hbEv hv))
      exact ⟨v, evalRhs_natBeq haEv hbEv hbv, hb, ext⟩
    · exact False.elim (except_err_elim hprim rfl)
  | natBle =>
    unfold TypedLower.tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (except_err_elim hprim rfl)
    · exact False.elim (except_err_elim hprim rfl)
    · simp only [argIsW64Var_bvmToTvmPub_false hvmCore, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hprim
      cases hkb : TypedLower.smallLitNat? 3 b with
      | some k =>
        simp only [hkb] at hprim
        obtain ⟨rfl, hk3⟩ := smallLitNat?_eq_some_b hkb
        obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv_b hprim
        dsimp only at hprim
        obtain ⟨xa, s2, hcoA, hprim⟩ := tBind_step_inv_b hprim
        obtain ⟨⟨ttE, ffE⟩, s3, hbp, hprim⟩ := tBind_step_inv_b hprim
        dsimp only at hprim
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprim
        obtain ⟨rfl, rfl⟩ := hprim
        have hnbA := hnoBig a List.mem_cons_self
        have hdemS2 : DemandLe s2.demand lp.demand := (boolPairExpr_stateLe_b hbp).1.demand.trans hdem
        obtain ⟨_, _, evX, hcont⟩ :=
          evalExprN_constCmpExpr fc (by unfold natLimit; omega) ev
        obtain ⟨n1, haEv, _, hn1, rfl, extA⟩ :=
          eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS2 henv evX
        have evBool := hcont n1 hn1 rfl
        have hltEq : decide (n1 < k + 1) = decide (n1 ≤ k) := by simp only [Nat.lt_succ_iff]
        rw [hltEq] at evBool
        have hbEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
        obtain ⟨v, hbv, hb, rfl⟩ := eval_boolPairExpr_base hkeys hbp evBool
          (fun v hv => hTarget v (evalRhs_natBle haEv hbEv hv))
        exact ⟨v, evalRhs_natBle haEv hbEv hbv, hb, extA⟩
      | none =>
        simp only [hkb] at hprim
        cases hka : TypedLower.smallLitNat? 3 a with
        | some k =>
          simp only [hka] at hprim
          obtain ⟨rfl, hk3⟩ := smallLitNat?_eq_some_b hka
          obtain ⟨⟨eb, rb⟩, s1, hrawB, hprim⟩ := tBind_step_inv_b hprim
          dsimp only at hprim
          obtain ⟨xb, s2, hcoB, hprim⟩ := tBind_step_inv_b hprim
          obtain ⟨⟨ttE, ffE⟩, s3, hbp, hprim⟩ := tBind_step_inv_b hprim
          dsimp only at hprim
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprim
          obtain ⟨rfl, rfl⟩ := hprim
          have hnbB := hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)
          have hdemS2 : DemandLe s2.demand lp.demand := (boolPairExpr_stateLe_b hbp).1.demand.trans hdem
          obtain ⟨_, _, evX, hcont⟩ :=
            evalExprN_constCmpExpr fc (by unfold natLimit; omega) ev
          obtain ⟨n2, hbEv, _, hn2, rfl, extB⟩ :=
            eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS2 henv evX
          have evBool := hcont n2 hn2 rfl
          have hflip :
              (if decide (n2 < k) then ffE else ttE) = (if decide (k ≤ n2) then ttE else ffE) := by
            by_cases hle : k ≤ n2
            · have hnot : ¬ n2 < k := by omega
              simp [hle, hnot]
            · have hlt : n2 < k := by omega
              simp [hle, hlt]
          rw [hflip] at evBool
          have haEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
          obtain ⟨v, hbv, hb, rfl⟩ := eval_boolPairExpr_base hkeys hbp evBool
            (fun v hv => hTarget v (evalRhs_natBle haEv hbEv hv))
          exact ⟨v, evalRhs_natBle haEv hbEv hbv, hb, extB⟩
        | none =>
          simp only [hka] at hprim
          obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv_b hprim
          dsimp only at hprim
          obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := tBind_step_inv_b hprim
          dsimp only at hprim
          obtain ⟨xa, s3, hcoA, hprim⟩ := tBind_step_inv_b hprim
          obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv_b hprim
          obtain ⟨s5, hle5, hdem5, hwrap⟩ := tMark_step_inv_b hprim (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          have hnbA := hnoBig a List.mem_cons_self
          have hnbB := hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)
          have hleW := hWrapStateLe hwrap (fun _ _ _ _ => rfl)
          have hdemS5 : DemandLe s5.demand lp.demand := hleW.demand.trans hdem
          have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
          have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
          have hneedSub : lp.demand.needSubBorrow56 = true := hdemS5.needSubBorrow56 (by rw [hdem5])
          have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedSub])
          obtain ⟨_, _, evScrut⟩ := hWrapScrut hwrap (fun _ _ _ _ => rfl) ev
          simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evScrut
          obtain ⟨_, evCall0, _⟩ := evalExprN_project_inv evScrut
          obtain ⟨_, _, _, _, _, _, evXb0, evXa0, _⟩ := evalExprN_call2_inv evCall0
          obtain ⟨n2, hbEv, _, _, _, ext10⟩ :=
            eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 henv evXb0
          obtain ⟨n1, haEv, _, _, _, _⟩ :=
            eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 (henv.extend ext10) evXa0
          have hcond : ∀ vc hm, EvalExprN world dDepth [] locals
              (qualifyExprF F (.project (callE (TypedLower.subBorrowFnName ra rb) [xb, xa]) 1)) h vc hm →
              vc = .field (if decide (n1 ≤ n2) then (1 : F) else 0) ∧ Heap.Extends h hm := by
            intro vc hm evC
            simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
            obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evC
            obtain ⟨_, vy, vx, _, hm1, _, evXb, evXa, hcal⟩ := evalExprN_call2_inv evCall
            obtain ⟨n2', hbEv', hfb2, hn2', rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 henv evXb
            obtain ⟨n1', haEv', hfb1, hn1', rfl, ext2⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 (henv.extend ext1) evXa
            have h1eq : n1' = n1 := by rw [haEv] at haEv'; cases haEv'; rfl
            have h2eq : n2' = n2 := by rw [hbEv] at hbEv'; cases hbEv'; rfl
            subst n1'; subst n2'
            obtain ⟨rfl, hvtEq⟩ :=
              eval_subBorrowFnName_b fc lw ps hneNone hneedSub (Or.inr ⟨hfb2, hfb1⟩) hn2' hn1' hcal
            have hvt := Value.tuple.inj hvtEq; subst hvt
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj; subst hproj
            exact ⟨by by_cases hle : n1 ≤ n2 <;> simp [hle], ext1.trans ext2⟩
          obtain ⟨v, hbv, hb, ext⟩ := eval_wrapBool_base hkeys hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev hcond
            (fun v hv => hTarget v (evalRhs_natBle haEv hbEv hv))
          exact ⟨v, evalRhs_natBle haEv hbEv hbv, hb, ext⟩
    · exact False.elim (except_err_elim hprim rfl)
  | natBlt =>
    unfold TypedLower.tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (except_err_elim hprim rfl)
    · exact False.elim (except_err_elim hprim rfl)
    · simp only [argIsW64Var_bvmToTvmPub_false hvmCore, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hprim
      cases hkb : TypedLower.smallLitNat? 4 b with
      | some k =>
        simp only [hkb] at hprim
        obtain ⟨rfl, hk4⟩ := smallLitNat?_eq_some_b hkb
        obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv_b hprim
        dsimp only at hprim
        obtain ⟨xa, s2, hcoA, hprim⟩ := tBind_step_inv_b hprim
        obtain ⟨⟨ttE, ffE⟩, s3, hbp, hprim⟩ := tBind_step_inv_b hprim
        dsimp only at hprim
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprim
        obtain ⟨rfl, rfl⟩ := hprim
        have hnbA := hnoBig a List.mem_cons_self
        have hdemS2 : DemandLe s2.demand lp.demand := (boolPairExpr_stateLe_b hbp).1.demand.trans hdem
        obtain ⟨_, _, evX, hcont⟩ :=
          evalExprN_constCmpExpr fc (by unfold natLimit; omega) ev
        obtain ⟨n1, haEv, _, hn1, rfl, extA⟩ :=
          eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS2 henv evX
        have evBool := hcont n1 hn1 rfl
        have hbEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
        obtain ⟨v, hbv, hb, rfl⟩ := eval_boolPairExpr_base hkeys hbp evBool
          (fun v hv => hTarget v (evalRhs_natBlt haEv hbEv hv))
        exact ⟨v, evalRhs_natBlt haEv hbEv hbv, hb, extA⟩
      | none =>
        simp only [hkb] at hprim
        cases hka : TypedLower.smallLitNat? 3 a with
        | some k =>
          simp only [hka] at hprim
          obtain ⟨rfl, hk3⟩ := smallLitNat?_eq_some_b hka
          obtain ⟨⟨eb, rb⟩, s1, hrawB, hprim⟩ := tBind_step_inv_b hprim
          dsimp only at hprim
          obtain ⟨xb, s2, hcoB, hprim⟩ := tBind_step_inv_b hprim
          obtain ⟨⟨ttE, ffE⟩, s3, hbp, hprim⟩ := tBind_step_inv_b hprim
          dsimp only at hprim
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprim
          obtain ⟨rfl, rfl⟩ := hprim
          have hnbB := hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)
          have hdemS2 : DemandLe s2.demand lp.demand := (boolPairExpr_stateLe_b hbp).1.demand.trans hdem
          obtain ⟨_, _, evX, hcont⟩ :=
            evalExprN_constCmpExpr fc (by unfold natLimit; omega) ev
          obtain ⟨n2, hbEv, _, hn2, rfl, extB⟩ :=
            eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS2 henv evX
          have evBool := hcont n2 hn2 rfl
          have hflip :
              (if decide (n2 < k + 1) then ffE else ttE) = (if decide (k < n2) then ttE else ffE) := by
            by_cases hlt : k < n2
            · have hnot : ¬ n2 < k + 1 := by omega
              simp [hlt, hnot]
            · have hle : n2 < k + 1 := by omega
              simp [hlt, hle]
          rw [hflip] at evBool
          have haEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
          obtain ⟨v, hbv, hb, rfl⟩ := eval_boolPairExpr_base hkeys hbp evBool
            (fun v hv => hTarget v (evalRhs_natBlt haEv hbEv hv))
          exact ⟨v, evalRhs_natBlt haEv hbEv hbv, hb, extB⟩
        | none =>
          simp only [hka] at hprim
          obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv_b hprim
          dsimp only at hprim
          obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := tBind_step_inv_b hprim
          dsimp only at hprim
          obtain ⟨xa, s3, hcoA, hprim⟩ := tBind_step_inv_b hprim
          obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv_b hprim
          obtain ⟨s5, hle5, hdem5, hwrap⟩ := tMark_step_inv_b hprim (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          have hnbA := hnoBig a List.mem_cons_self
          have hnbB := hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)
          have hleW := hWrapStateLe hwrap (fun _ _ _ _ => rfl)
          have hdemS5 : DemandLe s5.demand lp.demand := hleW.demand.trans hdem
          have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
          have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
          have hneedSub : lp.demand.needSubBorrow56 = true := hdemS5.needSubBorrow56 (by rw [hdem5])
          have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedSub])
          obtain ⟨_, _, evScrut⟩ := hWrapScrut hwrap (fun _ _ _ _ => rfl) ev
          simp only [subE, litE, callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evScrut
          obtain ⟨_, _, hLit0, evLit0, evProj0, _⟩ := evalExprN_binary_inv evScrut
          obtain ⟨_, _⟩ := evalExprN_literal_inv evLit0
          subst hLit0
          obtain ⟨_, evCall0, _⟩ := evalExprN_project_inv evProj0
          obtain ⟨_, _, _, _, _, _, evXa0, evXb0, _⟩ := evalExprN_call2_inv evCall0
          obtain ⟨n1, haEv, _, _, _, ext10⟩ :=
            eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv evXa0
          obtain ⟨n2, hbEv, _, _, _, _⟩ :=
            eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext10) evXb0
          have hcond : ∀ vc hm, EvalExprN world dDepth [] locals
              (qualifyExprF F (subE (litE 1) (.project (callE (TypedLower.subBorrowFnName ra rb) [xa, xb]) 1))) h vc hm →
              vc = .field (if decide (n1 < n2) then (1 : F) else 0) ∧ Heap.Extends h hm := by
            intro vc hm evC
            simp only [subE, litE, callE, qualifyExprF, qualifyExpr, Option.map_some,
              Aiur.Generic.Expr.map, List.map] at evC
            obtain ⟨v1, vge, _, ev1, evProj, hsub⟩ := evalExprN_binary_inv evC
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
            obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evProj
            obtain ⟨_, vx, vy, _, hm1, _, evXa, evXb, hcal⟩ := evalExprN_call2_inv evCall
            obtain ⟨n1', haEv', hfb1, hn1', rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv evXa
            obtain ⟨n2', hbEv', hfb2, hn2', rfl, ext2⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) evXb
            have h1eq : n1' = n1 := by rw [haEv] at haEv'; cases haEv'; rfl
            have h2eq : n2' = n2 := by rw [hbEv] at hbEv'; cases hbEv'; rfl
            subst n1'; subst n2'
            obtain ⟨rfl, hvtEq⟩ :=
              eval_subBorrowFnName_b fc lw ps hneNone hneedSub (Or.inl ⟨hfb1, hfb2⟩) hn1' hn2' hcal
            have hvt := Value.tuple.inj hvtEq; subst hvt
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj; subst hproj
            simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
            refine ⟨?_, ext1.trans ext2⟩
            by_cases hlt : n1 < n2
            · have hnotLe : ¬ n2 ≤ n1 := by omega
              simp [hlt, hnotLe]
            · have hle : n2 ≤ n1 := by omega
              simp [hlt, hle]
          obtain ⟨v, hbv, hb, ext⟩ := eval_wrapBool_base hkeys hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev hcond
            (fun v hv => hTarget v (evalRhs_natBlt haEv hbEv hv))
          exact ⟨v, evalRhs_natBlt haEv hbEv hbv, hb, ext⟩
    · exact False.elim (except_err_elim hprim rfl)
  | natLand | natLor | natXor =>
    have hbit : ∀ {opB : Prim}, (opB = .natLand ∨ opB = .natLor ∨ opB = .natXor) →
        TypedLower.tPrimE cx (bvmToTvmPub vm) opB as target st = .ok (res, st') →
        (∀ v, Fir.evalRhs P ρ (.prim opB as) = .ok v → BCoerceTargetOk P cert (scanFeatures P) (.base target) v) →
        ∃ v, Fir.evalRhs P ρ (.prim opB as) = .ok v ∧
          BTVR P cert plan (bigFast P cert) h' (.base target) v r ∧ Heap.Extends h h' := by
      intro opB hopB hpB hTB
      rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · rcases hopB with rfl | rfl | rfl <;> (unfold TypedLower.tPrimE at hpB; exact False.elim (except_err_elim hpB rfl))
      · rcases hopB with rfl | rfl | rfl <;> (unfold TypedLower.tPrimE at hpB; exact False.elim (except_err_elim hpB rfl))
      · have hBody : (do
            let (ea, ra) ← TypedLower.tArgRaw cx (bvmToTvmPub vm) a
            let (eb, rb) ← TypedLower.tArgRaw cx (bvmToTvmPub vm) b
            let xa ← TypedLower.coerceE cx ra (.nat natLimit) ea
            let xb ← TypedLower.coerceE cx rb (.nat natLimit) eb
            fMT fun d => { d with needU64Bitwise := true }
            if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then
              let u8Op := match opB with | .natLand => "UInt8::raw_and" | .natLor => "UInt8::raw_or" | _ => "UInt8::raw_xor"
              TypedLower.coerceE cx (.nat 256) target (callE "UInt8::to_field" [callE u8Op [xa, xb]])
            else
              let u64Op := match opB with | .natLand => "UInt64::and" | .natLor => "UInt64::or" | _ => "UInt64::xor"
              TypedLower.coerceE cx (.nat natLimit) target (callE "UInt64::to_field" [callE u64Op [Lower.wordE xa, Lower.wordE xb]])) st = .ok (res, st') := by
          rcases hopB with rfl | rfl | rfl <;> exact hpB
        obtain ⟨⟨ea, ra⟩, s1, hrawA, h0⟩ := tBind_step_inv_b hBody
        dsimp only at h0
        obtain ⟨⟨eb, rb⟩, s2, hrawB, h0⟩ := tBind_step_inv_b h0
        dsimp only at h0
        obtain ⟨xa, s3, hcoA, h0⟩ := tBind_step_inv_b h0
        obtain ⟨xb, s4, hcoB, h0⟩ := tBind_step_inv_b h0
        obtain ⟨_, s5, hm5, h0⟩ := tBind_step_inv_b h0
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm5)
        have hle5 : TStateLe s4 { s4 with demand := { s4.demand with needU64Bitwise := true } } :=
          ⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩
        have hnbA := hnoBig a List.mem_cons_self
        have hnbB := hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self)
        by_cases hu8 : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound ≤ 256) && decide (rb.fieldBound ≤ 256)) = true
        · simp only [hu8, ↓reduceIte] at h0
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8
          have hdemS5 : DemandLe ({ s4 with demand := { s4.demand with needU64Bitwise := true } }).demand lp.demand :=
            (coerceE_spec h0).1.demand.trans hdem
          have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
          have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
          have hneedU64 : lp.demand.needU64Bitwise = true := hdemS5.needU64Bitwise rfl
          have hu32 : U32LibraryContracts world := lw.u32Lib (ps.tier_eq_u64_of_needU64 (Or.inl hneedU64))
          refine eval_coerceE_base fc lw ps hbc hwf h0 rfl htCore (fun h => by cases h) hdem ev
            (Q := fun v => Fir.evalRhs P ρ (.prim opB [a, b]) = .ok v)
            (fun w0 hm evB => ?_) hTB
          have hqTF : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
          simp only [callE, qualifyExprF, qualifyExpr, hqTF, Option.map_some, Aiur.Generic.Expr.map, List.map] at evB
          obtain ⟨_, wRes, _, _, evOp, hToF⟩ := evalExprN_call1_inv evB
          obtain ⟨rfl, rfl⟩ := hu32.u8_to_field _ _ _ _ hToF.toEvalFn
          rcases hopB with rfl | rfl | rfl
          · have hqOp : qualifyName "UInt8::raw_and" = "UInt8::raw_and" := rfl
            rw [hqOp] at evOp
            obtain ⟨_, va, vb, _, _, _, evA, evB', hAnd⟩ := evalExprN_call2_inv evOp
            obtain ⟨n1, haEv, hfb1, _, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv evA
            obtain ⟨n2, hbEv, hfb2, _, rfl, ext2⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) evB'
            obtain ⟨rfl, rfl⟩ := hu32.u8_raw_and n1 n2 _ _ _ (by omega) (by omega) hAnd.toEvalFn
            have hlt : n1 &&& n2 < 256 := TypedWorld.land_lt_256 (by omega) (by omega)
            exact ⟨.lit (.nat (n1 &&& n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
              .nat (by unfold natLimit; omega), ext1.trans ext2⟩
          · have hqOp : qualifyName "UInt8::raw_or" = "UInt8::raw_or" := rfl
            rw [hqOp] at evOp
            obtain ⟨_, va, vb, _, _, _, evA, evB', hOr⟩ := evalExprN_call2_inv evOp
            obtain ⟨n1, haEv, hfb1, _, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv evA
            obtain ⟨n2, hbEv, hfb2, _, rfl, ext2⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) evB'
            obtain ⟨rfl, rfl⟩ := hu32.u8_raw_or n1 n2 _ _ _ (by omega) (by omega) hOr.toEvalFn
            have hlt : n1 ||| n2 < 256 := TypedWorld.lor_lt_256 (by omega) (by omega)
            exact ⟨.lit (.nat (n1 ||| n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
              .nat (by unfold natLimit; omega), ext1.trans ext2⟩
          · have hqOp : qualifyName "UInt8::raw_xor" = "UInt8::raw_xor" := rfl
            rw [hqOp] at evOp
            obtain ⟨_, va, vb, _, _, _, evA, evB', hXor⟩ := evalExprN_call2_inv evOp
            obtain ⟨n1, haEv, hfb1, _, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv evA
            obtain ⟨n2, hbEv, hfb2, _, rfl, ext2⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) evB'
            obtain ⟨rfl, rfl⟩ := hu32.u8_raw_xor n1 n2 _ _ _ (by omega) (by omega) hXor.toEvalFn
            have hlt : n1 ^^^ n2 < 256 := xor_lt_256_b (by omega) (by omega)
            exact ⟨.lit (.nat (n1 ^^^ n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
              .nat (by unfold natLimit; omega), ext1.trans ext2⟩
        · simp only [hu8, Bool.false_eq_true, ↓reduceIte] at h0
          have hdemS5 : DemandLe ({ s4 with demand := { s4.demand with needU64Bitwise := true } }).demand lp.demand :=
            (coerceE_spec h0).1.demand.trans hdem
          have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
          have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
          have hneedU64 : lp.demand.needU64Bitwise = true := hdemS5.needU64Bitwise rfl
          have hu64 : U64Contracts world := lw.u64 (ps.tier_eq_u64_of_needU64 (Or.inl hneedU64))
          refine eval_coerceE_base fc lw ps hbc hwf h0 rfl htCore (fun h => by cases h) hdem ev
            (Q := fun v => Fir.evalRhs P ρ (.prim opB [a, b]) = .ok v)
            (fun w0 hm evB => ?_) hTB
          have hqTF : qualifyName "UInt64::to_field" = "UInt64::to_field" := rfl
          have hqFF : qualifyName "UInt64::from_field" = "UInt64::from_field" := rfl
          simp only [callE, Lower.wordE, qualifyExprF, qualifyExpr, hqTF, hqFF,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at evB
          obtain ⟨_, wRes, _, _, evOp, hToF⟩ := evalExprN_call1_inv evB
          rcases hopB with rfl | rfl | rfl
          · have hqOp : qualifyName "UInt64::and" = "UInt64::and" := rfl
            rw [hqOp] at evOp
            obtain ⟨_, wa, wb, _, _, _, evWa, evWb, hAnd⟩ := evalExprN_call2_inv evOp
            obtain ⟨_, v1, _, _, ev1, hFrom1⟩ := evalExprN_call1_inv evWa
            obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv ev1
            obtain ⟨n1', hn1', hEq1, hu1, rfl⟩ := hu64.from_field _ _ _ _ hFrom1.toEvalFn
            have h1eq : n1 = n1' := fc.natCast_inj56 hn1 hn1' (Value.field.inj hEq1); subst h1eq
            obtain ⟨_, v2, _, _, ev2, hFrom2⟩ := evalExprN_call1_inv evWb
            obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) ev2
            obtain ⟨n2', hn2', hEq2, hu2, rfl⟩ := hu64.from_field _ _ _ _ hFrom2.toEvalFn
            have h2eq : n2 = n2' := fc.natCast_inj56 hn2 hn2' (Value.field.inj hEq2); subst h2eq
            obtain ⟨huRes, rfl⟩ := hu64.and n1 n2 wa wb _ _ _ hu1 hu2 hAnd.toEvalFn
            obtain ⟨hltRes, rfl, rfl⟩ := hu64.to_field (n1 &&& n2) wRes _ _ _ huRes hToF.toEvalFn
            exact ⟨.lit (.nat (n1 &&& n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
              .nat (Nat.lt_min.mpr ⟨hltRes, hltRes⟩), ext1.trans ext2⟩
          · have hqOp : qualifyName "UInt64::or" = "UInt64::or" := rfl
            rw [hqOp] at evOp
            obtain ⟨_, wa, wb, _, _, _, evWa, evWb, hOr⟩ := evalExprN_call2_inv evOp
            obtain ⟨_, v1, _, _, ev1, hFrom1⟩ := evalExprN_call1_inv evWa
            obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv ev1
            obtain ⟨n1', hn1', hEq1, hu1, rfl⟩ := hu64.from_field _ _ _ _ hFrom1.toEvalFn
            have h1eq : n1 = n1' := fc.natCast_inj56 hn1 hn1' (Value.field.inj hEq1); subst h1eq
            obtain ⟨_, v2, _, _, ev2, hFrom2⟩ := evalExprN_call1_inv evWb
            obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) ev2
            obtain ⟨n2', hn2', hEq2, hu2, rfl⟩ := hu64.from_field _ _ _ _ hFrom2.toEvalFn
            have h2eq : n2 = n2' := fc.natCast_inj56 hn2 hn2' (Value.field.inj hEq2); subst h2eq
            obtain ⟨huRes, rfl⟩ := hu64.or n1 n2 wa wb _ _ _ hu1 hu2 hOr.toEvalFn
            obtain ⟨hltRes, rfl, rfl⟩ := hu64.to_field (n1 ||| n2) wRes _ _ _ huRes hToF.toEvalFn
            exact ⟨.lit (.nat (n1 ||| n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
              .nat (Nat.lt_min.mpr ⟨hltRes, hltRes⟩), ext1.trans ext2⟩
          · have hqOp : qualifyName "UInt64::xor" = "UInt64::xor" := rfl
            rw [hqOp] at evOp
            obtain ⟨_, wa, wb, _, _, _, evWa, evWb, hXor⟩ := evalExprN_call2_inv evOp
            obtain ⟨_, v1, _, _, ev1, hFrom1⟩ := evalExprN_call1_inv evWa
            obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS3 henv ev1
            obtain ⟨n1', hn1', hEq1, hu1, rfl⟩ := hu64.from_field _ _ _ _ hFrom1.toEvalFn
            have h1eq : n1 = n1' := fc.natCast_inj56 hn1 hn1' (Value.field.inj hEq1); subst h1eq
            obtain ⟨_, v2, _, _, ev2, hFrom2⟩ := evalExprN_call1_inv evWb
            obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
              eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawB hcoB hvmCore hnbB hdemS4 (henv.extend ext1) ev2
            obtain ⟨n2', hn2', hEq2, hu2, rfl⟩ := hu64.from_field _ _ _ _ hFrom2.toEvalFn
            have h2eq : n2 = n2' := fc.natCast_inj56 hn2 hn2' (Value.field.inj hEq2); subst h2eq
            obtain ⟨huRes, rfl⟩ := hu64.xor n1 n2 wa wb _ _ _ hu1 hu2 hXor.toEvalFn
            obtain ⟨hltRes, rfl, rfl⟩ := hu64.to_field (n1 ^^^ n2) wRes _ _ _ huRes hToF.toEvalFn
            exact ⟨.lit (.nat (n1 ^^^ n2)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, hbEv, Fir.primResult, Fir.natArgs],
              .nat (Nat.lt_min.mpr ⟨hltRes, hltRes⟩), ext1.trans ext2⟩
      · rcases hopB with rfl | rfl | rfl <;> (unfold TypedLower.tPrimE at hpB; exact False.elim (except_err_elim hpB rfl))
    first
    | exact hbit (Or.inl rfl) hprim hTarget
    | exact hbit (Or.inr (Or.inl rfl)) hprim hTarget
    | exact hbit (Or.inr (Or.inr rfl)) hprim hTarget
  | word w wop =>
    cases w with
    | w16 | w32 | w64 => simp [bigAllowedPrim] at hallow
    | w8 =>
      have hwop : wop = .ofNat ∨ wop = .land ∨ wop = .lor ∨ wop = .xor := by
        cases wop <;> simp [bigAllowedPrim] at hallow
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact False.elim (hnotToNat rfl)
      rcases hwop with rfl | rfl | rfl | rfl
      · -- .word .w8 .ofNat
        unfold TypedLower.tPrimE at hprim
        rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · have hnbA := hnoBig a List.mem_cons_self
          have hGen : (do
              let (ea, ra) ← TypedLower.tArgRaw cx (bvmToTvmPub vm) a
              let xa ← TypedLower.coerceE cx ra (.nat natLimit) ea
              if ra.isFieldNat && ra.fieldBound ≤ 256 then
                TypedLower.coerceE cx .w8 target xa
              else do
                fMT fun d => { d with
                  needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                  needCheckU24 := true, needSubBorrow56 := true }
                TypedLower.coerceE cx .w8 target (.project (callE "divmod_256_56" [xa]) 1)) st = .ok (res, st') →
              ∃ v, Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [a]) = .ok v ∧
                BTVR P cert plan (bigFast P cert) h' (.base target) v r ∧ Heap.Extends h h' := by
            intro h0
            obtain ⟨⟨ea, ra⟩, s1, hrawA, h0⟩ := tBind_step_inv_b h0
            dsimp only at h0
            obtain ⟨xa, s2, hcoA, h0⟩ := tBind_step_inv_b h0
            by_cases hu8 : (ra.isFieldNat && decide (ra.fieldBound ≤ 256)) = true
            · simp only [hu8, ↓reduceIte] at h0
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8
              have hdemS2 : DemandLe s2.demand lp.demand := (coerceE_spec h0).1.demand.trans hdem
              refine eval_coerceE_base fc lw ps hbc hwf h0 rfl htCore (fun h => by cases h) hdem ev
                (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [a]) = .ok v)
                (fun w0 hm evXa => ?_) hTarget
              obtain ⟨n1, haEv, hfb1, _, rfl, ext1⟩ :=
                eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS2 henv evXa
              have hn8 : n1 < 256 := by omega
              refine ⟨.lit (.nat n1), ?_, .w8 hn8, ext1⟩
              simpa [Nat.mod_eq_of_lt hn8] using evalRhs_w8_ofNat (P := P) haEv
            · simp only [hu8, Bool.false_eq_true, ↓reduceIte] at h0
              obtain ⟨_, s3, hm3, hco⟩ := tBind_step_inv_b h0
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm3)
              have hle3 : TStateLe s2 { s2 with demand := { s2.demand with
                  needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                  needCheckU24 := true, needSubBorrow56 := true } } :=
                ⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩
              have hdemS3 : DemandLe ({ s2 with demand := { s2.demand with
                  needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                  needCheckU24 := true, needSubBorrow56 := true } }).demand lp.demand :=
                (coerceE_spec hco).1.demand.trans hdem
              have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
              have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 rfl
              have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneedDm])
              refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
                (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [a]) = .ok v)
                (fun w0 hm evProj => ?_) hTarget
              have hq : qualifyName "divmod_256_56" = qualified "divmod_256_56" := rfl
              simp only [callE, qualifyExprF, qualifyExpr, hq, Option.map_some, Aiur.Generic.Expr.map, List.map] at evProj
              obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evProj
              obtain ⟨_, vx, _, _, evXa, hcal⟩ := evalExprN_call1_inv evCall
              obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
                eval_tArgRaw_to_nat_base fc lw ps hbc hwf hrawA hcoA hvmCore hnbA hdemS2 henv evXa
              obtain ⟨rfl, hvtEq⟩ := eval_divmod_256_56 fc (lw.byteCheck hneNone)
                (ps.hasDivMod256_56 lw hneedDm) hn1 hcal.toEvalFn
              have hvt := Value.tuple.inj hvtEq; subst hvt
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj
              subst hproj
              exact ⟨.lit (.nat (n1 % 256)), evalRhs_w8_ofNat haEv, .w8 (Nat.mod_lt n1 (by decide)), ext1⟩
          cases a with
          | lit l =>
            cases l with
            | nat n =>
              refine eval_coerceE_base fc lw ps hbc hwf hprim rfl htCore (fun h => by cases h) hdem ev
                (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [.lit (.nat n)]) = .ok v)
                (fun w0 hm evLit => ?_) hTarget
              simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evLit
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evLit
              exact ⟨.lit (.nat (n % 256)), evalRhs_w8_ofNat (a := .lit (.nat n)) rfl,
                .w8 (Nat.mod_lt n (by decide)), Heap.Extends.refl _⟩
            | str _ => exact hGen hprim
          | var _ | erased => exact hGen hprim
        · exact False.elim (except_err_elim hprim rfl)
      · -- .word .w8 .land
        unfold TypedLower.tPrimE at hprim
        rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · obtain ⟨xa, s1, hargA, hprim⟩ := tBind_step_inv_b hprim
          obtain ⟨xb, s2, hargB, hprim⟩ := tBind_step_inv_b hprim
          obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv_b hprim (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
          have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
          have hdemS1 : DemandLe s1.demand lp.demand := (tArgE_spec hargB).1.demand.trans hdemS2
          have hneedU64 : lp.demand.needU64Bitwise = true := hdemS3.needU64Bitwise (by rw [hdem3])
          have hu32 := lw.u32Lib (ps.tier_eq_u64_of_needU64 (Or.inl hneedU64))
          refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
            (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .land) [a, b]) = .ok v)
            (fun w0 hm evB => ?_) hTarget
          have hqTF : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
          have hqOp : qualifyName "UInt8::raw_and" = "UInt8::raw_and" := rfl
          simp only [callE, qualifyExprF, qualifyExpr, hqTF, hqOp, Option.map_some, Aiur.Generic.Expr.map, List.map] at evB
          obtain ⟨_, wRes, _, _, evOp, hToF⟩ := evalExprN_call1_inv evB
          obtain ⟨rfl, rfl⟩ := hu32.u8_to_field _ _ _ _ hToF.toEvalFn
          obtain ⟨_, va, vb, _, _, _, evA, evB', hAnd⟩ := evalExprN_call2_inv evOp
          obtain ⟨n1, haEv, hn1, rfl, ext1⟩ := eval_tArgE_to_w8_base fc lw ps hbc hwf hargA hvmCore
            (hnoBig a List.mem_cons_self) (hnoObjW rfl a List.mem_cons_self) hdemS1 henv evA
          obtain ⟨n2, hbEv, hn2, rfl, ext2⟩ := eval_tArgE_to_w8_base fc lw ps hbc hwf hargB hvmCore
            (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self))
            (hnoObjW rfl b (List.mem_cons_of_mem _ List.mem_cons_self)) hdemS2 (henv.extend ext1) evB'
          obtain ⟨rfl, rfl⟩ := hu32.u8_raw_and n1 n2 _ _ _ hn1 hn2 hAnd.toEvalFn
          exact ⟨.lit (.nat (n1 &&& n2)), evalRhs_w8_land haEv hbEv hn1 hn2,
            .w8 (TypedWorld.land_lt_256 hn1 hn2), ext1.trans ext2⟩
        · exact False.elim (except_err_elim hprim rfl)
      · -- .word .w8 .lor
        unfold TypedLower.tPrimE at hprim
        rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · obtain ⟨xa, s1, hargA, hprim⟩ := tBind_step_inv_b hprim
          obtain ⟨xb, s2, hargB, hprim⟩ := tBind_step_inv_b hprim
          obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv_b hprim (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
          have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
          have hdemS1 : DemandLe s1.demand lp.demand := (tArgE_spec hargB).1.demand.trans hdemS2
          have hneedU64 : lp.demand.needU64Bitwise = true := hdemS3.needU64Bitwise (by rw [hdem3])
          have hu32 := lw.u32Lib (ps.tier_eq_u64_of_needU64 (Or.inl hneedU64))
          refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
            (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .lor) [a, b]) = .ok v)
            (fun w0 hm evB => ?_) hTarget
          have hqTF : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
          have hqOp : qualifyName "UInt8::raw_or" = "UInt8::raw_or" := rfl
          simp only [callE, qualifyExprF, qualifyExpr, hqTF, hqOp, Option.map_some, Aiur.Generic.Expr.map, List.map] at evB
          obtain ⟨_, wRes, _, _, evOp, hToF⟩ := evalExprN_call1_inv evB
          obtain ⟨rfl, rfl⟩ := hu32.u8_to_field _ _ _ _ hToF.toEvalFn
          obtain ⟨_, va, vb, _, _, _, evA, evB', hOr⟩ := evalExprN_call2_inv evOp
          obtain ⟨n1, haEv, hn1, rfl, ext1⟩ := eval_tArgE_to_w8_base fc lw ps hbc hwf hargA hvmCore
            (hnoBig a List.mem_cons_self) (hnoObjW rfl a List.mem_cons_self) hdemS1 henv evA
          obtain ⟨n2, hbEv, hn2, rfl, ext2⟩ := eval_tArgE_to_w8_base fc lw ps hbc hwf hargB hvmCore
            (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self))
            (hnoObjW rfl b (List.mem_cons_of_mem _ List.mem_cons_self)) hdemS2 (henv.extend ext1) evB'
          obtain ⟨rfl, rfl⟩ := hu32.u8_raw_or n1 n2 _ _ _ hn1 hn2 hOr.toEvalFn
          exact ⟨.lit (.nat (n1 ||| n2)), evalRhs_w8_lor haEv hbEv hn1 hn2,
            .w8 (TypedWorld.lor_lt_256 hn1 hn2), ext1.trans ext2⟩
        · exact False.elim (except_err_elim hprim rfl)
      · -- .word .w8 .xor
        unfold TypedLower.tPrimE at hprim
        rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · obtain ⟨xa, s1, hargA, hprim⟩ := tBind_step_inv_b hprim
          obtain ⟨xb, s2, hargB, hprim⟩ := tBind_step_inv_b hprim
          obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv_b hprim (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
          have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
          have hdemS1 : DemandLe s1.demand lp.demand := (tArgE_spec hargB).1.demand.trans hdemS2
          have hneedU64 : lp.demand.needU64Bitwise = true := hdemS3.needU64Bitwise (by rw [hdem3])
          have hu32 := lw.u32Lib (ps.tier_eq_u64_of_needU64 (Or.inl hneedU64))
          refine eval_coerceE_base fc lw ps hbc hwf hco rfl htCore (fun h => by cases h) hdem ev
            (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .xor) [a, b]) = .ok v)
            (fun w0 hm evB => ?_) hTarget
          have hqTF : qualifyName "UInt8::to_field" = "UInt8::to_field" := rfl
          have hqOp : qualifyName "UInt8::raw_xor" = "UInt8::raw_xor" := rfl
          simp only [callE, qualifyExprF, qualifyExpr, hqTF, hqOp, Option.map_some, Aiur.Generic.Expr.map, List.map] at evB
          obtain ⟨_, wRes, _, _, evOp, hToF⟩ := evalExprN_call1_inv evB
          obtain ⟨rfl, rfl⟩ := hu32.u8_to_field _ _ _ _ hToF.toEvalFn
          obtain ⟨_, va, vb, _, _, _, evA, evB', hXor⟩ := evalExprN_call2_inv evOp
          obtain ⟨n1, haEv, hn1, rfl, ext1⟩ := eval_tArgE_to_w8_base fc lw ps hbc hwf hargA hvmCore
            (hnoBig a List.mem_cons_self) (hnoObjW rfl a List.mem_cons_self) hdemS1 henv evA
          obtain ⟨n2, hbEv, hn2, rfl, ext2⟩ := eval_tArgE_to_w8_base fc lw ps hbc hwf hargB hvmCore
            (hnoBig b (List.mem_cons_of_mem _ List.mem_cons_self))
            (hnoObjW rfl b (List.mem_cons_of_mem _ List.mem_cons_self)) hdemS2 (henv.extend ext1) evB'
          obtain ⟨rfl, rfl⟩ := hu32.u8_raw_xor n1 n2 _ _ _ hn1 hn2 hXor.toEvalFn
          exact ⟨.lit (.nat (n1 ^^^ n2)), evalRhs_w8_xor haEv hbEv hn1 hn2,
            .w8 (xor_lt_256_b hn1 hn2), ext1.trans ext2⟩
        · exact False.elim (except_err_elim hprim rfl)

omit [Field F] [DecidableEq F] in
private theorem isBigArgPub_false_of_tArgE_w8_ok {cx : TCx} {vm : BVarMap} {a : Arg}
    {st st' : TState} {e : Lower.Expr}
    (ha : TypedLower.tArgE cx (bvmToTvmPub vm) a .w8 st = .ok (e, st'))
    (hvar : ∀ x, a = .var x → isBigArgPub vm (.var x) = false) :
    isBigArgPub vm a = false := by
  cases a with
  | var x => exact hvar x rfl
  | erased => rfl
  | lit l =>
    cases l with
    | str _ => rfl
    | nat n =>
      unfold TypedLower.tArgE at ha
      obtain ⟨⟨_, _⟩, _, hraw, _⟩ := tBind_step_inv_b ha
      unfold TypedLower.tArgRaw at hraw
      by_cases hn : n < natLimit
      · simp [isBigArgPub]; omega
      · simp only [hn, ↓reduceIte] at hraw
        exact False.elim (except_err_elim hraw rfl)

private theorem eval_withUnboxedWordArgs_w8 {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {ρ : Env}
    {fGo : BVarMap → List Arg → List Arg → BLowerM Lower.Expr}
    {k : BVarMap → List Arg → BLowerM Lower.Expr}
    (hNil : ∀ vm' revAs s, fGo vm' revAs [] s = k vm' revAs.reverse s)
    (hCons : ∀ vm' revAs a rest s, fGo vm' revAs (a :: rest) s =
      let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      ((match a with
        | .var x =>
          match vm'.lookup x with
          | some (nx, .base .obj) => do
            let ux ← bFreshLocalPub
            let unb ← coerceBigE cx (.base .obj) (.base .w8) (vE nx)
            let b0 ← fGo ((x, ux, .base .w8) :: vm') (.var x :: revAs) rest
            return letE ux unb b0
          | some (nx, .bigNat) => do
            let ux ← bFreshLocalPub
            let unb ← coerceBigE cx .bigNat (.base .w8) (vE nx)
            let b0 ← fGo ((x, ux, .base .w8) :: vm') (.var x :: revAs) rest
            return letE ux unb b0
          | _ => fGo vm' (a :: revAs) rest
        | _ => fGo vm' (a :: revAs) rest) : BLowerM Lower.Expr) s)
    (hkLe : ∀ vm' as' s e' s', k vm' as' s = .ok (e', s') → BStateLe s s')
    {Q : Fir.Val → Prop} {target : BigRep} :
    ∀ (as0 : List Arg) (vm0 : BVarMap) (rev0 : List Arg) (st st' : BState) (res : Lower.Expr)
      (locals : Environment F Nat) (h h' : Heap F) (r : SourceValue F),
      (∀ p ∈ vm0, isBigCoreRep p.2.2 = true) →
      AllLocalLt st.base.nextLocal (vm0.map fun p => p.2.1) →
      (∀ a ∈ rev0, ∀ x, a = .var x → isBigArgPub vm0 (.var x) = false ∧ isObjArgPub vm0 (.var x) = false) →
      BEnvRel P cert plan (bigFast P cert) h vm0 ρ locals →
      DemandLe st'.base.demand lp.demand →
      BFlagsLe st' ps.stFinal →
      fGo vm0 rev0 as0 st = .ok (res, st') →
      EvalExprN world dDepth [] locals (qualifyExprF F res) h r h' →
      (∀ vm1 locals1 h1 h2 st1 st2 e1,
        (∀ p ∈ vm1, isBigCoreRep p.2.2 = true) →
        AllLocalLt st1.base.nextLocal (vm1.map fun p => p.2.1) →
        (∀ a ∈ rev0.reverse ++ as0, ∀ x, a = .var x →
          isBigArgPub vm1 (.var x) = false ∧ isObjArgPub vm1 (.var x) = false) →
        Heap.Extends h h1 →
        BEnvRel P cert plan (bigFast P cert) h1 vm1 ρ locals1 →
        DemandLe st2.base.demand lp.demand →
        BFlagsLe st2 ps.stFinal →
        k vm1 (rev0.reverse ++ as0) st1 = .ok (e1, st2) →
        EvalExprN world dDepth [] locals1 (qualifyExprF F e1) h1 r h2 →
        ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) h2 target v r ∧ Heap.Extends h1 h2) →
      ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) h' target v r ∧ Heap.Extends h h' := by
  have hGoLe : ∀ (as0 : List Arg) (vm0 : BVarMap) (rev0 : List Arg) (s0 s1 : BState) (e0 : Lower.Expr),
      fGo vm0 rev0 as0 s0 = .ok (e0, s1) → BStateLe s0 s1 := by
    intro as0; induction as0 with
    | nil => intro vm0 rev0 s0 s1 e0 h0; rw [hNil] at h0; exact hkLe vm0 rev0.reverse s0 e0 s1 h0
    | cons a rest ih =>
      intro vm0 rev0 s0 s1 e0 h0; rw [hCons] at h0
      cases a with
      | lit _ | erased => exact ih vm0 (_ :: rev0) s0 s1 e0 h0
      | var x =>
        cases hl : vm0.lookup x with
        | none => simp only [hl] at h0; exact ih vm0 (.var x :: rev0) s0 s1 e0 h0
        | some nr =>
          rcases nr with ⟨nx, rx⟩
          cases rx with
          | bigNat =>
            simp only [hl] at h0
            obtain ⟨ux, sA, hux, h0⟩ := bBind_step_inv h0
            obtain ⟨unb, sB, hco, h0⟩ := bBind_step_inv h0
            obtain ⟨b0, sC, hb0, h0⟩ := bBind_step_inv h0
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨_, rfl⟩ := h0
            obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hux (fun _ => rfl)
            have hle1 : BStateLe s0 { s0 with base := { s0.base with nextLocal := s0.base.nextLocal + 1 } } :=
              ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
            exact (hle1.trans (coerceBigE_spec hco).1).trans (ih _ _ sB sC b0 hb0)
          | base rb =>
            cases rb with
            | obj =>
              simp only [hl] at h0
              obtain ⟨ux, sA, hux, h0⟩ := bBind_step_inv h0
              obtain ⟨unb, sB, hco, h0⟩ := bBind_step_inv h0
              obtain ⟨b0, sC, hb0, h0⟩ := bBind_step_inv h0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
              obtain ⟨_, rfl⟩ := h0
              obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hux (fun _ => rfl)
              have hle1 : BStateLe s0 { s0 with base := { s0.base with nextLocal := s0.base.nextLocal + 1 } } :=
                ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
              exact (hle1.trans (coerceBigE_spec hco).1).trans (ih _ _ sB sC b0 hb0)
            | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
              simp only [hl] at h0; exact ih vm0 (.var x :: rev0) s0 s1 e0 h0
  intro as0; induction as0 with
  | nil =>
    intro vm0 rev0 st st' res locals h h' r hvmCore hlocVm hrev henv hdem hfl h0 ev hk
    rw [hNil] at h0
    have hrevApp : rev0.reverse ++ [] = rev0.reverse := List.append_nil _
    rw [hrevApp] at hk
    exact hk vm0 locals h h' st st' res hvmCore hlocVm
      (fun a ha x hx => hrev a (List.mem_reverse.mp ha) x hx)
      (Heap.Extends.refl h) henv hdem hfl h0 ev
  | cons a rest ih =>
    intro vm0 rev0 st st' res locals h h' r hvmCore hlocVm hrev henv hdem hfl h0 ev hk
    rw [hCons] at h0
    have hrevShift : (a :: rev0).reverse ++ rest = rev0.reverse ++ (a :: rest) := by simp
    have hSkip : ∀ (hnoA : ∀ x, a = .var x → isBigArgPub vm0 (.var x) = false ∧ isObjArgPub vm0 (.var x) = false),
        fGo vm0 (a :: rev0) rest st = .ok (res, st') →
        ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) h' target v r ∧ Heap.Extends h h' := by
      intro hnoA hrec
      refine ih vm0 (a :: rev0) st st' res locals h h' r hvmCore hlocVm ?_ henv hdem hfl hrec ev ?_
      · intro b hb x hx
        rcases List.mem_cons.mp hb with rfl | htl
        · exact hnoA x hx
        · exact hrev b htl x hx
      · rw [hrevShift]; exact hk
    cases a with
    | lit _ | erased => exact hSkip (fun _ h => by cases h) h0
    | var x =>
      cases hl : vm0.lookup x with
      | none =>
        simp only [hl] at h0
        exact hSkip (fun y hy => by cases hy; simp [isBigArgPub, isObjArgPub, hl]) h0
      | some nr =>
        rcases nr with ⟨nx, rx⟩
        have hUnbox : ∀ (hCoreRx : isBigCoreRep rx = true),
            ((fun (st0 : BState) => .ok (localName st0.base.nextLocal, { st0 with base := { st0.base with nextLocal := st0.base.nextLocal + 1 } })) >>= fun ux =>
              coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
                rx (.base .w8) (vE nx) >>= fun unb =>
              fGo ((x, ux, .base .w8) :: vm0) (.var x :: rev0) rest >>= fun b0 =>
              pure (letE ux unb b0)) st = .ok (res, st') →
            ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) h' target v r ∧ Heap.Extends h h' := by
          intro hCoreRx hu
          obtain ⟨ux, sA, hux, hu⟩ := bBind_step_inv hu
          obtain ⟨unb, sB, hco, hu⟩ := bBind_step_inv hu
          obtain ⟨b0, sC, hb0, hu⟩ := bBind_step_inv hu
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hux (fun _ => rfl)
          have hleB : BStateLe sB sC := hGoLe rest _ _ sB sC b0 hb0
          have hleCo := (coerceBigE_spec hco).1
          simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
            Aiur.Generic.Pattern.map] at ev
          obtain ⟨wUnb, hm, evUnb, evBody⟩ := evalExprN_let_bind_inv ev
          obtain ⟨v0, hρx, hbw8, ext1⟩ := eval_coerceBigE fc lw ps hbc hwf hco hCoreRx rfl
            (hleB.base.demand.trans hdem) (hleB.flags.trans hfl) evUnb
            (Q := fun v => ρ.get? x = some v)
            (fun w0 hm0 evVx => by
              simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evVx
              obtain ⟨hlocNx, rfl⟩ := evalExprN_var_inv evVx
              obtain ⟨v1, hρ1, hb1⟩ := henv.rel x nx rx w0 hl hlocNx
              exact ⟨v1, hρ1, hb1, Heap.Extends.refl _⟩)
            (fun _ _ => trivial)
          have hfreshUx : localName st.base.nextLocal ∉ vm0.map (fun p => p.2.1) :=
            hlocVm.not_mem (Nat.le_refl _)
          have hvm1Core : ∀ p ∈ (x, localName st.base.nextLocal, BigRep.base .w8) :: vm0, isBigCoreRep p.2.2 = true := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | htl
            · rfl
            · exact hvmCore p htl
          have hlocVm1 : AllLocalLt sB.base.nextLocal
              (((x, localName st.base.nextLocal, BigRep.base .w8) :: vm0).map fun p => p.2.1) := by
            intro s hs
            simp only [List.map_cons, List.mem_cons] at hs
            rcases hs with rfl | htl
            · exact ⟨st.base.nextLocal, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hleCo.base.nextLocal, rfl⟩
            · exact hlocVm.mono (Nat.le_trans (Nat.le_succ _) hleCo.base.nextLocal) s htl
          have hrev1 : ∀ b ∈ Arg.var x :: rev0, ∀ y, b = .var y →
              isBigArgPub ((x, localName st.base.nextLocal, BigRep.base .w8) :: vm0) (.var y) = false ∧
              isObjArgPub ((x, localName st.base.nextLocal, BigRep.base .w8) :: vm0) (.var y) = false := by
            intro b hb y hy
            subst hy
            by_cases hyx : y = x
            · subst hyx; simp [isBigArgPub, isObjArgPub]
            · have hneB : (y == x) = false := beq_false_of_ne hyx
              rcases List.mem_cons.mp hb with heq | htl
              · exact False.elim (hyx (Arg.var.inj heq))
              · obtain ⟨h1, h2⟩ := hrev (.var y) htl y rfl
                simp only [isBigArgPub, isObjArgPub, List.lookup_cons, hneB]
                exact ⟨h1, h2⟩
          have henv1 := (henv.extend ext1).cons_rebind hfreshUx hρx hbw8
          obtain ⟨vOut, hvQ, hbOut, ext2⟩ :=
            ih ((x, localName st.base.nextLocal, BigRep.base .w8) :: vm0) (.var x :: rev0)
              sB sC b0 ((localName st.base.nextLocal, wUnb) :: locals) hm h' r
              hvm1Core hlocVm1 hrev1 henv1 hdem hfl hb0 evBody
              (fun vm1 locals1 h1 h2 st1 st2 e1 hvc hlv hrv extH henv' hd' hf' hk' ev' => by
                rw [hrevShift] at hrv hk'
                exact hk vm1 locals1 h1 h2 st1 st2 e1 hvc hlv hrv (ext1.trans extH) henv' hd' hf' hk' ev')
          exact ⟨vOut, hvQ, hbOut, ext1.trans ext2⟩
        cases rx with
        | bigNat =>
          simp only [hl] at h0
          exact hUnbox rfl h0
        | base rb =>
          cases rb with
          | obj =>
            simp only [hl] at h0
            exact hUnbox rfl h0
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
            simp only [hl] at h0
            exact hSkip (fun y hy => by cases hy; simp [isBigArgPub, isObjArgPub, hl]) h0

/-- Full backward simulation of `BigNatLower.tPrimBigE` covering all 16 `Nat` primitives
(arbitrary-precision `KernelPrim::klimbs_*`, `obj_nat_*` fast paths, and `TypedLower.tPrimE`
base fallthrough) plus `UInt8.{ofNat, toNat, land, lor, xor}`. -/
theorem eval_tPrimBigE {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {vm : BVarMap} {op : Prim} {as : List Arg} {target : BigRep}
    {st st' : BState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hallow : bigAllowedPrim op = true)
    (hvmCore : ∀ p ∈ vm, isBigCoreRep p.2.2 = true)
    (hlocVm : AllLocalLt st.base.nextLocal (vm.map fun p => p.2.1))
    (htCore : isBigCoreRep target = true)
    (hprim : tPrimBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm op as target st = .ok (res, st'))
    (hdem : DemandLe st'.base.demand lp.demand)
    (hfl : BFlagsLe st' ps.stFinal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, Fir.evalRhs P ρ (.prim op as) = .ok v →
      BCoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, Fir.evalRhs P ρ (.prim op as) = .ok v ∧
      BTVR P cert plan (bigFast P cert) h' target v r ∧ Heap.Extends h h' := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  have kp : KernelPrimContracts world := lw.kprim ps.planNe
  have hkeys := ps.keysNd
  have hMarkStEq : ∀ {fM : (BState → BState) → BLowerM Unit} {u : BState → BState} {x : Unit} {s0 s1 : BState},
      fM u s0 = .ok (x, s1) →
      (∀ u' s, fM u' s = .ok ((), u' s)) →
      s1 = u s0 := fun hf hd => by rw [hd] at hf; exact (Prod.mk.inj (Except.ok.inj hf)).2.symm
  have hMarkK2OEq : ∀ {fM : BLowerM Unit} {x : Unit} {s0 s1 : BState},
      fM s0 = .ok (x, s1) →
      (∀ s, fM s = .ok ((), { s with
        needBigNat := true, needKlimbsToObj := true,
        base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
      s1.needKlimbsToObj = true := fun hf hd => by
    rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
  have hNoBigFromAny : ∀ {b0 b1 : Bool} {l : List Arg},
      (b0 || l.any (isBigArgPub vm) || b1) = false → ∀ a ∈ l, isBigArgPub vm a = false := by
    intro b0 b1 l h a ha
    simp only [Bool.or_eq_false_iff, List.any_eq_false] at h
    exact Bool.eq_false_iff.mpr (h.1.2 a ha)
  have hNoBig4 : ∀ {fB : BVarMap → Arg → Bool} {b0 b1 b2 : Bool} {l : List Arg},
      ¬ ((b0 || l.any (fB vm) || b1 || b2) = true) →
      (∀ a, fB vm a = isBigArgPub vm a) →
      ∀ a ∈ l, isBigArgPub vm a = false := by
    intro fB b0 b1 b2 l h hfB a ha
    have hf := Bool.eq_false_iff.mpr h
    simp only [Bool.or_eq_false_iff, List.any_eq_false] at hf
    rw [← hfB a]; exact Bool.eq_false_iff.mpr (hf.1.1.2 a ha)
  have hNoBig1 : ∀ {fB : BVarMap → Arg → Bool} {l : List Arg},
      ¬ (l.any (fB vm) = true) →
      (∀ a, fB vm a = isBigArgPub vm a) →
      ∀ a ∈ l, isBigArgPub vm a = false := by
    intro fB l h hfB a ha
    have hf := List.any_eq_false.mp (Bool.eq_false_iff.mpr h) a ha
    rw [← hfB a]; exact Bool.eq_false_iff.mpr hf
  let fLB : {α : Type} → Except String α → BLowerM α := fun x s0 =>
    match x with | .ok a => .ok (a, s0) | .error e => .error e
  let fMB : (Demand → Demand) → BLowerM Unit := fun u s0 =>
    .ok ((), { s0 with base := { s0.base with demand := u s0.base.demand } })
  have hWrapBigScrut : ∀ {fW : BigCx → Lower.Expr → BigRep → BLowerM Lower.Expr}
      {ce res0 : Lower.Expr} {sa sb : BState},
      fW cx ce target sa = .ok (res0, sb) →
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
      EvalExprN world dDepth [] locals (qualifyExprF F res0) h r h' →
      ∃ v hm, EvalExprN world dDepth [] locals (qualifyExprF F ce) h v hm := by
    intro fW ce res0 sa sb hw hdef ev0
    rw [hdef] at hw
    cases target with
    | bigNat => simp [fLB, throw, throwThe, MonadExceptOf.throw] at hw
    | base tr =>
      cases tr with
      | «enum» ind =>
        cases hbe : cx.base.boolEnum? with
        | none => simp [hbe, fLB, throw, throwThe, MonadExceptOf.throw] at hw
        | some p =>
          simp only [hbe] at hw; split at hw
          · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            obtain ⟨v0, hm0, evC, _⟩ := evalExprN_match_lit_wild_inv ev0
            exact ⟨v0, hm0, evC⟩
          · simp [fLB, throw, throwThe, MonadExceptOf.throw] at hw
      | obj =>
        obtain ⟨_, _, _, hw⟩ := bBind_step_inv hw
        cases hbn : (Lower.Cx.mk cx.base.P).boolNames with
        | none => simp [hbn, fLB, throw, throwThe, MonadExceptOf.throw] at hw
        | some p =>
          simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          obtain ⟨v0, hm0, evC, _⟩ := evalExprN_match_lit_wild_inv ev0
          exact ⟨v0, hm0, evC⟩
      | _ => simp [fLB, throw, throwThe, MonadExceptOf.throw] at hw
  have hEvalBig1 : ∀ {op1 : Prim} {fNm : String} {a0 : Arg} {as1 : List Arg} {s1 : BState},
      (tArgBigE cx vm a0 .bigNat >>= fun xa =>
        pure (callE fNm [xa]) >>= fun r0 =>
        coerceBigE cx .bigNat target r0) s1 = .ok (res, st') →
      (∀ n1 vp hm1 w0 hm2, RepLimbs hm1 n1 vp →
        EvalFn world (qualifyName fNm) [vp] hm1 w0 hm2 →
        ∃ nOut, (a0.eval ρ = some (.lit (.nat n1)) →
          Fir.evalRhs P ρ (.prim op1 as1) = .ok (.lit (.nat nOut))) ∧
          RepLimbs hm2 nOut w0 ∧ Heap.Extends hm1 hm2) →
      (∀ v, Fir.evalRhs P ρ (.prim op1 as1) = .ok v → BCoerceTargetOk P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim op1 as1) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro op1 fNm a0 as1 s1 hp hkp hT1
    obtain ⟨xa, s2, hxa, hp⟩ := bBind_step_inv hp
    obtain ⟨r0, s3, hr0, hco⟩ := bBind_step_inv hp
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr0
    obtain ⟨rfl, rfl⟩ := hr0
    have hleCo := (coerceBigE_spec hco).1
    refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
      (Q := fun v => Fir.evalRhs P ρ (.prim op1 as1) = .ok v)
      (fun w0 hm evC => ?_) hT1
    simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
    obtain ⟨_, vp, hm1, _, evA, hcal⟩ := evalExprN_call1_inv evC
    obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl
      (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evA (fun _ _ => trivial)
    obtain ⟨n1, rfl, hp1⟩ := BTVR_bigNat_inv hb1
    obtain ⟨nOut, hRhs, hLimbs, ext2⟩ := hkp n1 vp hm1 w0 hm hp1 hcal.toEvalFn
    exact ⟨.lit (.nat nOut), hRhs haEv, .bigNat hLimbs, ext1.trans ext2⟩
  have hEvalBig2 : ∀ {op2 : Prim} {fNm : String} {a0 b0 : Arg} {s1 : BState},
      (tArgBigE cx vm a0 .bigNat >>= fun xa =>
        tArgBigE cx vm b0 .bigNat >>= fun xb =>
        pure (callE fNm [xa, xb]) >>= fun r0 =>
        coerceBigE cx .bigNat target r0) s1 = .ok (res, st') →
      (∀ n1 n2 va vb hm2 w0 hm, RepLimbs hm2 n1 va → RepLimbs hm2 n2 vb →
        EvalFn world (qualifyName fNm) [va, vb] hm2 w0 hm →
        ∃ nOut, (a0.eval ρ = some (.lit (.nat n1)) → b0.eval ρ = some (.lit (.nat n2)) →
          Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok (.lit (.nat nOut))) ∧
          RepLimbs hm nOut w0 ∧ Heap.Extends hm2 hm) →
      (∀ v, Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v → BCoerceTargetOk P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro op2 fNm a0 b0 s1 hp hkp hT2
    obtain ⟨xa, s2, hxa, hp⟩ := bBind_step_inv hp
    obtain ⟨xb, s3, hxb, hp⟩ := bBind_step_inv hp
    obtain ⟨r0, s4, hr0, hco⟩ := bBind_step_inv hp
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr0
    obtain ⟨rfl, rfl⟩ := hr0
    have hleCo := (coerceBigE_spec hco).1
    have hleXb := (tArgBigE_spec hxb).1
    refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
      (Q := fun v => Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v)
      (fun w0 hm evC => ?_) hT2
    simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
    obtain ⟨_, va, vb, hm1, hm2, _, evA, evB, hcal⟩ := evalExprN_call2_inv evC
    obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl
      ((hleXb.base.demand.trans hleCo.base.demand).trans hdem)
      ((hleXb.flags.trans hleCo.flags).trans hfl) henv evA (fun _ _ => trivial)
    obtain ⟨n1, rfl, hp1⟩ := BTVR_bigNat_inv hb1
    obtain ⟨v2, hbEv, hb2, ext2⟩ := eval_tArgBigE fc lw ps hbc hwf hxb hvmCore rfl
      (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) (henv.extend ext1) evB (fun _ _ => trivial)
    obtain ⟨n2, rfl, hp2'⟩ := BTVR_bigNat_inv hb2
    obtain ⟨nOut, hRhs, hLimbs, ext3⟩ := hkp n1 n2 va vb hm2 w0 hm (repLimbs_mono ext2 hp1) hp2' hcal.toEvalFn
    exact ⟨.lit (.nat nOut), hRhs haEv hbEv, .bigNat hLimbs, (ext1.trans ext2).trans ext3⟩
  have hEvalObj1 : ∀ {op2 : Prim} {fNm : String} {a0 b0 : Arg}
      {fK2O fO2K : BLowerM Unit} {fM : (BState → BState) → BLowerM Unit} {u : BState → BState},
      (fK2O >>= fun _ => fO2K >>= fun _ =>
        tArgBigE cx vm a0 (.base .obj) >>= fun xa =>
        tArgBigE cx vm b0 (.base .obj) >>= fun xb =>
        fM u >>= fun _ =>
        pure fNm >>= fun fnName =>
        coerceBigE cx (.base .obj) target (callE fnName [xa, xb])) st = .ok (res, st') →
      (∀ s, fK2O s = .ok ((), { s with
        needBigNat := true, needKlimbsToObj := true,
        base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
      (∀ s, fO2K s = .ok ((), { s with
        needBigNat := true, needObjToKlimbs := true,
        base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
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
      (∀ v, Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v → BCoerceTargetOk P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro op2 fNm a0 b0 fK2O fO2K fM u hp hK hO hS hu hcall hT2
    obtain ⟨_, s1, h1, hp⟩ := bBind_step_inv hp
    obtain ⟨_, s2, h2, hp⟩ := bBind_step_inv hp
    obtain ⟨xa, s3, hxa, hp⟩ := bBind_step_inv hp
    obtain ⟨xb, s4, hxb, hp⟩ := bBind_step_inv hp
    obtain ⟨_, s5, hm, hp⟩ := bBind_step_inv hp
    obtain ⟨fnNm, s6, hfn0, hco⟩ := bBind_step_inv hp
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
    have hneedK2O : ps.stFinal.needKlimbsToObj = true := hfl2.needKlimbsToObj rfl
    have hneedO2K : ps.stFinal.needObjToKlimbs = true := hfl2.needObjToKlimbs rfl
    have hneedBig : ps.stFinal.needBigNat = true := hfl2.needBigNat rfl
    refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
      (Q := fun v => Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v)
      (fun w0 hm evC => ?_) hT2
    simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
    obtain ⟨_, va, vb, hm1, hm2, _, evA, evB, hcal⟩ := evalExprN_call2_inv evC
    obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl hdem3 hfl3 henv evA (fun _ _ => trivial)
    obtain ⟨v2, hbEv, hb2, ext2⟩ := eval_tArgBigE fc lw ps hbc hwf hxb hvmCore rfl hdem4 hfl4 (henv.extend ext1) evB (fun _ _ => trivial)
    obtain ⟨n1, n2, nOut, rfl, rfl, hRhs, ext3, hbvr⟩ :=
      hcall s4 hneedK2O hneedO2K hneedBig hfl5 _ _ va vb hm2 w0 hm
        ((BTVR_obj_inv hb1).extend ext2) (BTVR_obj_inv hb2) hcal.toEvalFn
    exact ⟨.lit (.nat nOut), hRhs haEv hbEv, .obj hbvr, (ext1.trans ext2).trans ext3⟩
  have hEvalObj2 : ∀ {op2 : Prim} {fNm : String} {a0 b0 : Arg}
      {fK2O fO2K : BLowerM Unit}
      {fD : (Demand → Demand) → BLowerM Unit} {ud : Demand → Demand}
      {fM : (BState → BState) → BLowerM Unit} {u : BState → BState},
      (fK2O >>= fun _ => fO2K >>= fun _ =>
        tArgBigE cx vm a0 (.base .obj) >>= fun xa =>
        tArgBigE cx vm b0 (.base .obj) >>= fun xb =>
        fD ud >>= fun _ =>
        fM u >>= fun _ =>
        pure fNm >>= fun fnName =>
        coerceBigE cx (.base .obj) target (callE fnName [xa, xb])) st = .ok (res, st') →
      (∀ s, fK2O s = .ok ((), { s with
        needBigNat := true, needKlimbsToObj := true,
        base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
      (∀ s, fO2K s = .ok ((), { s with
        needBigNat := true, needObjToKlimbs := true,
        base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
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
      (∀ v, Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v → BCoerceTargetOk P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro op2 fNm a0 b0 fK2O fO2K fD ud fM u hp hK hO hD hud hS hu hcall hT2
    obtain ⟨_, s1, h1, hp⟩ := bBind_step_inv hp
    obtain ⟨_, s2, h2, hp⟩ := bBind_step_inv hp
    obtain ⟨xa, s3, hxa, hp⟩ := bBind_step_inv hp
    obtain ⟨xb, s4, hxb, hp⟩ := bBind_step_inv hp
    obtain ⟨_, s5, hmD, hp⟩ := bBind_step_inv hp
    obtain ⟨_, s6, hmS, hp⟩ := bBind_step_inv hp
    obtain ⟨fnNm, s7, hfn0, hco⟩ := bBind_step_inv hp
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
    have hfl6 : BFlagsLe (u { s4 with base := { s4.base with demand := ud s4.base.demand } }) ps.stFinal :=
      hleCo.flags.trans hfl
    have hfl5 : BFlagsLe { s4 with base := { s4.base with demand := ud s4.base.demand } } ps.stFinal :=
      hleM.flags.trans hfl6
    have hfl4 : BFlagsLe s4 ps.stFinal := (BFlagsLe.withBase s4 _).trans hfl5
    have hfl3 : BFlagsLe s3 ps.stFinal := hleXb.flags.trans hfl4
    have hfl2 : BFlagsLe _ ps.stFinal := hleXa.flags.trans hfl3
    have hdem5 : DemandLe (ud s4.base.demand) lp.demand :=
      (hleM.base.demand.trans hleCo.base.demand).trans hdem
    have hdem4 : DemandLe s4.base.demand lp.demand := (hud s4.base.demand).trans hdem5
    have hdem3 : DemandLe s3.base.demand lp.demand := hleXb.base.demand.trans hdem4
    have hneedK2O : ps.stFinal.needKlimbsToObj = true := hfl2.needKlimbsToObj rfl
    have hneedO2K : ps.stFinal.needObjToKlimbs = true := hfl2.needObjToKlimbs rfl
    have hneedBig : ps.stFinal.needBigNat = true := hfl2.needBigNat rfl
    have hneNone : lp.tier ≠ .none := by rw [ps.tier_eq_u64_of_needU64 (Or.inr hneedBig)]; simp
    refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
      (Q := fun v => Fir.evalRhs P ρ (.prim op2 [a0, b0]) = .ok v)
      (fun w0 hm evC => ?_) hT2
    simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
    obtain ⟨_, va, vb, hm1, hm2, _, evA, evB, hcal⟩ := evalExprN_call2_inv evC
    obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl hdem3 hfl3 henv evA (fun _ _ => trivial)
    obtain ⟨v2, hbEv, hb2, ext2⟩ := eval_tArgBigE fc lw ps hbc hwf hxb hvmCore rfl hdem4 hfl4 (henv.extend ext1) evB (fun _ _ => trivial)
    obtain ⟨n1, n2, nOut, rfl, rfl, hRhs, ext3, hbvr⟩ :=
      hcall s4 hneedK2O hneedO2K hneedBig hneNone hdem5 hfl6 _ _ va vb hm2 w0 hm
        ((BTVR_obj_inv hb1).extend ext2) (BTVR_obj_inv hb2) hcal.toEvalFn
    exact ⟨.lit (.nat nOut), hRhs haEv hbEv, .obj hbvr, (ext1.trans ext2).trans ext3⟩
  have hEvalCmpBig : ∀ {opC : Prim} {fNm : String} {a0 b0 : Arg} {s1 : BState}
      {fW : BigCx → Lower.Expr → BigRep → BLowerM Lower.Expr}
      (cmp : Nat → Nat → Bool),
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
      (∀ v, Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v → BCoerceTargetOk P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro opC fNm a0 b0 s1 fW cmp hp hWdef hkp hRhs hTC
    obtain ⟨xa, s2, hxa, hp⟩ := bBind_step_inv hp
    obtain ⟨xb, s3, hxb, hwrap⟩ := bBind_step_inv hp
    have hleW := (wrapBigBool_ok_inv hwrap (fun ce' tgt s => hWdef cx ce' tgt s)).1
    have hleXb := (tArgBigE_spec hxb).1
    have hdem3 : DemandLe s3.base.demand lp.demand := hleW.base.demand.trans hdem
    have hdem2 : DemandLe s2.base.demand lp.demand := hleXb.base.demand.trans hdem3
    have hfl3 : BFlagsLe s3 ps.stFinal := hleW.flags.trans hfl
    have hfl2 : BFlagsLe s2 ps.stFinal := hleXb.flags.trans hfl3
    obtain ⟨_, _, evScrut⟩ := hWrapBigScrut hwrap hWdef ev
    simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evScrut
    obtain ⟨_, _, _, _, _, _, evA0, evB0, _⟩ := evalExprN_call2_inv evScrut
    obtain ⟨v1, haEv, hb10, ext10⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl hdem2 hfl2 henv evA0 (fun _ _ => trivial)
    obtain ⟨n1, rfl, _⟩ := BTVR_bigNat_inv hb10
    obtain ⟨v2, hbEv, hb20, _⟩ := eval_tArgBigE fc lw ps hbc hwf hxb hvmCore rfl hdem3 hfl3 (henv.extend ext10) evB0 (fun _ _ => trivial)
    obtain ⟨n2, rfl, _⟩ := BTVR_bigNat_inv hb20
    have hcond : ∀ vc hm, EvalExprN world dDepth [] locals (qualifyExprF F (callE fNm [xa, xb])) h vc hm →
        vc = .field (if cmp n1 n2 then (1 : F) else 0) ∧ Heap.Extends h hm := by
      intro vc hm evC
      simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, va, vb, _, hm2, _, evA, evB, hcal⟩ := evalExprN_call2_inv evC
      obtain ⟨v1', haEv', hb1, ext1⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl hdem2 hfl2 henv evA (fun _ _ => trivial)
      obtain ⟨n1', rfl, hp1⟩ := BTVR_bigNat_inv hb1
      obtain ⟨v2', hbEv', hb2, ext2⟩ := eval_tArgBigE fc lw ps hbc hwf hxb hvmCore rfl hdem3 hfl3 (henv.extend ext1) evB (fun _ _ => trivial)
      obtain ⟨n2', rfl, hp2'⟩ := BTVR_bigNat_inv hb2
      have h1eq : n1' = n1 := by rw [haEv] at haEv'; cases haEv'; rfl
      have h2eq : n2' = n2 := by rw [hbEv] at hbEv'; cases hbEv'; rfl
      subst n1'; subst n2'
      obtain ⟨ext3, hvc⟩ := hkp n1 n2 va vb hm2 vc hm (repLimbs_mono ext2 hp1) hp2' hcal.toEvalFn
      exact ⟨hvc, (ext1.trans ext2).trans ext3⟩
    rw [hWdef] at hwrap
    obtain ⟨v, hbv, hb, ext⟩ := eval_wrapBigBool_poly hkeys hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev hcond
      (fun v hv => hTC v (hRhs n1 n2 v haEv hbEv hv))
    exact ⟨v, hRhs n1 n2 v haEv hbEv hbv, hb, ext⟩
  have hEvalCmpObj1 : ∀ {opC : Prim} {fNm : String} {a0 b0 : Arg}
      {fO2K : BLowerM Unit} {fM : (BState → BState) → BLowerM Unit} {u : BState → BState}
      {fW : BigCx → Lower.Expr → BigRep → BLowerM Lower.Expr}
      (cmp : Nat → Nat → Bool),
      (fO2K >>= fun _ =>
        tArgBigE cx vm a0 (.base .obj) >>= fun xa =>
        tArgBigE cx vm b0 (.base .obj) >>= fun xb =>
        fM u >>= fun _ =>
        pure fNm >>= fun fnName =>
        fW cx (callE fnName [xa, xb]) target) st = .ok (res, st') →
      (∀ s, fO2K s = .ok ((), { s with
        needBigNat := true, needObjToKlimbs := true,
        base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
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
      (∀ (s3 : BState), ps.stFinal.needObjToKlimbs = true → ps.stFinal.needBigNat = true →
        BFlagsLe (u s3) ps.stFinal →
        ∀ v1 v2 va vb hm2 vc hm,
          BVR P objQName bytesQName hm2 v1 va → BVR P objQName bytesQName hm2 v2 vb →
          EvalFn world (qualifyName fNm) [va, vb] hm2 vc hm →
          ∃ n1 n2, v1 = .lit (.nat n1) ∧ v2 = .lit (.nat n2) ∧
            Heap.Extends hm2 hm ∧ vc = .field (if cmp n1 n2 then (1 : F) else 0)) →
      (∀ n1 n2 v, a0.eval ρ = some (.lit (.nat n1)) → b0.eval ρ = some (.lit (.nat n2)) →
        Fir.boolVal P (cmp n1 n2) = some v → Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v) →
      (∀ v, Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v → BCoerceTargetOk P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro opC fNm a0 b0 fO2K fM u fW cmp hp hO hS hu hWdef hcall hRhs hTC
    obtain ⟨_, s1, h1, hp⟩ := bBind_step_inv hp
    obtain ⟨xa, s2, hxa, hp⟩ := bBind_step_inv hp
    obtain ⟨xb, s3, hxb, hp⟩ := bBind_step_inv hp
    obtain ⟨_, s4, hm, hp⟩ := bBind_step_inv hp
    obtain ⟨fnNm, s5, hfn0, hwrap⟩ := bBind_step_inv hp
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfn0
    obtain ⟨rfl, rfl⟩ := hfn0
    rw [hO] at h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
    rw [hS] at hm; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hm)
    have hleW := (wrapBigBool_ok_inv hwrap (fun ce' tgt s => hWdef cx ce' tgt s)).1
    have hleXa := (tArgBigE_spec hxa).1
    have hleXb := (tArgBigE_spec hxb).1
    have hleM := hu s3
    have hfl4 : BFlagsLe (u s3) ps.stFinal := hleW.flags.trans hfl
    have hfl3 : BFlagsLe s3 ps.stFinal := hleM.flags.trans hfl4
    have hfl2 : BFlagsLe s2 ps.stFinal := hleXb.flags.trans hfl3
    have hfl1 : BFlagsLe _ ps.stFinal := hleXa.flags.trans hfl2
    have hdem3 : DemandLe s3.base.demand lp.demand := (hleM.base.demand.trans hleW.base.demand).trans hdem
    have hdem2 : DemandLe s2.base.demand lp.demand := hleXb.base.demand.trans hdem3
    have hneedO2K : ps.stFinal.needObjToKlimbs = true := hfl1.needObjToKlimbs rfl
    have hneedBig : ps.stFinal.needBigNat = true := hfl1.needBigNat rfl
    obtain ⟨_, _, evScrut⟩ := hWrapBigScrut hwrap hWdef ev
    simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evScrut
    obtain ⟨_, va0, vb0, _, hm20, _, evA0, evB0, hcal0⟩ := evalExprN_call2_inv evScrut
    obtain ⟨v1, haEv, hb10, ext10⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl hdem2 hfl2 henv evA0 (fun _ _ => trivial)
    obtain ⟨v2, hbEv, hb20, ext20⟩ := eval_tArgBigE fc lw ps hbc hwf hxb hvmCore rfl hdem3 hfl3 (henv.extend ext10) evB0 (fun _ _ => trivial)
    obtain ⟨n1, n2, rfl, rfl, _, _⟩ := hcall s3 hneedO2K hneedBig hfl4 _ _ va0 vb0 hm20 _ _
      ((BTVR_obj_inv hb10).extend ext20) (BTVR_obj_inv hb20) hcal0.toEvalFn
    have hcond : ∀ vc hm, EvalExprN world dDepth [] locals (qualifyExprF F (callE fNm [xa, xb])) h vc hm →
        vc = .field (if cmp n1 n2 then (1 : F) else 0) ∧ Heap.Extends h hm := by
      intro vc hm evC
      simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, va, vb, _, hm2, _, evA, evB, hcal⟩ := evalExprN_call2_inv evC
      obtain ⟨v1', haEv', hb1, ext1⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl hdem2 hfl2 henv evA (fun _ _ => trivial)
      obtain ⟨v2', hbEv', hb2, ext2⟩ := eval_tArgBigE fc lw ps hbc hwf hxb hvmCore rfl hdem3 hfl3 (henv.extend ext1) evB (fun _ _ => trivial)
      have hv1Eq : v1' = .lit (.nat n1) := by rw [haEv] at haEv'; exact Option.some.inj haEv'.symm
      have hv2Eq : v2' = .lit (.nat n2) := by rw [hbEv] at hbEv'; exact Option.some.inj hbEv'.symm
      subst hv1Eq; subst hv2Eq
      obtain ⟨n1', n2', he1, he2, ext3, hvc⟩ := hcall s3 hneedO2K hneedBig hfl4 _ _ va vb hm2 vc hm
        ((BTVR_obj_inv hb1).extend ext2) (BTVR_obj_inv hb2) hcal.toEvalFn
      cases he1; cases he2
      exact ⟨hvc, (ext1.trans ext2).trans ext3⟩
    rw [hWdef] at hwrap
    obtain ⟨v, hbv, hb, ext⟩ := eval_wrapBigBool_poly hkeys hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev hcond
      (fun v hv => hTC v (hRhs n1 n2 v haEv hbEv hv))
    exact ⟨v, hRhs n1 n2 v haEv hbEv hbv, hb, ext⟩
  have hEvalCmpObj2 : ∀ {opC : Prim} {fNm : String} {a0 b0 : Arg}
      {fO2K : BLowerM Unit}
      {fD : (Demand → Demand) → BLowerM Unit} {ud : Demand → Demand}
      {fM : (BState → BState) → BLowerM Unit} {u : BState → BState}
      {fW : BigCx → Lower.Expr → BigRep → BLowerM Lower.Expr}
      (cmp : Nat → Nat → Bool),
      (fO2K >>= fun _ =>
        tArgBigE cx vm a0 (.base .obj) >>= fun xa =>
        tArgBigE cx vm b0 (.base .obj) >>= fun xb =>
        fD ud >>= fun _ =>
        fM u >>= fun _ =>
        pure fNm >>= fun fnName =>
        fW cx (callE fnName [xa, xb]) target) st = .ok (res, st') →
      (∀ s, fO2K s = .ok ((), { s with
        needBigNat := true, needObjToKlimbs := true,
        base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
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
      (∀ (s3 : BState), ps.stFinal.needObjToKlimbs = true → ps.stFinal.needBigNat = true →
        lp.tier ≠ .none → DemandLe (ud s3.base.demand) lp.demand →
        BFlagsLe (u { s3 with base := { s3.base with demand := ud s3.base.demand } }) ps.stFinal →
        ∀ v1 v2 va vb hm2 vc hm,
          BVR P objQName bytesQName hm2 v1 va → BVR P objQName bytesQName hm2 v2 vb →
          EvalFn world (qualifyName fNm) [va, vb] hm2 vc hm →
          ∃ n1 n2, v1 = .lit (.nat n1) ∧ v2 = .lit (.nat n2) ∧
            Heap.Extends hm2 hm ∧ vc = .field (if cmp n1 n2 then (1 : F) else 0)) →
      (∀ n1 n2 v, a0.eval ρ = some (.lit (.nat n1)) → b0.eval ρ = some (.lit (.nat n2)) →
        Fir.boolVal P (cmp n1 n2) = some v → Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v) →
      (∀ v, Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v → BCoerceTargetOk P cert feat target v) →
      ∃ v, Fir.evalRhs P ρ (.prim opC [a0, b0]) = .ok v ∧
        BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
    intro opC fNm a0 b0 fO2K fD ud fM u fW cmp hp hO hD hud hS hu hWdef hcall hRhs hTC
    obtain ⟨_, s1, h1, hp⟩ := bBind_step_inv hp
    obtain ⟨xa, s2, hxa, hp⟩ := bBind_step_inv hp
    obtain ⟨xb, s3, hxb, hp⟩ := bBind_step_inv hp
    obtain ⟨_, s4, hmD, hp⟩ := bBind_step_inv hp
    obtain ⟨_, s5, hmS, hp⟩ := bBind_step_inv hp
    obtain ⟨fnNm, s6, hfn0, hwrap⟩ := bBind_step_inv hp
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfn0
    obtain ⟨rfl, rfl⟩ := hfn0
    rw [hO] at h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
    rw [hD] at hmD; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hmD)
    rw [hS] at hmS; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hmS)
    have hleW := (wrapBigBool_ok_inv hwrap (fun ce' tgt s => hWdef cx ce' tgt s)).1
    have hleXa := (tArgBigE_spec hxa).1
    have hleXb := (tArgBigE_spec hxb).1
    have hleM := hu { s3 with base := { s3.base with demand := ud s3.base.demand } }
    have hfl5 : BFlagsLe (u { s3 with base := { s3.base with demand := ud s3.base.demand } }) ps.stFinal :=
      hleW.flags.trans hfl
    have hfl4 : BFlagsLe { s3 with base := { s3.base with demand := ud s3.base.demand } } ps.stFinal :=
      hleM.flags.trans hfl5
    have hfl3 : BFlagsLe s3 ps.stFinal := (BFlagsLe.withBase s3 _).trans hfl4
    have hfl2 : BFlagsLe s2 ps.stFinal := hleXb.flags.trans hfl3
    have hfl1 : BFlagsLe _ ps.stFinal := hleXa.flags.trans hfl2
    have hdem4 : DemandLe (ud s3.base.demand) lp.demand :=
      (hleM.base.demand.trans hleW.base.demand).trans hdem
    have hdem3 : DemandLe s3.base.demand lp.demand := (hud s3.base.demand).trans hdem4
    have hdem2 : DemandLe s2.base.demand lp.demand := hleXb.base.demand.trans hdem3
    have hneedO2K : ps.stFinal.needObjToKlimbs = true := hfl1.needObjToKlimbs rfl
    have hneedBig : ps.stFinal.needBigNat = true := hfl1.needBigNat rfl
    have hneNone : lp.tier ≠ .none := by rw [ps.tier_eq_u64_of_needU64 (Or.inr hneedBig)]; simp
    obtain ⟨_, _, evScrut⟩ := hWrapBigScrut hwrap hWdef ev
    simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evScrut
    obtain ⟨_, va0, vb0, _, hm20, _, evA0, evB0, hcal0⟩ := evalExprN_call2_inv evScrut
    obtain ⟨v1, haEv, hb10, ext10⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl hdem2 hfl2 henv evA0 (fun _ _ => trivial)
    obtain ⟨v2, hbEv, hb20, ext20⟩ := eval_tArgBigE fc lw ps hbc hwf hxb hvmCore rfl hdem3 hfl3 (henv.extend ext10) evB0 (fun _ _ => trivial)
    obtain ⟨n1, n2, rfl, rfl, _, _⟩ := hcall s3 hneedO2K hneedBig hneNone hdem4 hfl5 _ _ va0 vb0 hm20 _ _
      ((BTVR_obj_inv hb10).extend ext20) (BTVR_obj_inv hb20) hcal0.toEvalFn
    have hcond : ∀ vc hm, EvalExprN world dDepth [] locals (qualifyExprF F (callE fNm [xa, xb])) h vc hm →
        vc = .field (if cmp n1 n2 then (1 : F) else 0) ∧ Heap.Extends h hm := by
      intro vc hm evC
      simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
      obtain ⟨_, va, vb, _, hm2, _, evA, evB, hcal⟩ := evalExprN_call2_inv evC
      obtain ⟨v1', haEv', hb1, ext1⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl hdem2 hfl2 henv evA (fun _ _ => trivial)
      obtain ⟨v2', hbEv', hb2, ext2⟩ := eval_tArgBigE fc lw ps hbc hwf hxb hvmCore rfl hdem3 hfl3 (henv.extend ext1) evB (fun _ _ => trivial)
      have hv1Eq : v1' = .lit (.nat n1) := by rw [haEv] at haEv'; exact Option.some.inj haEv'.symm
      have hv2Eq : v2' = .lit (.nat n2) := by rw [hbEv] at hbEv'; exact Option.some.inj hbEv'.symm
      subst hv1Eq; subst hv2Eq
      obtain ⟨n1', n2', he1, he2, ext3, hvc⟩ := hcall s3 hneedO2K hneedBig hneNone hdem4 hfl5 _ _ va vb hm2 vc hm
        ((BTVR_obj_inv hb1).extend ext2) (BTVR_obj_inv hb2) hcal.toEvalFn
      cases he1; cases he2
      exact ⟨hvc, (ext1.trans ext2).trans ext3⟩
    rw [hWdef] at hwrap
    obtain ⟨v, hbv, hb, ext⟩ := eval_wrapBigBool_poly hkeys hwrap (fun _ _ => rfl) (fun _ _ => rfl) ev hcond
      (fun v hv => hTC v (hRhs n1 n2 v haEv hbEv hv))
    exact ⟨v, hRhs n1 n2 v haEv hbEv hbv, hb, ext⟩
  cases op with
  | arr _ => simp [bigAllowedPrim] at hallow
  | natPred =>
    unfold tPrimBigE at hprim
    dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        obtain ⟨xa, s2, hxa, hco⟩ := bBind_step_inv hprim
        have hleCo := (coerceBigE_spec hco).1
        refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
          (Q := fun v => Fir.evalRhs P ρ (.prim .natPred [a]) = .ok v)
          (fun w0 hm evDec => ?_) hTarget
        have hq : qualifyName "KernelPrim::klimbs_dec" = "KernelPrim::klimbs_dec" := rfl
        simp only [callE, qualifyExprF, qualifyExpr, hq, Option.map_some, Aiur.Generic.Expr.map, List.map] at evDec
        obtain ⟨_, vp, hm1, _, evXa, hcal⟩ := evalExprN_call1_inv evDec
        obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl
          (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evXa (fun _ _ => trivial)
        obtain ⟨n1, rfl, hp1⟩ := BTVR_bigNat_inv hb1
        obtain ⟨ext2, hres⟩ := kp.nat_pred n1 vp hm1 _ _ hp1 hcal.toEvalFn
        exact ⟨.lit (.nat (n1 - 1)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, Fir.primResult, Fir.natArgs],
          .bigNat hres.toRepLimbs, ext1.trans ext2⟩
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · obtain ⟨_, s1, hm1, hprim⟩ := bBind_step_inv hprim
          obtain ⟨_, s2, hm2, hprim⟩ := bBind_step_inv hprim
          obtain ⟨xa, s3, hxa, hco⟩ := bBind_step_inv hprim
          have hleCo := (coerceBigE_spec hco).1
          have hleXa := (tArgBigE_spec hxa).1
          have hs1K2O : s1.needKlimbsToObj = true := hMarkK2OEq (s0 := st) hm1 (fun _ => rfl)
          have hs2Eq := hMarkStEq hm2 (fun _ _ => rfl)
          have hneedK2O : ps.stFinal.needKlimbsToObj = true :=
            hfl.needKlimbsToObj (hleCo.flags.needKlimbsToObj (hleXa.flags.needKlimbsToObj (by
              rw [hs2Eq]; exact hs1K2O)))
          have hneedPred : ps.stFinal.needObjNatPred = true :=
            hfl.needObjNatPred (hleCo.flags.needObjNatPred (hleXa.flags.needObjNatPred (by rw [hs2Eq])))
          refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
            (Q := fun v => Fir.evalRhs P ρ (.prim .natPred [a]) = .ok v)
            (fun w0 hm evP => ?_) hTarget
          have hq : qualifyName "obj_nat_pred" = qualified "obj_nat_pred" := rfl
          simp only [callE, qualifyExprF, qualifyExpr, hq, Option.map_some, Aiur.Generic.Expr.map, List.map] at evP
          obtain ⟨_, vo, hm1, _, evXa, hcal⟩ := evalExprN_call1_inv evP
          obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl
            (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evXa (fun _ _ => trivial)
          obtain ⟨n1, rfl, ext2, hbvr⟩ := eval_objNatPred fc kp
            (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O)) (ps.hasKlimbsToObj lw (Or.inl hneedK2O))
            (ps.hasObjNatPred lw hneedPred) (BTVR_obj_inv hb1) hcal.toEvalFn
          exact ⟨.lit (.nat (n1 - 1)), by simp [Fir.evalRhs, Fir.evalArgs, haEv, Fir.primResult, Fir.natArgs],
            .obj hbvr, ext1.trans ext2⟩
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          have hnb : (BigRep.base tr == .bigNat || as.any (isBigArgPub vm) || as.any (isW64ArgPub vm)) = false :=
            Bool.eq_false_iff.mpr hNotBig
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBigFromAny hnb)
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natAdd =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        have hKpAdd : ∀ {a0 b0 : Arg} n1 n2 va vb hm2 w0 hm,
            RepLimbs hm2 n1 va → RepLimbs hm2 n2 vb →
            EvalFn world (qualifyName "KernelPrim::klimbs_add") [va, vb] hm2 w0 hm →
            ∃ nOut, (a0.eval ρ = some (.lit (.nat n1)) → b0.eval ρ = some (.lit (.nat n2)) →
              Fir.evalRhs P ρ (.prim .natAdd [a0, b0]) = .ok (.lit (.nat nOut))) ∧
              RepLimbs hm nOut w0 ∧ Heap.Extends hm2 hm := fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
          let ⟨ext3, hr⟩ := kp.nat_add n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
          ⟨n1 + n2, fun ha hb => evalRhs_natAdd ha hb, hr, ext3⟩
        have hKpSuccR : ∀ {a0 : Arg} n1 vp hm1 w0 hm2, RepLimbs hm1 n1 vp →
            EvalFn world (qualifyName "KernelPrim::klimbs_succ") [vp] hm1 w0 hm2 →
            ∃ nOut, (a0.eval ρ = some (.lit (.nat n1)) →
              Fir.evalRhs P ρ (.prim .natAdd [a0, .lit (.nat 1)]) = .ok (.lit (.nat nOut))) ∧
              RepLimbs hm2 nOut w0 ∧ Heap.Extends hm1 hm2 := fun n1 vp hm1 w0 hm2 hp1 hcal =>
          let ⟨ext2, hr⟩ := kp.nat_succ n1 vp hm1 w0 hm2 hp1 hcal
          ⟨n1 + 1, fun ha => evalRhs_natAdd ha (b := .lit (.nat 1)) rfl, hr, ext2⟩
        have hKpSuccL : ∀ {b0 : Arg} n2 vp hm1 w0 hm2, RepLimbs hm1 n2 vp →
            EvalFn world (qualifyName "KernelPrim::klimbs_succ") [vp] hm1 w0 hm2 →
            ∃ nOut, (b0.eval ρ = some (.lit (.nat n2)) →
              Fir.evalRhs P ρ (.prim .natAdd [.lit (.nat 1), b0]) = .ok (.lit (.nat nOut))) ∧
              RepLimbs hm2 nOut w0 ∧ Heap.Extends hm1 hm2 := fun n2 vp hm1 w0 hm2 hp2 hcal =>
          let ⟨ext2, hr⟩ := kp.nat_succ n2 vp hm1 w0 hm2 hp2 hcal
          ⟨1 + n2, fun hb => evalRhs_natAdd (a := .lit (.nat 1)) rfl hb, by rw [Nat.add_comm]; exact hr, ext2⟩
        cases b with
        | var _ | erased =>
          cases a with
          | var _ | erased => exact hEvalBig2 hprim hKpAdd hTarget
          | lit la => cases la with
            | str _ => exact hEvalBig2 hprim hKpAdd hTarget
            | nat na => cases na with
              | zero => exact hEvalBig2 hprim hKpAdd hTarget
              | succ ma => cases ma with
                | zero => exact hEvalBig1 hprim hKpSuccL hTarget
                | succ _ => exact hEvalBig2 hprim hKpAdd hTarget
        | lit lb => cases lb with
          | str _ =>
            cases a with
            | var _ | erased => exact hEvalBig2 hprim hKpAdd hTarget
            | lit la => cases la with
              | str _ => exact hEvalBig2 hprim hKpAdd hTarget
              | nat na => cases na with
                | zero => exact hEvalBig2 hprim hKpAdd hTarget
                | succ ma => cases ma with
                  | zero => exact hEvalBig1 hprim hKpSuccL hTarget
                  | succ _ => exact hEvalBig2 hprim hKpAdd hTarget
          | nat nb => cases nb with
            | zero =>
              cases a with
              | var _ | erased => exact hEvalBig2 hprim hKpAdd hTarget
              | lit la => cases la with
                | str _ => exact hEvalBig2 hprim hKpAdd hTarget
                | nat na => cases na with
                  | zero => exact hEvalBig2 hprim hKpAdd hTarget
                  | succ ma => cases ma with
                    | zero => exact hEvalBig1 hprim hKpSuccL hTarget
                    | succ _ => exact hEvalBig2 hprim hKpAdd hTarget
            | succ mb => cases mb with
              | zero => exact hEvalBig1 hprim hKpSuccR hTarget
              | succ _ =>
                cases a with
                | var _ | erased => exact hEvalBig2 hprim hKpAdd hTarget
                | lit la => cases la with
                  | str _ => exact hEvalBig2 hprim hKpAdd hTarget
                  | nat na => cases na with
                    | zero => exact hEvalBig2 hprim hKpAdd hTarget
                    | succ ma => cases ma with
                      | zero => exact hEvalBig1 hprim hKpSuccL hTarget
                      | succ _ => exact hEvalBig2 hprim hKpAdd hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact hEvalObj1 hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hneedK2O hneedO2K _ hfl5 _ _ _ _ _ _ _ hvr1 hvr2 hcal => by
              have hndA : ps.stFinal.needObjNatAdd = true := hfl5.needObjNatAdd rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatAdd fc kp
                (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O)) (ps.hasKlimbsToObj lw (Or.inl hneedK2O))
                (ps.hasObjToKlimbs lw (Or.inl hneedO2K)) (ps.hasObjAddNN lw hndA) (ps.hasObjNatAdd lw hndA)
                hvr1 hvr2 hcal
              exact ⟨n1, n2, n1 + n2, rfl, rfl, fun ha hb => evalRhs_natAdd ha hb, ext3, hbvr⟩)
            hTarget
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig4 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natSub =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        have hKpSub : ∀ {a0 b0 : Arg} n1 n2 va vb hm2 w0 hm,
            RepLimbs hm2 n1 va → RepLimbs hm2 n2 vb →
            EvalFn world (qualifyName "KernelPrim::klimbs_sub") [va, vb] hm2 w0 hm →
            ∃ nOut, (a0.eval ρ = some (.lit (.nat n1)) → b0.eval ρ = some (.lit (.nat n2)) →
              Fir.evalRhs P ρ (.prim .natSub [a0, b0]) = .ok (.lit (.nat nOut))) ∧
              RepLimbs hm nOut w0 ∧ Heap.Extends hm2 hm := fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
          let ⟨ext3, hr⟩ := kp.nat_sub n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
          ⟨n1 - n2, fun ha hb => evalRhs_natSub ha hb, hr.toRepLimbs, ext3⟩
        have hKpDec : ∀ {a0 : Arg} n1 vp hm1 w0 hm2, RepLimbs hm1 n1 vp →
            EvalFn world (qualifyName "KernelPrim::klimbs_dec") [vp] hm1 w0 hm2 →
            ∃ nOut, (a0.eval ρ = some (.lit (.nat n1)) →
              Fir.evalRhs P ρ (.prim .natSub [a0, .lit (.nat 1)]) = .ok (.lit (.nat nOut))) ∧
              RepLimbs hm2 nOut w0 ∧ Heap.Extends hm1 hm2 := fun n1 vp hm1 w0 hm2 hp1 hcal =>
          let ⟨ext2, hr⟩ := kp.nat_pred n1 vp hm1 w0 hm2 hp1 hcal
          ⟨n1 - 1, fun ha => evalRhs_natSub ha (b := .lit (.nat 1)) rfl, hr.toRepLimbs, ext2⟩
        cases b with
        | var _ | erased => exact hEvalBig2 hprim hKpSub hTarget
        | lit lb => cases lb with
          | str _ => exact hEvalBig2 hprim hKpSub hTarget
          | nat nb => cases nb with
            | zero => exact hEvalBig2 hprim hKpSub hTarget
            | succ mb => cases mb with
              | zero => exact hEvalBig1 hprim hKpDec hTarget
              | succ _ => exact hEvalBig2 hprim hKpSub hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · have hObjSub : ∀ {b0 : Arg} {fK2O fO2K : BLowerM Unit}
              {fD : (Demand → Demand) → BLowerM Unit} {fM : (BState → BState) → BLowerM Unit},
              (fK2O >>= fun _ => fO2K >>= fun _ =>
                tArgBigE cx vm a (.base .obj) >>= fun xa =>
                tArgBigE cx vm b0 (.base .obj) >>= fun xb =>
                fD (fun d => { d with needSubBorrow56 := true }) >>= fun _ =>
                fM (fun s => { s with needObjNatSub := true }) >>= fun _ =>
                pure "obj_nat_sub" >>= fun fnName =>
                coerceBigE cx (.base .obj) target (callE fnName [xa, xb])) st = .ok (res, st') →
              (∀ s, fK2O s = .ok ((), { s with
                needBigNat := true, needKlimbsToObj := true,
                base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
              (∀ s, fO2K s = .ok ((), { s with
                needBigNat := true, needObjToKlimbs := true,
                base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
              (∀ u' s, fD u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
              (∀ u' s, fM u' s = .ok ((), u' s)) →
              (∀ v, Fir.evalRhs P ρ (.prim .natSub [a, b0]) = .ok v → BCoerceTargetOk P cert feat target v) →
              ∃ v, Fir.evalRhs P ρ (.prim .natSub [a, b0]) = .ok v ∧
                BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := fun hp hK hO hD hS hT =>
            hEvalObj2 hp hK hO hD (fun _ => by constructor <;> first | exact id | (intro _; rfl)) hS
              (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
              (fun _ hneedK2O hneedO2K _ hneNone hdem5 hfl6 _ _ _ _ _ _ _ hvr1 hvr2 hcal => by
                have hndSub56 : lp.demand.needSubBorrow56 = true := hdem5.needSubBorrow56 rfl
                have hndSub : ps.stFinal.needObjNatSub = true := hfl6.needObjNatSub rfl
                obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatSub fc (lw.byteCheck hneNone) kp
                  (ps.hasSubBorrow56 lw hndSub56) (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O))
                  (ps.hasKlimbsToObj lw (Or.inl hneedK2O)) (ps.hasObjToKlimbs lw (Or.inl hneedO2K))
                  (ps.hasObjNatSub lw hndSub) hvr1 hvr2 hcal
                exact ⟨n1, n2, n1 - n2, rfl, rfl, fun ha hb => evalRhs_natSub ha hb, ext3, hbvr⟩)
              hT
          cases b with
          | var _ | erased => exact hObjSub hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hTarget
          | lit lb => cases lb with
            | str _ => exact hObjSub hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hTarget
            | nat nb => cases nb with
              | zero => exact hObjSub hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hTarget
              | succ mb => cases mb with
                | zero =>
                  obtain ⟨_, s1, hm1, hprim⟩ := bBind_step_inv hprim
                  obtain ⟨_, s2, hm2, hprim⟩ := bBind_step_inv hprim
                  obtain ⟨xa, s3, hxa, hco⟩ := bBind_step_inv hprim
                  have hleCo := (coerceBigE_spec hco).1
                  have hleXa := (tArgBigE_spec hxa).1
                  have hs1K2O : s1.needKlimbsToObj = true := hMarkK2OEq (s0 := st) hm1 (fun _ => rfl)
                  have hs2Eq := hMarkStEq hm2 (fun _ _ => rfl)
                  have hneedK2O : ps.stFinal.needKlimbsToObj = true :=
                    hfl.needKlimbsToObj (hleCo.flags.needKlimbsToObj (hleXa.flags.needKlimbsToObj (by rw [hs2Eq]; exact hs1K2O)))
                  have hneedPred : ps.stFinal.needObjNatPred = true :=
                    hfl.needObjNatPred (hleCo.flags.needObjNatPred (hleXa.flags.needObjNatPred (by rw [hs2Eq])))
                  refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
                    (Q := fun v => Fir.evalRhs P ρ (.prim .natSub [a, .lit (.nat 1)]) = .ok v)
                    (fun w0 hm evP => ?_) hTarget
                  have hq : qualifyName "obj_nat_pred" = qualified "obj_nat_pred" := rfl
                  simp only [callE, qualifyExprF, qualifyExpr, hq, Option.map_some, Aiur.Generic.Expr.map, List.map] at evP
                  obtain ⟨_, vo, hm1, _, evXa, hcal⟩ := evalExprN_call1_inv evP
                  obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl
                    (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evXa (fun _ _ => trivial)
                  obtain ⟨n1, rfl, ext2, hbvr⟩ := eval_objNatPred fc kp
                    (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O)) (ps.hasKlimbsToObj lw (Or.inl hneedK2O))
                    (ps.hasObjNatPred lw hneedPred) (BTVR_obj_inv hb1) hcal.toEvalFn
                  exact ⟨.lit (.nat (n1 - 1)), evalRhs_natSub haEv (b := .lit (.nat 1)) rfl, .obj hbvr, ext1.trans ext2⟩
                | succ _ => exact hObjSub hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hTarget
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig4 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natMul =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        exact hEvalBig2 hprim (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
          let ⟨ext3, hr⟩ := kp.nat_mul n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
          ⟨n1 * n2, fun ha hb => by simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs], hr, ext3⟩) hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact hEvalObj2 hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hneedK2O hneedO2K _ hneNone hdem5 hfl6 _ _ _ _ _ _ _ hvr1 hvr2 hcal => by
              have hndM56 : lp.demand.needMul56 = true := hdem5.needMul56 rfl
              have hndMul : ps.stFinal.needObjNatMul = true := hfl6.needObjNatMul rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatMul fc (lw.byteCheck hneNone) kp
                (ps.hasSplit32_24 lw hndM56)
                (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O)) (ps.hasKlimbsToObj lw (Or.inl hneedK2O))
                (ps.hasObjToKlimbs lw (Or.inl hneedO2K)) (ps.hasObjMulU32 lw hndMul)
                (ps.hasObjMulNN lw hndMul) (ps.hasObjNatMul lw hndMul) hvr1 hvr2 hcal
              exact ⟨n1, n2, n1 * n2, rfl, rfl, fun ha hb => by simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs], ext3, hbvr⟩)
            hTarget
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig4 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natDiv =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        exact hEvalBig2 hprim (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
          let ⟨ext3, hr⟩ := kp.nat_div n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
          ⟨n1 / n2, fun ha hb => evalRhs_natDiv ha hb, hr.toRepLimbs, ext3⟩) hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact hEvalObj2 hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hneedK2O hneedO2K _ hneNone hdem5 hfl6 _ _ _ _ _ _ _ hvr1 hvr2 hcal => by
              have hndDm : lp.demand.needDivMod56 = true := hdem5.needDivMod56 rfl
              have hndM56 : lp.demand.needMul56 = true := hdem5.needMul56 rfl
              have hndU56 : lp.demand.needCheckU56 = true := hdem5.needCheckU56 rfl
              have hndU24 : lp.demand.needCheckU24 = true := hdem5.needCheckU24 rfl
              have hndSub : lp.demand.needSubBorrow56 = true := hdem5.needSubBorrow56 rfl
              have hndDiv : ps.stFinal.needObjNatDiv = true := hfl6.needObjNatDiv rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatDiv fc (lw.byteCheck hneNone) kp
                (ps.hasSplit32_24 lw hndM56) (ps.hasCheckU24 lw (Or.inl hndU24))
                (ps.hasCheckU56 lw (Or.inl hndU56)) (ps.hasSubBorrow56 lw hndSub)
                (ps.hasMul56 lw hndM56) (ps.hasDivMod56 lw hndDm)
                (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O)) (ps.hasKlimbsToObj lw (Or.inl hneedK2O))
                (ps.hasObjToKlimbs lw (Or.inl hneedO2K)) (ps.hasObjDivNN lw hndDiv)
                (ps.hasObjNatDiv lw hndDiv) hvr1 hvr2 hcal
              exact ⟨n1, n2, n1 / n2, rfl, rfl, fun ha hb => evalRhs_natDiv ha hb, ext3, hbvr⟩)
            hTarget
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig4 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natMod =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        exact hEvalBig2 hprim (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
          let ⟨ext3, hr⟩ := kp.nat_mod n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
          ⟨n1 % n2, fun ha hb => evalRhs_natMod ha hb, hr.toRepLimbs, ext3⟩) hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact hEvalObj2 hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hneedK2O hneedO2K _ hneNone hdem5 hfl6 _ _ _ _ _ _ _ hvr1 hvr2 hcal => by
              have hndDm : lp.demand.needDivMod56 = true := hdem5.needDivMod56 rfl
              have hndM56 : lp.demand.needMul56 = true := hdem5.needMul56 rfl
              have hndU56 : lp.demand.needCheckU56 = true := hdem5.needCheckU56 rfl
              have hndU24 : lp.demand.needCheckU24 = true := hdem5.needCheckU24 rfl
              have hndSub : lp.demand.needSubBorrow56 = true := hdem5.needSubBorrow56 rfl
              have hndMod : ps.stFinal.needObjNatMod = true := hfl6.needObjNatMod rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatMod fc (lw.byteCheck hneNone) kp
                (ps.hasSplit32_24 lw hndM56) (ps.hasCheckU24 lw (Or.inl hndU24))
                (ps.hasCheckU56 lw (Or.inl hndU56)) (ps.hasSubBorrow56 lw hndSub)
                (ps.hasMul56 lw hndM56) (ps.hasDivMod56 lw hndDm)
                (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O)) (ps.hasKlimbsToObj lw (Or.inl hneedK2O))
                (ps.hasObjToKlimbs lw (Or.inl hneedO2K)) (ps.hasObjModNN lw hndMod)
                (ps.hasObjNatMod lw hndMod) hvr1 hvr2 hcal
              exact ⟨n1, n2, n1 % n2, rfl, rfl, fun ha hb => evalRhs_natMod ha hb, ext3, hbvr⟩)
            hTarget
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig4 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natPow =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        exact hEvalBig2 hprim (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
          let ⟨ext3, hr⟩ := kp.nat_pow n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
          ⟨n1 ^ n2, fun ha hb => by simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs], hr, ext3⟩) hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rename_i hObj
        exact False.elim (hNotBig (by simp [hObj]))
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig4 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natGcd =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        exact hEvalBig2 hprim (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
          let ⟨ext3, hr⟩ := kp.nat_gcd n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
          ⟨Nat.gcd n1 n2, fun ha hb => by simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs], hr, ext3⟩) hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact hEvalObj2 hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hneedK2O hneedO2K _ hneNone hdem5 hfl6 _ _ _ _ _ _ _ hvr1 hvr2 hcal => by
              have hndG56 : lp.demand.needGcd56 = true := hdem5.needGcd56 rfl
              have hndDm : lp.demand.needDivMod56 = true := hdem5.needDivMod56 rfl
              have hndM56 : lp.demand.needMul56 = true := hdem5.needMul56 rfl
              have hndU56 : lp.demand.needCheckU56 = true := hdem5.needCheckU56 rfl
              have hndU24 : lp.demand.needCheckU24 = true := hdem5.needCheckU24 rfl
              have hndSub : lp.demand.needSubBorrow56 = true := hdem5.needSubBorrow56 rfl
              have hndGcd : ps.stFinal.needObjNatGcd = true := hfl6.needObjNatGcd rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatGcd fc (lw.byteCheck hneNone) kp
                (ps.hasSplit32_24 lw hndM56) (ps.hasCheckU24 lw (Or.inl hndU24))
                (ps.hasCheckU56 lw (Or.inl hndU56)) (ps.hasSubBorrow56 lw hndSub)
                (ps.hasMul56 lw hndM56) (ps.hasDivMod56 lw hndDm) (ps.hasGcd56 lw hndG56)
                (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O)) (ps.hasKlimbsToObj lw (Or.inl hneedK2O))
                (ps.hasObjToKlimbs lw (Or.inl hneedO2K)) (ps.hasObjNatGcd lw hndGcd)
                hvr1 hvr2 hcal
              exact ⟨n1, n2, Nat.gcd n1 n2, rfl, rfl, fun ha hb => by simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs], ext3, hbvr⟩)
            hTarget
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig4 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natLand =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        exact hEvalBig2 hprim (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
          let ⟨ext3, hr⟩ := kp.nat_land n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
          ⟨n1 &&& n2, fun ha hb => by simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs], hr, ext3⟩) hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact hEvalObj1 hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hneedK2O hneedO2K _ hfl5 _ _ _ _ _ _ _ hvr1 hvr2 hcal => by
              have hndL : ps.stFinal.needObjNatLand = true := hfl5.needObjNatLand rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatBit (fnName := "obj_nat_land")
                (u64Op := "UInt64::and") (kpOp := "KernelPrim::klimbs_land") (op := (· &&& ·))
                fc kp rfl rfl kp.u64.and kp.nat_land
                (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O))
                (ps.hasKlimbsToObj lw (Or.inl hneedK2O)) (ps.hasObjToKlimbs lw (Or.inl hneedO2K))
                (ps.hasObjNatLand lw hndL) hvr1 hvr2 hcal
              exact ⟨n1, n2, n1 &&& n2, rfl, rfl, fun ha hb => by simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs], ext3, hbvr⟩)
            hTarget
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig4 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natLor =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        exact hEvalBig2 hprim (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
          let ⟨ext3, hr⟩ := kp.nat_lor n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
          ⟨n1 ||| n2, fun ha hb => by simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs], hr, ext3⟩) hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact hEvalObj1 hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hneedK2O hneedO2K _ hfl5 _ _ _ _ _ _ _ hvr1 hvr2 hcal => by
              have hndL : ps.stFinal.needObjNatLor = true := hfl5.needObjNatLor rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatBit (fnName := "obj_nat_lor")
                (u64Op := "UInt64::or") (kpOp := "KernelPrim::klimbs_lor") (op := (· ||| ·))
                fc kp rfl rfl kp.u64.or kp.nat_lor
                (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O))
                (ps.hasKlimbsToObj lw (Or.inl hneedK2O)) (ps.hasObjToKlimbs lw (Or.inl hneedO2K))
                (ps.hasObjNatLor lw hndL) hvr1 hvr2 hcal
              exact ⟨n1, n2, n1 ||| n2, rfl, rfl, fun ha hb => by simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs], ext3, hbvr⟩)
            hTarget
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig4 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natXor =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        exact hEvalBig2 hprim (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
          let ⟨ext3, hr⟩ := kp.nat_xor n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
          ⟨n1 ^^^ n2, fun ha hb => by simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs], hr, ext3⟩) hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact hEvalObj1 hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hneedK2O hneedO2K _ hfl5 _ _ _ _ _ _ _ hvr1 hvr2 hcal => by
              have hndL : ps.stFinal.needObjNatXor = true := hfl5.needObjNatXor rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatBit (fnName := "obj_nat_xor")
                (u64Op := "UInt64::xor") (kpOp := "KernelPrim::klimbs_xor") (op := (· ^^^ ·))
                fc kp rfl rfl kp.u64.xor kp.nat_xor
                (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O))
                (ps.hasKlimbsToObj lw (Or.inl hneedK2O)) (ps.hasObjToKlimbs lw (Or.inl hneedO2K))
                (ps.hasObjNatXor lw hndL) hvr1 hvr2 hcal
              exact ⟨n1, n2, n1 ^^^ n2, rfl, rfl, fun ha hb => by simp [Fir.evalRhs, Fir.evalArgs, ha, hb, Fir.primResult, Fir.natArgs], ext3, hbvr⟩)
            hTarget
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig4 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natShl =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        exact hEvalBig2 hprim (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
          let ⟨ext3, hr⟩ := kp.nat_shl n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
          ⟨n1 <<< n2, fun ha hb => evalRhs_natShl ha hb, hr, ext3⟩) hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rename_i hObj
        exact False.elim (hNotBig (by simp [hObj]))
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig4 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natShr =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        exact hEvalBig2 hprim (fun n1 n2 va vb hm2 w0 hm hp1 hp2 hcal =>
          let ⟨ext3, hr⟩ := kp.nat_shr n1 n2 va vb hm2 w0 hm hp1 hp2 hcal
          ⟨n1 >>> n2, fun ha hb => evalRhs_natShr ha hb, hr.toRepLimbs, ext3⟩) hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact hEvalObj2 hprim (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ hneedK2O hneedO2K _ hneNone hdem5 hfl6 _ _ _ _ _ _ _ hvr1 hvr2 hcal => by
              have hndS56 : lp.demand.needShr56 = true := hdem5.needShr56 rfl
              have hndP56 : lp.demand.needPow56 = true := hdem5.needPow56 rfl
              have hndDm : lp.demand.needDivMod56 = true := hdem5.needDivMod56 rfl
              have hndM56 : lp.demand.needMul56 = true := hdem5.needMul56 rfl
              have hndU56 : lp.demand.needCheckU56 = true := hdem5.needCheckU56 rfl
              have hndU24 : lp.demand.needCheckU24 = true := hdem5.needCheckU24 rfl
              have hndSub : lp.demand.needSubBorrow56 = true := hdem5.needSubBorrow56 rfl
              have hndShr : ps.stFinal.needObjNatShr = true := hfl6.needObjNatShr rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hbvr⟩ := eval_objNatShr fc (lw.byteCheck hneNone) kp
                (ps.hasSplit32_24 lw hndM56) (ps.hasCheckU24 lw (Or.inl hndU24))
                (ps.hasCheckU56 lw (Or.inl hndU56)) (ps.hasSubBorrow56 lw hndSub)
                (ps.hasMul56 lw hndM56) (ps.hasDivMod56 lw hndDm)
                (ps.hasPow56Loop lw hndP56) (ps.hasPow56 lw hndP56) (ps.hasShr56 lw hndS56)
                (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O)) (ps.hasKlimbsToObj lw (Or.inl hneedK2O))
                (ps.hasObjToKlimbs lw (Or.inl hneedO2K)) (ps.hasObjNatShr lw hndShr)
                hvr1 hvr2 hcal
              exact ⟨n1, n2, n1 >>> n2, rfl, rfl, fun ha hb => evalRhs_natShr ha hb, ext3, hbvr⟩)
            hTarget
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig4 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natBeq =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        exact hEvalCmpBig (fun x y => x == y) hprim (fun _ _ _ _ => rfl)
          (fun n1 n2 va vb hm2 vc hm hp1 hp2 hcal => by
            obtain ⟨ext3, rfl⟩ := kp.nat_beq n1 n2 va vb hm2 _ _ hp1 hp2 hcal
            exact ⟨ext3, by simp⟩)
          (fun n1 n2 v ha hb hv => evalRhs_natBeq ha hb hv) hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact hEvalCmpObj1 (fun x y => x == y) hprim (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ _ _ _ => rfl)
            (fun _ hneedO2K _ hfl4 _ _ _ _ _ _ _ hvr1 hvr2 hcal => by
              have hndB : ps.stFinal.needObjNatBeq = true := hfl4.needObjNatBeq rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hvc⟩ := eval_objNatBeq fc kp
                (ps.hasObjToKlimbs lw (Or.inl hneedO2K)) (ps.hasObjNatBeq lw hndB) hvr1 hvr2 hcal
              exact ⟨n1, n2, rfl, rfl, ext3, by simpa using hvc⟩)
            (fun n1 n2 v ha hb hv => evalRhs_natBeq ha hb hv) hTarget
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig1 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natBle =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        exact hEvalCmpBig (fun x y => decide (x ≤ y)) hprim (fun _ _ _ _ => rfl)
          (fun n1 n2 va vb hm2 vc hm hp1 hp2 hcal => by
            obtain ⟨ext3, rfl⟩ := kp.nat_ble n1 n2 va vb hm2 _ _ hp1 hp2 hcal
            exact ⟨ext3, by simp⟩)
          (fun n1 n2 v ha hb hv => evalRhs_natBle ha hb hv) hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact hEvalCmpObj2 (fun x y => decide (x ≤ y)) hprim (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ _ _ _ => rfl)
            (fun _ hneedO2K _ hneNone hdem4 hfl5 _ _ _ _ _ _ _ hvr1 hvr2 hcal => by
              have hndS : lp.demand.needSubBorrow56 = true := hdem4.needSubBorrow56 rfl
              have hndB : ps.stFinal.needObjNatBle = true := hfl5.needObjNatBle rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hvc⟩ := eval_objNatBle fc (lw.byteCheck hneNone) kp
                (ps.hasSubBorrow56 lw hndS) (ps.hasObjToKlimbs lw (Or.inl hneedO2K))
                (ps.hasObjNatBle lw hndB) hvr1 hvr2 hcal
              exact ⟨n1, n2, rfl, rfl, ext3, by simpa using hvc⟩)
            (fun n1 n2 v ha hb hv => evalRhs_natBle ha hb hv) hTarget
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig1 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | natBlt =>
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
        exact hEvalCmpBig (fun x y => decide (x < y)) hprim (fun _ _ _ _ => rfl)
          (fun n1 n2 va vb hm2 vc hm hp1 hp2 hcal => by
            obtain ⟨ext3, rfl⟩ := kp.nat_blt n1 n2 va vb hm2 _ _ hp1 hp2 hcal
            exact ⟨ext3, by simp⟩)
          (fun n1 n2 v ha hb hv => evalRhs_natBlt ha hb hv) hTarget
      · exact False.elim (except_err_elim hprim rfl)
    · rename_i hNotBig
      split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact hEvalCmpObj2 (fun x y => decide (x < y)) hprim (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            (fun _ _ _ _ => rfl)
            (fun _ hneedO2K _ hneNone hdem4 hfl5 _ _ _ _ _ _ _ hvr1 hvr2 hcal => by
              have hndS : lp.demand.needSubBorrow56 = true := hdem4.needSubBorrow56 rfl
              have hndB : ps.stFinal.needObjNatBlt = true := hfl5.needObjNatBlt rfl
              obtain ⟨n1, n2, rfl, rfl, ext3, hvc⟩ := eval_objNatBlt fc (lw.byteCheck hneNone) kp
                (ps.hasSubBorrow56 lw hndS) (ps.hasObjToKlimbs lw (Or.inl hneedO2K))
                (ps.hasObjNatBlt lw hndB) hvr1 hvr2 hcal
              exact ⟨n1, n2, rfl, rfl, ext3, by simpa using hvc⟩)
            (fun n1 n2 v ha hb hv => evalRhs_natBlt ha hb hv) hTarget
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          exact eval_tPrimE_base fc lw ps hbc hwf hallow (by simp) hvmCore (hNoBig1 hNotBig (fun _ => rfl))
            (fun h => by cases h) hlocVm htCore hm hdem henv ev hTarget
  | word w wop =>
    cases w with
    | w16 | w32 | w64 => simp [bigAllowedPrim] at hallow
    | w8 =>
      have hwop : wop = .ofNat ∨ wop = .toNat ∨ wop = .land ∨ wop = .lor ∨ wop = .xor := by
        cases wop <;> simp [bigAllowedPrim] at hallow ⊢
      rcases hwop with rfl | rfl | hwopBit
      · -- .word .w8 .ofNat
        unfold tPrimBigE at hprim
        dsimp only at hprim
        rcases as with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · dsimp only at hprim
          obtain ⟨e0, _, h1, _⟩ := bBind_step_inv hprim
          obtain ⟨b', hm, _⟩ := liftBase_ok_inv h1 (fun _ _ => rfl)
          unfold TypedLower.tPrimE at hm; dsimp only at hm
          exact False.elim (except_err_elim hm rfl)
        · cases a with
          | lit l =>
            cases l with
            | nat n =>
              obtain ⟨⟨raw, outR⟩, s1, h1, hco⟩ := bBind_step_inv hprim
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
              refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
                (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [.lit (.nat n)]) = .ok v)
                (fun w0 hm evLit => ?_) hTarget
              simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evLit
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evLit
              exact ⟨.lit (.nat (n % 256)), evalRhs_w8_ofNat (a := .lit (.nat n)) rfl,
                .w8 (Nat.mod_lt n (by decide)), Heap.Extends.refl _⟩
            | str s =>
              dsimp only at hprim
              obtain ⟨e0, s1, h1, hco⟩ := bBind_step_inv hprim
              obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv h1 (fun _ _ => rfl)
              have hleCo := (coerceBigE_spec hco).1
              refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
                (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [.lit (.str s)]) = .ok v)
                (fun w0 hm0 evE0 => ?_) hTarget
              exact eval_tPrimE_base fc lw ps hbc hwf rfl (by simp) hvmCore
                (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; rfl)
                (fun _ x hx => by simp only [List.mem_singleton] at hx; subst hx; rfl)
                hlocVm rfl hm (hleCo.base.demand.trans hdem) henv evE0 (fun _ _ => trivial)
          | erased =>
            dsimp only at hprim
            obtain ⟨e0, s1, h1, hco⟩ := bBind_step_inv hprim
            obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv h1 (fun _ _ => rfl)
            have hleCo := (coerceBigE_spec hco).1
            refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
              (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [.erased]) = .ok v)
              (fun w0 hm0 evE0 => ?_) hTarget
            exact eval_tPrimE_base fc lw ps hbc hwf rfl (by simp) hvmCore
              (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; rfl)
              (fun _ x hx => by simp only [List.mem_singleton] at hx; subst hx; rfl)
              hlocVm rfl hm (hleCo.base.demand.trans hdem) henv evE0 (fun _ _ => trivial)
          | var x =>
            dsimp only at hprim
            split at hprim
            · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
              obtain ⟨xa, s2, hxa, hco⟩ := bBind_step_inv hprim
              have hleCo := (coerceBigE_spec hco).1
              refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
                (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [.var x]) = .ok v)
                (fun w0 hm evLow => ?_) hTarget
              have hq : qualifyName "KernelPrim::klimbs_low_u8" = "KernelPrim::klimbs_low_u8" := rfl
              simp only [callE, qualifyExprF, qualifyExpr, hq, Option.map_some, Aiur.Generic.Expr.map, List.map] at evLow
              obtain ⟨_, vp, hm1, _, evA, hcal⟩ := evalExprN_call1_inv evLow
              obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl
                (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evA (fun _ _ => trivial)
              obtain ⟨n1, rfl, hp1⟩ := BTVR_bigNat_inv hb1
              obtain ⟨rfl, rfl⟩ := kp.klimbs_low_u8 n1 vp hm1 _ _ hp1 hcal.toEvalFn
              exact ⟨.lit (.nat (n1 % 256)), evalRhs_w8_ofNat haEv, .w8 (Nat.mod_lt n1 (by decide)), ext1⟩
            · rename_i hNotBig
              split at hprim
              · rename_i hW
                exact False.elim (by
                  have hFalse : ∀ {fW64 : BVarMap → Arg → Bool}, fW64 vm (.var x) = true →
                      fW64 vm (.var x) = isW64ArgPub vm (.var x) → False := fun h1 h2 => by
                    rw [h2, isW64ArgPub_false_of_core hvmCore] at h1; cases h1
                  exact hFalse hW rfl)
              · split at hprim
                · obtain ⟨_, s1, _, hprim⟩ := bBind_step_inv hprim
                  obtain ⟨_, s2, _, hprim⟩ := bBind_step_inv hprim
                  obtain ⟨xa, s3, hxa, hprim⟩ := bBind_step_inv hprim
                  obtain ⟨_, s4, hm4, hprim⟩ := bBind_step_inv hprim
                  obtain ⟨⟨fnNm, outR⟩, s5, hfn, hco⟩ := bBind_step_inv hprim
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfn
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hfn
                  have hleCo := (coerceBigE_spec hco).1
                  have hs4Eq : s4 = { s3 with needObjLowU8 := true } := by
                    have aux : ∀ (fM : (BState → BState) → BLowerM Unit) u, fM u s3 = .ok ((), s4) →
                        (∀ u' s, fM u' s = .ok ((), u' s)) → s4 = u s3 := fun fM u hf hd => by
                      rw [hd] at hf; exact (Prod.mk.inj (Except.ok.inj hf)).2.symm
                    exact aux _ _ hm4 (fun _ _ => rfl)
                  have hndLow : ps.stFinal.needObjLowU8 = true :=
                    hfl.needObjLowU8 (hleCo.flags.needObjLowU8 (by rw [hs4Eq]))
                  have hle4 : BStateLe s3 s4 :=
                    bMarkStLe_inv hm4 (fun _ _ => rfl) ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩
                  refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
                    (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [.var x]) = .ok v)
                    (fun w0 hm evLow => ?_) hTarget
                  have hq : qualifyName "obj_low_u8" = qualified "obj_low_u8" := rfl
                  simp only [callE, qualifyExprF, qualifyExpr, hq, Option.map_some, Aiur.Generic.Expr.map, List.map] at evLow
                  obtain ⟨_, vo, hm1, _, evA, hcal⟩ := evalExprN_call1_inv evLow
                  obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl
                    ((hle4.trans hleCo).base.demand.trans hdem) ((hle4.trans hleCo).flags.trans hfl)
                    henv evA (fun _ _ => trivial)
                  obtain ⟨n1, rfl, rfl, rfl⟩ := eval_objLowU8 fc kp
                    (ps.hasObjLowU8 lw hndLow) (BTVR_obj_inv hb1) hcal.toEvalFn
                  exact ⟨.lit (.nat (n1 % 256)), evalRhs_w8_ofNat haEv, .w8 (Nat.mod_lt n1 (by decide)), ext1⟩
                · rename_i hNotObj
                  have hBF : isBigArgPub vm (.var x) = false := by
                    have aux : ∀ {fB : BVarMap → Arg → Bool}, ¬ (fB vm (.var x) = true) →
                        fB vm (.var x) = isBigArgPub vm (.var x) → isBigArgPub vm (.var x) = false :=
                      fun h1 h2 => Bool.eq_false_iff.mpr (h2 ▸ h1)
                    exact aux hNotBig rfl
                  have hOF : isObjArgPub vm (.var x) = false := by
                    have aux : ∀ {fO : BVarMap → Arg → Bool}, ¬ (fO vm (.var x) = true) →
                        fO vm (.var x) = isObjArgPub vm (.var x) → isObjArgPub vm (.var x) = false :=
                      fun h1 h2 => Bool.eq_false_iff.mpr (h2 ▸ h1)
                    exact aux hNotObj rfl
                  obtain ⟨e0, s1, h1, hco⟩ := bBind_step_inv hprim
                  obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv h1 (fun _ _ => rfl)
                  have hleCo := (coerceBigE_spec hco).1
                  refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
                    (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .ofNat) [.var x]) = .ok v)
                    (fun w0 hm0 evE0 => ?_) hTarget
                  exact eval_tPrimE_base fc lw ps hbc hwf rfl (by simp) hvmCore
                    (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hBF)
                    (fun _ y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hOF)
                    hlocVm rfl hm (hleCo.base.demand.trans hdem) henv evE0 (fun _ _ => trivial)
        · -- ≥ 2 args for w8.ofNat: impossible (throws in TypedLower.tPrimE)
          exact False.elim (by
            rcases a with x | ⟨n | s⟩ | _
            all_goals
              try dsimp only at hprim
              rcases ite_blower_inv hprim with hprim | hprim
              · exact withUnboxedWordArgs_w8_false_inv hprim rfl (fun _ _ _ => rfl)
                  (fun _ _ _ _ _ => rfl)
                  (fun vm' as' s e1 s1 hlen h0 => by
                    obtain ⟨e0, sm, h1, _⟩ := bBind_step_inv h0
                    obtain ⟨b', hm, _⟩ := liftBase_ok_inv h1 (fun _ _ => rfl)
                    rcases as' with _ | ⟨_, _ | ⟨_, _⟩⟩
                    · simp at hlen
                    · simp at hlen
                    · unfold TypedLower.tPrimE at hm; dsimp only at hm; exact except_err_elim hm rfl)
                  (by simp)
              · obtain ⟨e0, sm, h1, _⟩ := bBind_step_inv hprim
                obtain ⟨b', hm, _⟩ := liftBase_ok_inv h1 (fun _ _ => rfl)
                unfold TypedLower.tPrimE at hm; dsimp only at hm; exact except_err_elim hm rfl)
      · -- .word .w8 .toNat
        unfold tPrimBigE at hprim
        dsimp only at hprim
        rcases as with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · dsimp only at hprim
          cases target with
          | bigNat => exact False.elim (except_err_elim hprim rfl)
          | base tr => exact False.elim (except_err_elim hprim rfl)
        · obtain ⟨xa, s1, hxa, hco⟩ := bBind_step_inv hprim
          have hleCo := (coerceBigE_spec hco).1
          refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hdem hfl ev
            (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 .toNat) [a]) = .ok v)
            (fun w0 hm evA => ?_) hTarget
          obtain ⟨v1, haEv, hb1, ext1⟩ := eval_tArgBigE fc lw ps hbc hwf hxa hvmCore rfl
            (hleCo.base.demand.trans hdem) (hleCo.flags.trans hfl) henv evA (fun _ _ => trivial)
          obtain ⟨n1, hn8, rfl, rfl⟩ := BTVR_w8_inv hb1
          exact ⟨.lit (.nat n1), evalRhs_w8_toNat haEv hn8, .w8 hn8, ext1⟩
        · dsimp only at hprim
          exact False.elim (by
            rcases ite_blower_inv hprim with hprim | hprim
            · exact withUnboxedWordArgs_w8_false_inv hprim rfl (fun _ _ _ => rfl)
                (fun _ _ _ _ _ => rfl)
                (fun vm' as' s e1 s1 hlen h0 => by
                  cases target with
                  | bigNat => exact except_err_elim h0 rfl
                  | base tr =>
                    dsimp only at h0
                    obtain ⟨b', hm, _⟩ := liftBase_ok_inv h0 (fun _ _ => rfl)
                    rcases as' with _ | ⟨_, _ | ⟨_, _⟩⟩
                    · simp at hlen
                    · simp at hlen
                    · unfold TypedLower.tPrimE at hm; dsimp only at hm; exact except_err_elim hm rfl)
                (by simp)
            · cases target with
              | bigNat => exact except_err_elim hprim rfl
              | base tr => exact except_err_elim hprim rfl)
      · -- .word .w8 {.land, .lor, .xor}
        have hallowB : bigAllowedPrim (.word .w8 wop) = true := by rcases hwopBit with rfl | rfl | rfl <;> rfl
        have hnotToB : Prim.word .w8 wop ≠ .word .w8 .toNat := by rcases hwopBit with rfl | rfl | rfl <;> simp
        have hLowerK : ∀ {vm1 locals1 h1 h2} {st1 st2 : BState} {e0 e1 b'},
            (∀ p ∈ vm1, isBigCoreRep p.2.2 = true) →
            AllLocalLt st1.base.nextLocal (vm1.map fun p => p.2.1) →
            (∀ a ∈ as, ∀ x, a = .var x → isBigArgPub vm1 (.var x) = false ∧ isObjArgPub vm1 (.var x) = false) →
            BEnvRel P cert plan fast h1 vm1 ρ locals1 →
            DemandLe st2.base.demand lp.demand →
            BFlagsLe st2 ps.stFinal →
            TypedLower.tPrimE cx.base (bvmToTvmPub vm1) (.word .w8 wop) as .w8 st1.base = .ok (e0, b') →
            coerceBigE cx (.base .w8) target e0 { st1 with base := b' } = .ok (e1, st2) →
            EvalExprN world dDepth [] locals1 (qualifyExprF F e1) h1 r h2 →
            ∃ v, Fir.evalRhs P ρ (.prim (.word .w8 wop) as) = .ok v ∧
              BTVR P cert plan fast h2 target v r ∧ Heap.Extends h1 h2 := by
          intro vm1 locals1 h1 h2 st1 st2 e0 e1 b' hvc hlv hnoVar henv1 hd2 hf2 hm hco ev1
          have hleCo := (coerceBigE_spec hco).1
          have hnoBigAll : ∀ a ∈ as, isBigArgPub vm1 a = false := by
            rcases as with _ | ⟨a0, _ | ⟨b0, _ | ⟨_, _⟩⟩⟩
            · intro _ h; cases h
            · rcases hwopBit with rfl | rfl | rfl <;> (unfold TypedLower.tPrimE at hm; dsimp only at hm; exact False.elim (except_err_elim hm rfl))
            · have hAB : ∃ ea1 s1' eb1 s2',
                  TypedLower.tArgE cx.base (bvmToTvmPub vm1) a0 .w8 st1.base = .ok (ea1, s1') ∧
                  TypedLower.tArgE cx.base (bvmToTvmPub vm1) b0 .w8 s1' = .ok (eb1, s2') := by
                rcases hwopBit with rfl | rfl | rfl <;> (
                  unfold TypedLower.tPrimE at hm
                  dsimp only at hm
                  obtain ⟨ea1, s1', ha1, hm⟩ := tBind_step_inv_b hm
                  obtain ⟨eb1, s2', hb1, _⟩ := tBind_step_inv_b hm
                  exact ⟨ea1, s1', eb1, s2', ha1, hb1⟩)
              obtain ⟨_, _, _, _, ha1, hb1⟩ := hAB
              intro a ha
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · exact isBigArgPub_false_of_tArgE_w8_ok ha1 (fun x hx => (hnoVar _ List.mem_cons_self x hx).1)
              · exact isBigArgPub_false_of_tArgE_w8_ok hb1 (fun x hx => (hnoVar _ (List.mem_cons_of_mem _ List.mem_cons_self) x hx).1)
            · rcases hwopBit with rfl | rfl | rfl <;> (unfold TypedLower.tPrimE at hm; dsimp only at hm; exact False.elim (except_err_elim hm rfl))
          have hnoObjAll : ∀ a ∈ as, isObjArgPub vm1 a = false := by
            intro a ha; cases a with
            | lit _ | erased => rfl
            | var x => exact (hnoVar (.var x) ha x rfl).2
          refine eval_coerceBigE fc lw ps hbc hwf hco rfl htCore hd2 hf2 ev1
            (Q := fun v => Fir.evalRhs P ρ (.prim (.word .w8 wop) as) = .ok v)
            (fun w0 hm0 evE0 => ?_) hTarget
          exact eval_tPrimE_base fc lw ps hbc hwf hallowB hnotToB hvc hnoBigAll (fun _ => hnoObjAll)
            hlv rfl hm (hleCo.base.demand.trans hd2) henv1 evE0 (fun _ _ => trivial)
        have hUnbW : ∀ {fW : BigCx → BVarMap → Src.Width → List Arg →
              (BVarMap → List Arg → BLowerM Lower.Expr) → BLowerM Lower.Expr}
              {fGo : BVarMap → List Arg → List Arg → BLowerM Lower.Expr}
              {k : BVarMap → List Arg → BLowerM Lower.Expr},
              fW cx vm .w8 as k st = .ok (res, st') →
              fW cx vm .w8 as k st = fGo vm [] as st →
              (∀ vm' revAs s, fGo vm' revAs [] s = k vm' revAs.reverse s) →
              (∀ vm' revAs a rest s, fGo vm' revAs (a :: rest) s =
                ((match a with
                  | .var x =>
                    match vm'.lookup x with
                    | some (nx, .base .obj) => do
                      let ux ← bFreshLocalPub
                      let unb ← coerceBigE cx (.base .obj) (.base .w8) (vE nx)
                      let b0 ← fGo ((x, ux, .base .w8) :: vm') (.var x :: revAs) rest
                      return letE ux unb b0
                    | some (nx, .bigNat) => do
                      let ux ← bFreshLocalPub
                      let unb ← coerceBigE cx .bigNat (.base .w8) (vE nx)
                      let b0 ← fGo ((x, ux, .base .w8) :: vm') (.var x :: revAs) rest
                      return letE ux unb b0
                    | _ => fGo vm' (a :: revAs) rest
                  | _ => fGo vm' (a :: revAs) rest) : BLowerM Lower.Expr) s) →
              (∀ vm' as' (s : BState) e' s', k vm' as' s = .ok (e', s') → BStateLe s s') →
              (∀ vm1 locals1 h1 h2 (st1 st2 : BState) e1,
                (∀ p ∈ vm1, isBigCoreRep p.2.2 = true) →
                AllLocalLt st1.base.nextLocal (vm1.map fun p => p.2.1) →
                (∀ a ∈ as, ∀ x, a = .var x →
                  isBigArgPub vm1 (.var x) = false ∧ isObjArgPub vm1 (.var x) = false) →
                Heap.Extends h h1 →
                BEnvRel P cert plan fast h1 vm1 ρ locals1 →
                DemandLe st2.base.demand lp.demand →
                BFlagsLe st2 ps.stFinal →
                k vm1 as st1 = .ok (e1, st2) →
                EvalExprN world dDepth [] locals1 (qualifyExprF F e1) h1 r h2 →
                ∃ v, Fir.evalRhs P ρ (.prim (.word .w8 wop) as) = .ok v ∧
                  BTVR P cert plan fast h2 target v r ∧ Heap.Extends h1 h2) →
              ∃ v, Fir.evalRhs P ρ (.prim (.word .w8 wop) as) = .ok v ∧
                BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' :=
          fun h0 hW hN hC hLe hK =>
            eval_withUnboxedWordArgs_w8 fc lw ps hbc hwf hN hC hLe
              as vm [] st st' res locals h h' r hvmCore hlocVm
              (fun _ hm => by cases hm) henv hdem hfl (hW ▸ h0) ev
              (fun vm1 locals1 h1 h2 st1 st2 e1 hvc hlv hrv hext henv1 hd2 hf2 hk1 ev1 => by
                simpa using hK vm1 locals1 h1 h2 st1 st2 e1 hvc hlv (by simpa using hrv) hext henv1 hd2 hf2 (by simpa using hk1) ev1)
        unfold tPrimBigE at hprim
        rcases hwopBit with rfl | rfl | rfl
        all_goals
          dsimp only at hprim
          split at hprim
          · exact hUnbW hprim rfl (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
              (fun vm' as' s0 e0 s1 h0 => by
                obtain ⟨e1, sm, h1, hco⟩ := bBind_step_inv h0
                obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv h1 (fun _ _ => rfl)
                exact (BStateLe.mk (tPrimE_w8_spec (by simp) hm).1 (BFlagsLe.withBase _ _)).trans (coerceBigE_spec hco).1)
              (fun vm1 locals1 h1 h2 st1 st2 e1 hvc hlv hrv _ henv1 hd2 hf2 hk1 ev1 => by
                obtain ⟨e0, sA, h1', hco⟩ := bBind_step_inv hk1
                obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv h1' (fun _ _ => rfl)
                exact hLowerK hvc hlv hrv henv1 hd2 hf2 hm hco ev1)
          · rename_i hNoAny
            have hNoAnyF : ∀ (fO fB : BVarMap → Arg → Bool),
                ¬ (as.any (fun a => fO vm a || fB vm a) = true) →
                (∀ x, fO vm (.var x) = isObjArgPub vm (.var x)) →
                (∀ x, fB vm (.var x) = isBigArgPub vm (.var x)) →
                ∀ a ∈ as, ∀ x, a = .var x →
                  isBigArgPub vm (.var x) = false ∧ isObjArgPub vm (.var x) = false := by
              intro fO fB hno hO hB a ha x hx; subst hx
              have h1 := List.any_eq_false.mp (Bool.eq_false_iff.mpr hno) (.var x) ha
              rw [hO, hB] at h1
              simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h1
              exact ⟨h1.2, h1.1⟩
            obtain ⟨e0, sA, h1', hco⟩ := bBind_step_inv hprim
            obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv h1' (fun _ _ => rfl)
            exact hLowerK hvmCore hlocVm
              (hNoAnyF _ _ hNoAny (fun _ => rfl) (fun _ => rfl))
              henv hdem hfl hm hco ev

end BigPrimSim



end IxCC.AiurBackend.BigNatWholeProof
