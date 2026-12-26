import IxCCAiur.BigNatWholeCore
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
   isPlainExpr_of_isCleanNoU32  
   evalExprN_of_rewriteExpr_clean evalExprN_localsAgree evalArgsN_localsAgree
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
      lookupLoaded_eq_some
   CoerceTargetOk coerceE_spec tArgRaw_spec tArgE_spec tPrimE_spec
    )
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

/-! ## Section 3: `BLowerM` Combinators, `isCleanNoU32` Preservation, `hasFun`, and `hasEntry` -/

section BLowerSpecs

/-- Public mirror of `BigNatLower.bBindVm`. -/
def bBindVmPub (vm : BVarMap) : List Var → List (String × BigRep) → BVarMap
  | x :: xs, nr :: nrs => bBindVmPub ((x, nr) :: vm) xs nrs
  | _, _ => vm

/-- Public mirror of `BigNatLower.bvmToTvm`. -/
def bvmToTvmPub (vm : BVarMap) : TVarMap :=
  vm.map fun (v, nm, br) => (v, nm, br.toBaseRep)

/-- Public mirror of `BigNatLower.dataCtorIdx`. -/
def dataCtorIdxPub (D : DataDecl CtorKey) (k : CtorKey) : Option (Nat × List Shape) :=
  let rec go (i : Nat) : List (CtorKey × List Shape) → Option (Nat × List Shape)
    | [] => none
    | (k', fl) :: rest => if k' == k then some (i, fl) else go (i + 1) rest
  go 0 D.ctors

theorem dataCtorIdxPub_go_sound :
    ∀ (cs : List (CtorKey × List Shape)) (i ci : Nat) (k : CtorKey) (fl : List Shape),
      dataCtorIdxPub.go k i cs = some (ci, fl) →
      i ≤ ci ∧ cs[ci - i]? = some (k, fl)
  | [], _, _, _, _, h => by simp [dataCtorIdxPub.go] at h
  | (k', fl') :: rest, i, ci, k, fl, h => by
    unfold dataCtorIdxPub.go at h
    by_cases hk : (k' == k) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hkeq := beq_iff_eq.mp hk
      subst hkeq
      exact ⟨Nat.le_refl _, by simp⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hle, hget⟩ := dataCtorIdxPub_go_sound rest (i + 1) ci k fl h
      have hpos : ci - i = (ci - (i + 1)) + 1 := by omega
      rw [hpos, List.getElem?_cons_succ]
      exact ⟨by omega, hget⟩

theorem dataCtorIdxPub_sound {D : DataDecl CtorKey} {k : CtorKey} {ci : Nat} {fl : List Shape}
    (h : dataCtorIdxPub D k = some (ci, fl)) : D.ctors[ci]? = some (k, fl) := by
  have ⟨_, hg⟩ := dataCtorIdxPub_go_sound D.ctors 0 ci k fl h
  simpa using hg

private theorem dataCtorIdx_go_poly (k : CtorKey)
    (fGo : Nat → List (CtorKey × List Shape) → Option (Nat × List Shape))
    (hNil : ∀ i, fGo i [] = none)
    (hCons : ∀ i k' fl rest, fGo i ((k', fl) :: rest) =
      if k' == k then some (i, fl) else fGo (i + 1) rest) :
    ∀ cs i, fGo i cs = dataCtorIdxPub.go k i cs
  | [], i => hNil i
  | (k', fl) :: rest, i => by
    rw [hCons]
    unfold dataCtorIdxPub.go
    split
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
  rw [hEq]
  exact dataCtorIdx_go_poly k fGo hN hC D.ctors 0

/-- Public mirrors of `BigNatLower.isBigArg`, `isObjArg`, and `isW64Arg`. -/
def isBigArgPub (vm : BVarMap) : Arg → Bool
  | .var x => match vm.lookup x with | some (_, .bigNat) => true | _ => false
  | .lit (.nat n) => decide (n ≥ natLimit)
  | _ => false

def isObjArgPub (vm : BVarMap) : Arg → Bool
  | .var x => match vm.lookup x with | some (_, .base .obj) => true | _ => false
  | _ => false

def isW64ArgPub (vm : BVarMap) : Arg → Bool
  | .var x => match vm.lookup x with | some (_, .base .w64) => true | _ => false
  | _ => false

theorem isW64ArgPub_false_of_core {vm : BVarMap}
    (hcore : ∀ p ∈ vm, isBigCoreRep p.2.2 = true) (a : Arg) :
    isW64ArgPub vm a = false := by
  cases a with
  | lit _ | erased => rfl
  | var x =>
    simp only [isW64ArgPub]
    cases hl : vm.lookup x with
    | none => rfl
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      have hm : (x, (nx, rx)) ∈ vm := by
        have aux : ∀ (l : BVarMap), l.lookup x = some (nx, rx) → (x, (nx, rx)) ∈ l := by
          intro l; induction l with
          | nil => intro h0; cases h0
          | cons hd tl ih =>
            intro h0; rcases hd with ⟨k, v⟩
            simp only [List.lookup_cons] at h0
            cases heq : (x == k) with
            | true =>
              simp only [heq, Option.some.injEq] at h0
              subst h0; rw [beq_iff_eq.mp heq]; exact List.mem_cons_self
            | false =>
              simp only [heq] at h0
              exact List.mem_cons_of_mem _ (ih h0)
        exact aux vm hl
      have hc := hcore _ hm
      cases rx with
      | bigNat => rfl
      | base rb => cases rb <;> simp [isBigCoreRep, isNatCoreRep] at hc ⊢

private theorem bBind_step_inv {α β : Type} {m : BLowerM α} {f : α → BLowerM β}
    {st st' : BState} {b : β} (h : (m >>= f) st = .ok (b, st')) :
    ∃ a st1, m st = .ok (a, st1) ∧ f a st1 = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases h1 : m st with
  | error _ => simp [h1] at h
  | ok r1 => rcases r1 with ⟨a, st1⟩; simp only [h1] at h; exact ⟨a, st1, rfl, h⟩

private def isExceptOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

private theorem except_err_elim {ε α : Type} {x : Except ε α} {a : α}
    (h : x = .ok a) (he : isExceptOk x = false) : False := by
  rw [h] at he; cases he

private theorem bLift_throw_elim {α : Type} {fL : {β : Type} → Except String β → BLowerM β}
    {msg : String} {st st' : BState} {r : α}
    (h : fL (throw msg) st = .ok (r, st'))
    (hdef : ∀ {β : Type} (e : Except String β) s, fL e s = match e with | .ok a => .ok (a, s) | .error err => .error err) :
    False := by
  rw [hdef] at h
  simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem liftBase_ok_inv {α : Type} {fB : TLowerM α → BLowerM α}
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
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨b', rfl, rfl⟩

private abbrev bLiftBasePub {α : Type} (k : TLowerM α) : BLowerM α :=
  fun s => match k s.base with
    | .ok (x, b') => .ok (x, { s with base := b' })
    | .error e => .error e

private theorem ite_blower_inv {α : Type} {c : Bool} {t f : BLowerM α} {s st' : BState} {x : α}
    (h : (if c = true then t else f) s = .ok (x, st')) :
    t s = .ok (x, st') ∨ f s = .ok (x, st') := by
  cases c <;> simp_all

private theorem bFreshLocal_poly
    {fF : BLowerM String} {st st' : BState} {nm : String}
    (h : fF st = .ok (nm, st'))
    (hdef : ∀ s, fF s = .ok (localName s.base.nextLocal,
      { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })) :
    nm = localName st.base.nextLocal ∧
    st' = { st with base := { st.base with nextLocal := st.base.nextLocal + 1 } } := by
  rw [hdef] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem bFreshLocals_poly
    (fFL : Nat → BLowerM (List String))
    (h0 : ∀ st, fFL 0 st = .ok ([], st))
    (hS : ∀ n st, fFL (n + 1) st =
      (fFL n { st with base := { st.base with nextLocal := st.base.nextLocal + 1 } }).bind
        fun (t, s') => .ok (localName st.base.nextLocal :: t, s')) :
    ∀ n st, fFL n st =
      .ok ((List.range n).map (fun i => localName (st.base.nextLocal + i)),
        { st with base := { st.base with nextLocal := st.base.nextLocal + n } }) := by
  intro n
  induction n with
  | zero => intro st; simpa using h0 st
  | succ n ih =>
    intro st
    rw [hS, ih]
    simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq, BState.mk.injEq, TState.mk.injEq,
      and_true]
    constructor
    · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp [Nat.add_assoc, Nat.add_comm 1 i]
    · omega

private theorem bBindVm_poly
    (fBV : BVarMap → List Var → List (String × BigRep) → BVarMap)
    (hCons : ∀ vm x xs nr nrs, fBV vm (x :: xs) (nr :: nrs) = fBV ((x, nr) :: vm) xs nrs)
    (hNil1 : ∀ vm nrs, fBV vm [] nrs = vm)
    (hNil2 : ∀ vm x xs, fBV vm (x :: xs) [] = vm) :
    ∀ vm ps nrs, fBV vm ps nrs = bBindVmPub vm ps nrs := by
  intro vm ps
  induction ps generalizing vm with
  | nil => intro nrs; exact hNil1 vm nrs
  | cons x xs ih =>
    intro nrs
    cases nrs with
    | nil => exact hNil2 vm x xs
    | cons nr nrs => rw [hCons, ih]; rfl

private theorem markBigRep_poly
    (fMR : BigRep → BLowerM Unit)
    (hBig : ∀ st, fMR .bigNat st = .ok ((), { st with
      needBigNat := true,
      base := { st.base with demand := { st.base.demand with needU64Bitwise := true } } }))
    (hObj : ∀ st, fMR (.base .obj) st = .ok ((), { st with
      base := { st.base with demand := { st.base.demand with needObj := true } } }))
    (hW64 : ∀ st, fMR (.base .w64) st = .ok ((), { st with
      base := { st.base with demand := { st.base.demand with needU64Bitwise := true } } }))
    (hOther : ∀ r st, r ≠ .bigNat → r ≠ .base .obj → r ≠ .base .w64 → fMR r st = .ok ((), st)) :
    ∀ r st, ∃ st', fMR r st = .ok ((), st') ∧
      st'.base.nextLocal = st.base.nextLocal ∧ st'.base.nextJp = st.base.nextJp ∧
      st'.base.lifted = st.base.lifted ∧ BStateLe st st' := by
  intro r st
  cases r with
  | bigNat =>
    refine ⟨_, hBig st, rfl, rfl, rfl,
      ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
       by constructor <;> first | exact id | (intro _; rfl)⟩⟩
  | base rb =>
    cases rb with
    | obj =>
      refine ⟨_, hObj st, rfl, rfl, rfl,
        ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
         BFlagsLe.withBase _ _⟩⟩
    | w64 =>
      refine ⟨_, hW64 st, rfl, rfl, rfl,
        ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
         BFlagsLe.withBase _ _⟩⟩
    | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ =>
      exact ⟨st, hOther _ st (by simp) (by simp) (by simp), rfl, rfl, rfl, BStateLe.refl _⟩

private theorem forIn_markBigRep_poly {α : Type} (g : α → BigRep)
    (fMR : BigRep → BLowerM Unit)
    (hMR : ∀ r st, ∃ st', fMR r st = .ok ((), st') ∧
      st'.base.nextLocal = st.base.nextLocal ∧ st'.base.nextJp = st.base.nextJp ∧
      st'.base.lifted = st.base.lifted ∧ BStateLe st st') :
    ∀ (xs : List α) (st : BState),
      ∃ st',
        (forIn xs PUnit.unit (fun x _ => StateT.bind (fMR (g x)) fun _ =>
          StateT.pure (ForInStep.yield PUnit.unit)) : BLowerM PUnit) st = .ok (PUnit.unit, st') ∧
        st'.base.nextLocal = st.base.nextLocal ∧ st'.base.nextJp = st.base.nextJp ∧
        st'.base.lifted = st.base.lifted ∧ BStateLe st st'
  | [], st => ⟨st, rfl, rfl, rfl, rfl, BStateLe.refl _⟩
  | x :: xs, st => by
    obtain ⟨st1, h1, hnl1, hnj1, hlf1, hle1⟩ := hMR (g x) st
    obtain ⟨st2, h2, hnl2, hnj2, hlf2, hle2⟩ := forIn_markBigRep_poly g fMR hMR xs st1
    refine ⟨st2, ?_, hnl2.trans hnl1, hnj2.trans hnj1, hlf2.trans hlf1, hle1.trans hle2⟩
    simp only [forIn, List.forIn'_cons, bind, StateT.bind, StateT.pure, Except.bind, h1]
    exact h2

private theorem markBigRep_ok_inv {fMR : BigRep → BLowerM Unit} {r : BigRep} {st st' : BState}
    (h : fMR r st = .ok ((), st'))
    (hBig : ∀ s, fMR .bigNat s = .ok ((), { s with
      needBigNat := true,
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hObj : ∀ s, fMR (.base .obj) s = .ok ((), { s with
      base := { s.base with demand := { s.base.demand with needObj := true } } }))
    (hW64 : ∀ s, fMR (.base .w64) s = .ok ((), { s with
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hOther : ∀ r' s, r' ≠ .bigNat → r' ≠ .base .obj → r' ≠ .base .w64 → fMR r' s = .ok ((), s)) :
    st'.base.nextLocal = st.base.nextLocal ∧ st'.base.nextJp = st.base.nextJp ∧
    st'.base.lifted = st.base.lifted ∧ BStateLe st st' := by
  obtain ⟨s1, heq, hnl, hnj, hlf, hle⟩ := markBigRep_poly fMR hBig hObj hW64 hOther r st
  rw [heq, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  exact ⟨hnl, hnj, hlf, hle⟩

private theorem forIn_markBigRep_id_ok_inv {fMR : BigRep → BLowerM Unit} {xs : List BigRep}
    {st st' : BState}
    (h : (forIn xs PUnit.unit (fun pr _ => do fMR pr; pure (ForInStep.yield PUnit.unit)) : BLowerM PUnit) st =
      .ok (PUnit.unit, st'))
    (hBig : ∀ s, fMR .bigNat s = .ok ((), { s with
      needBigNat := true,
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hObj : ∀ s, fMR (.base .obj) s = .ok ((), { s with
      base := { s.base with demand := { s.base.demand with needObj := true } } }))
    (hW64 : ∀ s, fMR (.base .w64) s = .ok ((), { s with
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hOther : ∀ r' s, r' ≠ .bigNat → r' ≠ .base .obj → r' ≠ .base .w64 → fMR r' s = .ok ((), s)) :
    st'.base.nextLocal = st.base.nextLocal ∧ st'.base.nextJp = st.base.nextJp ∧
    st'.base.lifted = st.base.lifted ∧ BStateLe st st' := by
  have hmr := markBigRep_poly fMR hBig hObj hW64 hOther
  have hfunEq : (fun (pr : BigRep) (_ : PUnit) =>
      (do fMR pr; pure (ForInStep.yield PUnit.unit) : BLowerM (ForInStep PUnit))) =
      (fun (x : BigRep) (_ : PUnit) =>
        StateT.bind (fMR (id x)) fun _ => StateT.pure (ForInStep.yield PUnit.unit)) := by
    funext _ _; rfl
  obtain ⟨s1, heq, hnl, hnj, hlf, hle⟩ := forIn_markBigRep_poly id fMR hmr xs st
  rw [hfunEq] at h
  rw [heq, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  exact ⟨hnl, hnj, hlf, hle⟩

private theorem forIn_markBigRep_snd_ok_inv {α : Type} {fMR : BigRep → BLowerM Unit}
    {xs : List (α × BigRep)} {st st' : BState}
    (h : (forIn xs PUnit.unit (fun (_, cr) _ => do fMR cr; pure (ForInStep.yield PUnit.unit)) : BLowerM PUnit) st =
      .ok (PUnit.unit, st'))
    (hBig : ∀ s, fMR .bigNat s = .ok ((), { s with
      needBigNat := true,
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hObj : ∀ s, fMR (.base .obj) s = .ok ((), { s with
      base := { s.base with demand := { s.base.demand with needObj := true } } }))
    (hW64 : ∀ s, fMR (.base .w64) s = .ok ((), { s with
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hOther : ∀ r' s, r' ≠ .bigNat → r' ≠ .base .obj → r' ≠ .base .w64 → fMR r' s = .ok ((), s)) :
    st'.base.nextLocal = st.base.nextLocal ∧ st'.base.nextJp = st.base.nextJp ∧
    st'.base.lifted = st.base.lifted ∧ BStateLe st st' := by
  have hmr := markBigRep_poly fMR hBig hObj hW64 hOther
  have hfunEq : (fun ((_, cr) : α × BigRep) (_ : PUnit) =>
      (do fMR cr; pure (ForInStep.yield PUnit.unit) : BLowerM (ForInStep PUnit))) =
      (fun (p : α × BigRep) (_ : PUnit) =>
        StateT.bind (fMR p.2) fun _ => StateT.pure (ForInStep.yield PUnit.unit)) := by
    funext ⟨_, _⟩ _; rfl
  obtain ⟨s1, heq, hnl, hnj, hlf, hle⟩ := forIn_markBigRep_poly Prod.snd fMR hmr xs st
  rw [hfunEq] at h
  rw [heq, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  exact ⟨hnl, hnj, hlf, hle⟩

private theorem bFreshLocals_ok_inv {fFL : Nat → BLowerM (List String)}
    {n : Nat} {st st' : BState} {pns : List String}
    (h : fFL n st = .ok (pns, st'))
    (h0 : ∀ s, fFL 0 s = .ok ([], s))
    (hS : ∀ k s, fFL (k + 1) s =
      (fFL k { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } }).bind
        fun (t, s') => .ok (localName s.base.nextLocal :: t, s')) :
    pns = (List.range n).map (fun i => localName (st.base.nextLocal + i)) ∧
    st' = { st with base := { st.base with nextLocal := st.base.nextLocal + n } } := by
  rw [bFreshLocals_poly fFL h0 hS n st, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem bBindVm_tCodeBigE {cx : BigCx} {fid : FunId} {retR : BigRep}
    {fBV : BVarMap → List Var → List (String × BigRep) → BVarMap}
    {vm : BVarMap} {ps : List Var} {nrs : List (String × BigRep)}
    {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {c : Code} {st st' : BState} {res : Lower.Expr}
    (h : tCodeBigE cx fid retR (fBV vm ps nrs) jenv nz offs loaded c st = .ok (res, st'))
    (hCons : ∀ v x xs nr nrs', fBV v (x :: xs) (nr :: nrs') = fBV ((x, nr) :: v) xs nrs')
    (hNil1 : ∀ v nrs', fBV v [] nrs' = v)
    (hNil2 : ∀ v x xs, fBV v (x :: xs) [] = v) :
    tCodeBigE cx fid retR (bBindVmPub vm ps nrs) jenv nz offs loaded c st = .ok (res, st') := by
  rw [bBindVm_poly fBV hCons hNil1 hNil2] at h; exact h

private theorem filterMapM_pure_stateT_B {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (st : BState),
      (xs.filterMapM (m := BLowerM) fun a => pure (f a)) st = .ok (xs.filterMap f, st) := by
  have hloop : ∀ (l : List α) (bacc : List β) (st : BState),
      (List.filterMapM.loop (m := BLowerM) (fun a => pure (f a)) l bacc) st =
        .ok (bacc.reverse ++ l.filterMap f, st) := by
    intro l; induction l with
    | nil => intro bacc st; simp [List.filterMapM.loop, pure, StateT.pure, Except.pure]
    | cons a tl ih =>
      intro bacc st
      rw [List.filterMapM.loop]
      simp only [bind, StateT.bind, Except.bind]
      have hp : (pure (f a) : BLowerM (Option β)) st = .ok (f a, st) := rfl
      rw [hp]
      cases hfa : f a with
      | none =>
        simp only [List.filterMap_cons_none hfa]
        exact ih bacc st
      | some b =>
        simp only [List.filterMap_cons_some hfa]
        rw [ih (b :: bacc) st]
        simp [List.reverse_cons, List.append_assoc]
  intro xs st
  simpa [List.filterMapM] using hloop xs [] st

private theorem mem_mapM_stateT_B {α β : Type} {f : α → BLowerM β} :
    ∀ {xs : List α} {st st' : BState} {ys : List β},
      (∀ a ∈ xs, ∀ s b s', f a s = .ok (b, s') → BStateLe s s') →
      xs.mapM (m := BLowerM) f st = .ok (ys, st') →
      BStateLe st st' ∧ ys.length = xs.length ∧
      ∀ a ∈ xs, ∃ b st1 st2, b ∈ ys ∧ f a st1 = .ok (b, st2) ∧
        BStateLe st st1 ∧ BStateLe st2 st'
  | [], st, st', ys, _, h => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨BStateLe.refl _, rfl, fun _ hm => by cases hm⟩
  | a :: tl, st, st', ys, hle, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, st1, h1, h⟩ := bBind_step_inv h
    obtain ⟨bs, st2, h2, h⟩ := bBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hle1 := hle a List.mem_cons_self st b st1 h1
    obtain ⟨hle2, hlen, hall⟩ :=
      mem_mapM_stateT_B (fun x hx => hle x (List.mem_cons_of_mem _ hx)) h2
    refine ⟨hle1.trans hle2, by simp [hlen], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact ⟨b, st, st1, List.mem_cons_self, h1, BStateLe.refl _, hle2⟩
    · obtain ⟨y, s1, s2, hym, hfy, hs1, hs2⟩ := hall x htl
      exact ⟨y, s1, s2, List.mem_cons_of_mem _ hym, hfy, hle1.trans hs1, hs2⟩

private theorem getElem?_mapM_stateT_B {α β : Type} {f : α → BLowerM β} :
    ∀ {xs : List α} {st st' : BState} {ys : List β},
      (∀ a ∈ xs, ∀ s b s', f a s = .ok (b, s') → BStateLe s s') →
      xs.mapM (m := BLowerM) f st = .ok (ys, st') →
      ∀ (i : Nat) (a : α), xs[i]? = some a →
        ∃ b st1 st2, ys[i]? = some b ∧ f a st1 = .ok (b, st2) ∧
          BStateLe st st1 ∧ BStateLe st2 st'
  | [], _, _, _, _, _, _, _, hx => by simp at hx
  | a :: tl, st, st', ys, hle, h, i, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨b, st1, h1, h⟩ := bBind_step_inv h
    obtain ⟨bs, st2, h2, h⟩ := bBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hle1 := hle a List.mem_cons_self st b st1 h1
    have hleTl := fun x hx => hle x (List.mem_cons_of_mem _ hx)
    obtain ⟨hle2, _, _⟩ := mem_mapM_stateT_B hleTl h2
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact ⟨b, st, st1, rfl, h1, BStateLe.refl _, hle2⟩
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hx ⊢
      obtain ⟨y, s1, s2, hy, hfy, hs1, hs2⟩ := getElem?_mapM_stateT_B hleTl h2 i' x hx
      exact ⟨y, s1, s2, hy, hfy, hle1.trans hs1, hs2⟩

private theorem dedupByFstB_spec :
    ∀ (xs acc : List (String × BigRep)),
      (acc.map Prod.fst).Nodup →
      let res := xs.foldl (init := acc) fun a p => if a.any (·.1 == p.1) then a else a ++ [p]
      (res.map Prod.fst).Nodup ∧ (∀ p ∈ res, p ∈ acc ∨ p ∈ xs)
  | [], acc, hnd => ⟨hnd, fun _ hp => Or.inl hp⟩
  | p :: xs, acc, hnd => by
    simp only [List.foldl_cons]
    by_cases hany : acc.any (·.1 == p.1) = true
    · simp only [hany, ↓reduceIte]
      obtain ⟨hnd', hmem⟩ := dedupByFstB_spec xs acc hnd
      exact ⟨hnd', fun q hq => (hmem q hq).imp id (List.mem_cons_of_mem p)⟩
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      have hni : p.1 ∉ acc.map Prod.fst := by
        intro hm
        obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm
        exact hany (List.any_eq_true.mpr ⟨q, hq, by simp [hqp]⟩)
      have hnd1 : ((acc ++ [p]).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        intro heq; subst heq; exact hni ha
      obtain ⟨hnd', hmem⟩ := dedupByFstB_spec xs (acc ++ [p]) hnd1
      refine ⟨hnd', fun q hq => ?_⟩
      rcases hmem q hq with h1 | h2
      · rcases List.mem_append.mp h1 with ha | hp'
        · exact Or.inl ha
        · simp only [List.mem_singleton] at hp'; subst hp'; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem p h2)

private theorem collectBigJpCaptures_poly
    (fCap : BVarMap → List BJEntry → List Var → JoinId → Bool → Code → Bool → List (String × BigRep))
    (hFalse : ∀ (vm : BVarMap) (jenv : List BJEntry) (ps : List Var) (j : JoinId)
        (isRec : Bool) (body : Code),
      fCap vm jenv ps j isRec body false =
        ((vm.map fun (p : Var × String × BigRep) => p.2) ++ jenv.flatMap BJEntry.capVars).foldl (init := [])
          fun (acc : List (String × BigRep)) (p : String × BigRep) =>
            if acc.any (·.1 == p.1) then acc else acc ++ [p])
    (hTrue : ∀ (vm : BVarMap) (jenv : List BJEntry) (ps : List Var) (j : JoinId)
        (isRec : Bool) (body : Code),
      ∃ needed : List String,
        fCap vm jenv ps j isRec body true =
          (((vm.map fun (p : Var × String × BigRep) => p.2) ++ jenv.flatMap BJEntry.capVars).foldl (init := [])
            fun (acc : List (String × BigRep)) (p : String × BigRep) =>
              if acc.any (·.1 == p.1) then acc else acc ++ [p]).filter
            fun (p : String × BigRep) => needed.contains p.1) :
    ∀ vm jenv ps j isRec body fc,
      ((fCap vm jenv ps j isRec body fc).map Prod.fst).Nodup ∧
      ∀ p ∈ fCap vm jenv ps j isRec body fc,
        p ∈ (vm.map fun (q : Var × String × BigRep) => q.2) ++ jenv.flatMap BJEntry.capVars := by
  intro vm jenv ps j isRec body fc
  set src := (vm.map fun (q : Var × String × BigRep) => q.2) ++ jenv.flatMap BJEntry.capVars
  obtain ⟨hnd, hmem⟩ := dedupByFstB_spec src [] List.nodup_nil
  have hmem' : ∀ p ∈ src.foldl (init := [])
      (fun a p => if a.any (·.1 == p.1) then a else a ++ [p]), p ∈ src := by
    intro p hp; rcases hmem p hp with h1 | h2
    · cases h1
    · exact h2
  cases fc
  · rw [hFalse]; exact ⟨hnd, hmem'⟩
  · obtain ⟨needed, hEq⟩ := hTrue vm jenv ps j isRec body
    rw [hEq]
    constructor
    · exact List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) hnd
    · intro p hp
      exact hmem' p (List.mem_of_mem_filter hp)

/-! ### `isPeepholeU32Name` and `isCleanNoU32` Helpers for `BigNatLower` -/

private theorem isPeepholeU32Name_of_head_not_UuP {s : String}
    (hU : s.toList.head? ≠ some 'U') (hu : s.toList.head? ≠ some 'u') (hP : s.toList.head? ≠ some 'P') :
    isPeepholeU32Name s = false := by
  have hne : ∀ t : String,
      (t.toList.head? = some 'U' ∨ t.toList.head? = some 'u' ∨ t.toList.head? = some 'P') →
      (s == t) = false := by
    intro t ht
    apply beq_false_of_ne
    intro heq; subst heq
    rcases ht with h1 | h2 | h3
    · exact hU h1
    · exact hu h2
    · exact hP h3
  unfold isPeepholeU32Name
  rw [hne "UInt32::add" (Or.inl rfl), hne "UInt32::sub" (Or.inl rfl),
      hne "UInt32::or" (Or.inl rfl), hne "UInt32::xor" (Or.inl rfl),
      hne "UInt32::from_field" (Or.inl rfl), hne "UInt32::from_fields" (Or.inl rfl),
      hne "u32_of_field" (Or.inr (Or.inl rfl)), hne "Prog::u32_of_field" (Or.inr (Or.inr rfl)),
      hne "u32_shr" (Or.inr (Or.inl rfl)), hne "Prog::u32_shr" (Or.inr (Or.inr rfl)),
      hne "u32_shl" (Or.inr (Or.inl rfl)), hne "Prog::u32_shl" (Or.inr (Or.inr rfl))]
  rfl

theorem isPeepholeU32Name_funName_b (f : FunId) : isPeepholeU32Name (funName f) = false :=
  isPeepholeU32Name_of_head_not_UuP (by simp [funName]) (by simp [funName]) (by simp [funName])

private theorem isPeepholeU32Name_jpFunName_b (f : FunId) (uid : Nat) :
    isPeepholeU32Name (jpFunName f uid) = false :=
  isPeepholeU32Name_of_head_not_UuP (by simp [jpFunName]) (by simp [jpFunName]) (by simp [jpFunName])

private theorem isPeepholeU32Name_dataToObj_b (d : Nat) :
    isPeepholeU32Name (dataToObjFnName d) = false :=
  isPeepholeU32Name_of_head_not_UuP (by simp [dataToObjFnName]) (by simp [dataToObjFnName]) (by simp [dataToObjFnName])

private theorem isPeepholeU32Name_objToData_b (d : Nat) :
    isPeepholeU32Name (objToDataFnName d) = false :=
  isPeepholeU32Name_of_head_not_UuP (by simp [objToDataFnName]) (by simp [objToDataFnName]) (by simp [objToDataFnName])

private theorem isCleanNoU32_callE {nm : String} {xs : List Lower.Expr}
    (hnm : isPeepholeU32Name nm = false) (hxs : isCleanNoU32List xs = true) :
    isCleanNoU32 (callE nm xs) = true := by
  simp [callE, isCleanNoU32, hnm, hxs]

private theorem isCleanNoU32_u64LitExpr (n : Nat) :
    isCleanNoU32 (TypedLower.u64LitExpr n) = true := by
  simp [TypedLower.u64LitExpr, callE, litE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name]

private theorem isCleanNoU32_limbsToKlimbsExpr : ∀ ls : List UInt64,
    isCleanNoU32 (limbsToKlimbsExpr ls) = true
  | [] => by simp [limbsToKlimbsExpr, callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name]
  | w :: rest => by
    simp [limbsToKlimbsExpr, callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name,
      isCleanNoU32_u64LitExpr w.toNat, isCleanNoU32_limbsToKlimbsExpr rest]

private theorem isCleanNoU32_natToKlimbsExpr (n : Nat) :
    isCleanNoU32 (natToKlimbsExpr n) = true :=
  isCleanNoU32_limbsToKlimbsExpr (natToLimbs n)

private theorem isCleanNoU32_bytesE_b : ∀ bs, isCleanNoU32 (Lower.bytesE bs) = true
  | [] => rfl
  | _ :: rest => by
    simp [Lower.bytesE, Lower.bytesConsE, isCleanNoU32, isCleanNoU32List, isCleanNoU32_bytesE_b rest]

private theorem isCleanNoU32_strE_b (s : String) : isCleanNoU32 (strE s) = true := by
  simpa [strE, mk, isCleanNoU32, isCleanNoU32List] using isCleanNoU32_bytesE_b s.toUTF8.toList

private theorem isCleanNoU32Arms_append_b {a b : List (Lower.Pat × Lower.Expr)}
    (ha : isCleanNoU32Arms a = true) (hb : isCleanNoU32Arms b = true) :
    isCleanNoU32Arms (a ++ b) = true := by
  rw [isCleanNoU32Arms_iff] at ha hb ⊢
  intro x hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact ha x h1
  · exact hb x h2

private theorem isCleanNoU32Arms_append_eq (a b : List (Lower.Pat × Lower.Expr)) :
    isCleanNoU32Arms (a ++ b) = (isCleanNoU32Arms a && isCleanNoU32Arms b) := by
  induction a with
  | nil => simp [isCleanNoU32Arms]
  | cons hd tl ih => simp [isCleanNoU32Arms, ih, Bool.and_assoc]

private theorem isCleanNoU32_matchE_vE (nx : String) (arms : List (Lower.Pat × Lower.Expr)) :
    isCleanNoU32 (matchE (vE nx) arms) = isCleanNoU32Arms arms := by
  simp [matchE, vE, isCleanNoU32]

private theorem isCleanNoU32_projE_b (cx : Lower.Cx) (nx : String) (c : CtorKey) (i : Nat) :
    isCleanNoU32 (Lower.projE cx nx c i) = true := by
  unfold Lower.projE
  have hsp : ∀ (l : List Nat), isSimplePatList (l.map fun j =>
      if j = i then .bind "q" else .wildcard) = true := by
    intro l; induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, isSimplePatList, ih, Bool.and_true]
      split <;> rfl
  let tableArm : List (Lower.Pat × Lower.Expr) := match cx.ctorEntry? c with
    | some (idx, entry) =>
      if i < entry.arity then
        [(pC (ctorNameOf idx entry.key) ((List.range entry.arity).map fun j =>
            if j = i then .bind "q" else .wildcard), .load (vE "q"))]
      else []
    | none => []
  let natArm : List (Lower.Pat × Lower.Expr) :=
    if cx.P.known.natSucc == some c && i == 0 then
      [(pN (.bind "q"), matchE (vE "q")
        [(.literal 0, Lower.trapE "Nat.zero has no field"),
         (.wildcard, natE (subE (vE "q") (litE 1)))])]
    else []
  have htable : isCleanNoU32Arms tableArm = true := by
    dsimp only [tableArm]
    cases cx.ctorEntry? c with
    | none => rfl
    | some ie =>
      rcases ie with ⟨idx, entry⟩
      dsimp only
      split
      · simp [pC, vE, isCleanNoU32Arms, isSimplePat, hsp, isCleanNoU32]
      · rfl
  have hnat : isCleanNoU32Arms natArm = true := by
    dsimp only [natArm]
    split
    · simp [pN, matchE, vE, Lower.trapE, seqE, erasedE, mk, litE, natE, subE,
        isCleanNoU32Arms, isCleanNoU32, isCleanNoU32List, isSimplePat, isSimplePatList]
    · rfl
  have harms : isCleanNoU32Arms (tableArm ++ natArm) = true := by
    rw [isCleanNoU32Arms_iff]
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact isCleanNoU32Arms_iff.mp htable a h1
    · exact isCleanNoU32Arms_iff.mp hnat a h2
  change isCleanNoU32 (if (tableArm ++ natArm).isEmpty then Lower.trapE "projection of a missing field"
      else matchE (vE nx) (tableArm ++ natArm)) = true
  by_cases hE : (tableArm ++ natArm).isEmpty = true
  · simp [hE, Lower.trapE, seqE, erasedE, mk, litE, isCleanNoU32, isCleanNoU32List, isSimplePat]
  · simp [hE, matchE, vE, isCleanNoU32, harms]

private theorem isCleanNoU32Arms_ctorArms_b (cx : Lower.Cx) :
    ∀ {alts : List (CtorKey × Lower.Expr)},
      (∀ a ∈ alts, isCleanNoU32 a.2 = true) →
      isCleanNoU32Arms (Lower.ctorArms cx alts) = true
  | [], _ => rfl
  | (k, b) :: rest, hall => by
    simp only [Lower.ctorArms]
    have hrest := isCleanNoU32Arms_ctorArms_b cx (fun a ha => hall a (List.mem_cons_of_mem _ ha))
    cases hc : cx.ctorEntry? k with
    | none => exact hrest
    | some ie =>
      rcases ie with ⟨idx, entry⟩
      have hrep : ∀ n : Nat, isSimplePatList (List.replicate n (.wildcard : Lower.Pat)) = true := by
        intro n; induction n with
        | zero => rfl
        | succ m ih => simp [List.replicate_succ, isSimplePatList, isSimplePat, ih]
      simp [pC, isCleanNoU32Arms, isSimplePat, hrep, hall (k, b) List.mem_cons_self, hrest]

/-! ### `BStateLe` & `isCleanNoU32` Preservation for `BigNatLower` -/

theorem coerceBigE_spec {cx : BigCx} {fromR toR : BigRep} {e res : Lower.Expr} {st st' : BState}
    (hco : coerceBigE cx fromR toR e st = .ok (res, st')) :
    BStateLe st st' ∧
    (isBigCoreRep fromR = true → isBigCoreRep toR = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 e = true → isCleanNoU32 res = true) := by
  unfold coerceBigE at hco
  by_cases heq : (fromR == toR) = true
  · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl⟩ := hco
    exact ⟨BStateLe.refl _, fun _ _ _ he => he⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hco
    cases fromR with
    | bigNat =>
      cases toR with
      | bigNat => exact False.elim (heq (by simp))
      | base r2 =>
        cases r2 with
        | nat _ =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_step_inv hco
          have hle1 : BStateLe st s1 := by
            have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                (∀ s, fM s = .ok ((), { s with
                  needBigNat := true,
                  base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
                BStateLe st s1 := fun _ hf hd => by
              rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
              exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                by constructor <;> first | exact id | (intro _; rfl)⟩
            exact hs _ h1 (fun _ => rfl)
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
          obtain ⟨rfl, rfl⟩ := hco
          refine ⟨hle1, fun _ _ _ he => ?_⟩
          simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, he]
        | w8 | w16 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_step_inv hco
          obtain ⟨_, s2, h2, hco⟩ := bBind_step_inv hco
          obtain ⟨tmp, s3, h3, hco⟩ := bBind_step_inv hco
          have hle1 : BStateLe st s1 := by
            have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                (∀ s, fM s = .ok ((), { s with
                  needBigNat := true,
                  base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
                BStateLe st s1 := fun _ hf hd => by
              rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
              exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                by constructor <;> first | exact id | (intro _; rfl)⟩
            exact hs _ h1 (fun _ => rfl)
          have hle2 : BStateLe s1 s2 := by
            have hs : ∀ (fM : (Demand → Demand) → BLowerM Unit) (upd : Demand → Demand),
                fM upd s1 = .ok ((), s2) →
                (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
                DemandLe s1.base.demand (upd s1.base.demand) →
                BStateLe s1 s2 := fun _ _ hf hd hdl => by
              rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
              exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hdl⟩, BFlagsLe.withBase _ _⟩
            exact hs _ _ h2 (fun _ _ => rfl) (by constructor <;> first | exact id | (intro _; rfl))
          obtain ⟨rfl, rfl⟩ := bFreshLocal_poly h3 (fun _ => rfl)
          have hle3 : BStateLe s2 { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + 1 } } :=
            ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
          obtain ⟨rfl, rfl⟩ := hco
          refine ⟨(hle1.trans hle2).trans hle3, fun _ _ _ he => ?_⟩
          simp [letE, seqE, callE, vE, isCleanNoU32, isCleanNoU32List, isSimplePat, isPeepholeU32Name, he]
        | w32 | w64 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_step_inv hco
          have hle1 : BStateLe st s1 := by
            have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                (∀ s, fM s = .ok ((), { s with
                  needBigNat := true,
                  base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
                BStateLe st s1 := fun _ hf hd => by
              rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
              exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                by constructor <;> first | exact id | (intro _; rfl)⟩
            exact hs _ h1 (fun _ => rfl)
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
          obtain ⟨rfl, rfl⟩ := hco
          exact ⟨hle1, fun _ hc2 _ _ => by simp [isBigCoreRep, isNatCoreRep] at hc2⟩
        | obj =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_step_inv hco
          have hle1 : BStateLe st s1 := by
            have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                (∀ s, fM s = .ok ((), { s with
                  needBigNat := true, needKlimbsToObj := true,
                  base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                BStateLe st s1 := fun _ hf hd => by
              rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
              exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                by constructor <;> first | exact id | (intro _; rfl)⟩
            exact hs _ h1 (fun _ => rfl)
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
          obtain ⟨rfl, rfl⟩ := hco
          refine ⟨hle1, fun _ _ _ he => ?_⟩
          simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, he]
        | irr | «enum» _ | data _ =>
          exact False.elim (except_err_elim hco rfl)
    | base r1 =>
      cases toR with
      | bigNat =>
        cases r1 with
        | nat _ | w8 | w16 | w32 | w64 =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_step_inv hco
          have hle1 : BStateLe st s1 := by
            have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                (∀ s, fM s = .ok ((), { s with
                  needBigNat := true,
                  base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
                BStateLe st s1 := fun _ hf hd => by
              rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
              exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                by constructor <;> first | exact id | (intro _; rfl)⟩
            exact hs _ h1 (fun _ => rfl)
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
          obtain ⟨rfl, rfl⟩ := hco
          refine ⟨hle1, fun _ _ _ he => ?_⟩
          simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, he]
        | obj =>
          obtain ⟨_, s1, h1, hco⟩ := bBind_step_inv hco
          have hle1 : BStateLe st s1 := by
            have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                (∀ s, fM s = .ok ((), { s with
                  needBigNat := true, needObjToKlimbs := true,
                  base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                BStateLe st s1 := fun _ hf hd => by
              rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
              exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                by constructor <;> first | exact id | (intro _; rfl)⟩
            exact hs _ h1 (fun _ => rfl)
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
          obtain ⟨rfl, rfl⟩ := hco
          refine ⟨hle1, fun _ _ _ he => ?_⟩
          simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, he]
        | irr | «enum» _ | data _ =>
          exact False.elim (except_err_elim hco rfl)
      | base r2 =>
        cases r1 with
        | obj =>
          cases r2 with
          | nat _ =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_step_inv hco
            have hle1 : BStateLe st s1 := by
              have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ s, fM s = .ok ((), { s with
                    needBigNat := true, needObjToField := true,
                    base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  BStateLe st s1 := fun _ hf hd => by
                rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                  by constructor <;> first | exact id | (intro _; rfl)⟩
              exact hs _ h1 (fun _ => rfl)
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            refine ⟨hle1, fun _ _ _ he => ?_⟩
            simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, he]
          | w8 | w16 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_step_inv hco
            obtain ⟨_, s2, h2, hco⟩ := bBind_step_inv hco
            obtain ⟨tmp, s3, h3, hco⟩ := bBind_step_inv hco
            have hle1 : BStateLe st s1 := by
              have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ s, fM s = .ok ((), { s with
                    needBigNat := true, needObjToField := true,
                    base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  BStateLe st s1 := fun _ hf hd => by
                rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                  by constructor <;> first | exact id | (intro _; rfl)⟩
              exact hs _ h1 (fun _ => rfl)
            have hle2 : BStateLe s1 s2 := by
              have hs : ∀ (fM : (Demand → Demand) → BLowerM Unit) (upd : Demand → Demand),
                  fM upd s1 = .ok ((), s2) →
                  (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
                  DemandLe s1.base.demand (upd s1.base.demand) →
                  BStateLe s1 s2 := fun _ _ hf hd hdl => by
                rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hdl⟩, BFlagsLe.withBase _ _⟩
              exact hs _ _ h2 (fun _ _ => rfl) (by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨rfl, rfl⟩ := bFreshLocal_poly h3 (fun _ => rfl)
            have hle3 : BStateLe s2 { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + 1 } } :=
              ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            refine ⟨(hle1.trans hle2).trans hle3, fun _ _ _ he => ?_⟩
            simp [letE, seqE, callE, vE, isCleanNoU32, isCleanNoU32List, isSimplePat, isPeepholeU32Name, he]
          | w32 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_step_inv hco
            have hle1 : BStateLe st s1 := by
              have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ s, fM s = .ok ((), { s with
                    needBigNat := true, needObjToU32 := true,
                    base := { s.base with demand := { s.base.demand with
                      needObj := true, needU32OfField := true, needU64Bitwise := true } } })) →
                  BStateLe st s1 := fun _ hf hd => by
                rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                  by constructor <;> first | exact id | (intro _; rfl)⟩
              exact hs _ h1 (fun _ => rfl)
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            exact ⟨hle1, fun _ hc2 _ _ => by simp [isBigCoreRep, isNatCoreRep] at hc2⟩
          | w64 =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_step_inv hco
            have hle1 : BStateLe st s1 := by
              have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ s, fM s = .ok ((), { s with
                    needBigNat := true, needObjToU64 := true,
                    base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  BStateLe st s1 := fun _ hf hd => by
                rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                  by constructor <;> first | exact id | (intro _; rfl)⟩
              exact hs _ h1 (fun _ => rfl)
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            exact ⟨hle1, fun _ hc2 _ _ => by simp [isBigCoreRep, isNatCoreRep] at hc2⟩
          | data d =>
            by_cases hv : cx.fast.validDataArr.getD d false = true
            · simp only [hv, ↓reduceIte] at hco
              obtain ⟨_, s1, h1, hco⟩ := bBind_step_inv hco
              have hle1 : BStateLe st s1 := by
                have hs : ∀ (fM : (Demand → Demand) → BLowerM Unit) (upd : Demand → Demand),
                    fM upd st = .ok ((), s1) →
                    (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
                    DemandLe st.base.demand (upd st.base.demand) →
                    BStateLe st s1 := fun _ _ hf hd hdl => by
                  rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                  exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hdl⟩, BFlagsLe.withBase _ _⟩
                exact hs _ _ h1 (fun _ _ => rfl)
                  (by constructor <;> first | exact id | (intro h; simp [h]))
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
              obtain ⟨rfl, rfl⟩ := hco
              refine ⟨hle1, fun _ _ _ he => ?_⟩
              exact isCleanNoU32_callE (isPeepholeU32Name_objToData_b d) (by simp [isCleanNoU32List, he])
            · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hco
              exact False.elim (except_err_elim hco rfl)
          | irr | «enum» _ | obj =>
            dsimp only at hco
            obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hco (fun _ _ => rfl)
            obtain ⟨hle, hcl⟩ := coerceE_spec hm
            exact ⟨⟨hle, BFlagsLe.withBase _ _⟩, fun h1 h2 hd he => hcl h1 h2 hd he⟩
        | w64 =>
          cases r2 with
          | obj =>
            obtain ⟨_, s1, h1, hco⟩ := bBind_step_inv hco
            have hle1 : BStateLe st s1 := by
              have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                  (∀ s, fM s = .ok ((), { s with
                    needBigNat := true, needU64ToObj := true,
                    base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  BStateLe st s1 := fun _ hf hd => by
                rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                  by constructor <;> first | exact id | (intro _; rfl)⟩
              exact hs _ h1 (fun _ => rfl)
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            exact ⟨hle1, fun hc1 _ _ _ => by simp [isBigCoreRep, isNatCoreRep] at hc1⟩
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
            dsimp only at hco
            obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hco (fun _ _ => rfl)
            obtain ⟨hle, hcl⟩ := coerceE_spec hm
            exact ⟨⟨hle, BFlagsLe.withBase _ _⟩, fun h1 h2 hd he => hcl h1 h2 hd he⟩
        | data d =>
          cases r2 with
          | obj =>
            by_cases hv : cx.fast.validDataArr.getD d false = true
            · simp only [hv, ↓reduceIte] at hco
              obtain ⟨_, s1, h1, hco⟩ := bBind_step_inv hco
              have hle1 : BStateLe st s1 := by
                have hs : ∀ (fM : (Demand → Demand) → BLowerM Unit) (upd : Demand → Demand),
                    fM upd st = .ok ((), s1) →
                    (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
                    DemandLe st.base.demand (upd st.base.demand) →
                    BStateLe st s1 := fun _ _ hf hd hdl => by
                  rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                  exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hdl⟩, BFlagsLe.withBase _ _⟩
                exact hs _ _ h1 (fun _ _ => rfl)
                  (by constructor <;> first | exact id | (intro h; simp [h]))
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
              obtain ⟨rfl, rfl⟩ := hco
              refine ⟨hle1, fun _ _ _ he => ?_⟩
              exact isCleanNoU32_callE (isPeepholeU32Name_dataToObj_b d) (by simp [isCleanNoU32List, he])
            · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hco
              exact False.elim (except_err_elim hco rfl)
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
            dsimp only at hco
            obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hco (fun _ _ => rfl)
            obtain ⟨hle, hcl⟩ := coerceE_spec hm
            exact ⟨⟨hle, BFlagsLe.withBase _ _⟩, fun h1 h2 hd he => hcl h1 h2 hd he⟩
        | irr | nat _ | w8 | w16 | w32 | «enum» _ =>
          dsimp only at hco
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hco (fun _ _ => rfl)
          obtain ⟨hle, hcl⟩ := coerceE_spec hm
          exact ⟨⟨hle, BFlagsLe.withBase _ _⟩, fun h1 h2 hd he => hcl h1 h2 hd he⟩

theorem tArgBigRaw_spec {vm : BVarMap} {a : Arg} {st st' : BState} {e : Lower.Expr} {r : BigRep}
    (ha : tArgBigRaw vm a st = .ok ((e, r), st')) :
    BStateLe st st' ∧ isCleanNoU32 e = true ∧
    ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep r = true) := by
  cases a with
  | var x =>
    unfold tArgBigRaw at ha
    cases hl : vm.lookup x with
    | none => simp only [hl] at ha; exact False.elim (except_err_elim ha rfl)
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      refine ⟨BStateLe.refl _, rfl, fun hcore => ?_⟩
      have hm : (x, (nx, rx)) ∈ vm := by
        have aux : ∀ (l : BVarMap), l.lookup x = some (nx, rx) → (x, (nx, rx)) ∈ l := by
          intro l; induction l with
          | nil => intro h0; cases h0
          | cons hd tl ih =>
            intro h0; rcases hd with ⟨k, v⟩
            simp only [List.lookup_cons] at h0
            cases heq : (x == k) with
            | true =>
              simp only [heq, Option.some.injEq] at h0
              subst h0; rw [beq_iff_eq.mp heq]; exact List.mem_cons_self
            | false =>
              simp only [heq] at h0
              exact List.mem_cons_of_mem _ (ih h0)
        exact aux vm hl
      exact hcore _ hm
  | lit l =>
    cases l with
    | nat n =>
      unfold tArgBigRaw at ha
      by_cases hn : n < natLimit
      · simp only [hn, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
        exact ⟨BStateLe.refl _, rfl, fun _ => rfl⟩
      · simp only [hn, ↓reduceIte] at ha
        obtain ⟨_, s1, h1, ha⟩ := bBind_step_inv ha
        have hle1 : BStateLe st s1 := by
          have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
              (∀ s, fM s = .ok ((), { s with
                needBigNat := true,
                base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
              BStateLe st s1 := fun _ hf hd => by
            rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
            exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
              by constructor <;> first | exact id | (intro _; rfl)⟩
          exact hs _ h1 (fun _ => rfl)
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
        exact ⟨hle1, isCleanNoU32_natToKlimbsExpr n, fun _ => rfl⟩
    | str s =>
      unfold tArgBigRaw at ha
      obtain ⟨_, s1, h1, ha⟩ := bBind_step_inv ha
      have hle1 : BStateLe st s1 := by
        have hs : ∀ (fM : (Demand → Demand) → BLowerM Unit) (upd : Demand → Demand),
            fM upd st = .ok ((), s1) →
            (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
            DemandLe st.base.demand (upd st.base.demand) →
            BStateLe st s1 := fun _ _ hf hd hdl => by
          rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
          exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hdl⟩, BFlagsLe.withBase _ _⟩
        exact hs _ _ h1 (fun _ _ => rfl) (by constructor <;> first | exact id | (intro _; rfl))
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      exact ⟨hle1, isCleanNoU32_strE_b s, fun _ => rfl⟩
  | erased =>
    unfold tArgBigRaw at ha
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
    exact ⟨BStateLe.refl _, rfl, fun _ => rfl⟩

theorem tArgBigE_spec {cx : BigCx} {vm : BVarMap} {a : Arg} {target : BigRep}
    {st st' : BState} {e : Lower.Expr}
    (ha : tArgBigE cx vm a target st = .ok (e, st')) :
    BStateLe st st' ∧
    ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 e = true) := by
  unfold tArgBigE at ha
  have hFallback : ∀ {st0 st1 : BState} {e0 : Lower.Expr},
      (do let (e1, r1) ← tArgBigRaw vm a; coerceBigE cx r1 target e1) st0 = .ok (e0, st1) →
      BStateLe st0 st1 ∧
      ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
       datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
       isCleanNoU32 e0 = true) := by
    intro st0 st1 e0 hfb
    obtain ⟨⟨e1, r1⟩, sm, hraw, hco⟩ := bBind_step_inv hfb
    obtain ⟨hle1, hcl1, hcr1⟩ := tArgBigRaw_spec hraw
    obtain ⟨hle2, hcl2⟩ := coerceBigE_spec hco
    exact ⟨hle1.trans hle2, fun hvm ht hd => hcl2 (hcr1 hvm) ht hd hcl1⟩
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      cases target with
      | bigNat =>
        obtain ⟨_, s1, h1, ha⟩ := bBind_step_inv ha
        have hle1 : BStateLe st s1 := by
          have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
              (∀ s, fM s = .ok ((), { s with
                needBigNat := true,
                base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
              BStateLe st s1 := fun _ hf hd => by
            rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
            exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
              by constructor <;> first | exact id | (intro _; rfl)⟩
          exact hs _ h1 (fun _ => rfl)
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        exact ⟨hle1, fun _ _ _ => isCleanNoU32_natToKlimbsExpr n⟩
      | base rb =>
        cases rb with
        | w64 =>
          by_cases hn : n < 2 ^ 64
          · simp only [hn, ↓reduceIte] at ha
            obtain ⟨_, s1, h1, ha⟩ := bBind_step_inv ha
            have hle1 : BStateLe st s1 := by
              have hs : ∀ (fM : (Demand → Demand) → BLowerM Unit) (upd : Demand → Demand),
                  fM upd st = .ok ((), s1) →
                  (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
                  DemandLe st.base.demand (upd st.base.demand) →
                  BStateLe st s1 := fun _ _ hf hd hdl => by
                rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hdl⟩, BFlagsLe.withBase _ _⟩
              exact hs _ _ h1 (fun _ _ => rfl) (by constructor <;> first | exact id | (intro _; rfl))
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
            obtain ⟨rfl, rfl⟩ := ha
            exact ⟨hle1, fun _ ht _ => by simp [isBigCoreRep, isNatCoreRep] at ht⟩
          · simp only [hn, ↓reduceIte] at ha
            exact False.elim (except_err_elim ha rfl)
        | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj => exact hFallback ha
    | str _ => exact hFallback ha
  | var _ | erased => exact hFallback ha

private theorem bTrapE_poly_spec {cx : BigCx}
    (fDummy : Nat → BigCx → BigRep → BLowerM Lower.Expr)
    (fTrap : BigCx → BigRep → String → BLowerM Lower.Expr)
    (hTrapDef : ∀ r msg st, fTrap cx r msg st =
      (do let dv ← fDummy (cx.base.cert.datas.length + 2) cx r
          return seqE (.builtin (.assertEq (Lower.assertion msg)) [litE 0, litE 1]) dv) st)
    (hDummySpec : ∀ fuel r st e st', fDummy fuel cx r st = .ok (e, st') →
      BStateLe st st' ∧
      (isBigCoreRep r = true → datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
       fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
       isCleanNoU32 e = true))
    {r : BigRep} {msg : String} {st st' : BState} {e : Lower.Expr}
    (h : fTrap cx r msg st = .ok (e, st')) :
    isTrapExpr e ∧ BStateLe st st' ∧
    (isBigCoreRep r = true → datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
     isCleanNoU32 e = true) := by
  rw [hTrapDef] at h
  obtain ⟨dv, s1, hdv, h⟩ := bBind_step_inv h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hle, hcl⟩ := hDummySpec _ r st dv s1 hdv
  refine ⟨⟨msg, dv, rfl⟩, hle, fun hr hd hfok => ?_⟩
  simp [seqE, litE, isCleanNoU32, isCleanNoU32List, isSimplePat, hcl hr hd hfok]

private abbrev bLiftPub {α : Type} (x : Except String α) : BLowerM α :=
  fun s => match x with | .ok a => .ok (a, s) | .error e => .error e

private abbrev bMarkPub (upd : Demand → Demand) : BLowerM Unit :=
  fun s => .ok ((), { s with base := { s.base with demand := upd s.base.demand } })

private abbrev bMarkBigNatPub : BLowerM Unit :=
  fun s => .ok ((), { s with
    needBigNat := true,
    base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })

private abbrev bFreshLocalPub : BLowerM String :=
  fun s => .ok (localName s.base.nextLocal,
    { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })

private theorem map_fst_zipIdx_b {α : Type} : ∀ (l : List α) (n : Nat), (l.zipIdx n).map Prod.fst = l
  | [], _ => rfl
  | a :: tl, n => congrArg (a :: ·) (map_fst_zipIdx_b tl (n + 1))

private theorem dummyOfBigRepAux_poly_spec {cx : BigCx}
    (fDummy : Nat → BigCx → BigRep → BLowerM Lower.Expr)
    (fMarkBig : BLowerM Unit) (fMark : (Demand → Demand) → BLowerM Unit)
    (fLift : {α : Type} → Except String α → BLowerM α)
    (hMarkBig : ∀ s, fMarkBig s = .ok ((), { s with
      needBigNat := true,
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } }))
    (hMark : ∀ u s, fMark u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } }))
    (hLift : ∀ {α : Type} (x : Except String α) s, fLift x s =
      match x with | .ok a => .ok (a, s) | .error e => .error e)
    (hDef : ∀ fuel r st, fDummy fuel cx r st =
      (match r with
       | .bigNat => do fMarkBig; return callE "KernelPrim::klimbs_nil" []
       | .base .irr => pure (.tuple [])
       | .base (.nat _) | .base .w8 | .base .w16 => pure (litE 0)
       | .base .w32 => pure (callE "UInt32::from_field" [litE 0])
       | .base .w64 => do fMark fun d => { d with needU64Bitwise := true }; pure (callE "UInt64::from_field" [litE 0])
       | .base (.enum ind) => do
         let some (k :: _) := cx.base.cert.enum? ind | fLift (throw s!"dummy: empty enum {ind}")
         let some (idx, e) := cx.fast.ctorEntry? cx.base.P k | fLift (throw "dummy: missing enum ctor")
         return .construct (enumName ind) (some []) (ctorNameOf idx e.key) []
       | .base (.data d) =>
         match fuel with
         | 0 => fLift (throw s!"dummy: data {d} exceeded depth")
         | fuel' + 1 => do
           let some D := cx.fast.datasArr[d]? | fLift (throw s!"dummy: missing data {d}")
           let indexed : List ((CtorKey × List Shape) × Nat) := D.ctors.zipIdx
           let basePick :=
             indexed.find? (fun (((_, fl), _) : (CtorKey × List Shape) × Nat) =>
               fl.all fun s => match cx.fast.repOf s with | .data _ => false | _ => true)
             |>.orElse fun _ =>
               indexed.find? (fun (((_, fl), _) : (CtorKey × List Shape) × Nat) => fl.all fun s => cx.fast.repOf s != Rep.data d)
           let some ((k, fl), ci) := basePick
             | fLift (throw s!"dummy: data {d} has no base constructor")
           let some (idx, e) := cx.fast.ctorEntry? cx.base.P k | fLift (throw "dummy: missing data ctor")
           let args ← fl.zipIdx.mapM fun (s, fi) => do
             let fr := cx.dataFieldRep d ci fi s
             let dv ← fDummy fuel' cx fr
             return if cx.dataFieldNeedsPtr d fr then (Aiur.Generic.Expr.store dv) else dv
           let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx e.key) args
           return if cx.isPtrData d then Aiur.Generic.Expr.store node else node
       | .base .obj => do fMark fun d => { d with needObj := true }; pure erasedE) st) :
    ∀ fuel r st e st', fDummy fuel cx r st = .ok (e, st') →
      BStateLe st st' ∧
      (isBigCoreRep r = true → datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
       fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
       isCleanNoU32 e = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r st e st' h
    rw [hDef] at h
    cases r with
    | bigNat =>
      obtain ⟨_, s1, h1, h⟩ := bBind_step_inv h
      rw [hMarkBig] at h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
        by constructor <;> first | exact id | (intro _; rfl)⟩,
        fun _ _ _ => by simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name]⟩
    | base rb =>
      cases rb with
      | irr | nat _ | w8 | w16 =>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨BStateLe.refl _, fun _ _ _ => rfl⟩
      | w32 =>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨BStateLe.refl _, fun hr _ _ => by simp [isBigCoreRep, isNatCoreRep] at hr⟩
      | w64 =>
        obtain ⟨_, s1, h1, h⟩ := bBind_step_inv h
        rw [hMark] at h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
          BFlagsLe.withBase _ _⟩, fun hr _ _ => by simp [isBigCoreRep, isNatCoreRep] at hr⟩
      | «enum» ind =>
        cases he : cx.base.cert.enum? ind with
        | none => simp only [he] at h; exact False.elim (bLift_throw_elim h hLift)
        | some ks =>
          cases ks with
          | nil => simp only [he] at h; exact False.elim (bLift_throw_elim h hLift)
          | cons k _ =>
            simp only [he] at h
            cases hc : cx.fast.ctorEntry? cx.base.P k with
            | none => simp only [hc] at h; exact False.elim (bLift_throw_elim h hLift)
            | some ie =>
              simp only [hc, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨BStateLe.refl _, fun _ _ _ => rfl⟩
      | data d => exact False.elim (bLift_throw_elim h hLift)
      | obj =>
        obtain ⟨_, s1, h1, h⟩ := bBind_step_inv h
        rw [hMark] at h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
          BFlagsLe.withBase _ _⟩, fun _ _ _ => by simp [erasedE, mk, isCleanNoU32, isCleanNoU32List]⟩
  | succ fuel' ih =>
    intro r st e st' h
    rw [hDef] at h
    cases r with
    | bigNat =>
      obtain ⟨_, s1, h1, h⟩ := bBind_step_inv h
      rw [hMarkBig] at h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
        by constructor <;> first | exact id | (intro _; rfl)⟩,
        fun _ _ _ => by simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name]⟩
    | base rb =>
      cases rb with
      | irr | nat _ | w8 | w16 =>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨BStateLe.refl _, fun _ _ _ => rfl⟩
      | w32 =>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨BStateLe.refl _, fun hr _ _ => by simp [isBigCoreRep, isNatCoreRep] at hr⟩
      | w64 =>
        obtain ⟨_, s1, h1, h⟩ := bBind_step_inv h
        rw [hMark] at h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
          BFlagsLe.withBase _ _⟩, fun hr _ _ => by simp [isBigCoreRep, isNatCoreRep] at hr⟩
      | «enum» ind =>
        cases he : cx.base.cert.enum? ind with
        | none => simp only [he] at h; exact False.elim (bLift_throw_elim h hLift)
        | some ks =>
          cases ks with
          | nil => simp only [he] at h; exact False.elim (bLift_throw_elim h hLift)
          | cons k _ =>
            simp only [he] at h
            cases hc : cx.fast.ctorEntry? cx.base.P k with
            | none => simp only [hc] at h; exact False.elim (bLift_throw_elim h hLift)
            | some ie =>
              simp only [hc, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨BStateLe.refl _, fun _ _ _ => rfl⟩
      | obj =>
        obtain ⟨_, s1, h1, h⟩ := bBind_step_inv h
        rw [hMark] at h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
          BFlagsLe.withBase _ _⟩, fun _ _ _ => by simp [erasedE, mk, isCleanNoU32, isCleanNoU32List]⟩
      | data d =>
        cases hD : cx.fast.datasArr[d]? with
        | none => simp only [hD] at h; exact False.elim (bLift_throw_elim h hLift)
        | some D =>
          simp only [hD] at h
          set indexed : List ((CtorKey × List Shape) × Nat) := D.ctors.zipIdx
          set basePick :=
            indexed.find? (fun (((_, fl), _) : (CtorKey × List Shape) × Nat) =>
              fl.all fun s => match cx.fast.repOf s with | .data _ => false | _ => true)
            |>.orElse fun _ =>
              indexed.find? (fun (((_, fl), _) : (CtorKey × List Shape) × Nat) => fl.all fun s => cx.fast.repOf s != Rep.data d)
          cases hbp : basePick with
          | none => simp only [hbp] at h; exact False.elim (bLift_throw_elim h hLift)
          | some p =>
            rcases p with ⟨⟨k, fl⟩, ci⟩
            simp only [hbp] at h
            cases hce : cx.fast.ctorEntry? cx.base.P k with
            | none => simp only [hce] at h; exact False.elim (bLift_throw_elim h hLift)
            | some ie =>
              rcases ie with ⟨idx, entry⟩
              simp only [hce] at h
              obtain ⟨args, sArgs, hmap, h⟩ := bBind_step_inv h
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hStepLe : ∀ sf ∈ fl.zipIdx, ∀ s0 a0 s1,
                  (do let fr := cx.dataFieldRep d ci sf.2 sf.1
                      let dv ← fDummy fuel' cx fr
                      return if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store dv else dv) s0 = .ok (a0, s1) →
                  BStateLe s0 s1 := by
                intro sf _ s0 a0 s1 hm
                obtain ⟨dv, sm, hdv, hm⟩ := bBind_step_inv hm
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                obtain ⟨_, rfl⟩ := hm
                exact (ih _ _ _ _ hdv).1
              obtain ⟨hleArgs, _, hallArgs⟩ := mem_mapM_stateT_B hStepLe hmap
              refine ⟨hleArgs, fun _ hdatas hfok => ?_⟩
              have hmemIdx : ((k, fl), ci) ∈ indexed := by
                dsimp only [basePick] at hbp
                cases hf1 : indexed.find? (fun (((_, fl), _) : (CtorKey × List Shape) × Nat) =>
                    fl.all fun s => match cx.fast.repOf s with | .data _ => false | _ => true) with
                | some q =>
                  simp only [hf1, Option.orElse_some, Option.some.injEq] at hbp
                  subst hbp; exact List.mem_of_find?_eq_some hf1
                | none =>
                  simp only [hf1, Option.orElse_none] at hbp
                  exact List.mem_of_find?_eq_some hbp
              have hctMem : (k, fl) ∈ D.ctors := by
                have hzip : (D.ctors.zipIdx).map Prod.fst = D.ctors := map_fst_zipIdx_b _ 0
                rw [← hzip]; exact List.mem_map.mpr ⟨((k, fl), ci), hmemIdx, rfl⟩
              have hdLt : d < cx.base.cert.datas.length := by
                simp only [fastRepEnvOk, Bool.and_eq_true, beq_iff_eq] at hfok
                have hdA : d < cx.fast.datasArr.size := (Array.getElem?_eq_some_iff.mp hD).1
                omega
              obtain ⟨D2, hD2⟩ : ∃ D2, cx.base.cert.data? d = some D2 :=
                ⟨cx.base.cert.datas[d]'hdLt, List.getElem?_eq_getElem hdLt⟩
              have hctEq := fastRepEnvOk_datasArr_ctors hfok hD hD2
              have hctMem2 : (k, fl) ∈ D2.ctors := hctEq ▸ hctMem
              have hargsClean : isCleanNoU32List args = true := by
                have aux : ∀ (ls : List (Shape × Nat)) (s0 s1 : BState) (es : List Lower.Expr),
                    (∀ sf ∈ ls, sf.1 ∈ fl) →
                    ls.mapM (m := BLowerM) (fun (s, fi) => do
                      let fr := cx.dataFieldRep d ci fi s
                      let dv ← fDummy fuel' cx fr
                      return if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store dv else dv) s0 = .ok (es, s1) →
                    isCleanNoU32List es = true := by
                  intro ls; induction ls with
                  | nil =>
                    intro _ _ _ _ hm
                    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                      Except.ok.injEq, Prod.mk.injEq] at hm
                    obtain ⟨rfl, _⟩ := hm; rfl
                  | cons hd tl iht =>
                    intro s0 s1 es hsub hm
                    rw [List.mapM_cons] at hm
                    obtain ⟨a1, sm1, h1, hm⟩ := bBind_step_inv hm
                    obtain ⟨es2, sm2, h2, hm⟩ := bBind_step_inv hm
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                    obtain ⟨rfl, _⟩ := hm
                    obtain ⟨dv, sm0, hdv, h1⟩ := bBind_step_inv h1
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
                    obtain ⟨rfl, _⟩ := h1
                    have hshMem := hsub hd List.mem_cons_self
                    obtain ⟨hrepEq, hcoreRep⟩ := (fastRepEnvOk_dataField hfok hD2 hctMem2).2 hd.1 hshMem
                    have hfrCore : isBigCoreRep (cx.dataFieldRep d ci hd.2 hd.1) = true := by
                      unfold BigCx.dataFieldRep
                      rw [hrepEq]
                      cases hrr : repOf cx.base.P cx.base.cert cx.base.feat hd.1 with
                      | nat _ => by_cases hb : cx.bigPlan.isBigDataField d ci hd.2 = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
                      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
                        rw [hrr] at hcoreRep; exact hcoreRep
                    have hdvCl := (ih _ _ _ _ hdv).2 hfrCore hdatas hfok
                    have htlCl := iht sm1 sm2 es2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) h2
                    simp only [isCleanNoU32List, htlCl, Bool.and_true]
                    split <;> simp [isCleanNoU32, hdvCl]
                exact aux fl.zipIdx st sArgs args (fun sf hsf => by
                  have hzip : fl.zipIdx.map Prod.fst = fl := map_fst_zipIdx_b _ 0
                  rw [← hzip]; exact List.mem_map.mpr ⟨sf, hsf, rfl⟩) hmap
              split <;> simp [isCleanNoU32, hargsClean]

private theorem bTrapE_ok_inv {cx : BigCx}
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
    isTrapExpr e0 ∧ BStateLe s0 s1 ∧
    (isBigCoreRep r0 = true → datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
     isCleanNoU32 e0 = true) :=
  bTrapE_poly_spec fDummy fTrap hTrapDef
    (dummyOfBigRepAux_poly_spec fDummy bMarkBigNatPub bMarkPub (@bLiftPub)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hDummyDef) h

private theorem tPrimE_w8_spec {cx : TCx} {vm : TVarMap} {wop : Src.WordOp} {as : List Arg}
    {target : Rep} {st st' : TState} {res : Lower.Expr}
    (hwop : wop = .ofNat ∨ wop = .land ∨ wop = .lor ∨ wop = .xor)
    (hprim : TypedLower.tPrimE cx vm (.word .w8 wop) as target st = .ok (res, st')) :
    TStateLe st st' ∧
    ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) → isNatCoreRep target = true →
     datasNatCoreReps cx.P cx.cert cx.feat = true →
     isCleanNoU32 res = true) := by
  rcases hwop with rfl | rfl | rfl | rfl
  · unfold TypedLower.tPrimE at hprim
    dsimp only at hprim
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
    · exact False.elim (except_err_elim hprim rfl)
    · have hNonNat : ∀ (a0 : Arg),
          (do let (ea, ra) ← TypedLower.tArgRaw cx vm a0
              let xa ← TypedLower.coerceE cx ra (.nat natLimit) ea
              if ra.isFieldNat && ra.fieldBound ≤ 256 then
                TypedLower.coerceE cx .w8 target xa
              else
                (fun s => .ok ((), { s with demand := { s.demand with
                  needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                  needCheckU24 := true, needSubBorrow56 := true } })) >>= fun _ =>
                TypedLower.coerceE cx .w8 target (.project (callE "divmod_256_56" [xa]) 1)) st = .ok (res, st') →
          TStateLe st st' ∧
          ((∀ p ∈ vm, isNatCoreRep p.2.2 = true) → isNatCoreRep target = true →
           datasNatCoreReps cx.P cx.cert cx.feat = true → isCleanNoU32 res = true) := by
        intro a0 hp0
        simp only [bind, StateT.bind, Except.bind] at hp0
        cases h1 : TypedLower.tArgRaw cx vm a0 st with
        | error _ => simp [h1] at hp0
        | ok p1 =>
          rcases p1 with ⟨⟨ea, ra⟩, s1⟩; simp only [h1] at hp0
          cases h2 : TypedLower.coerceE cx ra (.nat natLimit) ea s1 with
          | error _ => simp [h2] at hp0
          | ok p2 =>
            rcases p2 with ⟨xa, s2⟩; simp only [h2] at hp0
            obtain ⟨hle1, hcl1, hcr1⟩ := tArgRaw_spec h1
            obtain ⟨hle2, hcl2⟩ := coerceE_spec h2
            by_cases hc : (ra.isFieldNat && decide (ra.fieldBound ≤ 256)) = true
            · simp only [hc, ↓reduceIte] at hp0
              obtain ⟨hle3, hcl3⟩ := coerceE_spec hp0
              exact ⟨(hle1.trans hle2).trans hle3, fun hvm ht hd =>
                hcl3 rfl ht hd (hcl2 (hcr1 hvm) rfl hd hcl1)⟩
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp0
              obtain ⟨hle3, hcl3⟩ := coerceE_spec hp0
              have hleM : TStateLe s2 { s2 with demand := { s2.demand with
                  needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                  needCheckU24 := true, needSubBorrow56 := true } } :=
                ⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩
              refine ⟨((hle1.trans hle2).trans hleM).trans hle3, fun hvm ht hd => ?_⟩
              apply hcl3 rfl ht hd
              simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name,
                hcl2 (hcr1 hvm) rfl hd hcl1]
      cases a with
      | lit l =>
        cases l with
        | nat n =>
          obtain ⟨hle, hcl⟩ := coerceE_spec hprim
          exact ⟨hle, fun _ ht hd => hcl rfl ht hd rfl⟩
        | str s => exact hNonNat (.lit (.str s)) hprim
      | var x => exact hNonNat (.var x) hprim
      | erased => exact hNonNat .erased hprim
    · exact False.elim (except_err_elim hprim rfl)
  all_goals
    unfold TypedLower.tPrimE at hprim
    dsimp only at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · exact False.elim (except_err_elim hprim rfl)
    · exact False.elim (except_err_elim hprim rfl)
    · simp only [bind, StateT.bind, Except.bind] at hprim
      cases h1 : TypedLower.tArgE cx vm a .w8 st with
      | error _ => simp [h1] at hprim
      | ok p1 =>
        rcases p1 with ⟨xa, s1⟩; simp only [h1] at hprim
        cases h2 : TypedLower.tArgE cx vm b .w8 s1 with
        | error _ => simp [h2] at hprim
        | ok p2 =>
          rcases p2 with ⟨xb, s2⟩; simp only [h2] at hprim
          obtain ⟨hle1, hcl1⟩ := tArgE_spec h1
          obtain ⟨hle2, hcl2⟩ := tArgE_spec h2
          have hleM : TStateLe s2 { s2 with demand := { s2.demand with needU64Bitwise := true } } :=
            ⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩
          obtain ⟨hle3, hcl3⟩ := coerceE_spec hprim
          refine ⟨((hle1.trans hle2).trans hleM).trans hle3, fun hvm ht hd => ?_⟩
          apply hcl3 rfl ht hd
          simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name,
            hcl1 hvm rfl hd, hcl2 hvm rfl hd]
    · exact False.elim (except_err_elim hprim rfl)

private theorem wrapBigBool_ok_inv {cx : BigCx}
    {fWrap : BigCx → Lower.Expr → BigRep → BLowerM Lower.Expr}
    {condE res : Lower.Expr} {target : BigRep} {st st' : BState}
    (h : fWrap cx condE target st = .ok (res, st'))
    (hDef : ∀ condE target st, fWrap cx condE target st =
      ((match target with
       | .base (.enum ind) =>
         match cx.base.boolEnum? with
         | some (bind, tt, ff) =>
           if bind == ind then
             return matchE condE
               [(.literal 0, .construct (enumName ind) (some []) ff []),
                (.wildcard, .construct (enumName ind) (some []) tt [])]
           else bLiftPub (throw "wrapBigBool: enum mismatch")
         | none => bLiftPub (throw "wrapBigBool: Bool enum missing")
       | .base .obj => do
         bMarkPub fun d => { d with needObj := true }
         let some (tt, ff) := (Lower.Cx.mk cx.base.P).boolNames
           | bLiftPub (throw "wrapBigBool: Bool pins missing")
         return matchE condE [(.literal 0, mk ff []), (.wildcard, mk tt [])]
       | _ => bLiftPub (throw s!"wrapBigBool: unexpected target rep {reprStr target}")) : BLowerM Lower.Expr) st) :
    BStateLe st st' ∧ (isCleanNoU32 condE = true → isCleanNoU32 res = true) := by
  rw [hDef] at h
  cases target with
  | bigNat => exact False.elim (except_err_elim h rfl)
  | base rb =>
    cases rb with
    | «enum» ind =>
      cases hb : cx.base.boolEnum? with
      | none => simp only [hb] at h; exact False.elim (except_err_elim h rfl)
      | some triple =>
        rcases triple with ⟨bind, tt, ff⟩
        simp only [hb] at h
        by_cases heq : (bind == ind) = true
        · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨BStateLe.refl _, fun hc => by
            simp [matchE, isCleanNoU32, isCleanNoU32Arms, isCleanNoU32List, isSimplePat, hc]⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
          exact False.elim (except_err_elim h rfl)
    | obj =>
      obtain ⟨_, s1, h1, h⟩ := bBind_step_inv h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨_, rfl⟩ := h1
      have hle1 : BStateLe st { st with base := { st.base with demand := { st.base.demand with needObj := true } } } :=
        ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩, BFlagsLe.withBase _ _⟩
      cases hbn : (Lower.Cx.mk cx.base.P).boolNames with
      | none => simp only [hbn] at h; exact False.elim (except_err_elim h rfl)
      | some tf =>
        rcases tf with ⟨tt, ff⟩
        simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hle1, fun hc => by
          simp [matchE, mk, isCleanNoU32, isCleanNoU32Arms, isCleanNoU32List, isSimplePat, hc]⟩
    | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
      exact False.elim (except_err_elim h rfl)

private theorem withUnboxedWordArgs_w8_false_spec {cx : BigCx}
    (as0 : List Arg) (vm0 : BVarMap) (rev0 : List Arg) (s0 : BState)
    (e0 : Lower.Expr) (s1 : BState)
    (fGo : BVarMap → List Arg → List Arg → BLowerM Lower.Expr)
    (k : BVarMap → List Arg → BLowerM Lower.Expr)
    (hN : ∀ vm' revAs s, fGo vm' revAs [] s = k vm' revAs.reverse s)
    (hC : ∀ vm' revAs a rest s, fGo vm' revAs (a :: rest) s =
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
    (hk : ∀ vm' as' s e' s', as'.length ≥ 2 → k vm' as' s = .ok (e', s') → False)
    (hlen : rev0.length + as0.length ≥ 2)
    (h0 : fGo vm0 rev0 as0 s0 = .ok (e0, s1)) : False := by
  induction as0 generalizing vm0 rev0 s0 e0 s1 with
  | nil =>
    rw [hN] at h0; exact hk _ _ _ _ _ (by simp only [List.length_reverse, List.length_nil] at hlen ⊢; omega) h0
  | cons a tl ih =>
    rw [hC] at h0
    cases a with
    | lit _ | erased => exact ih _ _ _ _ _ (by simp only [List.length_cons] at hlen ⊢; omega) h0
    | var x =>
      cases hl : vm0.lookup x with
      | none => simp only [hl] at h0; exact ih _ _ _ _ _ (by simp only [List.length_cons] at hlen ⊢; omega) h0
      | some nr =>
        rcases nr with ⟨nx, rx⟩
        cases rx with
        | bigNat =>
          simp only [hl] at h0
          obtain ⟨_, _, _, h0⟩ := bBind_step_inv h0
          obtain ⟨_, _, _, h0⟩ := bBind_step_inv h0
          obtain ⟨_, _, hb0, _⟩ := bBind_step_inv h0
          exact ih _ _ _ _ _ (by simp only [List.length_cons] at hlen ⊢; omega) hb0
        | base rb =>
          cases rb with
          | obj =>
            simp only [hl] at h0
            obtain ⟨_, _, _, h0⟩ := bBind_step_inv h0
            obtain ⟨_, _, _, h0⟩ := bBind_step_inv h0
            obtain ⟨_, _, hb0, _⟩ := bBind_step_inv h0
            exact ih _ _ _ _ _ (by simp only [List.length_cons] at hlen ⊢; omega) hb0
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
            simp only [hl] at h0; exact ih _ _ _ _ _ (by simp only [List.length_cons] at hlen ⊢; omega) h0

private theorem withUnboxedWordArgs_w8_spec {cx : BigCx} {target : BigRep}
    (as0 : List Arg) (vm0 : BVarMap) (rev0 : List Arg) (s0 : BState)
    (e0 : Lower.Expr) (s1 : BState)
    (fGo : BVarMap → List Arg → List Arg → BLowerM Lower.Expr)
    (k : BVarMap → List Arg → BLowerM Lower.Expr)
    (hN : ∀ vm' revAs s, fGo vm' revAs [] s = k vm' revAs.reverse s)
    (hC : ∀ vm' revAs a rest s, fGo vm' revAs (a :: rest) s =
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
    (hk : ∀ vm' as' s e' s', k vm' as' s = .ok (e', s') →
      BStateLe s s' ∧
      ((∀ p ∈ vm', isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
       datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
       isCleanNoU32 e' = true))
    (h0 : fGo vm0 rev0 as0 s0 = .ok (e0, s1)) :
    BStateLe s0 s1 ∧
    ((∀ p ∈ vm0, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 e0 = true) := by
  induction as0 generalizing vm0 rev0 s0 e0 s1 with
  | nil =>
    rw [hN] at h0; exact hk _ _ _ _ _ h0
  | cons a tl ih =>
    rw [hC] at h0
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
          obtain ⟨ux, s2, hux, h0⟩ := bBind_step_inv h0
          obtain ⟨unb, s3, hunb, h0⟩ := bBind_step_inv h0
          obtain ⟨b0, s4, hb0, h0⟩ := bBind_step_inv h0
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          simp only [Except.ok.injEq, Prod.mk.injEq] at hux
          obtain ⟨rfl, rfl⟩ := hux
          have hleF : BStateLe s0 { s0 with base := { s0.base with nextLocal := s0.base.nextLocal + 1 } } :=
            ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
          obtain ⟨hleU, hclU⟩ := coerceBigE_spec hunb
          obtain ⟨hleB, hclB⟩ := ih _ _ _ _ _ hb0
          refine ⟨(hleF.trans hleU).trans hleB, fun hvm0 ht hd => ?_⟩
          have hvm' : ∀ p ∈ ((x, localName s0.base.nextLocal, .base .w8) :: vm0), isBigCoreRep p.2.2 = true := by
            intro p hp; rcases List.mem_cons.mp hp with rfl | hm
            · rfl
            · exact hvm0 p hm
          simp [letE, isCleanNoU32, isSimplePat, hclU rfl rfl hd rfl, hclB hvm' ht hd]
        | base rb =>
          cases rb with
          | obj =>
            simp only [hl] at h0
            obtain ⟨ux, s2, hux, h0⟩ := bBind_step_inv h0
            obtain ⟨unb, s3, hunb, h0⟩ := bBind_step_inv h0
            obtain ⟨b0, s4, hb0, h0⟩ := bBind_step_inv h0
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            simp only [Except.ok.injEq, Prod.mk.injEq] at hux
            obtain ⟨rfl, rfl⟩ := hux
            have hleF : BStateLe s0 { s0 with base := { s0.base with nextLocal := s0.base.nextLocal + 1 } } :=
              ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
            obtain ⟨hleU, hclU⟩ := coerceBigE_spec hunb
            obtain ⟨hleB, hclB⟩ := ih _ _ _ _ _ hb0
            refine ⟨(hleF.trans hleU).trans hleB, fun hvm0 ht hd => ?_⟩
            have hvm' : ∀ p ∈ ((x, localName s0.base.nextLocal, .base .w8) :: vm0), isBigCoreRep p.2.2 = true := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hm
              · rfl
              · exact hvm0 p hm
            simp [letE, isCleanNoU32, isSimplePat, hclU rfl rfl hd rfl, hclB hvm' ht hd]
          | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | data _ =>
            simp only [hl] at h0; exact ih _ _ _ _ _ h0

private theorem withUnboxedWordArgs_w8_false_inv {cx : BigCx}
    {fW : BigCx → BVarMap → Src.Width → List Arg → (BVarMap → List Arg → BLowerM Lower.Expr) → BLowerM Lower.Expr}
    {fGo : BVarMap → List Arg → List Arg → BLowerM Lower.Expr}
    {vm : BVarMap} {as : List Arg} {k : BVarMap → List Arg → BLowerM Lower.Expr}
    {s0 s1 : BState} {e0 : Lower.Expr}
    (h0 : fW cx vm .w8 as k s0 = .ok (e0, s1))
    (hW : fW cx vm .w8 as k s0 = fGo vm [] as s0)
    (hN : ∀ vm' revAs s, fGo vm' revAs [] s = k vm' revAs.reverse s)
    (hC : ∀ vm' revAs a rest s, fGo vm' revAs (a :: rest) s =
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
    (hk : ∀ vm' as' s e' s', as'.length ≥ 2 → k vm' as' s = .ok (e', s') → False)
    (hlen : as.length ≥ 2) : False :=
  withUnboxedWordArgs_w8_false_spec as vm [] s0 e0 s1 fGo k hN hC hk (by simpa using hlen) (hW ▸ h0)

private theorem withUnboxedWordArgs_w8_ok_inv {cx : BigCx} {target : BigRep}
    {fW : BigCx → BVarMap → Src.Width → List Arg → (BVarMap → List Arg → BLowerM Lower.Expr) → BLowerM Lower.Expr}
    {fGo : BVarMap → List Arg → List Arg → BLowerM Lower.Expr}
    {vm : BVarMap} {as : List Arg} {k : BVarMap → List Arg → BLowerM Lower.Expr}
    {s0 s1 : BState} {e0 : Lower.Expr}
    (h0 : fW cx vm .w8 as k s0 = .ok (e0, s1))
    (hW : fW cx vm .w8 as k s0 = fGo vm [] as s0)
    (hN : ∀ vm' revAs s, fGo vm' revAs [] s = k vm' revAs.reverse s)
    (hC : ∀ vm' revAs a rest s, fGo vm' revAs (a :: rest) s =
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
    (hk : ∀ vm' as' s e' s', k vm' as' s = .ok (e', s') →
      BStateLe s s' ∧
      ((∀ p ∈ vm', isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
       datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
       isCleanNoU32 e' = true)) :
    BStateLe s0 s1 ∧
    ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 e0 = true) :=
  withUnboxedWordArgs_w8_spec as vm [] s0 e0 s1 fGo k hN hC hk (hW ▸ h0)

private theorem bvmBaseCore_of_core {vm : BVarMap}
    (hvm : ∀ p ∈ vm, isBigCoreRep p.2.2 = true) :
    ∀ p ∈ bvmToTvmPub vm, isNatCoreRep p.2.2 = true := by
  intro p hp
  obtain ⟨⟨v, nm, br⟩, hm, rfl⟩ := List.mem_map.mp hp
  have hbr := hvm _ hm
  cases br with
  | bigNat => rfl
  | base rb => exact hbr

private theorem bMarkBigLe_inv {fM : BLowerM Unit} {s0 s1 : BState}
    (hf : fM s0 = .ok ((), s1))
    (hd : ∀ s, fM s = .ok ((), { s with
      needBigNat := true,
      base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) :
    BStateLe s0 s1 := by
  rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
  exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
    by constructor <;> first | exact id | (intro _; rfl)⟩

private theorem bMarkK2OLe_inv {fM : BLowerM Unit} {s0 s1 : BState}
    (hf : fM s0 = .ok ((), s1))
    (hd : ∀ s, fM s = .ok ((), { s with
      needBigNat := true, needKlimbsToObj := true,
      base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) :
    BStateLe s0 s1 := by
  rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
  exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
    by constructor <;> first | exact id | (intro _; rfl)⟩

private theorem bMarkO2KLe_inv {fM : BLowerM Unit} {s0 s1 : BState}
    (hf : fM s0 = .ok ((), s1))
    (hd : ∀ s, fM s = .ok ((), { s with
      needBigNat := true, needObjToKlimbs := true,
      base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) :
    BStateLe s0 s1 := by
  rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
  exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
    by constructor <;> first | exact id | (intro _; rfl)⟩

private theorem bMarkDemLe_inv {fM : (Demand → Demand) → BLowerM Unit} {upd : Demand → Demand} {s0 s1 : BState}
    (hf : fM upd s0 = .ok ((), s1))
    (hd : ∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } }))
    (hdl : DemandLe s0.base.demand (upd s0.base.demand)) :
    BStateLe s0 s1 := by
  rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
  exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hdl⟩, BFlagsLe.withBase _ _⟩

private theorem bMarkStLe_inv {fM : (BState → BState) → BLowerM Unit} {upd : BState → BState} {s0 s1 : BState}
    (hf : fM upd s0 = .ok ((), s1))
    (hd : ∀ u s, fM u s = .ok ((), u s))
    (hle : BStateLe s0 (upd s0)) :
    BStateLe s0 s1 := by
  rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
  exact hle

private theorem tPrimBigE_bigArg1_spec {cx : BigCx} {vm : BVarMap} {target : BigRep}
    {fNm : String} {a0 : Arg} {s1 st' : BState} {res : Lower.Expr}
    (hp : (tArgBigE cx vm a0 .bigNat >>= fun xa =>
      pure (callE fNm [xa]) >>= fun r0 =>
      coerceBigE cx .bigNat target r0) s1 = .ok (res, st'))
    (hfn : isPeepholeU32Name fNm = false) :
    BStateLe s1 st' ∧
    ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 res = true) := by
  obtain ⟨xa, s2, hxa, hp⟩ := bBind_step_inv hp
  obtain ⟨r0, s3, hr0, hco⟩ := bBind_step_inv hp
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr0
  obtain ⟨rfl, rfl⟩ := hr0
  obtain ⟨hleA, hclA⟩ := tArgBigE_spec hxa
  obtain ⟨hleC, hclC⟩ := coerceBigE_spec hco
  exact ⟨hleA.trans hleC, fun hvm ht hd =>
    hclC rfl ht hd (isCleanNoU32_callE hfn (by simp [isCleanNoU32List, hclA hvm rfl hd]))⟩

private theorem tPrimBigE_bigArg2_spec {cx : BigCx} {vm : BVarMap} {target : BigRep}
    {fNm : String} {a0 b0 : Arg} {s1 st' : BState} {res : Lower.Expr}
    (hp : (tArgBigE cx vm a0 .bigNat >>= fun xa =>
      tArgBigE cx vm b0 .bigNat >>= fun xb =>
      pure (callE fNm [xa, xb]) >>= fun r0 =>
      coerceBigE cx .bigNat target r0) s1 = .ok (res, st'))
    (hfn : isPeepholeU32Name fNm = false) :
    BStateLe s1 st' ∧
    ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 res = true) := by
  obtain ⟨xa, s2, hxa, hp⟩ := bBind_step_inv hp
  obtain ⟨xb, s3, hxb, hp⟩ := bBind_step_inv hp
  obtain ⟨r0, s4, hr0, hco⟩ := bBind_step_inv hp
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr0
  obtain ⟨rfl, rfl⟩ := hr0
  obtain ⟨hleA, hclA⟩ := tArgBigE_spec hxa
  obtain ⟨hleB, hclB⟩ := tArgBigE_spec hxb
  obtain ⟨hleC, hclC⟩ := coerceBigE_spec hco
  exact ⟨(hleA.trans hleB).trans hleC, fun hvm ht hd =>
    hclC rfl ht hd (isCleanNoU32_callE hfn (by simp [isCleanNoU32List, hclA hvm rfl hd, hclB hvm rfl hd]))⟩

private theorem tPrimBigE_obj1_spec {cx : BigCx} {vm : BVarMap} {target : BigRep}
    {fNm : String} {a0 b0 : Arg} {fK2O fO2K : BLowerM Unit}
    {fM : (BState → BState) → BLowerM Unit} {u : BState → BState}
    {st st' : BState} {res : Lower.Expr}
    (hp : (fK2O >>= fun _ => fO2K >>= fun _ =>
      tArgBigE cx vm a0 (.base .obj) >>= fun xa =>
      tArgBigE cx vm b0 (.base .obj) >>= fun xb =>
      fM u >>= fun _ =>
      pure fNm >>= fun fnName =>
      coerceBigE cx (.base .obj) target (callE fnName [xa, xb])) st = .ok (res, st'))
    (hfn : isPeepholeU32Name fNm = false)
    (hK : ∀ s, fK2O s = .ok ((), { s with
      needBigNat := true, needKlimbsToObj := true,
      base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } }))
    (hO : ∀ s, fO2K s = .ok ((), { s with
      needBigNat := true, needObjToKlimbs := true,
      base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } }))
    (hS : ∀ u' s, fM u' s = .ok ((), u' s))
    (hu : ∀ s, BStateLe s (u s)) :
    BStateLe st st' ∧
    ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 res = true) := by
  obtain ⟨_, s1, h1, hp⟩ := bBind_step_inv hp
  obtain ⟨_, s2, h2, hp⟩ := bBind_step_inv hp
  obtain ⟨xa, s3, hxa, hp⟩ := bBind_step_inv hp
  obtain ⟨xb, s4, hxb, hp⟩ := bBind_step_inv hp
  obtain ⟨_, s5, hm, hp⟩ := bBind_step_inv hp
  obtain ⟨fnNm, s6, hfn0, hco⟩ := bBind_step_inv hp
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfn0
  obtain ⟨rfl, rfl⟩ := hfn0
  have hle1 := bMarkK2OLe_inv h1 hK
  have hle2 := bMarkO2KLe_inv h2 hO
  obtain ⟨hle3, hcl3⟩ := tArgBigE_spec hxa
  obtain ⟨hle4, hcl4⟩ := tArgBigE_spec hxb
  have hle5 := bMarkStLe_inv hm hS (hu s4)
  obtain ⟨hle6, hcl6⟩ := coerceBigE_spec hco
  exact ⟨((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6, fun hvm ht hd =>
    hcl6 rfl ht hd (isCleanNoU32_callE hfn (by simp [isCleanNoU32List, hcl3 hvm rfl hd, hcl4 hvm rfl hd]))⟩

private theorem tPrimBigE_obj2_spec {cx : BigCx} {vm : BVarMap} {target : BigRep}
    {fNm : String} {a0 b0 : Arg} {fK2O fO2K : BLowerM Unit}
    {fD : (Demand → Demand) → BLowerM Unit} {ud : Demand → Demand}
    {fM : (BState → BState) → BLowerM Unit} {u : BState → BState}
    {st st' : BState} {res : Lower.Expr}
    (hp : (fK2O >>= fun _ => fO2K >>= fun _ =>
      tArgBigE cx vm a0 (.base .obj) >>= fun xa =>
      tArgBigE cx vm b0 (.base .obj) >>= fun xb =>
      fD ud >>= fun _ =>
      fM u >>= fun _ =>
      pure fNm >>= fun fnName =>
      coerceBigE cx (.base .obj) target (callE fnName [xa, xb])) st = .ok (res, st'))
    (hfn : isPeepholeU32Name fNm = false)
    (hK : ∀ s, fK2O s = .ok ((), { s with
      needBigNat := true, needKlimbsToObj := true,
      base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } }))
    (hO : ∀ s, fO2K s = .ok ((), { s with
      needBigNat := true, needObjToKlimbs := true,
      base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } }))
    (hD : ∀ u' s, fD u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } }))
    (hud : ∀ d, DemandLe d (ud d))
    (hS : ∀ u' s, fM u' s = .ok ((), u' s))
    (hu : ∀ s, BStateLe s (u s)) :
    BStateLe st st' ∧
    ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 res = true) := by
  obtain ⟨_, s1, h1, hp⟩ := bBind_step_inv hp
  obtain ⟨_, s2, h2, hp⟩ := bBind_step_inv hp
  obtain ⟨xa, s3, hxa, hp⟩ := bBind_step_inv hp
  obtain ⟨xb, s4, hxb, hp⟩ := bBind_step_inv hp
  obtain ⟨_, s5, hm1, hp⟩ := bBind_step_inv hp
  obtain ⟨_, s6, hm2, hp⟩ := bBind_step_inv hp
  obtain ⟨fnNm, s7, hfn0, hco⟩ := bBind_step_inv hp
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfn0
  obtain ⟨rfl, rfl⟩ := hfn0
  have hle1 := bMarkK2OLe_inv h1 hK
  have hle2 := bMarkO2KLe_inv h2 hO
  obtain ⟨hle3, hcl3⟩ := tArgBigE_spec hxa
  obtain ⟨hle4, hcl4⟩ := tArgBigE_spec hxb
  have hle5 := bMarkDemLe_inv hm1 hD (hud s4.base.demand)
  have hle6 := bMarkStLe_inv hm2 hS (hu s5)
  obtain ⟨hle7, hcl7⟩ := coerceBigE_spec hco
  exact ⟨(((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6).trans hle7, fun hvm ht hd =>
    hcl7 rfl ht hd (isCleanNoU32_callE hfn (by simp [isCleanNoU32List, hcl3 hvm rfl hd, hcl4 hvm rfl hd]))⟩

private theorem tPrimBigE_natPredAddSub_spec {cx : BigCx} {vm : BVarMap} {op : Prim} {as : List Arg}
    {target : BigRep} {st st' : BState} {res : Lower.Expr}
    (hop : op = .natPred ∨ op = .natAdd ∨ op = .natSub)
    (hprim : tPrimBigE cx vm op as target st = .ok (res, st')) :
    BStateLe st st' ∧
    ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 res = true) := by
  rcases hop with rfl | rfl | rfl
  · -- natPred
    unfold tPrimBigE at hprim
    dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
        obtain ⟨xa, s2, h2, hco⟩ := bBind_step_inv hprim
        have hle1 := bMarkBigLe_inv h1 (fun _ => rfl)
        obtain ⟨hle2, hcl2⟩ := tArgBigE_spec h2
        obtain ⟨hle3, hcl3⟩ := coerceBigE_spec hco
        refine ⟨(hle1.trans hle2).trans hle3, fun hvm ht hd => ?_⟩
        exact hcl3 rfl ht hd (by simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, hcl2 hvm rfl hd])
      · exact False.elim (except_err_elim hprim rfl)
    · split at hprim
      · rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
          obtain ⟨_, s2, h2, hprim⟩ := bBind_step_inv hprim
          obtain ⟨xa, s3, h3, hco⟩ := bBind_step_inv hprim
          have hle1 := bMarkK2OLe_inv h1 (fun _ => rfl)
          have hle2 := bMarkStLe_inv h2 (fun _ _ => rfl)
            ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩
          obtain ⟨hle3, hcl3⟩ := tArgBigE_spec h3
          obtain ⟨hle4, hcl4⟩ := coerceBigE_spec hco
          refine ⟨((hle1.trans hle2).trans hle3).trans hle4, fun hvm ht hd => ?_⟩
          exact hcl4 rfl ht hd (by simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, hcl3 hvm rfl hd])
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          obtain ⟨hle, hcl⟩ := tPrimE_spec hm
          exact ⟨⟨hle, BFlagsLe.withBase _ _⟩, fun hvm ht hd => hcl rfl (bvmBaseCore_of_core hvm) ht hd⟩
  · -- natAdd
    unfold tPrimBigE at hprim
    dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
        have hle1 := bMarkBigLe_inv h1 (fun _ => rfl)
        have hrest : BStateLe s1 st' ∧
            ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
             datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
             isCleanNoU32 res = true) := by
          cases b with
          | var _ | erased =>
            cases a with
            | var _ | erased => exact tPrimBigE_bigArg2_spec hprim rfl
            | lit la => cases la with
              | str _ => exact tPrimBigE_bigArg2_spec hprim rfl
              | nat na => cases na with
                | zero => exact tPrimBigE_bigArg2_spec hprim rfl
                | succ ma => cases ma with
                  | zero => exact tPrimBigE_bigArg1_spec hprim rfl
                  | succ _ => exact tPrimBigE_bigArg2_spec hprim rfl
          | lit lb => cases lb with
            | str _ =>
              cases a with
              | var _ | erased => exact tPrimBigE_bigArg2_spec hprim rfl
              | lit la => cases la with
                | str _ => exact tPrimBigE_bigArg2_spec hprim rfl
                | nat na => cases na with
                  | zero => exact tPrimBigE_bigArg2_spec hprim rfl
                  | succ ma => cases ma with
                    | zero => exact tPrimBigE_bigArg1_spec hprim rfl
                    | succ _ => exact tPrimBigE_bigArg2_spec hprim rfl
            | nat nb => cases nb with
              | zero =>
                cases a with
                | var _ | erased => exact tPrimBigE_bigArg2_spec hprim rfl
                | lit la => cases la with
                  | str _ => exact tPrimBigE_bigArg2_spec hprim rfl
                  | nat na => cases na with
                    | zero => exact tPrimBigE_bigArg2_spec hprim rfl
                    | succ ma => cases ma with
                      | zero => exact tPrimBigE_bigArg1_spec hprim rfl
                      | succ _ => exact tPrimBigE_bigArg2_spec hprim rfl
              | succ mb => cases mb with
                | zero => exact tPrimBigE_bigArg1_spec hprim rfl
                | succ _ =>
                  cases a with
                  | var _ | erased => exact tPrimBigE_bigArg2_spec hprim rfl
                  | lit la => cases la with
                    | str _ => exact tPrimBigE_bigArg2_spec hprim rfl
                    | nat na => cases na with
                      | zero => exact tPrimBigE_bigArg2_spec hprim rfl
                      | succ ma => cases ma with
                        | zero => exact tPrimBigE_bigArg1_spec hprim rfl
                        | succ _ => exact tPrimBigE_bigArg2_spec hprim rfl
        exact ⟨hle1.trans hrest.1, hrest.2⟩
      · exact False.elim (except_err_elim hprim rfl)
    · split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact tPrimBigE_obj1_spec hprim rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          obtain ⟨hle, hcl⟩ := tPrimE_spec hm
          exact ⟨⟨hle, BFlagsLe.withBase _ _⟩, fun hvm ht hd => hcl rfl (bvmBaseCore_of_core hvm) ht hd⟩
  · -- natSub
    unfold tPrimBigE at hprim
    dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
        have hle1 := bMarkBigLe_inv h1 (fun _ => rfl)
        have hrest : BStateLe s1 st' ∧
            ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
             datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
             isCleanNoU32 res = true) := by
          cases b with
          | var _ | erased => exact tPrimBigE_bigArg2_spec hprim rfl
          | lit lb => cases lb with
            | str _ => exact tPrimBigE_bigArg2_spec hprim rfl
            | nat nb => cases nb with
              | zero => exact tPrimBigE_bigArg2_spec hprim rfl
              | succ mb => cases mb with
                | zero => exact tPrimBigE_bigArg1_spec hprim rfl
                | succ _ => exact tPrimBigE_bigArg2_spec hprim rfl
        exact ⟨hle1.trans hrest.1, hrest.2⟩
      · exact False.elim (except_err_elim hprim rfl)
    · split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · cases b with
          | var _ | erased =>
            exact tPrimBigE_obj2_spec hprim rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
              (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
              (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
          | lit lb => cases lb with
            | str _ =>
              exact tPrimBigE_obj2_spec hprim rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
                (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
                (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
            | nat nb => cases nb with
              | zero =>
                exact tPrimBigE_obj2_spec hprim rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
                  (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
                  (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
              | succ mb => cases mb with
                | zero =>
                  obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
                  obtain ⟨_, s2, h2, hprim⟩ := bBind_step_inv hprim
                  obtain ⟨xa, s3, hxa, hco⟩ := bBind_step_inv hprim
                  have hle1 := bMarkK2OLe_inv h1 (fun _ => rfl)
                  have hle2 := bMarkStLe_inv h2 (fun _ _ => rfl)
                    ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩
                  obtain ⟨hle3, hcl3⟩ := tArgBigE_spec hxa
                  obtain ⟨hle4, hcl4⟩ := coerceBigE_spec hco
                  exact ⟨((hle1.trans hle2).trans hle3).trans hle4, fun hvm ht hd =>
                    hcl4 rfl ht hd (by simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, hcl3 hvm rfl hd])⟩
                | succ _ =>
                  exact tPrimBigE_obj2_spec hprim rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
                    (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
                    (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          obtain ⟨hle, hcl⟩ := tPrimE_spec hm
          exact ⟨⟨hle, BFlagsLe.withBase _ _⟩, fun hvm ht hd => hcl rfl (bvmBaseCore_of_core hvm) ht hd⟩

private theorem tPrimBigE_natBin_spec {cx : BigCx} {vm : BVarMap} {op : Prim} {as : List Arg}
    {target : BigRep} {st st' : BState} {res : Lower.Expr}
    (hop : op = .natLand ∨ op = .natLor ∨ op = .natXor ∨ op = .natMul ∨ op = .natDiv ∨
      op = .natMod ∨ op = .natPow ∨ op = .natGcd ∨ op = .natShl ∨ op = .natShr)
    (hprim : tPrimBigE cx vm op as target st = .ok (res, st')) :
    BStateLe st st' ∧
    ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 res = true) := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- natLand
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
        obtain ⟨hle2, hcl2⟩ := tPrimBigE_bigArg2_spec hprim rfl
        exact ⟨(bMarkBigLe_inv h1 (fun _ => rfl)).trans hle2, hcl2⟩
      · exact False.elim (except_err_elim hprim rfl)
    · split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact tPrimBigE_obj1_spec hprim rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          obtain ⟨hle, hcl⟩ := tPrimE_spec hm
          exact ⟨⟨hle, BFlagsLe.withBase _ _⟩, fun hvm ht hd => hcl rfl (bvmBaseCore_of_core hvm) ht hd⟩
  · -- natLor
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
        obtain ⟨hle2, hcl2⟩ := tPrimBigE_bigArg2_spec hprim rfl
        exact ⟨(bMarkBigLe_inv h1 (fun _ => rfl)).trans hle2, hcl2⟩
      · exact False.elim (except_err_elim hprim rfl)
    · split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact tPrimBigE_obj1_spec hprim rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          obtain ⟨hle, hcl⟩ := tPrimE_spec hm
          exact ⟨⟨hle, BFlagsLe.withBase _ _⟩, fun hvm ht hd => hcl rfl (bvmBaseCore_of_core hvm) ht hd⟩
  · -- natXor
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
        obtain ⟨hle2, hcl2⟩ := tPrimBigE_bigArg2_spec hprim rfl
        exact ⟨(bMarkBigLe_inv h1 (fun _ => rfl)).trans hle2, hcl2⟩
      · exact False.elim (except_err_elim hprim rfl)
    · split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact tPrimBigE_obj1_spec hprim rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          obtain ⟨hle, hcl⟩ := tPrimE_spec hm
          exact ⟨⟨hle, BFlagsLe.withBase _ _⟩, fun hvm ht hd => hcl rfl (bvmBaseCore_of_core hvm) ht hd⟩
  all_goals
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
        obtain ⟨hle2, hcl2⟩ := tPrimBigE_bigArg2_spec hprim rfl
        exact ⟨(bMarkBigLe_inv h1 (fun _ => rfl)).trans hle2, hcl2⟩
      · exact False.elim (except_err_elim hprim rfl)
    · split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · exact tPrimBigE_obj2_spec hprim rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl)) (fun _ _ => rfl)
            (fun _ => ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩)
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          obtain ⟨hle, hcl⟩ := tPrimE_spec hm
          exact ⟨⟨hle, BFlagsLe.withBase _ _⟩, fun hvm ht hd => hcl rfl (bvmBaseCore_of_core hvm) ht hd⟩

private theorem tPrimBigE_natCmp_spec {cx : BigCx} {vm : BVarMap} {op : Prim} {as : List Arg}
    {target : BigRep} {st st' : BState} {res : Lower.Expr}
    (hop : op = .natBeq ∨ op = .natBle ∨ op = .natBlt)
    (hprim : tPrimBigE cx vm op as target st = .ok (res, st')) :
    BStateLe st st' ∧
    ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 res = true) := by
  rcases hop with rfl | rfl | rfl
  · -- natBeq
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
        obtain ⟨xa, s2, hxa, hprim⟩ := bBind_step_inv hprim
        obtain ⟨xb, s3, hxb, hwrap⟩ := bBind_step_inv hprim
        have hle1 := bMarkBigLe_inv h1 (fun _ => rfl)
        obtain ⟨hle2, hcl2⟩ := tArgBigE_spec hxa
        obtain ⟨hle3, hcl3⟩ := tArgBigE_spec hxb
        obtain ⟨hle4, hcl4⟩ := wrapBigBool_ok_inv hwrap (fun _ _ _ => rfl)
        exact ⟨((hle1.trans hle2).trans hle3).trans hle4, fun hvm _ hd =>
          hcl4 (isCleanNoU32_callE rfl (by simp [isCleanNoU32List, hcl2 hvm rfl hd, hcl3 hvm rfl hd]))⟩
      · exact False.elim (except_err_elim hprim rfl)
    · split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
          obtain ⟨xa, s2, hxa, hprim⟩ := bBind_step_inv hprim
          obtain ⟨xb, s3, hxb, hprim⟩ := bBind_step_inv hprim
          obtain ⟨_, s4, hm, hprim⟩ := bBind_step_inv hprim
          obtain ⟨fnNm, s5, hfn, hwrap⟩ := bBind_step_inv hprim
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfn
          obtain ⟨rfl, rfl⟩ := hfn
          have hle1 := bMarkO2KLe_inv h1 (fun _ => rfl)
          obtain ⟨hle2, hcl2⟩ := tArgBigE_spec hxa
          obtain ⟨hle3, hcl3⟩ := tArgBigE_spec hxb
          have hle4 := bMarkStLe_inv hm (fun _ _ => rfl) ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩
          obtain ⟨hle5, hcl5⟩ := wrapBigBool_ok_inv hwrap (fun _ _ _ => rfl)
          exact ⟨(((hle1.trans hle2).trans hle3).trans hle4).trans hle5, fun hvm _ hd =>
            hcl5 (isCleanNoU32_callE rfl (by simp [isCleanNoU32List, hcl2 hvm rfl hd, hcl3 hvm rfl hd]))⟩
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          obtain ⟨hle, hcl⟩ := tPrimE_spec hm
          exact ⟨⟨hle, BFlagsLe.withBase _ _⟩, fun hvm ht hd => hcl rfl (bvmBaseCore_of_core hvm) ht hd⟩
  all_goals
    -- natBle / natBlt
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · exact False.elim (except_err_elim hprim rfl)
      · exact False.elim (except_err_elim hprim rfl)
      · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
        obtain ⟨xa, s2, hxa, hprim⟩ := bBind_step_inv hprim
        obtain ⟨xb, s3, hxb, hwrap⟩ := bBind_step_inv hprim
        have hle1 := bMarkBigLe_inv h1 (fun _ => rfl)
        obtain ⟨hle2, hcl2⟩ := tArgBigE_spec hxa
        obtain ⟨hle3, hcl3⟩ := tArgBigE_spec hxb
        obtain ⟨hle4, hcl4⟩ := wrapBigBool_ok_inv hwrap (fun _ _ _ => rfl)
        exact ⟨((hle1.trans hle2).trans hle3).trans hle4, fun hvm _ hd =>
          hcl4 (isCleanNoU32_callE rfl (by simp [isCleanNoU32List, hcl2 hvm rfl hd, hcl3 hvm rfl hd]))⟩
      · exact False.elim (except_err_elim hprim rfl)
    · split at hprim
      · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
        · exact False.elim (except_err_elim hprim rfl)
        · exact False.elim (except_err_elim hprim rfl)
        · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
          obtain ⟨xa, s2, hxa, hprim⟩ := bBind_step_inv hprim
          obtain ⟨xb, s3, hxb, hprim⟩ := bBind_step_inv hprim
          obtain ⟨_, s4, hm1, hprim⟩ := bBind_step_inv hprim
          obtain ⟨_, s5, hm2, hprim⟩ := bBind_step_inv hprim
          obtain ⟨fnNm, s6, hfn, hwrap⟩ := bBind_step_inv hprim
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfn
          obtain ⟨rfl, rfl⟩ := hfn
          have hle1 := bMarkO2KLe_inv h1 (fun _ => rfl)
          obtain ⟨hle2, hcl2⟩ := tArgBigE_spec hxa
          obtain ⟨hle3, hcl3⟩ := tArgBigE_spec hxb
          have hle4 := bMarkDemLe_inv hm1 (fun _ _ => rfl) (by constructor <;> first | exact id | (intro _; rfl))
          have hle5 := bMarkStLe_inv hm2 (fun _ _ => rfl) ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩
          obtain ⟨hle6, hcl6⟩ := wrapBigBool_ok_inv hwrap (fun _ _ _ => rfl)
          exact ⟨((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6, fun hvm _ hd =>
            hcl6 (isCleanNoU32_callE rfl (by simp [isCleanNoU32List, hcl2 hvm rfl hd, hcl3 hvm rfl hd]))⟩
        · exact False.elim (except_err_elim hprim rfl)
      · cases target with
        | bigNat => exact False.elim (except_err_elim hprim rfl)
        | base tr =>
          dsimp only at hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hprim (fun _ _ => rfl)
          obtain ⟨hle, hcl⟩ := tPrimE_spec hm
          exact ⟨⟨hle, BFlagsLe.withBase _ _⟩, fun hvm ht hd => hcl rfl (bvmBaseCore_of_core hvm) ht hd⟩

private theorem tPrimBigE_w8_spec {cx : BigCx} {vm : BVarMap} {wop : Src.WordOp} {as : List Arg}
    {target : BigRep} {st st' : BState} {res : Lower.Expr}
    (hwop : wop = .ofNat ∨ wop = .toNat ∨ wop = .land ∨ wop = .lor ∨ wop = .xor)
    (hprim : tPrimBigE cx vm (.word .w8 wop) as target st = .ok (res, st')) :
    BStateLe st st' ∧
    ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 res = true) := by
  rcases hwop with rfl | rfl | rfl | rfl | rfl
  · -- .word .w8 .ofNat
    unfold tPrimBigE at hprim; dsimp only at hprim
    rcases as with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · dsimp only at hprim
      obtain ⟨e0, s1, h1, _⟩ := bBind_step_inv hprim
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
          obtain ⟨hle, hcl⟩ := coerceBigE_spec hco
          exact ⟨hle, fun _ ht hd => hcl rfl ht hd rfl⟩
        | str s =>
          dsimp only at hprim
          obtain ⟨e0, s1, h1, hco⟩ := bBind_step_inv hprim
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv h1 (fun _ _ => rfl)
          obtain ⟨hle1, hcl1⟩ := tPrimE_w8_spec (Or.inl rfl) hm
          obtain ⟨hle2, hcl2⟩ := coerceBigE_spec hco
          exact ⟨(BStateLe.mk hle1 (BFlagsLe.withBase _ _)).trans hle2, fun hvm ht hd =>
            hcl2 rfl ht hd (hcl1 (bvmBaseCore_of_core hvm) rfl hd)⟩
      | erased =>
        dsimp only at hprim
        obtain ⟨e0, s1, h1, hco⟩ := bBind_step_inv hprim
        obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv h1 (fun _ _ => rfl)
        obtain ⟨hle1, hcl1⟩ := tPrimE_w8_spec (Or.inl rfl) hm
        obtain ⟨hle2, hcl2⟩ := coerceBigE_spec hco
        exact ⟨(BStateLe.mk hle1 (BFlagsLe.withBase _ _)).trans hle2, fun hvm ht hd =>
          hcl2 rfl ht hd (hcl1 (bvmBaseCore_of_core hvm) rfl hd)⟩
      | var x =>
        dsimp only at hprim
        split at hprim
        · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
          obtain ⟨xa, s2, hxa, hco⟩ := bBind_step_inv hprim
          obtain ⟨hle2, hcl2⟩ := tArgBigE_spec hxa
          obtain ⟨hle3, hcl3⟩ := coerceBigE_spec hco
          exact ⟨(bMarkBigLe_inv h1 (fun _ => rfl)).trans (hle2.trans hle3), fun hvm ht hd =>
            hcl3 rfl ht hd (by simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, hcl2 hvm rfl hd])⟩
        · split at hprim
          · rename_i hW
            obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
            obtain ⟨xa, s2, hxa, hprim⟩ := bBind_step_inv hprim
            obtain ⟨⟨raw, outR⟩, s3, h3, hco⟩ := bBind_step_inv hprim
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
            obtain ⟨hle2, _⟩ := tArgBigE_spec hxa
            obtain ⟨hle3, _⟩ := coerceBigE_spec hco
            have hle1 := bMarkDemLe_inv h1 (fun _ _ => rfl) (by constructor <;> first | exact id | (intro _; rfl))
            exact ⟨(hle1.trans hle2).trans hle3, fun hvm _ _ => by
              have hFalse : ∀ {fW64 : BVarMap → Arg → Bool}, fW64 vm (.var x) = true →
                  fW64 vm (.var x) = isW64ArgPub vm (.var x) → False := fun h1 h2 => by
                rw [h2, isW64ArgPub_false_of_core hvm] at h1; cases h1
              exact False.elim (hFalse hW rfl)⟩
          · split at hprim
            · obtain ⟨_, s1, h1, hprim⟩ := bBind_step_inv hprim
              obtain ⟨_, s2, h2, hprim⟩ := bBind_step_inv hprim
              obtain ⟨xa, s3, hxa, hprim⟩ := bBind_step_inv hprim
              obtain ⟨_, s4, h4, hprim⟩ := bBind_step_inv hprim
              obtain ⟨⟨fnNm, outR⟩, s5, hfn, hco⟩ := bBind_step_inv hprim
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfn
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hfn
              have hle1 := bMarkBigLe_inv h1 (fun _ => rfl)
              have hle2 := bMarkDemLe_inv h2 (fun _ _ => rfl) (by constructor <;> first | exact id | (intro _; rfl))
              obtain ⟨hle3, hcl3⟩ := tArgBigE_spec hxa
              have hle4 := bMarkStLe_inv h4 (fun _ _ => rfl) ⟨TStateLe.refl _, by constructor <;> first | exact id | (intro _; rfl)⟩
              obtain ⟨hle5, hcl5⟩ := coerceBigE_spec hco
              exact ⟨(((hle1.trans hle2).trans hle3).trans hle4).trans hle5, fun hvm ht hd =>
                hcl5 rfl ht hd (by simp [callE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name, hcl3 hvm rfl hd])⟩
            · obtain ⟨e0, s1, h1, hco⟩ := bBind_step_inv hprim
              obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv h1 (fun _ _ => rfl)
              obtain ⟨hle1, hcl1⟩ := tPrimE_w8_spec (Or.inl rfl) hm
              obtain ⟨hle2, hcl2⟩ := coerceBigE_spec hco
              exact ⟨(BStateLe.mk hle1 (BFlagsLe.withBase _ _)).trans hle2, fun hvm ht hd =>
                hcl2 rfl ht hd (hcl1 (bvmBaseCore_of_core hvm) rfl hd)⟩
    · -- ≥ 2 args for w8.ofNat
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
                · unfold TypedLower.tPrimE at hm; dsimp only at hm
                  exact except_err_elim hm rfl)
              (by simp)
          · obtain ⟨e0, sm, h1, _⟩ := bBind_step_inv hprim
            obtain ⟨b', hm, _⟩ := liftBase_ok_inv h1 (fun _ _ => rfl)
            unfold TypedLower.tPrimE at hm; dsimp only at hm
            exact except_err_elim hm rfl)
  · -- .word .w8 .toNat
    unfold tPrimBigE at hprim; dsimp only at hprim
    rcases as with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · dsimp only at hprim
      cases target with
      | bigNat => exact False.elim (except_err_elim hprim rfl)
      | base tr => exact False.elim (except_err_elim hprim rfl)
    · obtain ⟨xa, s1, hxa, hco⟩ := bBind_step_inv hprim
      obtain ⟨hle1, hcl1⟩ := tArgBigE_spec hxa
      obtain ⟨hle2, hcl2⟩ := coerceBigE_spec hco
      exact ⟨hle1.trans hle2, fun hvm ht hd => hcl2 rfl ht hd (hcl1 hvm rfl hd)⟩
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
                · unfold TypedLower.tPrimE at hm; dsimp only at hm
                  exact except_err_elim hm rfl)
            (by simp)
        · cases target with
          | bigNat => exact except_err_elim hprim rfl
          | base tr => exact except_err_elim hprim rfl)
  all_goals
    -- .word .w8 (.land | .lor | .xor)
    unfold tPrimBigE at hprim; dsimp only at hprim
    split at hprim
    · exact withUnboxedWordArgs_w8_ok_inv hprim rfl (fun _ _ _ => rfl)
        (fun _ _ _ _ _ => rfl)
        (fun vm' as' s0 e0 s1 h0 => by
          obtain ⟨e1, sm, h1, hco⟩ := bBind_step_inv h0
          obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv h1 (fun _ _ => rfl)
          obtain ⟨hle1, hcl1⟩ := tPrimE_w8_spec (by simp) hm
          obtain ⟨hle2, hcl2⟩ := coerceBigE_spec hco
          exact ⟨(BStateLe.mk hle1 (BFlagsLe.withBase _ _)).trans hle2, fun hvm' ht hd =>
            hcl2 rfl ht hd (hcl1 (bvmBaseCore_of_core hvm') rfl hd)⟩)
    · obtain ⟨e1, sm, h1, hco⟩ := bBind_step_inv hprim
      obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv h1 (fun _ _ => rfl)
      obtain ⟨hle1, hcl1⟩ := tPrimE_w8_spec (by simp) hm
      obtain ⟨hle2, hcl2⟩ := coerceBigE_spec hco
      exact ⟨(BStateLe.mk hle1 (BFlagsLe.withBase _ _)).trans hle2, fun hvm' ht hd =>
        hcl2 rfl ht hd (hcl1 (bvmBaseCore_of_core hvm') rfl hd)⟩

theorem tPrimBigE_spec {cx : BigCx} {vm : BVarMap} {op : Prim} {as : List Arg}
    {target : BigRep} {st st' : BState} {res : Lower.Expr}
    (hallow : bigAllowedPrim op = true)
    (hprim : tPrimBigE cx vm op as target st = .ok (res, st')) :
    BStateLe st st' ∧
    ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 res = true) := by
  cases op with
  | arr _ => simp [bigAllowedPrim] at hallow
  | natPred => exact tPrimBigE_natPredAddSub_spec (Or.inl rfl) hprim
  | natAdd => exact tPrimBigE_natPredAddSub_spec (Or.inr (Or.inl rfl)) hprim
  | natSub => exact tPrimBigE_natPredAddSub_spec (Or.inr (Or.inr rfl)) hprim
  | natLand => exact tPrimBigE_natBin_spec (Or.inl rfl) hprim
  | natLor => exact tPrimBigE_natBin_spec (Or.inr (Or.inl rfl)) hprim
  | natXor => exact tPrimBigE_natBin_spec (Or.inr (Or.inr (Or.inl rfl))) hprim
  | natMul => exact tPrimBigE_natBin_spec (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hprim
  | natDiv => exact tPrimBigE_natBin_spec (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hprim
  | natMod => exact tPrimBigE_natBin_spec (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hprim
  | natPow => exact tPrimBigE_natBin_spec (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hprim
  | natGcd => exact tPrimBigE_natBin_spec (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) hprim
  | natShl => exact tPrimBigE_natBin_spec (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) hprim
  | natShr => exact tPrimBigE_natBin_spec (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))) hprim
  | natBeq => exact tPrimBigE_natCmp_spec (Or.inl rfl) hprim
  | natBle => exact tPrimBigE_natCmp_spec (Or.inr (Or.inl rfl)) hprim
  | natBlt => exact tPrimBigE_natCmp_spec (Or.inr (Or.inr rfl)) hprim
  | word w wop =>
    cases w with
    | w16 | w32 | w64 => simp [bigAllowedPrim] at hallow
    | w8 =>
      have hwop : wop = .ofNat ∨ wop = .toNat ∨ wop = .land ∨ wop = .lor ∨ wop = .xor := by
        cases wop <;> simp [bigAllowedPrim] at hallow ⊢
      exact tPrimBigE_w8_spec hwop hprim

/-- Function-level core-rep invariant on `cx` (all functions' params & returns satisfy `isBigCoreRep`). -/
def BigFunCoreRepsOk (cx : BigCx) : Prop :=
  ∀ f fd, cx.base.P.fun? f = some fd → f < cx.base.P.size →
    (∀ p ∈ fd.params.map Prod.fst, isBigCoreRep (cx.varRep f p) = true) ∧
    isBigCoreRep (cx.retRep f) = true

theorem bigFunCoreRepsOk_of_bigCoreProgram {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {plan : BigNatPlan}
    (hbc : bigCoreProgram P cert plan = true) :
    BigFunCoreRepsOk { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert } := by
  intro f fd hfun hsz
  obtain ⟨_, _, hparams, hretEq, hretCore, _⟩ := bigCoreProgram_funInfo hbc hfun hsz
  constructor
  · intro p hp
    obtain ⟨hpEq, hpCore⟩ := hparams p hp
    unfold BigCx.varRep
    dsimp only [TCx.funShapes]
    rw [hpEq]
    cases hr : repOf P cert (scanFeatures P) ((cert.fn f).var p) with
    | nat _ => by_cases hb : plan.isBigVar f p = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
    | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
      rw [hr] at hpCore; exact hpCore
  · unfold BigCx.retRep
    dsimp only [TCx.funShapes]
    rw [hretEq]
    cases hr : repOf P cert (scanFeatures P) (cert.fn f).ret with
    | nat _ => by_cases hb : plan.isBigRet f = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
    | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
      rw [hr] at hretCore; exact hretCore

private theorem stepDownBigNat_poly_spec {cx : BigCx}
    {fSD : BigCx → OffMap → Var → String → BigRep → BigRep → BLowerM (Lower.Expr × Option (String × Nat))}
    {offs : OffMap} {x : Var} {nx : String} {rx target : BigRep}
    {st st' : BState} {res : Lower.Expr} {xOff? : Option (String × Nat)}
    (h : fSD cx offs x nx rx target st = .ok ((res, xOff?), st'))
    (hDef : ∀ offs x nx rx target st, fSD cx offs x nx rx target st =
      (match offs.lookup x with
       | some (baseNm, d) =>
         if d < 256 then
           do let e ← coerceBigE cx (.base (.nat rx.fieldBound)) target (subE (vE baseNm) (litE (d + 1)))
              let off? := match target with | .base (.nat _) => some (baseNm, d + 1) | _ => none
              return (e, off?)
         else
           do let e ← coerceBigE cx (.base (.nat rx.fieldBound)) target (subE (vE nx) (litE 1))
              let off? := match target with | .base (.nat _) => some (nx, 1) | _ => none
              return (e, off?)
       | none =>
         do let e ← coerceBigE cx (.base (.nat rx.fieldBound)) target (subE (vE nx) (litE 1))
            let off? := match target with | .base (.nat _) => some (nx, 1) | _ => none
            return (e, off?)) st) :
    BStateLe st st' ∧
    (isBigCoreRep target = true → datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     isCleanNoU32 res = true) := by
  rw [hDef] at h
  cases ho : offs.lookup x with
  | none =>
    simp only [ho] at h
    obtain ⟨e1, s1, hco, h⟩ := bBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    obtain ⟨hle, hcl⟩ := coerceBigE_spec hco
    exact ⟨hle, fun ht hd => hcl rfl ht hd rfl⟩
  | some bd =>
    rcases bd with ⟨baseNm, d⟩
    simp only [ho] at h
    split at h <;> (
      obtain ⟨e1, s1, hco, h⟩ := bBind_step_inv h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, _⟩, rfl⟩ := h
      obtain ⟨hle, hcl⟩ := coerceBigE_spec hco
      exact ⟨hle, fun ht hd => hcl rfl ht hd rfl⟩)

theorem tRhsBigE_spec {cx : BigCx} {vm : BVarMap} {nz : List Var} {offs : OffMap}
    {loaded : LoadedMap} {r : Rhs} {target : BigRep}
    {st st' : BState} {res : Lower.Expr} {xOff? : Option (String × Nat)}
    (hallow : bigAllowedRhs cx.base.P cx.fast r = true)
    (hrhs : tRhsBigE cx vm nz offs loaded r target st = .ok ((res, xOff?), st')) :
    BStateLe st st' ∧
    ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
     BigFunCoreRepsOk cx →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
     isCleanNoU32 res = true) := by
  cases r with
  | arg a =>
    unfold tRhsBigE at hrhs
    obtain ⟨e1, s1, ha, hrhs⟩ := bBind_step_inv hrhs
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
    obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs
    obtain ⟨hle, hcl⟩ := tArgBigE_spec ha
    exact ⟨hle, fun hvm ht _ hd _ => hcl hvm ht hd⟩
  | ctor c as =>
    unfold tRhsBigE at hrhs
    cases hce : cx.fast.ctorEntry? cx.base.P c.key with
    | none => simp only [hce] at hrhs; exact False.elim (except_err_elim hrhs rfl)
    | some ie =>
      rcases ie with ⟨idx, entry⟩
      simp only [hce] at hrhs
      by_cases har : (as.length == entry.arity && c.arity == entry.arity) = true
      · simp only [har, ↓reduceIte] at hrhs
        cases target with
        | base rb =>
          cases rb with
          | «enum» ind =>
            simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs
            exact ⟨BStateLe.refl _, fun _ _ _ _ _ => rfl⟩
          | data d =>
            cases hD : cx.fast.datasArr[d]? with
            | none => simp only [hD] at hrhs; exact False.elim (except_err_elim hrhs rfl)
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
                | some cf =>
                  rcases cf with ⟨ci, fl⟩
                  simp only [hci] at h0
                  obtain ⟨fes, s2, hmap, h0⟩ := bBind_step_inv h0
                  rw [hmk] at h0
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h0
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0
                  exact ⟨ci, fl, fes, rfl, hmap, rfl, rfl⟩
              obtain ⟨ci, fl, fes, hci, hmap, rfl, _⟩ := hStepData hrhs
                (dataCtorIdx_poly _ fun _ _ => ⟨_, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩)
                ⟨_, rfl⟩ (fun _ _ => rfl)
              have hstepLe : ∀ p ∈ (as.zip fl).zipIdx, ∀ s0 e0 s1',
                  (do let fr := cx.dataFieldRep d ci p.2 p.1.2
                      let ae ← tArgBigE cx vm p.1.1 fr
                      pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae else ae)) s0 = .ok (e0, s1') →
                  BStateLe s0 s1' := by
                intro p _ s0 e0 s1' hm
                obtain ⟨ae, sm, hae, hm⟩ := bBind_step_inv hm
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                obtain ⟨_, rfl⟩ := hm
                exact (tArgBigE_spec hae).1
              obtain ⟨hleM, _, _⟩ := mem_mapM_stateT_B hstepLe hmap
              refine ⟨hleM, fun hvm _ _ hd hfok => ?_⟩
              have hdLt : d < cx.base.cert.datas.length := by
                simp only [fastRepEnvOk, Bool.and_eq_true, beq_iff_eq] at hfok
                have hdA : d < cx.fast.datasArr.size := (Array.getElem?_eq_some_iff.mp hD).1
                omega
              obtain ⟨D2, hD2⟩ : ∃ D2, cx.base.cert.data? d = some D2 :=
                ⟨cx.base.cert.datas[d]'hdLt, List.getElem?_eq_getElem hdLt⟩
              have hctMem2 : (c.key, fl) ∈ D2.ctors := by
                rw [← fastRepEnvOk_datasArr_ctors hfok hD hD2]
                exact List.mem_of_getElem? (dataCtorIdxPub_sound hci)
              have hfesCl : isCleanNoU32List fes = true := by
                have aux : ∀ (ls : List ((Arg × Shape) × Nat)) (s0 s1' : BState) (es : List Lower.Expr),
                    (∀ p ∈ ls, p.1.2 ∈ fl) →
                    ls.mapM (m := BLowerM) (fun ((a, sh), fi) => do
                      let fr := cx.dataFieldRep d ci fi sh
                      let ae ← tArgBigE cx vm a fr
                      pure (if cx.dataFieldNeedsPtr d fr then Aiur.Generic.Expr.store ae else ae)) s0 = .ok (es, s1') →
                    isCleanNoU32List es = true := by
                  intro ls; induction ls with
                  | nil =>
                    intro _ _ _ _ hm
                    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                      Except.ok.injEq, Prod.mk.injEq] at hm
                    obtain ⟨rfl, _⟩ := hm; rfl
                  | cons p tl iht =>
                    intro s0 s1' es hsub hm
                    rw [List.mapM_cons] at hm
                    obtain ⟨a1, sm1, h1, hm⟩ := bBind_step_inv hm
                    obtain ⟨es2, sm2, h2, hm⟩ := bBind_step_inv hm
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                    obtain ⟨rfl, _⟩ := hm
                    obtain ⟨ae, sm0, hae, h1⟩ := bBind_step_inv h1
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
                    obtain ⟨rfl, _⟩ := h1
                    have hshMem := hsub p List.mem_cons_self
                    obtain ⟨hrepEq, hcoreRep⟩ := (fastRepEnvOk_dataField hfok hD2 hctMem2).2 p.1.2 hshMem
                    have hfrCore : isBigCoreRep (cx.dataFieldRep d ci p.2 p.1.2) = true := by
                      unfold BigCx.dataFieldRep; rw [hrepEq]
                      cases hrr : repOf cx.base.P cx.base.cert cx.base.feat p.1.2 with
                      | nat _ => by_cases hb : cx.bigPlan.isBigDataField d ci p.2 = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
                      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
                        rw [hrr] at hcoreRep; exact hcoreRep
                    have haeCl := (tArgBigE_spec hae).2 hvm hfrCore hd
                    have htlCl := iht sm1 sm2 es2 (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) h2
                    simp only [isCleanNoU32List, htlCl, Bool.and_true]
                    split <;> simp [isCleanNoU32, haeCl]
                exact aux (as.zip fl).zipIdx st st' fes (fun p hp => by
                  have hzip1 : (as.zip fl).zipIdx.map Prod.fst = as.zip fl := map_fst_zipIdx_b _ 0
                  have hp1 : p.1 ∈ as.zip fl := by rw [← hzip1]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
                  exact (List.of_mem_zip hp1).2) hmap
              split <;> simp [isCleanNoU32, hfesCl]
          | irr | nat _ | w8 | w16 | w32 | w64 | obj =>
            obtain ⟨_, s1', h1, hrhs⟩ := bBind_step_inv hrhs
            obtain ⟨argEs, s2, hmap, hrhs⟩ := bBind_step_inv hrhs
            obtain ⟨e1, s3, hco, hrhs⟩ := bBind_step_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs
            have hle1 : BStateLe st s1' := by
              have hs : ∀ (fM : (Demand → Demand) → BLowerM Unit) (upd : Demand → Demand),
                  fM upd st = .ok ((), s1') →
                  (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
                  DemandLe st.base.demand (upd st.base.demand) → BStateLe st s1' := fun _ _ hf hd hdl => by
                rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hdl⟩, BFlagsLe.withBase _ _⟩
              exact hs _ _ h1 (fun _ _ => rfl) (by constructor <;> first | exact id | (intro _; rfl))
            have hstepLe : ∀ a ∈ as, ∀ s0 e0 s1'',
                (do pure (.store (← tArgBigE cx vm a (.base .obj))) : BLowerM Lower.Expr) s0 = .ok (e0, s1'') →
                BStateLe s0 s1'' := by
              intro a _ s0 e0 s1'' hm
              obtain ⟨ae, sm, hae, hm⟩ := bBind_step_inv hm
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
              obtain ⟨_, rfl⟩ := hm; exact (tArgBigE_spec hae).1
            obtain ⟨hleM, _, _⟩ := mem_mapM_stateT_B hstepLe hmap
            obtain ⟨hleC, hclC⟩ := coerceBigE_spec hco
            refine ⟨(hle1.trans hleM).trans hleC, fun hvm ht _ hd _ => ?_⟩
            have hargsCl : isCleanNoU32List argEs = true := by
              have aux : ∀ (ls : List Arg) (s0 s1'' : BState) (es : List Lower.Expr),
                  ls.mapM (m := BLowerM) (fun a => do pure (.store (← tArgBigE cx vm a (.base .obj)))) s0 = .ok (es, s1'') →
                  isCleanNoU32List es = true := by
                intro ls; induction ls with
                | nil =>
                  intro _ _ _ hm
                  simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                    Except.ok.injEq, Prod.mk.injEq] at hm
                  obtain ⟨rfl, _⟩ := hm; rfl
                | cons a tl iht =>
                  intro s0 s1'' es hm
                  rw [List.mapM_cons] at hm
                  obtain ⟨e1, sm1, h1', hm⟩ := bBind_step_inv hm
                  obtain ⟨es2, sm2, h2', hm⟩ := bBind_step_inv hm
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                  obtain ⟨rfl, _⟩ := hm
                  obtain ⟨ae, sm0, hae, h1'⟩ := bBind_step_inv h1'
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1'
                  obtain ⟨rfl, _⟩ := h1'
                  simp [isCleanNoU32List, isCleanNoU32, (tArgBigE_spec hae).2 hvm rfl hd, iht sm1 sm2 es2 h2']
              exact aux as s1' s2 argEs hmap
            exact hclC rfl ht hd (by simp [mk, isCleanNoU32, hargsCl])
        | bigNat =>
          obtain ⟨_, s1', h1, hrhs⟩ := bBind_step_inv hrhs
          obtain ⟨argEs, s2, hmap, hrhs⟩ := bBind_step_inv hrhs
          obtain ⟨e1, s3, hco, hrhs⟩ := bBind_step_inv hrhs
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
          obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs
          have hle1 : BStateLe st s1' := by
            have hs : ∀ (fM : (Demand → Demand) → BLowerM Unit) (upd : Demand → Demand),
                fM upd st = .ok ((), s1') →
                (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
                DemandLe st.base.demand (upd st.base.demand) → BStateLe st s1' := fun _ _ hf hd hdl => by
              rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
              exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hdl⟩, BFlagsLe.withBase _ _⟩
            exact hs _ _ h1 (fun _ _ => rfl) (by constructor <;> first | exact id | (intro _; rfl))
          have hstepLe : ∀ a ∈ as, ∀ s0 e0 s1'',
              (do pure (.store (← tArgBigE cx vm a (.base .obj))) : BLowerM Lower.Expr) s0 = .ok (e0, s1'') →
              BStateLe s0 s1'' := by
            intro a _ s0 e0 s1'' hm
            obtain ⟨ae, sm, hae, hm⟩ := bBind_step_inv hm
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
            obtain ⟨_, rfl⟩ := hm; exact (tArgBigE_spec hae).1
          obtain ⟨hleM, _, _⟩ := mem_mapM_stateT_B hstepLe hmap
          obtain ⟨hleC, hclC⟩ := coerceBigE_spec hco
          refine ⟨(hle1.trans hleM).trans hleC, fun hvm ht _ hd _ => ?_⟩
          have hargsCl : isCleanNoU32List argEs = true := by
            have aux : ∀ (ls : List Arg) (s0 s1'' : BState) (es : List Lower.Expr),
                ls.mapM (m := BLowerM) (fun a => do pure (.store (← tArgBigE cx vm a (.base .obj)))) s0 = .ok (es, s1'') →
                isCleanNoU32List es = true := by
              intro ls; induction ls with
              | nil =>
                intro _ _ _ hm
                simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at hm
                obtain ⟨rfl, _⟩ := hm; rfl
              | cons a tl iht =>
                intro s0 s1'' es hm
                rw [List.mapM_cons] at hm
                obtain ⟨e1, sm1, h1', hm⟩ := bBind_step_inv hm
                obtain ⟨es2, sm2, h2', hm⟩ := bBind_step_inv hm
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                obtain ⟨rfl, _⟩ := hm
                obtain ⟨ae, sm0, hae, h1'⟩ := bBind_step_inv h1'
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1'
                obtain ⟨rfl, _⟩ := h1'
                simp [isCleanNoU32List, isCleanNoU32, (tArgBigE_spec hae).2 hvm rfl hd, iht sm1 sm2 es2 h2']
            exact aux as s1' s2 argEs hmap
          exact hclC rfl ht hd (by simp [mk, isCleanNoU32, hargsCl])
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at hrhs
        exact False.elim (except_err_elim hrhs rfl)
  | proj x c i =>
    unfold tRhsBigE at hrhs
    cases hl : vm.lookup x with
    | none => simp only [hl] at hrhs; exact False.elim (except_err_elim hrhs rfl)
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl] at hrhs
      cases rx with
      | bigNat =>
        dsimp only at hrhs
        split at hrhs
        · obtain ⟨_, s1, h1, hrhs⟩ := bBind_step_inv hrhs
          have hle1 : BStateLe st s1 := by
            have hs : ∀ (fM : BLowerM Unit), fM st = .ok ((), s1) →
                (∀ s, fM s = .ok ((), { s with
                  needBigNat := true,
                  base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
                BStateLe st s1 := fun _ hf hd => by
              rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
              exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                by constructor <;> first | exact id | (intro _; rfl)⟩
            exact hs _ h1 (fun _ => rfl)
          split at hrhs
          · obtain ⟨e1, s2, hco, hrhs⟩ := bBind_step_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs
            obtain ⟨hle2, hcl2⟩ := coerceBigE_spec hco
            exact ⟨hle1.trans hle2, fun _ ht _ hd _ => hcl2 rfl ht hd
              (by simp [callE, vE, isCleanNoU32, isCleanNoU32List, isPeepholeU32Name])⟩
          · obtain ⟨tr, s2, htr, hrhs⟩ := bBind_step_inv hrhs
            obtain ⟨e1, s3, hco, hrhs⟩ := bBind_step_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs
            obtain ⟨_, hle2, hcl2⟩ := bTrapE_ok_inv htr (fun _ _ _ => rfl)
              (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
            obtain ⟨hle3, hcl3⟩ := coerceBigE_spec hco
            exact ⟨(hle1.trans hle2).trans hle3, fun _ ht _ hd hfok => hcl3 rfl ht hd
              (by simp [matchE, callE, vE, isCleanNoU32, isCleanNoU32List, isCleanNoU32Arms,
                isSimplePat, isPeepholeU32Name, hcl2 rfl hd hfok])⟩
        · obtain ⟨tr, s1, htr, hrhs⟩ := bBind_step_inv hrhs
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
          obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs
          obtain ⟨_, hle1, hcl1⟩ := bTrapE_ok_inv htr (fun _ _ _ => rfl)
            (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
          exact ⟨hle1, fun _ ht _ hd hfok => hcl1 ht hd hfok⟩
      | base rb =>
        cases rb with
        | nat _ | w8 | w16 =>
          dsimp only at hrhs
          split at hrhs
          · split at hrhs
            · obtain ⟨hle, hcl⟩ := stepDownBigNat_poly_spec hrhs (fun _ _ _ _ _ _ => rfl)
              exact ⟨hle, fun _ ht _ hd _ => hcl ht hd⟩
            · obtain ⟨tr, s1, htr, hrhs⟩ := bBind_step_inv hrhs
              obtain ⟨e1, s2, hco, hrhs⟩ := bBind_step_inv hrhs
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
              obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs
              obtain ⟨_, hle1, hcl1⟩ := bTrapE_ok_inv htr (fun _ _ _ => rfl)
                (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
              obtain ⟨hle2, hcl2⟩ := coerceBigE_spec hco
              exact ⟨hle1.trans hle2, fun _ ht _ hd hfok => hcl2 rfl ht hd
                (by simp [matchE, vE, subE, litE, isCleanNoU32, isCleanNoU32Arms, isSimplePat, hcl1 rfl hd hfok])⟩
          · obtain ⟨tr, s1, htr, hrhs⟩ := bBind_step_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs
            obtain ⟨_, hle1, hcl1⟩ := bTrapE_ok_inv htr (fun _ _ _ => rfl)
              (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
            exact ⟨hle1, fun _ ht _ hd hfok => hcl1 ht hd hfok⟩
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
                     return (matchE scrut [(.construct (.named (dataName d) []) nm pats, body)], none)
                   | _, _ => do return (← fT cx target "projection of missing data field", none)
                 | none => do return (← fT cx target "projection of missing data ctor", none)) st = .ok ((res, xOff?), st') →
                (∀ D0 k0, fD D0 k0 = dataCtorIdxPub D0 k0) →
                (∀ s, fF s = .ok (localName s.base.nextLocal, { s with base := { s.base with nextLocal := s.base.nextLocal + 1 } })) →
                (∀ m s0 s1 e0, fT cx target m s0 = .ok (e0, s1) →
                  BStateLe s0 s1 ∧
                  (isBigCoreRep target = true → datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
                   fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true → isCleanNoU32 e0 = true)) →
                BStateLe st st' ∧
                ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
                 BigFunCoreRepsOk cx →
                 datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
                 fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
                 isCleanNoU32 res = true) := by
              intro fD fF fT h0 hfD hfF hfT
              rw [hfD] at h0
              cases hci : dataCtorIdxPub D c with
              | none =>
                simp only [hci] at h0
                obtain ⟨tr, s1, htr, h0⟩ := bBind_step_inv h0
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
                obtain ⟨⟨rfl, _⟩, rfl⟩ := h0
                obtain ⟨hle1, hcl1⟩ := hfT _ _ _ _ htr
                exact ⟨hle1, fun _ ht _ hd hfok => hcl1 ht hd hfok⟩
              | some cf =>
                rcases cf with ⟨ci, fl⟩
                simp only [hci] at h0
                cases hce : cx.fast.ctorEntry? cx.base.P c with
                | none =>
                  simp only [hce] at h0
                  obtain ⟨tr, s1, htr, h0⟩ := bBind_step_inv h0
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
                  obtain ⟨⟨rfl, _⟩, rfl⟩ := h0
                  obtain ⟨hle1, hcl1⟩ := hfT _ _ _ _ htr
                  exact ⟨hle1, fun _ ht _ hd hfok => hcl1 ht hd hfok⟩
                | some ie =>
                  rcases ie with ⟨idx, entry⟩
                  cases hsh : fl[i]? with
                  | none =>
                    simp only [hce, hsh] at h0
                    obtain ⟨tr, s1, htr, h0⟩ := bBind_step_inv h0
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
                    obtain ⟨⟨rfl, _⟩, rfl⟩ := h0
                    obtain ⟨hle1, hcl1⟩ := hfT _ _ _ _ htr
                    exact ⟨hle1, fun _ ht _ hd hfok => hcl1 ht hd hfok⟩
                  | some sh =>
                    simp only [hce, hsh] at h0
                    obtain ⟨q, s1, hq, h0⟩ := bBind_step_inv h0
                    obtain ⟨body, s2, hco, h0⟩ := bBind_step_inv h0
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
                    obtain ⟨⟨rfl, _⟩, rfl⟩ := h0
                    obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hq hfF
                    have hle1 : BStateLe st { st with base := { st.base with nextLocal := st.base.nextLocal + 1 } } :=
                      ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
                    obtain ⟨hle2, hcl2⟩ := coerceBigE_spec hco
                    refine ⟨hle1.trans hle2, fun _ ht _ hd hfok => ?_⟩
                    have hdLt : d < cx.base.cert.datas.length := by
                      simp only [fastRepEnvOk, Bool.and_eq_true, beq_iff_eq] at hfok
                      have hdA : d < cx.fast.datasArr.size := (Array.getElem?_eq_some_iff.mp hD).1
                      omega
                    obtain ⟨D2, hD2⟩ : ∃ D2, cx.base.cert.data? d = some D2 :=
                      ⟨cx.base.cert.datas[d]'hdLt, List.getElem?_eq_getElem hdLt⟩
                    have hctMem2 : (c, fl) ∈ D2.ctors := by
                      rw [← fastRepEnvOk_datasArr_ctors hfok hD hD2]
                      exact List.mem_of_getElem? (dataCtorIdxPub_sound hci)
                    obtain ⟨hrepEq, hcoreRep⟩ := (fastRepEnvOk_dataField hfok hD2 hctMem2).2 sh (List.mem_of_getElem? hsh)
                    have hfrCore : isBigCoreRep (cx.dataFieldRep d ci i sh) = true := by
                      unfold BigCx.dataFieldRep; rw [hrepEq]
                      cases hrr : repOf cx.base.P cx.base.cert cx.base.feat sh with
                      | nat _ => by_cases hb : cx.bigPlan.isBigDataField d ci i = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
                      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
                        rw [hrr] at hcoreRep; exact hcoreRep
                    have hbody0Cl : isCleanNoU32
                        (if cx.dataFieldNeedsPtr d (cx.dataFieldRep d ci i sh) then
                          .load (vE (localName st.base.nextLocal))
                         else vE (localName st.base.nextLocal)) = true := by
                      split <;> rfl
                    have hbodyCl := hcl2 hfrCore ht hd hbody0Cl
                    have hscrutCl : isCleanNoU32
                        (if cx.isPtrData d then
                          match lookupLoaded loaded x d with
                          | some vx => vE vx
                          | none => .load (vE nx)
                         else vE nx) = true := by
                      split
                      · cases lookupLoaded loaded x d <;> rfl
                      · rfl
                    have hsp : ∀ (l : List Nat), isSimplePatList (l.map fun j =>
                        if j = i then .bind (localName st.base.nextLocal) else .wildcard) = true := by
                      intro l; induction l with
                      | nil => rfl
                      | cons a tl iht =>
                        simp only [List.map_cons, isSimplePatList, iht, Bool.and_true]
                        split <;> rfl
                    simp [matchE, isCleanNoU32, isCleanNoU32Arms, isSimplePat, hscrutCl, hsp, hbodyCl]
            exact hStepProj hrhs
              (dataCtorIdx_poly _ fun _ _ => ⟨_, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩)
              (fun _ => rfl)
              (fun _ _ _ _ htr =>
                let ⟨_, hle, hcl⟩ := bTrapE_ok_inv htr (fun _ _ _ => rfl)
                  (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
                ⟨hle, hcl⟩)
        | obj =>
          obtain ⟨_, s1, h1, hrhs⟩ := bBind_step_inv hrhs
          have hle1 : BStateLe st s1 := by
            have hs : ∀ (fM : (Demand → Demand) → BLowerM Unit) (upd : Demand → Demand),
                fM upd st = .ok ((), s1) →
                (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
                DemandLe st.base.demand (upd st.base.demand) → BStateLe st s1 := fun _ _ hf hd hdl => by
              rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
              exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hdl⟩, BFlagsLe.withBase _ _⟩
            exact hs _ _ h1 (fun _ _ => rfl) (by constructor <;> first | exact id | (intro _; rfl))
          split at hrhs
          · obtain ⟨_, s2, h2, hrhs⟩ := bBind_step_inv hrhs
            obtain ⟨qn, s3, hqn, hrhs⟩ := bBind_step_inv hrhs
            obtain ⟨qbn, s4, hqbn, hrhs⟩ := bBind_step_inv hrhs
            obtain ⟨tr, s5, htr, hrhs⟩ := bBind_step_inv hrhs
            obtain ⟨e1, s6, hco, hrhs⟩ := bBind_step_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs
            have hle2 : BStateLe s1 s2 := by
              have hs : ∀ (fM : BLowerM Unit), fM s1 = .ok ((), s2) →
                  (∀ s, fM s = .ok ((), { s with
                    needBigNat := true, needKlimbsToObj := true,
                    base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
                  BStateLe s1 s2 := fun _ hf hd => by
                rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
                exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
                  by constructor <;> first | exact id | (intro _; rfl)⟩
              exact hs _ h2 (fun _ => rfl)
            obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hqn (fun _ => rfl)
            obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hqbn (fun _ => rfl)
            have hle3 : BStateLe s2 { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + 1 } } :=
              ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
            have hle4 : BStateLe { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + 1 } }
                { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + 1 + 1 } } :=
              ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase2 _ _ _⟩
            obtain ⟨_, hle5, hcl5⟩ := bTrapE_ok_inv htr (fun _ _ _ => rfl)
              (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
            obtain ⟨hle6, hcl6⟩ := coerceBigE_spec hco
            refine ⟨((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).trans hle6,
              fun _ ht _ hd hfok => ?_⟩
            apply hcl6 rfl ht hd
            simp [matchE, pN, pC, natE, mk, vE, subE, litE, callE, isCleanNoU32, isCleanNoU32List,
              isCleanNoU32Arms, isSimplePat, isSimplePatList, isPeepholeU32Name, hcl5 rfl hd hfok]
          · obtain ⟨e1, s2, hco, hrhs⟩ := bBind_step_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs
            obtain ⟨hle2, hcl2⟩ := coerceBigE_spec hco
            exact ⟨hle1.trans hle2, fun _ ht _ hd _ => hcl2 rfl ht hd (isCleanNoU32_projE_b ⟨cx.base.P⟩ nx c i)⟩
        | irr | w32 | w64 | «enum» _ =>
          obtain ⟨tr, s1, htr, hrhs⟩ := bBind_step_inv hrhs
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
          obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs
          obtain ⟨_, hle1, hcl1⟩ := bTrapE_ok_inv htr (fun _ _ _ => rfl)
            (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
          exact ⟨hle1, fun _ ht _ hd hfok => hcl1 ht hd hfok⟩
  | prim op as =>
    have hallowP : bigAllowedPrim op = true := by
      cases op with
      | word w wop =>
        cases w <;> cases wop <;> simp [bigAllowedRhs, bigAllowedPrim] at hallow ⊢
      | arr _ => simp [bigAllowedRhs, bigAllowedPrim] at hallow
      | _ => rfl
    have hPrimFallback : ∀ {h0 : (do let e1 ← tPrimBigE cx vm op as target; pure (e1, none)) st = .ok ((res, xOff?), st')},
        BStateLe st st' ∧
        ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep target = true →
         BigFunCoreRepsOk cx →
         datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
         fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
         isCleanNoU32 res = true) := by
      intro h0
      obtain ⟨e1, s1, hp, h0⟩ := bBind_step_inv h0
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
      obtain ⟨⟨rfl, _⟩, rfl⟩ := h0
      obtain ⟨hle, hcl⟩ := tPrimBigE_spec hallowP hp
      exact ⟨hle, fun hvm ht _ hd _ => hcl hvm ht hd⟩
    unfold tRhsBigE at hrhs
    dsimp only at hrhs
    split at hrhs
    · rename_i x bnd
      by_cases hnz : nz.contains x = true
      · simp only [hnz, ↓reduceIte] at hrhs
        cases hl : vm.lookup x with
        | none => simp only [hl] at hrhs; exact hPrimFallback (h0 := hrhs)
        | some nr =>
          rcases nr with ⟨nx, rx⟩
          simp only [hl] at hrhs
          by_cases hfn : rx.isFieldNat = true
          · simp only [hfn, ↓reduceIte] at hrhs
            obtain ⟨hle, hcl⟩ := stepDownBigNat_poly_spec hrhs (fun _ _ _ _ _ _ => rfl)
            exact ⟨hle, fun _ ht _ hd _ => hcl ht hd⟩
          · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hrhs
            exact hPrimFallback (h0 := hrhs)
      · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hrhs
        exact hPrimFallback (h0 := hrhs)
    · rename_i x bnd
      by_cases hnz : nz.contains x = true
      · simp only [hnz, ↓reduceIte] at hrhs
        cases hl : vm.lookup x with
        | none => simp only [hl] at hrhs; exact hPrimFallback (h0 := hrhs)
        | some nr =>
          rcases nr with ⟨nx, rx⟩
          simp only [hl] at hrhs
          by_cases hfn : rx.isFieldNat = true
          · simp only [hfn, ↓reduceIte] at hrhs
            obtain ⟨hle, hcl⟩ := stepDownBigNat_poly_spec hrhs (fun _ _ _ _ _ _ => rfl)
            exact ⟨hle, fun _ ht _ hd _ => hcl ht hd⟩
          · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hrhs
            exact hPrimFallback (h0 := hrhs)
      · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hrhs
        exact hPrimFallback (h0 := hrhs)
    · rename_i x k bnd
      cases ho : offs.lookup x with
      | none => simp only [ho] at hrhs; exact hPrimFallback (h0 := hrhs)
      | some bd =>
        rcases bd with ⟨baseNm, d0⟩
        simp only [ho] at hrhs
        by_cases hle : k ≤ d0
        · simp only [hle, ↓reduceIte] at hrhs
          by_cases heq : (k == d0) = true
          · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs; exact ⟨BStateLe.refl _, fun _ _ _ _ _ => rfl⟩
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs; exact ⟨BStateLe.refl _, fun _ _ _ _ _ => rfl⟩
        · simp only [hle, ↓reduceIte] at hrhs
          exact hPrimFallback (h0 := hrhs)
    · rename_i k x bnd
      cases ho : offs.lookup x with
      | none => simp only [ho] at hrhs; exact hPrimFallback (h0 := hrhs)
      | some bd =>
        rcases bd with ⟨baseNm, d0⟩
        simp only [ho] at hrhs
        by_cases hle : k ≤ d0
        · simp only [hle, ↓reduceIte] at hrhs
          by_cases heq : (k == d0) = true
          · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs; exact ⟨BStateLe.refl _, fun _ _ _ _ _ => rfl⟩
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs; exact ⟨BStateLe.refl _, fun _ _ _ _ _ => rfl⟩
        · simp only [hle, ↓reduceIte] at hrhs
          exact hPrimFallback (h0 := hrhs)
    · exact hPrimFallback (h0 := hrhs)
  | call f as =>
    unfold tRhsBigE at hrhs
    cases hf : cx.base.P.fun? f with
    | none => simp only [hf] at hrhs; exact False.elim (except_err_elim hrhs rfl)
    | some fd =>
      simp only [hf] at hrhs
      by_cases hsz : f < cx.base.P.size
      · simp only [hsz, ↓reduceIte] at hrhs
        by_cases har : (as.length == fd.params.length) = true
        · simp only [har, ↓reduceIte] at hrhs
          obtain ⟨argEs, s1, hmap, hrhs⟩ := bBind_step_inv hrhs
          obtain ⟨e1, s2, hco, hrhs⟩ := bBind_step_inv hrhs
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
          obtain ⟨⟨rfl, _⟩, rfl⟩ := hrhs
          have hstepLe : ∀ p ∈ as.zip ((fd.params.map (·.1)).map fun p => cx.varRep f p),
              ∀ s0 e0 s1', tArgBigE cx vm p.1 p.2 s0 = .ok (e0, s1') → BStateLe s0 s1' :=
            fun _ _ _ _ _ hm => (tArgBigE_spec hm).1
          obtain ⟨hle1, _, _⟩ := mem_mapM_stateT_B hstepLe hmap
          obtain ⟨hle2, hcl2⟩ := coerceBigE_spec hco
          refine ⟨hle1.trans hle2, fun hvm ht hfc hd _ => ?_⟩
          obtain ⟨hfParams, hfRet⟩ := hfc f fd hf hsz
          have hargsCl : isCleanNoU32List argEs = true := by
            have aux : ∀ (ls : List (Arg × BigRep)) (s0 s1' : BState) (es : List Lower.Expr),
                (∀ p ∈ ls, isBigCoreRep p.2 = true) →
                ls.mapM (m := BLowerM) (fun (a, pr) => tArgBigE cx vm a pr) s0 = .ok (es, s1') →
                isCleanNoU32List es = true := by
              intro ls; induction ls with
              | nil =>
                intro _ _ _ _ hm
                simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at hm
                obtain ⟨rfl, _⟩ := hm; rfl
              | cons p tl iht =>
                intro s0 s1' es hsub hm
                rw [List.mapM_cons] at hm
                obtain ⟨e1, sm1, h1', hm⟩ := bBind_step_inv hm
                obtain ⟨es2, sm2, h2', hm⟩ := bBind_step_inv hm
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                obtain ⟨rfl, _⟩ := hm
                simp [isCleanNoU32List, (tArgBigE_spec h1').2 hvm (hsub p List.mem_cons_self) hd,
                  iht sm1 sm2 es2 (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) h2']
            exact aux _ st s1 argEs (fun p hp => by
              obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
              rw [← hqEq]; exact hfParams q hq) hmap
          exact hcl2 hfRet ht hd (isCleanNoU32_callE (isPeepholeU32Name_funName_b f) hargsCl)
        · simp only [har, Bool.false_eq_true, ↓reduceIte] at hrhs
          exact False.elim (except_err_elim hrhs rfl)
      · simp only [hsz, ↓reduceIte] at hrhs
        exact False.elim (except_err_elim hrhs rfl)

theorem tCaseBigE_spec {cx : BigCx} {nx : String} {rx retR : BigRep}
    {alts : List (CtorKey × Lower.Expr)} {d : Option Lower.Expr}
    {st st' : BState} {res : Lower.Expr}
    (hcase : tCaseBigE cx nx rx retR alts d st = .ok (res, st')) :
    BStateLe st st' ∧
    (isBigCoreRep rx = true → isBigCoreRep retR = true →
     datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
     fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
     (∀ a ∈ alts, isCleanNoU32 a.2 = true) →
     (∀ de, d = some de → isCleanNoU32 de = true) →
     isCleanNoU32 res = true) := by
  have hFirstsCl : (∀ a ∈ alts, isCleanNoU32 a.2 = true) →
      ∀ a ∈ firstPerKey [] alts, isCleanNoU32 a.2 = true := by
    intro hall a ha
    have hmem : ∀ (acc : List (CtorKey × Lower.Expr)) (ls : List (CtorKey × Lower.Expr)) (p : CtorKey × Lower.Expr),
        p ∈ firstPerKey acc ls → p ∈ acc ∨ p ∈ ls := by
      intro acc ls; induction ls generalizing acc with
      | nil => intro p hp; left; exact List.mem_reverse.mp hp
      | cons hd tl ih =>
        intro p hp
        unfold firstPerKey at hp
        by_cases hc : acc.any (fun (q : CtorKey × Lower.Expr) => q.1 == hd.1) = true
        · simp only [hc, ↓reduceIte] at hp
          rcases ih acc p hp with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp
          rcases ih (hd :: acc) p hp with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | ha'
            · exact Or.inr List.mem_cons_self
            · exact Or.inl ha'
          · exact Or.inr (List.mem_cons_of_mem _ h2)
    rcases hmem [] alts a ha with hnil | hls
    · cases hnil
    · exact hall a hls
  unfold tCaseBigE at hcase
  have hExtract : ∀ {α : Type} {g : BLowerM Lower.Expr} {f : Lower.Expr → BLowerM α}
      {r0 : α} {s' : BState},
      (match d with
       | some e => (pure e : BLowerM Lower.Expr) >>= f
       | none => g >>= f) st = .ok (r0, s') →
      ∃ fb sFb,
        ((∃ e, d = some e ∧ fb = e ∧ sFb = st) ∨ (d = none ∧ g st = .ok (fb, sFb))) ∧
        f fb sFb = .ok (r0, s') := by
    intro α g f r0 s' h0
    cases d with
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
      (isBigCoreRep retR = true → datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
       fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
       (∀ de, d = some de → isCleanNoU32 de = true) → isCleanNoU32 fb = true) := by
    rcases hfbRaw with ⟨de, hdEq, rfl, rfl⟩ | ⟨_, hfb⟩
    · exact ⟨BStateLe.refl _, fun _ _ _ hde => hde fb hdEq⟩
    · obtain ⟨_, hle, hcl⟩ := bTrapE_ok_inv hfb (fun _ _ _ => rfl)
        (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
      exact ⟨hle, fun hret hda hfok _ => hcl hret hda hfok⟩
  have hPickApp : ∀ {ok : Option CtorKey} {sa sb : BState} {be : Lower.Expr}
      {fTrap : BigCx → BigRep → String → BLowerM Lower.Expr},
      (match ok with
       | some k => (pure (((firstPerKey [] alts).find? (fun (p : CtorKey × Lower.Expr) => p.1 == k)).map (fun (p : CtorKey × Lower.Expr) => p.2) |>.getD fb) : BLowerM Lower.Expr)
       | none => fTrap cx retR "unpinned Nat literal under case") sa = .ok (be, sb) →
      (∀ e' s', fTrap cx retR "unpinned Nat literal under case" sa = .ok (e', s') →
        BStateLe sa s' ∧
        (isBigCoreRep retR = true → datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
         fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true → isCleanNoU32 e' = true)) →
      BStateLe sa sb ∧
      (isBigCoreRep retR = true → datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
       fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
       (∀ a ∈ alts, isCleanNoU32 a.2 = true) →
       (∀ de, d = some de → isCleanNoU32 de = true) →
       isCleanNoU32 be = true) := by
    intro ok sa sb be fTrap hp hT
    cases ok with
    | some k =>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨BStateLe.refl _, fun hret hda hfok halts hde => ?_⟩
      cases hf : (firstPerKey [] alts).find? (fun (p : CtorKey × Lower.Expr) => p.1 == k) with
      | none => exact hfbSpec.2 hret hda hfok hde
      | some a => exact hFirstsCl halts a (List.mem_of_find?_eq_some hf)
    | none =>
      obtain ⟨hle, hcl⟩ := hT be sb hp
      exact ⟨hle, fun hret hda hfok _ _ => hcl hret hda hfok⟩
  cases rx with
  | bigNat =>
    obtain ⟨_, s1, h1, hcase⟩ := bBind_step_inv hcase
    obtain ⟨zBody, s2, hz, hcase⟩ := bBind_step_inv hcase
    obtain ⟨sBody, s3, hs, hcase⟩ := bBind_step_inv hcase
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
    obtain ⟨rfl, rfl⟩ := hcase
    have hle1 : BStateLe sFb s1 := by
      have hst : ∀ (fM : BLowerM Unit), fM sFb = .ok ((), s1) →
          (∀ s, fM s = .ok ((), { s with
            needBigNat := true,
            base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
          BStateLe sFb s1 := fun _ hf hd => by
        rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
        exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
          by constructor <;> first | exact id | (intro _; rfl)⟩
      exact hst _ h1 (fun _ => rfl)
    obtain ⟨hle2, hcl2⟩ := hPickApp hz (fun e' s' ht =>
      let ⟨_, hle, hcl⟩ := bTrapE_ok_inv ht (fun _ _ _ => rfl)
        (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
      ⟨hle, hcl⟩)
    obtain ⟨hle3, hcl3⟩ := hPickApp hs (fun e' s' ht =>
      let ⟨_, hle, hcl⟩ := bTrapE_ok_inv ht (fun _ _ _ => rfl)
        (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
      ⟨hle, hcl⟩)
    exact ⟨((hfbSpec.1.trans hle1).trans hle2).trans hle3, fun _ hret hda hfok halts hde => by
      simp [matchE, callE, vE, isCleanNoU32, isCleanNoU32List, isCleanNoU32Arms, isSimplePat,
        isPeepholeU32Name, hcl2 hret hda hfok halts hde, hcl3 hret hda hfok halts hde]⟩
  | base rb =>
    cases rb with
    | nat _ | w8 | w16 =>
      obtain ⟨zBody, s2, hz, hcase⟩ := bBind_step_inv hcase
      obtain ⟨sBody, s3, hs, hcase⟩ := bBind_step_inv hcase
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      obtain ⟨hle2, hcl2⟩ := hPickApp hz (fun e' s' ht =>
        let ⟨_, hle, hcl⟩ := bTrapE_ok_inv ht (fun _ _ _ => rfl)
          (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
        ⟨hle, hcl⟩)
      obtain ⟨hle3, hcl3⟩ := hPickApp hs (fun e' s' ht =>
        let ⟨_, hle, hcl⟩ := bTrapE_ok_inv ht (fun _ _ _ => rfl)
          (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
        ⟨hle, hcl⟩)
      exact ⟨(hfbSpec.1.trans hle2).trans hle3, fun _ hret hda hfok halts hde => by
        simp [matchE, vE, isCleanNoU32, isCleanNoU32Arms, isSimplePat,
          hcl2 hret hda hfok halts hde, hcl3 hret hda hfok halts hde]⟩
    | «enum» ind =>
      cases he : cx.base.cert.enum? ind with
      | none => simp only [he] at hcase; exact False.elim (except_err_elim hcase rfl)
      | some ks =>
        simp only [he] at hcase
        obtain ⟨arms, s1, hfm, hcase⟩ := bBind_step_inv hcase
        let armFn : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
          if ks.contains k then
            match cx.fast.ctorEntry? cx.base.P k with
            | some (idx, entry) => some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body)
            | none => none
          else none
        have hfnEq : (fun (p : CtorKey × Lower.Expr) =>
            match p with
            | (k, body) =>
              if ks.contains k then
                match cx.fast.ctorEntry? cx.base.P k with
                | some (idx, entry) => (pure (some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body)) : BLowerM (Option (Lower.Pat × Lower.Expr)))
                | none => pure none
              else pure none) = (fun p => pure (armFn p)) := by
          funext ⟨k, body⟩; dsimp only [armFn]
          cases ks.contains k with
          | true => simp only [↓reduceIte]; cases cx.fast.ctorEntry? cx.base.P k <;> rfl
          | false => simp only [Bool.false_eq_true, ↓reduceIte]
        have hfm' : (firstPerKey [] alts).filterMapM (m := BLowerM) (fun p => pure (armFn p)) sFb = .ok (arms, s1) := by
          rw [← hfnEq]; exact hfm
        rw [filterMapM_pure_stateT_B armFn (firstPerKey [] alts) sFb, Except.ok.injEq, Prod.mk.injEq] at hfm'
        obtain ⟨rfl, rfl⟩ := hfm'
        have harmsCl : ∀ (hall : ∀ a ∈ alts, isCleanNoU32 a.2 = true),
            isCleanNoU32Arms ((firstPerKey [] alts).filterMap armFn) = true := by
          intro hall
          have hsub := hFirstsCl hall
          have aux : ∀ (ls : List (CtorKey × Lower.Expr)), (∀ a ∈ ls, isCleanNoU32 a.2 = true) →
              isCleanNoU32Arms (ls.filterMap armFn) = true := by
            intro ls; induction ls with
            | nil => intro _; rfl
            | cons p0 tl iht =>
              rcases p0 with ⟨k, body⟩
              intro hs
              cases hfa : armFn (k, body) with
              | none =>
                rw [List.filterMap_cons_none hfa]
                exact iht (fun a ha => hs a (List.mem_cons_of_mem _ ha))
              | some p =>
                rw [List.filterMap_cons_some hfa]
                have hp : isSimplePat p.1 = true ∧ isCleanNoU32 p.2 = true := by
                  dsimp only [armFn] at hfa
                  by_cases hk : ks.contains k = true
                  · simp only [hk, ↓reduceIte] at hfa
                    cases hce : cx.fast.ctorEntry? cx.base.P k with
                    | none => simp [hce] at hfa
                    | some ie =>
                      rcases ie with ⟨idx, entry⟩
                      simp only [hce, Option.some.injEq] at hfa; subst hfa
                      exact ⟨rfl, hs (k, body) List.mem_cons_self⟩
                  · have hkf : ks.contains k = false := Bool.eq_false_iff.mpr hk
                    simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hfa; cases hfa
                simp [isCleanNoU32Arms, hp.1, hp.2, iht (fun a ha => hs a (List.mem_cons_of_mem _ ha))]
          exact aux (firstPerKey [] alts) hsub
        rcases ite_blower_inv hcase with hcase | hcase
        · obtain ⟨_, hle2, hcl2⟩ := bTrapE_ok_inv hcase (fun _ _ _ => rfl)
            (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
          exact ⟨hfbSpec.1.trans hle2, fun _ hret hda hfok _ _ => hcl2 hret hda hfok⟩
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
          obtain ⟨rfl, rfl⟩ := hcase
          refine ⟨hfbSpec.1, fun _ _ _ _ halts hde => ?_⟩
          rw [isCleanNoU32_matchE_vE, isCleanNoU32Arms_append_eq, harmsCl halts, Bool.true_and]
          cases hd0 : d with
          | none => rfl
          | some de => simp [isCleanNoU32Arms, isSimplePat, hde de hd0]
    | data did =>
      cases hD : cx.fast.datasArr[did]? with
      | none => simp only [hD] at hcase; exact False.elim (except_err_elim hcase rfl)
      | some D =>
        simp only [hD] at hcase
        obtain ⟨arms, s1, hfm, hcase⟩ := bBind_step_inv hcase
        have hrep : ∀ n : Nat, isSimplePatList (List.replicate n (.wildcard : Lower.Pat)) = true := by
          intro n; induction n with | zero => rfl | succ m ih => simp [List.replicate_succ, isSimplePatList, isSimplePat, ih]
        let armFn : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
          if D.ctors.any (·.1 == k) then
            match cx.fast.ctorEntry? cx.base.P k with
            | some (idx, entry) => some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key) (List.replicate entry.arity .wildcard), body)
            | none => none
          else none
        have hfnEq : (fun (p : CtorKey × Lower.Expr) =>
            match p with
            | (k, body) =>
              if D.ctors.any (·.1 == k) then
                match cx.fast.ctorEntry? cx.base.P k with
                | some (idx, entry) => (pure (some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key) (List.replicate entry.arity .wildcard), body)) : BLowerM (Option (Lower.Pat × Lower.Expr)))
                | none => pure none
              else pure none) = (fun p => pure (armFn p)) := by
          funext ⟨k, body⟩; dsimp only [armFn]
          cases D.ctors.any (·.1 == k) with
          | true => simp only [↓reduceIte]; cases cx.fast.ctorEntry? cx.base.P k <;> rfl
          | false => simp only [Bool.false_eq_true, ↓reduceIte]
        have hfm' : (firstPerKey [] alts).filterMapM (m := BLowerM) (fun p => pure (armFn p)) sFb = .ok (arms, s1) := by
          rw [← hfnEq]; exact hfm
        rw [filterMapM_pure_stateT_B armFn (firstPerKey [] alts) sFb, Except.ok.injEq, Prod.mk.injEq] at hfm'
        obtain ⟨rfl, rfl⟩ := hfm'
        have harmsCl : ∀ (hall : ∀ a ∈ alts, isCleanNoU32 a.2 = true),
            isCleanNoU32Arms ((firstPerKey [] alts).filterMap armFn) = true := by
          intro hall
          have hsub := hFirstsCl hall
          have aux : ∀ (ls : List (CtorKey × Lower.Expr)), (∀ a ∈ ls, isCleanNoU32 a.2 = true) →
              isCleanNoU32Arms (ls.filterMap armFn) = true := by
            intro ls; induction ls with
            | nil => intro _; rfl
            | cons p0 tl iht =>
              rcases p0 with ⟨k, body⟩
              intro hs
              cases hfa : armFn (k, body) with
              | none =>
                rw [List.filterMap_cons_none hfa]
                exact iht (fun a ha => hs a (List.mem_cons_of_mem _ ha))
              | some p =>
                rw [List.filterMap_cons_some hfa]
                have hp : isSimplePat p.1 = true ∧ isCleanNoU32 p.2 = true := by
                  dsimp only [armFn] at hfa
                  by_cases hk : D.ctors.any (·.1 == k) = true
                  · simp only [hk, ↓reduceIte] at hfa
                    cases hce : cx.fast.ctorEntry? cx.base.P k with
                    | none => simp [hce] at hfa
                    | some ie =>
                      rcases ie with ⟨idx, entry⟩
                      simp only [hce, Option.some.injEq] at hfa; subst hfa
                      exact ⟨by simp [isSimplePat, hrep], hs (k, body) List.mem_cons_self⟩
                  · simp [hk] at hfa
                simp [isCleanNoU32Arms, hp.1, hp.2, iht (fun a ha => hs a (List.mem_cons_of_mem _ ha))]
          exact aux (firstPerKey [] alts) hsub
        rcases ite_blower_inv hcase with hcase | hcase
        · obtain ⟨_, hle2, hcl2⟩ := bTrapE_ok_inv hcase (fun _ _ _ => rfl)
            (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
          exact ⟨hfbSpec.1.trans hle2, fun _ hret hda hfok _ _ => hcl2 hret hda hfok⟩
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
          obtain ⟨rfl, rfl⟩ := hcase
          refine ⟨hfbSpec.1, fun _ _ _ _ halts hde => ?_⟩
          rw [isCleanNoU32_matchE_vE, isCleanNoU32Arms_append_eq, harmsCl halts, Bool.true_and]
          cases hd0 : d with
          | none => rfl
          | some de => simp [isCleanNoU32Arms, isSimplePat, hde de hd0]
    | obj =>
      obtain ⟨_, s1, h1, hcase⟩ := bBind_step_inv hcase
      obtain ⟨erTr, s2, her, hcase⟩ := bBind_step_inv hcase
      obtain ⟨stTr, s3, hst, hcase⟩ := bBind_step_inv hcase
      have hle1 : BStateLe sFb s1 := by
        have hs : ∀ (fM : (Demand → Demand) → BLowerM Unit) (upd : Demand → Demand),
            fM upd sFb = .ok ((), s1) →
            (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
            DemandLe sFb.base.demand (upd sFb.base.demand) → BStateLe sFb s1 := fun _ _ hf hd hdl => by
          rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
          exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hdl⟩, BFlagsLe.withBase _ _⟩
        exact hs _ _ h1 (fun _ _ => rfl) (by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨_, hle2, hcl2⟩ := bTrapE_ok_inv her (fun _ _ _ => rfl)
        (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
      obtain ⟨_, hle3, hcl3⟩ := bTrapE_ok_inv hst (fun _ _ _ => rfl)
        (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
      dsimp only at hcase
      cases hskip : skipObjNatArm cx.base.P (firstPerKey [] alts) with
      | true =>
        simp only [hskip, ↓reduceIte] at hcase
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        refine ⟨((hfbSpec.1.trans hle1).trans hle2).trans hle3, fun _ hret hda hfok halts hde => ?_⟩
        have ha1 := isCleanNoU32Arms_ctorArms_b ⟨cx.base.P⟩ (hFirstsCl halts)
        have ha2 : isCleanNoU32Arms [(pC "E" [], erTr), (pC "S" [.wildcard], stTr)] = true := by
          simp only [pC, isCleanNoU32Arms, isSimplePat, isSimplePatList, hcl2 hret hda hfok, hcl3 hret hda hfok, Bool.and_true]
        rw [isCleanNoU32_matchE_vE, isCleanNoU32Arms_append_eq, isCleanNoU32Arms_append_eq, ha1, ha2]
        cases hd0 : d with
        | none => rfl
        | some de => simp [isCleanNoU32Arms, isSimplePat, hde de hd0]
      | false =>
        simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hcase
        obtain ⟨_, s4, h4, hcase⟩ := bBind_step_inv hcase
        obtain ⟨q, s5, hq, hcase⟩ := bBind_step_inv hcase
        obtain ⟨qbn, s6, hqbn, hcase⟩ := bBind_step_inv hcase
        obtain ⟨zBody, s7, hz, hcase⟩ := bBind_step_inv hcase
        obtain ⟨sBody, s8, hs, hcase⟩ := bBind_step_inv hcase
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        have hle4 : BStateLe s3 s4 := by
          have hst' : ∀ (fM : BLowerM Unit), fM s3 = .ok ((), s4) →
              (∀ s, fM s = .ok ((), { s with
                needBigNat := true,
                base := { s.base with demand := { s.base.demand with needU64Bitwise := true } } })) →
              BStateLe s3 s4 := fun _ hf hd => by
            rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
            exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
              by constructor <;> first | exact id | (intro _; rfl)⟩
          exact hst' _ h4 (fun _ => rfl)
        obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hq (fun _ => rfl)
        obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hqbn (fun _ => rfl)
        have hle5 : BStateLe s4 { s4 with base := { s4.base with nextLocal := s4.base.nextLocal + 1 } } :=
          ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
        have hle6 : BStateLe { s4 with base := { s4.base with nextLocal := s4.base.nextLocal + 1 } }
            { s4 with base := { s4.base with nextLocal := s4.base.nextLocal + 1 + 1 } } :=
          ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase2 _ _ _⟩
        obtain ⟨hle7, hcl7⟩ := hPickApp hz (fun e' s' ht =>
          let ⟨_, hle, hcl⟩ := bTrapE_ok_inv ht (fun _ _ _ => rfl)
            (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
          ⟨hle, hcl⟩)
        obtain ⟨hle8, hcl8⟩ := hPickApp hs (fun e' s' ht =>
          let ⟨_, hle, hcl⟩ := bTrapE_ok_inv ht (fun _ _ _ => rfl)
            (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
          ⟨hle, hcl⟩)
        refine ⟨(((((((hfbSpec.1.trans hle1).trans hle2).trans hle3).trans hle4).trans hle5).trans hle6).trans hle7).trans hle8,
          fun _ hret hda hfok halts hde => ?_⟩
        have ha1 := isCleanNoU32Arms_ctorArms_b ⟨cx.base.P⟩ (hFirstsCl halts)
        have ha2 : isCleanNoU32Arms
            [(pN (.bind (localName s4.base.nextLocal)),
                matchE (vE (localName s4.base.nextLocal)) [(.literal 0, zBody), (.wildcard, sBody)]),
             (pC "BN" [.bind (localName (s4.base.nextLocal + 1))],
                matchE (callE "KernelPrim::klimbs_is_zero" [vE (localName (s4.base.nextLocal + 1))])
                  [(.literal 0, sBody), (.wildcard, zBody)]),
             (pC "E" [], erTr), (pC "S" [.wildcard], stTr)] = true := by
          simp [pN, pC, matchE, callE, vE, isCleanNoU32, isCleanNoU32List, isCleanNoU32Arms,
            isSimplePat, isSimplePatList, isPeepholeU32Name,
            hcl2 hret hda hfok, hcl3 hret hda hfok,
            hcl7 hret hda hfok halts hde, hcl8 hret hda hfok halts hde]
        rw [isCleanNoU32_matchE_vE, isCleanNoU32Arms_append_eq, isCleanNoU32Arms_append_eq, ha1, ha2]
        cases hd0 : d with
        | none => rfl
        | some de => simp [isCleanNoU32Arms, isSimplePat, hde de hd0]
    | irr =>
      dsimp only at hcase
      obtain ⟨_, hle2, hcl2⟩ := bTrapE_ok_inv hcase (fun _ _ _ => rfl)
        (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
      exact ⟨hfbSpec.1.trans hle2, fun _ hret hda hfok _ _ => hcl2 hret hda hfok⟩
    | w32 =>
      obtain ⟨zBody, s2, hz, hcase⟩ := bBind_step_inv hcase
      obtain ⟨sBody, s3, hs, hcase⟩ := bBind_step_inv hcase
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      obtain ⟨hle2, _⟩ := hPickApp hz (fun e' s' ht =>
        let ⟨_, hle, hcl⟩ := bTrapE_ok_inv ht (fun _ _ _ => rfl)
          (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
        ⟨hle, hcl⟩)
      obtain ⟨hle3, _⟩ := hPickApp hs (fun e' s' ht =>
        let ⟨_, hle, hcl⟩ := bTrapE_ok_inv ht (fun _ _ _ => rfl)
          (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
        ⟨hle, hcl⟩)
      exact ⟨(hfbSpec.1.trans hle2).trans hle3, fun hrx => by simp [isBigCoreRep, isNatCoreRep] at hrx⟩
    | w64 =>
      obtain ⟨_, s1, h1, hcase⟩ := bBind_step_inv hcase
      obtain ⟨zBody, s2, hz, hcase⟩ := bBind_step_inv hcase
      obtain ⟨sBody, s3, hs, hcase⟩ := bBind_step_inv hcase
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      have hle1 : BStateLe sFb s1 := by
        have hs' : ∀ (fM : (Demand → Demand) → BLowerM Unit) (upd : Demand → Demand),
            fM upd sFb = .ok ((), s1) →
            (∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } })) →
            DemandLe sFb.base.demand (upd sFb.base.demand) → BStateLe sFb s1 := fun _ _ hf hd hdl => by
          rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf)
          exact ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, hdl⟩, BFlagsLe.withBase _ _⟩
        exact hs' _ _ h1 (fun _ _ => rfl) (by constructor <;> first | exact id | (intro _; rfl))
      obtain ⟨hle2, _⟩ := hPickApp hz (fun e' s' ht =>
        let ⟨_, hle, hcl⟩ := bTrapE_ok_inv ht (fun _ _ _ => rfl)
          (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
        ⟨hle, hcl⟩)
      obtain ⟨hle3, _⟩ := hPickApp hs (fun e' s' ht =>
        let ⟨_, hle, hcl⟩ := bTrapE_ok_inv ht (fun _ _ _ => rfl)
          (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
        ⟨hle, hcl⟩)
      exact ⟨((hfbSpec.1.trans hle1).trans hle2).trans hle3, fun hrx => by simp [isBigCoreRep, isNatCoreRep] at hrx⟩

/-- Join-point environment core-rep and clean-name invariant. -/
def BJEnvCoreOk (jenv : List BJEntry) : Prop :=
  ∀ je ∈ jenv,
    isPeepholeU32Name je.fnName = false ∧
    (∀ p ∈ je.paramReps, isBigCoreRep p = true) ∧
    isBigCoreRep je.retRep = true

private theorem bBindVmPub_core {vm : BVarMap} :
    ∀ {ps : List Var} {nrs : List (String × BigRep)},
      (∀ p ∈ vm, isBigCoreRep p.2.2 = true) →
      (∀ nr ∈ nrs, isBigCoreRep nr.2 = true) →
      ∀ p ∈ bBindVmPub vm ps nrs, isBigCoreRep p.2.2 = true
  | [], _, hvm, _, p, hp => hvm p hp
  | _ :: _, [], hvm, _, p, hp => hvm p hp
  | x :: xs, nr :: nrs, hvm, hnrs, p, hp =>
    bBindVmPub_core (vm := (x, nr) :: vm)
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hm
        · exact hnrs nr List.mem_cons_self
        · exact hvm q hm)
      (fun q hq => hnrs q (List.mem_cons_of_mem _ hq)) p hp

mutual

theorem tCodeBigE_spec {cx : BigCx} {fid : FunId} {retR : BigRep} :
    ∀ {vm : BVarMap} {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
      {c : Code} {st st' : BState} {res : Lower.Expr},
      codeBigOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.funShapes fid) c = true →
      tCodeBigE cx fid retR vm jenv nz offs loaded c st = .ok (res, st') →
      BCodeStateLe st st' ∧
      ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → BJEnvCoreOk jenv → isBigCoreRep retR = true →
       BigFunCoreRepsOk cx →
       datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
       fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
       (∀ g ∈ st.base.lifted, isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j') →
       isCleanNoU32 res = true ∧ ∀ g ∈ st'.base.lifted, isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j')
  | vm, jenv, nz, offs, loaded, .bind x r k, st, st', res, hok, hcode => by
    simp only [codeBigOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hrAllow, hxRepEq⟩, hxCoreRep⟩, hkOk⟩ := hok
    have hrxCore : isBigCoreRep (cx.varRep fid x) = true := by
      unfold BigCx.varRep; rw [hxRepEq]
      cases hrr : repOf cx.base.P cx.base.cert cx.base.feat ((cx.base.funShapes fid).var x) with
      | nat _ => by_cases hb : cx.bigPlan.isBigVar fid x = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
        rw [hrr] at hxCoreRep; exact hxCoreRep
    unfold tCodeBigE at hcode
    obtain ⟨_, s1, hmr, hcode⟩ := bBind_step_inv hcode
    obtain ⟨_, _, hlf1, hle1⟩ :=
      markBigRep_ok_inv hmr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun r' s' h1 h2 h3 => by cases r' with
          | bigNat => exact False.elim (h1 rfl)
          | base rb => cases rb with
            | obj => exact False.elim (h2 rfl)
            | w64 => exact False.elim (h3 rfl)
            | _ => rfl)
    cases hpre : preloadBigProj? cx vm loaded x r k with
    | some znd =>
      rcases znd with ⟨z, nzNm, d⟩
      simp only [hpre] at hcode
      obtain ⟨vx, s2, hvx, hcode⟩ := bBind_step_inv hcode
      obtain ⟨⟨re, xOff?⟩, s3, hrhs, hcode⟩ := bBind_step_inv hcode
      obtain ⟨nx, s4, hnx, hcode⟩ := bBind_step_inv hcode
      obtain ⟨ke, s5, hk, hcode⟩ := bBind_step_inv hcode
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
      obtain ⟨rfl, rfl⟩ := hcode
      obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hvx (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hnx (fun _ => rfl)
      have hleVx : BStateLe s1 { s1 with base := { s1.base with nextLocal := s1.base.nextLocal + 1 } } :=
        ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
      obtain ⟨hleR, hclR⟩ := tRhsBigE_spec hrAllow hrhs
      have hleNx : BStateLe s3 { s3 with base := { s3.base with nextLocal := s3.base.nextLocal + 1 } } :=
        ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
      obtain ⟨hleK, hclK⟩ := tCodeBigE_spec hkOk hk
      refine ⟨(((hle1.trans hleVx).trans hleR).trans hleNx).toCodeLe.trans hleK,
        fun hvm hj hret hfc hda hfok hlft => ?_⟩
      have hlft4 : ∀ g ∈ ({ s3 with base := { s3.base with nextLocal := s3.base.nextLocal + 1 } }).base.lifted,
          isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j' := by
        simpa [hleR.base.lifted, hlf1] using hlft
      have hvm' : ∀ p ∈ ((x, localName s3.base.nextLocal, cx.varRep fid x) :: vm), isBigCoreRep p.2.2 = true := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hm
        · exact hrxCore
        · exact hvm p hm
      obtain ⟨hkeCl, hlft5⟩ := hclK hvm' hj hret hfc hda hfok hlft4
      exact ⟨by simp [letE, vE, isCleanNoU32, isSimplePat, hclR hvm hrxCore hfc hda hfok, hkeCl], hlft5⟩
    | none =>
      simp only [hpre] at hcode
      obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := bBind_step_inv hcode
      obtain ⟨nx, s3, hnx, hcode⟩ := bBind_step_inv hcode
      obtain ⟨ke, s4, hk, hcode⟩ := bBind_step_inv hcode
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
      obtain ⟨rfl, rfl⟩ := hcode
      obtain ⟨hleR, hclR⟩ := tRhsBigE_spec hrAllow hrhs
      obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hnx (fun _ => rfl)
      have hleNx : BStateLe s2 { s2 with base := { s2.base with nextLocal := s2.base.nextLocal + 1 } } :=
        ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
      obtain ⟨hleK, hclK⟩ := tCodeBigE_spec hkOk hk
      refine ⟨((hle1.trans hleR).trans hleNx).toCodeLe.trans hleK,
        fun hvm hj hret hfc hda hfok hlft => ?_⟩
      have hlft3 : ∀ g ∈ ({ s2 with base := { s2.base with nextLocal := s2.base.nextLocal + 1 } }).base.lifted,
          isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j' := by
        simpa [hleR.base.lifted, hlf1] using hlft
      have hvm' : ∀ p ∈ ((x, localName s2.base.nextLocal, cx.varRep fid x) :: vm), isBigCoreRep p.2.2 = true := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hm
        · exact hrxCore
        · exact hvm p hm
      obtain ⟨hkeCl, hlft4⟩ := hclK hvm' hj hret hfc hda hfok hlft3
      exact ⟨by simp [letE, isCleanNoU32, isSimplePat, hclR hvm hrxCore hfc hda hfok, hkeCl], hlft4⟩
  | vm, jenv, nz, offs, loaded, .jp j ps isRec body k, st, st', res, hok, hcode => by
    simp only [codeBigOk, Bool.and_eq_true] at hok
    obtain ⟨⟨hpsOk, hbOk⟩, hkOk⟩ := hok
    have hpsCore : ∀ p ∈ ps, isBigCoreRep (cx.varRep fid p) = true := by
      intro p hp
      have h1 := List.all_eq_true.mp hpsOk p hp
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      unfold BigCx.varRep; rw [h1.1]
      cases hrr : repOf cx.base.P cx.base.cert cx.base.feat ((cx.base.funShapes fid).var p) with
      | nat _ => by_cases hb : cx.bigPlan.isBigVar fid p = true <;> simp [hb, isBigCoreRep, isNatCoreRep]
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
        rw [hrr] at h1; exact h1.2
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
    obtain ⟨_, _, hlf2, hle2⟩ := forIn_markBigRep_snd_ok_inv hmCaps (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun r' s' h1 h2 h3 => by cases r' with
        | bigNat => exact False.elim (h1 rfl)
        | base rb => cases rb with
          | obj => exact False.elim (h2 rfl)
          | w64 => exact False.elim (h3 rfl)
          | _ => rfl)
    obtain ⟨_, _, hlf3, hle3⟩ := forIn_markBigRep_id_ok_inv hmParams (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun r' s' h1 h2 h3 => by cases r' with
        | bigNat => exact False.elim (h1 rfl)
        | base rb => cases rb with
          | obj => exact False.elim (h2 rfl)
          | w64 => exact False.elim (h3 rfl)
          | _ => rfl)
    obtain ⟨_, _, hlf4, hle4⟩ := markBigRep_ok_inv hmRet (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun r' s' h1 h2 h3 => by cases r' with
        | bigNat => exact False.elim (h1 rfl)
        | base rb => cases rb with
          | obj => exact False.elim (h2 rfl)
          | w64 => exact False.elim (h3 rfl)
          | _ => rfl)
    obtain ⟨rfl, rfl⟩ := bFreshLocals_ok_inv hpns (fun _ => rfl) (fun _ _ => rfl)
    have hle5 : BStateLe s4 { s4 with base := { s4.base with nextLocal := s4.base.nextLocal + ps.length } } :=
      ⟨⟨Nat.le_add_right _ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
    have hbody' := bBindVm_tCodeBigE hbody (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    obtain ⟨hleB, hclB⟩ := tCodeBigE_spec hbOk hbody'
    have ⟨gEmit, hgName, hgBody, hemitEq⟩ : ∃ g : Lower.Fn,
        g.name = jpFunName fid st.base.nextJp ∧ g.body = bodyExpr ∧
        s7 = { s6 with base := { s6.base with lifted := s6.base.lifted ++ [g] } } := by
      have hs : ∀ (fE : Lower.Fn → BLowerM Unit) (g : Lower.Fn), fE g s6 = .ok ((), s7) →
          (∀ g' s, fE g' s = .ok ((), { s with base := { s.base with lifted := s.base.lifted ++ [g'] } })) →
          g.name = jpFunName fid st.base.nextJp → g.body = bodyExpr →
          ∃ g0 : Lower.Fn, g0.name = jpFunName fid st.base.nextJp ∧ g0.body = bodyExpr ∧
            s7 = { s6 with base := { s6.base with lifted := s6.base.lifted ++ [g0] } } :=
        fun _ g hf hd hn hb => by rw [hd] at hf; exact ⟨g, hn, hb, (Prod.mk.inj (Except.ok.inj hf)).2.symm⟩
      exact hs _ _ hemit (fun _ _ => rfl) rfl rfl
    subst hemitEq
    have hleEmit : BCodeStateLe s6 { s6 with base := { s6.base with lifted := s6.base.lifted ++ [gEmit] } } :=
      ⟨⟨Nat.le_refl _, Nat.le_refl _, fun _ h => List.mem_append_left _ h, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
    obtain ⟨hleK, hclK⟩ := tCodeBigE_spec hkOk hk
    refine ⟨((((((hle1.trans hle2).trans hle3).trans hle4).trans hle5).toCodeLe.trans hleB).trans hleEmit).trans hleK,
      fun hvm hj hret hfc hda hfok hlft => ?_⟩
    have hjiCore : ∀ caps, BJEnvCoreOk (⟨j, jpFunName fid st.base.nextJp, caps, ps.map fun p => cx.varRep fid p, retR⟩ :: jenv) := by
      intro caps je hje
      rcases List.mem_cons.mp hje with rfl | htl
      · refine ⟨isPeepholeU32Name_jpFunName_b fid st.base.nextJp, ?_, hret⟩
        intro pr hpr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr
        exact hpsCore p hp
      · exact hj je htl
    have hbodyJCore : ∀ caps, BJEnvCoreOk (if isRec then ⟨j, jpFunName fid st.base.nextJp, caps, ps.map fun p => cx.varRep fid p, retR⟩ :: jenv else jenv) := by
      intro caps
      split
      · exact hjiCore caps
      · exact hj
    have hbodyVmCore : ∀ p ∈ bBindVmPub vm ps (((List.range ps.length).map fun i => localName (s4.base.nextLocal + i)).zip (ps.map fun p => cx.varRep fid p)),
        isBigCoreRep p.2.2 = true := by
      apply bBindVmPub_core hvm
      intro nr hnr
      obtain ⟨p, hp, hpEq⟩ := List.mem_map.mp (List.of_mem_zip hnr).2
      rw [← hpEq]; exact hpsCore p hp
    have hlft5 : ∀ g ∈ ({ s4 with base := { s4.base with nextLocal := s4.base.nextLocal + ps.length } }).base.lifted,
        isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j' := by
      simpa [hlf4, hlf3, hlf2] using hlft
    obtain ⟨hbCl, hlft6⟩ := hclB hbodyVmCore (hbodyJCore _) hret hfc hda hfok hlft5
    have hlft7 : ∀ g ∈ ({ s6 with base := { s6.base with lifted := s6.base.lifted ++ [gEmit] } }).base.lifted,
        isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j' := by
      intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · exact hlft6 g h1
      · simp only [List.mem_singleton] at h2; subst h2
        exact ⟨by rw [hgBody]; exact hbCl, by rw [hgName]; simp [jpFunName, String.toList_ofList]⟩
    exact hclK hvm (hjiCore _) hret hfc hda hfok hlft7
  | vm, jenv, nz, offs, loaded, .jmp j as, st, st', res, _, hcode => by
    unfold tCodeBigE at hcode
    cases hj : jenv.find? (·.id == j) with
    | none => simp only [hj] at hcode; exact False.elim (except_err_elim hcode rfl)
    | some ji =>
      simp only [hj] at hcode
      by_cases har : (as.length == ji.paramReps.length) = true
      · simp only [har, ↓reduceIte] at hcode
        obtain ⟨argEs, s1, hmap, hcode⟩ := bBind_step_inv hcode
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
        obtain ⟨rfl, rfl⟩ := hcode
        have hstepLe : ∀ p ∈ as.zip ji.paramReps, ∀ s0 e0 s1',
            tArgBigE cx vm p.1 p.2 s0 = .ok (e0, s1') → BStateLe s0 s1' :=
          fun _ _ _ _ _ hm => (tArgBigE_spec hm).1
        obtain ⟨hle1, _, _⟩ := mem_mapM_stateT_B hstepLe hmap
        refine ⟨hle1.toCodeLe, fun hvm hjCore _ _ hda _ hlft => ?_⟩
        obtain ⟨hnm, hprCore, _⟩ := hjCore ji (List.mem_of_find?_eq_some hj)
        have hargsCl : isCleanNoU32List argEs = true := by
          have aux : ∀ (ls : List (Arg × BigRep)) (s0 s1' : BState) (es : List Lower.Expr),
              (∀ p ∈ ls, isBigCoreRep p.2 = true) →
              ls.mapM (m := BLowerM) (fun (a, pr) => tArgBigE cx vm a pr) s0 = .ok (es, s1') →
              isCleanNoU32List es = true := by
            intro ls; induction ls with
            | nil =>
              intro _ _ _ _ hm
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, _⟩ := hm; rfl
            | cons p tl iht =>
              intro s0 s1' es hsub hm
              rw [List.mapM_cons] at hm
              obtain ⟨e1, sm1, h1', hm⟩ := bBind_step_inv hm
              obtain ⟨es2, sm2, h2', hm⟩ := bBind_step_inv hm
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, _⟩ := hm
              simp [isCleanNoU32List, (tArgBigE_spec h1').2 hvm (hsub p List.mem_cons_self) hda,
                iht sm1 sm2 es2 (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) h2']
          exact aux _ st s1 argEs (fun p hp => hprCore p.2 (List.of_mem_zip hp).2) hmap
        have hcapsCl : isCleanNoU32List (ji.capVars.map fun (nm, _) => vE nm) = true := by
          have : (ji.capVars.map fun (nm, _) => vE nm) = (ji.capVars.map Prod.fst).map vE := by
            rw [List.map_map]; rfl
          rw [this]; exact isCleanNoU32List_map_vE _
        have hallCl : isCleanNoU32List ((ji.capVars.map fun (nm, _) => vE nm) ++ argEs) = true := by
          rw [isCleanNoU32List_iff] at hcapsCl hargsCl ⊢
          intro e he; rcases List.mem_append.mp he with h1 | h2
          · exact hcapsCl e h1
          · exact hargsCl e h2
        exact ⟨isCleanNoU32_callE hnm hallCl, by simpa [hle1.base.lifted] using hlft⟩
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at hcode
        exact False.elim (except_err_elim hcode rfl)
  | vm, jenv, nz, offs, loaded, .case x alts d, st, st', res, hok, hcode => by
    simp only [codeBigOk, Bool.and_eq_true] at hok
    obtain ⟨halOk, hdOk⟩ := hok
    unfold tCodeBigE at hcode
    cases hl : vm.lookup x with
    | none => simp only [hl] at hcode; exact False.elim (except_err_elim hcode rfl)
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl] at hcode
      have hrxCore : (∀ p ∈ vm, isBigCoreRep p.2.2 = true) → isBigCoreRep rx = true := by
        intro hvm
        have hm : (x, (nx, rx)) ∈ vm := by
          have aux : ∀ (l : BVarMap), l.lookup x = some (nx, rx) → (x, (nx, rx)) ∈ l := by
            intro l; induction l with
            | nil => intro h0; cases h0
            | cons hd tl ih =>
              intro h0; rcases hd with ⟨k, v⟩
              simp only [List.lookup_cons] at h0
              cases heq : (x == k) with
              | true =>
                simp only [heq, Option.some.injEq] at h0
                subst h0; rw [beq_iff_eq.mp heq]; exact List.mem_cons_self
              | false =>
                simp only [heq] at h0
                exact List.mem_cons_of_mem _ (ih h0)
          exact aux vm hl
        exact hvm _ hm
      have hBranch : ∀ (nx' : String) (loaded' : LoadedMap) (st0 : BState) (res0 : Lower.Expr) (st1 : BState),
          (do let altExprs ← tAltsBigE cx fid retR vm jenv nz offs loaded' x rx alts
              let dExpr ← tOptBigE cx fid retR vm jenv nz offs loaded' d
              tCaseBigE cx nx' rx retR altExprs dExpr) st0 = .ok (res0, st1) →
          BCodeStateLe st0 st1 ∧
          ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → BJEnvCoreOk jenv → isBigCoreRep retR = true →
           BigFunCoreRepsOk cx →
           datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
           fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
           (∀ g ∈ st0.base.lifted, isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j') →
           isCleanNoU32 res0 = true ∧ ∀ g ∈ st1.base.lifted, isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j') := by
        intro nx' loaded' st0 res0 st1 h0
        obtain ⟨altEs, s1, hal, h0⟩ := bBind_step_inv h0
        obtain ⟨dE, s2, hopt, hca⟩ := bBind_step_inv h0
        obtain ⟨hleA, hclA⟩ := tAltsBigE_spec halOk hal
        obtain ⟨hleO, hclO⟩ := tOptBigE_spec hdOk hopt
        obtain ⟨hleC, hclC⟩ := tCaseBigE_spec hca
        refine ⟨(hleA.trans hleO).trans hleC.toCodeLe, fun hvm hj hret hfc hda hfok hlft => ?_⟩
        obtain ⟨halCl, hlft1⟩ := hclA hvm hj hret hfc hda hfok hlft
        obtain ⟨hoptCl, hlft2⟩ := hclO hvm hj hret hfc hda hfok hlft1
        exact ⟨hclC (hrxCore hvm) hret hda hfok halCl hoptCl, by simpa [hleC.base.lifted] using hlft2⟩
      cases rx with
      | base rb =>
        cases rb with
        | data did =>
          by_cases hp : cx.isPtrData did = true
          · simp only [hp, ↓reduceIte] at hcode
            cases hll : lookupLoaded loaded x did with
            | some vx => simp only [hll] at hcode; exact hBranch vx loaded st res st' hcode
            | none =>
              simp only [hll] at hcode
              obtain ⟨vx, s1, hvx, hcode⟩ := bBind_step_inv hcode
              obtain ⟨rfl, rfl⟩ := bFreshLocal_poly hvx (fun _ => rfl)
              have hle1 : BStateLe st { st with base := { st.base with nextLocal := st.base.nextLocal + 1 } } :=
                ⟨⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩, BFlagsLe.withBase _ _⟩
              obtain ⟨altEs, s2, hal, hcode⟩ := bBind_step_inv hcode
              obtain ⟨dE, s3, hopt, hcode⟩ := bBind_step_inv hcode
              obtain ⟨ce, s4, hca, hcode⟩ := bBind_step_inv hcode
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
              obtain ⟨rfl, rfl⟩ := hcode
              obtain ⟨hleA, hclA⟩ := tAltsBigE_spec halOk hal
              obtain ⟨hleO, hclO⟩ := tOptBigE_spec hdOk hopt
              obtain ⟨hleC, hclC⟩ := tCaseBigE_spec hca
              refine ⟨((hle1.toCodeLe.trans hleA).trans hleO).trans hleC.toCodeLe,
                fun hvm hj hret hfc hda hfok hlft => ?_⟩
              obtain ⟨halCl, hlft2⟩ := hclA hvm hj hret hfc hda hfok hlft
              obtain ⟨hoptCl, hlft3⟩ := hclO hvm hj hret hfc hda hfok hlft2
              exact ⟨by simp [letE, vE, isCleanNoU32, isSimplePat, hclC (hrxCore hvm) hret hda hfok halCl hoptCl],
                by simpa [hleC.base.lifted] using hlft3⟩
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcode
            exact hBranch nx loaded st res st' hcode
        | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
          exact hBranch nx loaded st res st' hcode
      | bigNat => exact hBranch nx loaded st res st' hcode
  | vm, jenv, nz, offs, loaded, .ret a, st, st', res, _, hcode => by
    unfold tCodeBigE at hcode
    obtain ⟨hle, hcl⟩ := tArgBigE_spec hcode
    exact ⟨hle.toCodeLe, fun hvm _ hret _ hda _ hlft =>
      ⟨hcl hvm hret hda, by simpa [hle.base.lifted] using hlft⟩⟩
  | vm, jenv, nz, offs, loaded, .tcall f as, st, st', res, _, hcode => by
    unfold tCodeBigE at hcode
    cases hf : cx.base.P.fun? f with
    | none => simp only [hf] at hcode; exact False.elim (except_err_elim hcode rfl)
    | some fd =>
      simp only [hf] at hcode
      by_cases hsz : f < cx.base.P.size
      · simp only [hsz, ↓reduceIte] at hcode
        by_cases har : (as.length == fd.params.length) = true
        · simp only [har, ↓reduceIte] at hcode
          obtain ⟨argEs, s1, hmap, hco⟩ := bBind_step_inv hcode
          have hstepLe : ∀ p ∈ as.zip ((fd.params.map (·.1)).map fun p => cx.varRep f p),
              ∀ s0 e0 s1', tArgBigE cx vm p.1 p.2 s0 = .ok (e0, s1') → BStateLe s0 s1' :=
            fun _ _ _ _ _ hm => (tArgBigE_spec hm).1
          obtain ⟨hle1, _, _⟩ := mem_mapM_stateT_B hstepLe hmap
          obtain ⟨hle2, hcl2⟩ := coerceBigE_spec hco
          refine ⟨(hle1.trans hle2).toCodeLe, fun hvm _ hret hfc hda _ hlft => ?_⟩
          obtain ⟨hfParams, hfRet⟩ := hfc f fd hf hsz
          have hargsCl : isCleanNoU32List argEs = true := by
            have aux : ∀ (ls : List (Arg × BigRep)) (s0 s1' : BState) (es : List Lower.Expr),
                (∀ p ∈ ls, isBigCoreRep p.2 = true) →
                ls.mapM (m := BLowerM) (fun (a, pr) => tArgBigE cx vm a pr) s0 = .ok (es, s1') →
                isCleanNoU32List es = true := by
              intro ls; induction ls with
              | nil =>
                intro _ _ _ _ hm
                simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at hm
                obtain ⟨rfl, _⟩ := hm; rfl
              | cons p tl iht =>
                intro s0 s1' es hsub hm
                rw [List.mapM_cons] at hm
                obtain ⟨e1, sm1, h1', hm⟩ := bBind_step_inv hm
                obtain ⟨es2, sm2, h2', hm⟩ := bBind_step_inv hm
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
                obtain ⟨rfl, _⟩ := hm
                simp [isCleanNoU32List, (tArgBigE_spec h1').2 hvm (hsub p List.mem_cons_self) hda,
                  iht sm1 sm2 es2 (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) h2']
            exact aux _ st s1 argEs (fun p hp => by
              obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
              rw [← hqEq]; exact hfParams q hq) hmap
          exact ⟨hcl2 hfRet hret hda (isCleanNoU32_callE (isPeepholeU32Name_funName_b f) hargsCl),
            by simpa [hle2.base.lifted, hle1.base.lifted] using hlft⟩
        · simp only [har, Bool.false_eq_true, ↓reduceIte] at hcode
          exact False.elim (except_err_elim hcode rfl)
      · simp only [hsz, ↓reduceIte] at hcode
        exact False.elim (except_err_elim hcode rfl)
  | vm, jenv, nz, offs, loaded, .trap, st, st', res, _, hcode => by
    unfold tCodeBigE at hcode
    obtain ⟨_, hle, hcl⟩ := bTrapE_ok_inv hcode (fun _ _ _ => rfl)
      (fun fuel r' _ => by cases fuel <;> cases r' with | bigNat => rfl | base rb => cases rb <;> rfl)
    exact ⟨hle.toCodeLe, fun _ _ hret _ hda hfok hlft =>
      ⟨hcl hret hda hfok, by simpa [hle.base.lifted] using hlft⟩⟩

theorem tAltsBigE_spec {cx : BigCx} {fid : FunId} {retR : BigRep} :
    ∀ {vm : BVarMap} {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
      {scrut : Var} {scrutR : BigRep} {alts : List Alt} {st st' : BState}
      {res : List (CtorKey × Lower.Expr)},
      altsBigOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.funShapes fid) alts = true →
      tAltsBigE cx fid retR vm jenv nz offs loaded scrut scrutR alts st = .ok (res, st') →
      BCodeStateLe st st' ∧
      ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → BJEnvCoreOk jenv → isBigCoreRep retR = true →
       BigFunCoreRepsOk cx →
       datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
       fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
       (∀ g ∈ st.base.lifted, isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j') →
       (∀ a ∈ res, isCleanNoU32 a.2 = true) ∧ ∀ g ∈ st'.base.lifted, isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j')
  | _, _, _, _, _, _, _, [], st, st', res, _, h => by
    unfold tAltsBigE at h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨BCodeStateLe.refl _, fun _ _ _ _ _ _ hlft => ⟨fun _ hm => (by cases hm), hlft⟩⟩
  | vm, jenv, nz, offs, loaded, scrut, scrutR, .mk k b :: rest, st, st', res, hok, h => by
    simp only [altsBigOk, Bool.and_eq_true] at hok
    unfold tAltsBigE at h
    obtain ⟨be, s1, hb, h⟩ := bBind_step_inv h
    obtain ⟨re, s2, hr, h⟩ := bBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hle1, hcl1⟩ := tCodeBigE_spec hok.1.2 hb
    obtain ⟨hle2, hcl2⟩ := tAltsBigE_spec hok.2 hr
    refine ⟨hle1.trans hle2, fun hvm hj hret hfc hda hfok hlft => ?_⟩
    obtain ⟨hbCl, hlft1⟩ := hcl1 hvm hj hret hfc hda hfok hlft
    obtain ⟨hrCl, hlft2⟩ := hcl2 hvm hj hret hfc hda hfok hlft1
    refine ⟨fun a ha => ?_, hlft2⟩
    rcases List.mem_cons.mp ha with rfl | htl
    · exact hbCl
    · exact hrCl a htl

theorem tOptBigE_spec {cx : BigCx} {fid : FunId} {retR : BigRep} :
    ∀ {vm : BVarMap} {jenv : List BJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
      {opt : Option Code} {st st' : BState} {res : Option Lower.Expr},
      optBigOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.funShapes fid) opt = true →
      tOptBigE cx fid retR vm jenv nz offs loaded opt st = .ok (res, st') →
      BCodeStateLe st st' ∧
      ((∀ p ∈ vm, isBigCoreRep p.2.2 = true) → BJEnvCoreOk jenv → isBigCoreRep retR = true →
       BigFunCoreRepsOk cx →
       datasNatCoreReps cx.base.P cx.base.cert cx.base.feat = true →
       fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true →
       (∀ g ∈ st.base.lifted, isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j') →
       (∀ de, res = some de → isCleanNoU32 de = true) ∧ ∀ g ∈ st'.base.lifted, isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j')
  | _, _, _, _, _, none, st, st', res, _, h => by
    unfold tOptBigE at h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨BCodeStateLe.refl _, fun _ _ _ _ _ _ hlft => ⟨fun _ he => (by cases he), hlft⟩⟩
  | vm, jenv, nz, offs, loaded, some c, st, st', res, hok, h => by
    unfold tOptBigE at h
    obtain ⟨e1, s1, hc, h⟩ := bBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hle1, hcl1⟩ := tCodeBigE_spec hok hc
    refine ⟨hle1, fun hvm hj hret hfc hda hfok hlft => ?_⟩
    obtain ⟨heCl, hlft1⟩ := hcl1 hvm hj hret hfc hda hfok hlft
    exact ⟨fun de hde => by simp only [Option.some.injEq] at hde; subst hde; exact heCl, hlft1⟩

end

/-! ### `tFunBigE_spec`, `tEntryBigE_spec`, `BigProgramState.hasFun`, and `BigProgramState.hasEntry` -/

private def tFunBigBuildFns (cx : BigCx) (fid : FunId) (fd : Fun)
    (ptrEqWrap? : Option PtrEqWrapSpec) (pns : List String) (paramReps : List BigRep)
    (retR : BigRep) (body : Lower.Expr) (liftedHere : List Lower.Fn) : List Lower.Fn :=
  let params := (pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r)
  let mainFn : Lower.Fn := {
    name := funName fid
    params
    result := cx.aiurTy retR
    body
    isInline := shouldInlineFun cx.base.P cx.base.sched fid fd
  }
  match ptrEqWrap? with
  | some w =>
    if pns.length == w.prefixLen + 2 then
      match pns.drop w.prefixLen with
      | [p0, p1] =>
        let wrapperFn : Lower.Fn := {
          name := funName fid
          params
          result := cx.aiurTy retR
          body := ptrEqWrapperBody w pns p0 p1
          isInline := false
        }
        let slowFn : Lower.Fn := {
          name := slowFunName fid
          params
          result := cx.aiurTy retR
          body
          isInline := false
        }
        wrapperFn :: slowFn :: liftedHere
      | _ => mainFn :: liftedHere
    else mainFn :: liftedHere
  | none => mainFn :: liftedHere

private theorem tFunBigBuildFns_mem_lifted (cx : BigCx) (fid : FunId) (fd : Fun)
    (ptrEqWrap? : Option PtrEqWrapSpec) (pns : List String) (paramReps : List BigRep)
    (retR : BigRep) (body : Lower.Expr) (liftedHere : List Lower.Fn)
    {g : Lower.Fn} (hg : g ∈ liftedHere) :
    g ∈ tFunBigBuildFns cx fid fd ptrEqWrap? pns paramReps retR body liftedHere := by
  unfold tFunBigBuildFns
  cases ptrEqWrap? with
  | none => exact List.mem_cons_of_mem _ hg
  | some w =>
    by_cases hlen : (pns.length == w.prefixLen + 2) = true
    · simp only [hlen, ↓reduceIte]
      cases pns.drop w.prefixLen with
      | nil => exact List.mem_cons_of_mem _ hg
      | cons p0 rest =>
        cases rest with
        | nil => exact List.mem_cons_of_mem _ hg
        | cons p1 tail =>
          cases tail with
          | nil => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)
          | cons _ _ => exact List.mem_cons_of_mem _ hg
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_of_mem _ hg

private theorem tFunBigBuildFns_mem_main_or_wrap (cx : BigCx) (fid : FunId) (fd : Fun)
    (ptrEqWrap? : Option PtrEqWrapSpec) (pns : List String) (paramReps : List BigRep)
    (retR : BigRep) (body : Lower.Expr) (liftedHere : List Lower.Fn) :
    let params := (pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r)
    ({ name := funName fid, params, result := cx.aiurTy retR, body,
       isInline := shouldInlineFun cx.base.P cx.base.sched fid fd } : Lower.Fn) ∈
      tFunBigBuildFns cx fid fd ptrEqWrap? pns paramReps retR body liftedHere ∨
    ∃ w p0 p1,
      ptrEqWrap? = some w ∧
      pns.length = w.prefixLen + 2 ∧
      pns.drop w.prefixLen = [p0, p1] ∧
      ({ name := funName fid, params, result := cx.aiurTy retR,
         body := ptrEqWrapperBody w pns p0 p1, isInline := false } : Lower.Fn) ∈
        tFunBigBuildFns cx fid fd ptrEqWrap? pns paramReps retR body liftedHere ∧
      ({ name := slowFunName fid, params, result := cx.aiurTy retR, body, isInline := false } : Lower.Fn) ∈
        tFunBigBuildFns cx fid fd ptrEqWrap? pns paramReps retR body liftedHere := by
  unfold tFunBigBuildFns
  cases hopt : ptrEqWrap? with
  | none => left; exact List.mem_cons_self
  | some w =>
    by_cases hlen : (pns.length == w.prefixLen + 2) = true
    · simp only [hlen, ↓reduceIte]
      cases hdrop : pns.drop w.prefixLen with
      | nil => left; exact List.mem_cons_self
      | cons p0 rest =>
        cases rest with
        | nil => left; exact List.mem_cons_self
        | cons p1 tail =>
          cases tail with
          | nil =>
            right
            exact ⟨w, p0, p1, rfl, beq_iff_eq.mp hlen, hdrop,
              List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
          | cons _ _ => left; exact List.mem_cons_self
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte]; left; exact List.mem_cons_self

theorem tFunBigE_spec {cx : BigCx} {fid : FunId} {fd : Fun}
    {ptrEqWrap? : Option PtrEqWrapSpec} {st st' : BState} {fns : List Lower.Fn}
    (hok : codeBigOk cx.base.P cx.base.cert cx.base.feat cx.fast (cx.base.funShapes fid) fd.body = true)
    (hfun : tFunBigE cx fid fd ptrEqWrap? st = .ok (fns, st')) :
    let paramReps := (fd.params.map (·.1)).map fun p => cx.varRep fid p
    let retR := cx.retRep fid
    let pns := (List.range fd.params.length).map (fun k => localName (st.base.nextLocal + k))
    let initOffs : OffMap :=
      ((fd.params.map Prod.fst).zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
        match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none
    BStateLe st st' ∧
    ∃ stIn stOut body,
      stIn.base.nextLocal = st.base.nextLocal + fd.params.length ∧
      stIn.base.lifted = [] ∧
      tCodeBigE cx fid retR (bBindVmPub [] (fd.params.map Prod.fst) (pns.zip paramReps))
        [] [] initOffs [] fd.body stIn = .ok (body, stOut) ∧
      DemandLe stOut.base.demand st'.base.demand ∧
      BFlagsLe stOut st' ∧
      fns = tFunBigBuildFns cx fid fd ptrEqWrap? pns paramReps retR body stOut.base.lifted ∧
      (bigCoreProgram cx.base.P cx.base.cert cx.bigPlan = true →
       cx.base.feat = scanFeatures cx.base.P →
       cx.fast = bigFast cx.base.P cx.base.cert →
       cx.base.P.fun? fid = some fd → fid < cx.base.P.size →
       isCleanNoU32 body = true ∧ ∀ g ∈ stOut.base.lifted, isCleanNoU32 g.body = true ∧ g.name.toList.head? = some 'j') := by
  unfold tFunBigE at hfun
  obtain ⟨_, s1, hmP, hfun⟩ := bBind_step_inv hfun
  obtain ⟨_, s2, hmR, hfun⟩ := bBind_step_inv hfun
  obtain ⟨pns, s3, hpns, hfun⟩ := bBind_step_inv hfun
  obtain ⟨hnl1, hnj1, hlf1, hle1⟩ := forIn_markBigRep_id_ok_inv hmP (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun r' s' h1 h2 h3 => by cases r' with
      | bigNat => exact False.elim (h1 rfl)
      | base rb => cases rb with
        | obj => exact False.elim (h2 rfl)
        | w64 => exact False.elim (h3 rfl)
        | _ => rfl)
  obtain ⟨hnl2, hnj2, hlf2, hle2⟩ := markBigRep_ok_inv hmR (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun r' s' h1 h2 h3 => by cases r' with
      | bigNat => exact False.elim (h1 rfl)
      | base rb => cases rb with
        | obj => exact False.elim (h2 rfl)
        | w64 => exact False.elim (h3 rfl)
        | _ => rfl)
  obtain ⟨rfl, rfl⟩ := bFreshLocals_ok_inv hpns (fun _ => rfl) (fun _ _ => rfl)
  rw [hnl2, hnl1] at hfun
  obtain ⟨prevLifted, s4, hget, hfun⟩ := bBind_step_inv hfun
  obtain ⟨_, s5, hmod1, hfun⟩ := bBind_step_inv hfun
  obtain ⟨body, s6, hcode, hfun⟩ := bBind_step_inv hfun
  obtain ⟨liftedHere, s7, hget2, hfun⟩ := bBind_step_inv hfun
  obtain ⟨_, s8, hmod2, hfun⟩ := bBind_step_inv hfun
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at hget hget2
  obtain ⟨rfl, rfl⟩ := hget
  obtain ⟨rfl, rfl⟩ := hget2
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmod1 hmod2
  obtain ⟨_, rfl⟩ := hmod1
  obtain ⟨_, rfl⟩ := hmod2
  have hcode' := bBindVm_tCodeBigE hcode (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨hcodeLe, hcodeCl⟩ := tCodeBigE_spec hok hcode'
  have hretFns : fns = tFunBigBuildFns cx fid fd ptrEqWrap?
      ((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k))
      ((fd.params.map (·.1)).map fun p => cx.varRep fid p) (cx.retRep fid) body s6.base.lifted ∧
      st' = { s6 with base := { s6.base with lifted := s2.base.lifted } } := by
    unfold tFunBigBuildFns
    cases hpw : ptrEqWrap? with
    | none =>
      simp only [hpw, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfun
      exact ⟨hfun.1.symm, hfun.2.symm⟩
    | some w =>
      simp only [hpw] at hfun ⊢
      cases hlen : ((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k)).length == w.prefixLen + 2 with
      | true =>
        rw [hlen] at hfun
        simp only [↓reduceIte] at hfun ⊢
        cases hdrop : ((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k)).drop w.prefixLen with
        | nil =>
          rw [hdrop] at hfun
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfun
          exact ⟨hfun.1.symm, hfun.2.symm⟩
        | cons p0 rest =>
          cases rest with
          | nil =>
            rw [hdrop] at hfun
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfun
            exact ⟨hfun.1.symm, hfun.2.symm⟩
          | cons p1 tail =>
            cases tail with
            | nil =>
              rw [hdrop] at hfun
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfun
              exact ⟨hfun.1.symm, hfun.2.symm⟩
            | cons _ _ =>
              rw [hdrop] at hfun
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfun
              exact ⟨hfun.1.symm, hfun.2.symm⟩
      | false =>
        rw [hlen] at hfun
        simp only [Bool.false_eq_true, ↓reduceIte] at hfun ⊢
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfun
        exact ⟨hfun.1.symm, hfun.2.symm⟩
  obtain ⟨hfnsEq, hst'Eq⟩ := hretFns
  have hleTotal : BStateLe st st' := by
    rw [hst'Eq]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact Nat.le_trans (Nat.le_add_right _ _) hcodeLe.base.nextLocal
    · have h12 := (hle1.trans hle2).base.nextJp
      exact Nat.le_trans h12 hcodeLe.base.nextJp
    · exact hlf2.trans hlf1
    · exact ((hle1.trans hle2).base.demand).trans hcodeLe.base.demand
    · exact (((hle1.trans hle2).flags.trans (BFlagsLe.withBase _ _)).trans hcodeLe.flags).trans (BFlagsLe.withBase _ _)
  refine ⟨hleTotal, { s2 with base := { s2.base with nextLocal := st.base.nextLocal + fd.params.length, lifted := [] } },
    s6, body, rfl, rfl, hcode', ?_, ?_, hfnsEq, ?_⟩
  · rw [hst'Eq]; exact DemandLe.refl _
  · rw [hst'Eq]; exact BFlagsLe.withBase _ _
  · intro hbc hfeat hfast hPfun hsz
    have hfc : BigFunCoreRepsOk cx := by
      cases cx with
      | mk base bp fst =>
        cases base with
        | mk P0 cert0 feat0 sched0 =>
          dsimp only at hfeat hfast hbc
          subst hfeat; subst hfast
          exact bigFunCoreRepsOk_of_bigCoreProgram hbc
    obtain ⟨hparamCore, hretCore⟩ := hfc fid fd hPfun hsz
    have hvmCore : ∀ p ∈ bBindVmPub [] (fd.params.map Prod.fst)
        (((List.range fd.params.length).map fun k => localName (st.base.nextLocal + k)).zip
          ((fd.params.map (·.1)).map fun p => cx.varRep fid p)),
        isBigCoreRep p.2.2 = true := by
      apply bBindVmPub_core (fun _ hm => by cases hm)
      intro nr hnr
      obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hnr).2
      rw [← hqEq]; exact hparamCore q hq
    have hfok : fastRepEnvOk cx.base.P cx.base.cert cx.base.feat cx.fast = true := by
      rw [hfeat, hfast]; exact bigCoreProgram_fastOk hbc
    exact hcodeCl hvmCore (fun _ hm => by cases hm) hretCore hfc
      (fastRepEnvOk_datasNatCoreReps hfok) hfok (fun _ hm => by cases hm)

theorem tEntryBigE_spec {cx : BigCx} {i : Nat} {f : FunId} {st st' : BState}
    {ef : Lower.Fn} {retBase : Rep}
    (hent : tEntryBigE cx i f st = .ok ((ef, retBase), st')) :
    BStateLe st st' ∧
    ∃ fd st1 argEs,
      cx.base.P.fun? f = some fd ∧
      f < cx.base.P.size ∧
      retBase = (cx.retRep f).toBaseRep ∧
      BStateLe st st1 ∧
      (fd.params.length > 0 → st1.base.demand.needCheckU56 = true) ∧
      ((List.range fd.params.length).zip
        ((fd.params.map (·.1)).map fun p => cx.varRep f p)).mapM (m := BLowerM)
          (fun (j, pr) =>
            let pName := entryParamName j
            coerceBigE cx (.base (.nat natLimit)) pr
              (seqE (callE "check_u56" [vE pName]) (vE pName))) st1 = .ok (argEs, st') ∧
      ef = {
        name := entryName i
        params := (List.range fd.params.length).map fun j => (entryParamName j, (.field : Lower.Ty))
        result := cx.aiurTy (cx.retRep f)
        body := callE (funName f) argEs
        isInline := false
      } := by
  unfold tEntryBigE at hent
  cases hf : cx.base.P.fun? f with
  | none => simp only [hf] at hent; exact False.elim (except_err_elim hent rfl)
  | some fd =>
    simp only [hf] at hent
    by_cases hsz : f < cx.base.P.size
    · simp only [hsz, ↓reduceIte] at hent
      have hstepLe : ∀ p ∈ (List.range fd.params.length).zip ((fd.params.map (·.1)).map fun p => cx.varRep f p),
          ∀ s0 e0 s0', coerceBigE cx (.base (.nat natLimit)) p.2
            (seqE (callE "check_u56" [vE (entryParamName p.1)]) (vE (entryParamName p.1))) s0 = .ok (e0, s0') →
          BStateLe s0 s0' := fun _ _ _ _ _ hco => (coerceBigE_spec hco).1
      by_cases hpos : fd.params.length > 0
      · simp only [hpos, ↓reduceIte] at hent
        obtain ⟨_, s1, h1, hent⟩ := bBind_step_inv hent
        change bMarkPub (fun d => { d with needCheckU56 := true }) st = .ok ((), s1) at h1
        simp only [bMarkPub, Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨_, rfl⟩ := h1
        obtain ⟨argEs, s2, hmap, hent⟩ := bBind_step_inv hent
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hent
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hent
        have hle1 : BStateLe st { st with base := { st.base with demand := { st.base.demand with needCheckU56 := true } } } :=
          ⟨⟨Nat.le_refl _, Nat.le_refl _, rfl, by constructor <;> first | exact id | (intro _; rfl)⟩,
           BFlagsLe.withBase _ _⟩
        obtain ⟨hle2, _, _⟩ := mem_mapM_stateT_B hstepLe hmap
        exact ⟨hle1.trans hle2, fd, _, argEs, rfl, hsz, rfl, hle1, fun _ => rfl, hmap, rfl⟩
      · simp only [hpos, ↓reduceIte] at hent
        obtain ⟨argEs, s2, hmap, hent⟩ := bBind_step_inv hent
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hent
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hent
        obtain ⟨hle2, _, _⟩ := mem_mapM_stateT_B hstepLe hmap
        exact ⟨hle2, fd, st, argEs, rfl, hsz, rfl, BStateLe.refl _, fun hp => False.elim (hpos hp), hmap, rfl⟩
    · simp only [hsz, ↓reduceIte] at hent
      exact False.elim (except_err_elim hent rfl)

/-- Extract lowered function body (direct or `ptrEq`-wrapped), lifted join points,
`isCleanNoU32`, and `BFlagsLe`/`DemandLe` from `BigProgramState` for any function `f` in `P`. -/
theorem BigProgramState.hasFun {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true)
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
      isCleanNoU32 body = true ∧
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
        isCleanNoU32 g.body = true ∧
        WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
          (qualifyExprF F (Peephole.rewriteExpr g.body))) := by
  have hmemFL := funList_mem_of_fun? hfun hsz
  have hallCodeOk : ∀ p ∈ P.funList,
      codeBigOk P cert (scanFeatures P) (bigFast P cert) (cert.fn p.1) p.2.body = true := by
    intro p hp
    simp only [bigCoreProgram, Bool.and_eq_true] at hbc
    have h1 := List.all_eq_true.mp hbc.1.2 p hp
    simp only [Bool.and_eq_true] at h1
    exact h1.2
  obtain ⟨hleFuns, _, hallFuns⟩ := mem_mapM_stateT_B
    (fun (p : FunId × Fun) hp _ _ _ hf => (tFunBigE_spec (hallCodeOk p hp) hf).1) ps.hFuns
  obtain ⟨hleEnt, _, _⟩ := mem_mapM_stateT_B
    (fun (p : Nat × FunId) _ _ _ _ he => (tEntryBigE_spec he).1) ps.hEntries
  obtain ⟨fns, st1, st2, hfnsMem, hfunE, _, hle2Funs⟩ := hallFuns (f, fd) hmemFL
  obtain ⟨_, stIn, stOut, body, hnl, hlf, hcode, hdOut2, hflOut2, hfnsEq, hclean⟩ :=
    tFunBigE_spec (hallCodeOk (f, fd) hmemFL) hfunE
  obtain ⟨hbodyClean, hliftClean⟩ := hclean hbc rfl rfl hfun hsz
  have hdemLp : DemandLe stOut.base.demand lp.demand := by
    rw [ps.hDemand]
    exact (hdOut2.trans hle2Funs.base.demand).trans hleEnt.base.demand
  have hflLp : BFlagsLe stOut ps.stFinal :=
    (hflOut2.trans hle2Funs.flags).trans hleEnt.flags
  set feat := scanFeatures P
  set fast := bigFast P cert
  set cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  set ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
  set repDataId : Shape → Option Nat := fun s => match fast.repOf s with | .data d => some d | _ => none
  set repEnumId : Shape → Option Src.CId := fun s => match fast.repOf s with | .enum ind => some ind | _ => none
  set ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands ps.profileRows
  set paramReps := (fd.params.map (·.1)).map fun p => cx.varRep f p
  set retR := cx.retRep f
  set pns := (List.range fd.params.length).map (fun k => localName (st1.base.nextLocal + k))
  have hlenPns : pns.length = paramReps.length := by simp [pns, paramReps]
  have hparamsFst : ((pns.zip paramReps).map fun (nm, r) => (nm, cx.aiurTy r)).map Prod.fst = pns := by
    rw [List.map_map]
    change (pns.zip paramReps).map Prod.fst = pns
    exact List.map_fst_zip (Nat.le_of_eq hlenPns)
  have hInProg : ∀ g : Lower.Fn, g ∈ fns → Peephole.rewriteFn g ∈ lp.program.functions := by
    intro g hg
    rw [ps.hFuncs]
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map_of_mem
    rw [List.mem_flatten]
    exact ⟨fns, hfnsMem, hg⟩
  refine ⟨st1.base.nextLocal, stIn, stOut, body, hnl, hlf, hcode, hdemLp, hflLp, hbodyClean, ?_, ?_⟩
  · rcases tFunBigBuildFns_mem_main_or_wrap cx f fd (ptrEqWraps.find? (·.fid == f))
        pns paramReps retR body stOut.base.lifted with hMain | ⟨w, p0, p1, hfind, hpnsLen, hpnsDrop, hWrap, hSlow⟩
    · left
      have hIn := hInProg _ (by rw [hfnsEq]; exact hMain)
      have hUnb := isUnboundFnName_funName_of_not_mem hfNotBound
      simpa only [Peephole.rewriteFn, hparamsFst] using lw.hasFn _ hIn hUnb
    · right
      have hwMem : w ∈ PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId
          ptrEqCands :=
        PtrEqReflect.buildPtrEqWraps_mem_of_profileRows (List.mem_of_find?_eq_some hfind)
      have hwFid : w.fid = f := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      have hInW := hInProg _ (by rw [hfnsEq]; exact hWrap)
      have hInS := hInProg _ (by rw [hfnsEq]; exact hSlow)
      have hUnbW := isUnboundFnName_funName_of_not_mem hfNotBound
      have hUnbS := isUnboundFnName_slowFunName_of_not_mem hfNotBound
      exact ⟨w, p0, p1, hpnsLen, hpnsDrop, hwMem, hwFid,
        by simpa only [Peephole.rewriteFn, hparamsFst] using lw.hasFn _ hInW hUnbW,
        by simpa only [Peephole.rewriteFn, hparamsFst] using lw.hasFn _ hInS hUnbS⟩
  · intro g hg
    have hgMem : g ∈ fns := by
      rw [hfnsEq]
      exact tFunBigBuildFns_mem_lifted cx f fd (ptrEqWraps.find? (·.fid == f))
        pns paramReps retR body stOut.base.lifted hg
    have hUnb : isUnboundFnName boundFids (Peephole.rewriteFn g).name :=
      isUnboundFnName_of_head?_ne_f (by
        change g.name.toList.head? ≠ some 'f'
        rw [(hliftClean g hg).2]; decide)
    exact ⟨(hliftClean g hg).1, lw.hasFn (Peephole.rewriteFn g) (hInProg g hgMem) hUnb⟩

/-- Extract lowered entry wrapper `Prog::main<i>`, its `exportReps[i]?`, `needCheckU56` demand,
`BFlagsLe`, and `WorldHasFn` from `BigProgramState` for export `i`. -/
theorem BigProgramState.hasEntry {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f) :
    let feat := scanFeatures P
    let fast := bigFast P cert
    let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    ∃ fd st1 st2 argEs,
      P.fun? f = some fd ∧
      f < P.size ∧
      lp.exportReps[i]? = some (cx.retRep f).toBaseRep ∧
      (fd.params.length > 0 → lp.demand.needCheckU56 = true) ∧
      ((List.range fd.params.length).zip
        ((fd.params.map (·.1)).map fun p => cx.varRep f p)).mapM (m := BLowerM)
          (fun (j, pr) =>
            let pName := entryParamName j
            coerceBigE cx (.base (.nat natLimit)) pr
              (seqE (callE "check_u56" [vE pName]) (vE pName))) st1 =
        .ok (argEs, st2) ∧
      DemandLe st2.base.demand lp.demand ∧
      BFlagsLe st2 ps.stFinal ∧
      WorldHasFn world (qualified (entryName i))
        ((List.range fd.params.length).map entryParamName)
        (qualifyExprF F (callE (funName f) argEs)) := by
  have hiLt : i < P.exports.length := (List.getElem?_eq_some_iff.mp hexp).1
  have hget : P.exports[i] = f := (List.getElem?_eq_some_iff.mp hexp).2
  have hzipGet : ((List.range P.exports.length).zip P.exports)[i]? = some (i, f) :=
    List.getElem?_eq_some_iff.mpr ⟨by simp [hiLt], by simp [hget]⟩
  obtain ⟨⟨ef, retBase⟩, s0, s2, hentGet, hentE, _, hle2Final⟩ :=
    getElem?_mapM_stateT_B (fun (p : Nat × FunId) _ _ _ _ he => (tEntryBigE_spec he).1) ps.hEntries i (i, f) hzipGet
  obtain ⟨_, fd, st1, argEs, hfun, hsz, rfl, _, hchk56, hmap, hefEq⟩ := tEntryBigE_spec hentE
  let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  have hrepGet : lp.exportReps[i]? = some (cx.retRep f).toBaseRep := by
    rw [ps.hExportReps, List.getElem?_map, hentGet]; rfl
  have hdem2 : DemandLe s2.base.demand lp.demand := by rw [ps.hDemand]; exact hle2Final.base.demand
  have hfl2 : BFlagsLe s2 ps.stFinal := hle2Final.flags
  have hchk56Lp : fd.params.length > 0 → lp.demand.needCheckU56 = true := by
    intro hpos
    have h1 := hchk56 hpos
    have hstepLe : ∀ p ∈ (List.range fd.params.length).zip
        ((fd.params.map (·.1)).map fun p => cx.varRep f p),
        ∀ sa e0 sb, coerceBigE cx (.base (.nat natLimit)) p.2
          (seqE (callE "check_u56" [vE (entryParamName p.1)]) (vE (entryParamName p.1))) sa = .ok (e0, sb) →
        BStateLe sa sb := fun _ _ _ _ _ hco => (coerceBigE_spec hco).1
    obtain ⟨hmapLe, _, _⟩ := mem_mapM_stateT_B hstepLe hmap
    exact hdem2.needCheckU56 (hmapLe.base.demand.needCheckU56 h1)
  have hmemEf : ef ∈ lp.program.functions := by
    rw [ps.hFuncs]
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(ef, _), List.mem_of_getElem? hentGet, rfl⟩
  have hUnbEf : isUnboundFnName boundFids ef.name :=
    isUnboundFnName_of_head?_ne_f (by rw [hefEq]; simp [entryName, String.toList_ofList])
  have hwf := lw.hasFn ef hmemEf hUnbEf
  rw [hefEq] at hwf
  refine ⟨fd, st1, s2, argEs, hfun, hsz, hrepGet, hchk56Lp, hmap, hdem2, hfl2, ?_⟩
  simpa [List.map_map, Function.comp_def] using hwf

/-- Extract the lowered entry function `ef ∈ lp.program.functions` for export `i` with
`ef.name = entryName i` and all parameters typed `.field`. -/
theorem BigProgramState.mem_entryFn
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (ps : BigProgramState P cert sched lp plan)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f) :
    ∃ ef ∈ lp.program.functions,
      ef.name = entryName i ∧ ∀ p ∈ ef.params, p.2 = .field := by
  have hiLt : i < P.exports.length := (List.getElem?_eq_some_iff.mp hexp).1
  have hget : P.exports[i] = f := (List.getElem?_eq_some_iff.mp hexp).2
  have hzipGet : ((List.range P.exports.length).zip P.exports)[i]? = some (i, f) :=
    List.getElem?_eq_some_iff.mpr ⟨by simp [hiLt], by simp [hget]⟩
  obtain ⟨⟨ef, _⟩, _, _, hentGet, hentE, _, _⟩ :=
    getElem?_mapM_stateT_B (fun (p : Nat × FunId) _ _ _ _ he => (tEntryBigE_spec he).1) ps.hEntries i (i, f) hzipGet
  obtain ⟨_, fd, _, _, _, _, _, _, _, _, hefEq⟩ := tEntryBigE_spec hentE
  have hmemEf : ef ∈ lp.program.functions := by
    rw [ps.hFuncs]
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(ef, _), List.mem_of_getElem? hentGet, rfl⟩
  refine ⟨ef, hmemEf, by rw [hefEq], fun p hp => ?_⟩
  rw [hefEq] at hp
  simp only [List.mem_map] at hp
  obtain ⟨_, _, rfl⟩ := hp
  rfl

/-- Any valid data declaration field upgraded to `.bigNat` guarantees `stFinal.needBigNat = true`,
since `lowerProgramWithBigNat` marks all valid data fields before lowering functions and entries. -/
theorem BigProgramState.needBigNat_of_bigDataField {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true)
    {d ci fi : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape}
    (hD : cert.data? d = some D) (hv : (bigFast P cert).validDataArr.getD d false = true)
    (hc : D.ctors[ci]? = some (k, fl)) (hsh : fl[fi]? = some sh)
    (hbig : bigDataFieldRep plan (bigFast P cert) d ci fi sh = .bigNat) :
    ps.stFinal.needBigNat = true := by
  have h0 : ps.stDatas.needBigNat = true := ps.hDatasMarkBig d D ci k fl fi sh hD hv hc hsh hbig
  have hallCodeOk : ∀ p ∈ P.funList,
      codeBigOk P cert (scanFeatures P) (bigFast P cert) (cert.fn p.1) p.2.body = true := by
    intro p hp
    simp only [bigCoreProgram, Bool.and_eq_true] at hbc
    exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hbc.1.2 p hp)).2
  obtain ⟨hleFuns, _, _⟩ := mem_mapM_stateT_B
    (fun (p : FunId × Fun) hp _ _ _ hf => (tFunBigE_spec (hallCodeOk p hp) hf).1) ps.hFuns
  obtain ⟨hleEnt, _, _⟩ := mem_mapM_stateT_B
    (fun (p : Nat × FunId) _ _ _ _ he => (tEntryBigE_spec he).1) ps.hEntries
  exact hleEnt.flags.needBigNat (hleFuns.flags.needBigNat h0)

end BLowerSpecs



end IxCC.AiurBackend.BigNatWholeProof
