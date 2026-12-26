import IxCCAiur.BigNatWholeState
import IxCCAiur.BigNatWholeHelpers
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

open private objCtorNames_idx_inj from IxCCAiur.BigNatWholeCore
open private bBind_step_inv except_err_elim liftBase_ok_inv bFreshLocal_poly mem_mapM_stateT_B from IxCCAiur.BigNatWholeState
open private constructorName_objQName matchPattern_obj_bind1 matchPattern_obj_nil selectArm_obj_bind1_ne selectArm_nil_ne_some matchListWith_attach_eq_b from IxCCAiur.BigNatWholeHelpers

/-! ## Section 5: Typed Environments & Expression / Coercion / Primitive / RHS / Case Simulation -/

section BigEnvs

/-- Per-variable `BigRep` matching `BigCx.varRep`. -/
def varBigRep (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv)
    (fid : FunId) (x : Var) : BigRep :=
  let r := fast.repOf ((cert.fn fid).var x)
  match r with
  | .nat _ => if plan.isBigVar fid x then .bigNat else .base r
  | _ => .base r

/-- Semantic side-condition on the target `BigRep` of `coerceBigE`.
Only `.base (.nat b)`, `.base (.enum ind)`, and `.base (.data d)` require a shape side-condition;
`.base .w8` and `.base .w16` are enforced dynamically by `check_u8`/`check_u16` in `coerceBigE`. -/
def BCoerceTargetOk (P : Program) (cert : ShapeCert) (feat : Features) :
    BigRep → Fir.Val → Prop
  | .base (.nat b), v => CoerceTargetOk P cert feat (.nat b) v
  | .base (.enum ind), v => CoerceTargetOk P cert feat (.enum ind) v
  | .base (.data d), v => CoerceTargetOk P cert feat (.data d) v
  | _, _ => True

theorem BCoerceTargetOk.of_base {P : Program} {cert : ShapeCert} {feat : Features}
    {r : Rep} {v : Fir.Val} (h : CoerceTargetOk P cert feat r v) :
    BCoerceTargetOk P cert feat (.base r) v := by
  cases r <;> first | exact h | exact trivial

theorem BCoerceTargetOk.of_valOk_var {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {fid : FunId} {x : Var} {v : Fir.Val}
    (hv : Fir.Shape.ValOk cert dummyEnc ((cert.fn fid).var x) v)
    (hrep : fast.repOf ((cert.fn fid).var x) = repOf P cert (scanFeatures P) ((cert.fn fid).var x)) :
    BCoerceTargetOk P cert (scanFeatures P) (varBigRep cert plan fast fid x) v := by
  have hco := CoerceTargetOk.of_valOk (P := P) (feat := scanFeatures P) hv
  unfold varBigRep
  rw [hrep]
  cases hr : repOf P cert (scanFeatures P) ((cert.fn fid).var x) with
  | nat b =>
    rw [hr] at hco
    by_cases hb : plan.isBigVar fid x = true
    · simp [hb, BCoerceTargetOk]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, BCoerceTargetOk]; exact hco
  | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
    rw [hr] at hco; exact BCoerceTargetOk.of_base hco

theorem BCoerceTargetOk.of_valOk_ret {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {fid : FunId} {v : Fir.Val}
    (hv : Fir.Shape.ValOk cert dummyEnc (cert.fn fid).ret v)
    (hrep : fast.repOf (cert.fn fid).ret = repOf P cert (scanFeatures P) (cert.fn fid).ret) :
    BCoerceTargetOk P cert (scanFeatures P) (retBigRep cert plan fast fid) v := by
  have hco := CoerceTargetOk.of_valOk (P := P) (feat := scanFeatures P) hv
  unfold retBigRep
  rw [hrep]
  cases hr : repOf P cert (scanFeatures P) (cert.fn fid).ret with
  | nat b =>
    rw [hr] at hco
    by_cases hb : plan.isBigRet fid = true
    · simp [hb, BCoerceTargetOk]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, BCoerceTargetOk]; exact hco
  | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
    rw [hr] at hco; exact BCoerceTargetOk.of_base hco

theorem BCoerceTargetOk.of_valOk_field {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {d ci fi : Nat} {sh : Shape} {v : Fir.Val}
    (hv : Fir.Shape.ValOk cert dummyEnc sh v)
    (hrep : fast.repOf sh = repOf P cert (scanFeatures P) sh) :
    BCoerceTargetOk P cert (scanFeatures P) (bigDataFieldRep plan fast d ci fi sh) v := by
  have hco := CoerceTargetOk.of_valOk (P := P) (feat := scanFeatures P) hv
  unfold bigDataFieldRep
  rw [hrep]
  cases hr : repOf P cert (scanFeatures P) sh with
  | nat b =>
    rw [hr] at hco
    by_cases hb : plan.isBigDataField d ci fi = true
    · simp [hb, BCoerceTargetOk]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, BCoerceTargetOk]; exact hco
  | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
    rw [hr] at hco; exact BCoerceTargetOk.of_base hco

private theorem blookup_mem_names {vm : BVarMap} {x : Var} {nx : String} {r : BigRep}
    (h : vm.lookup x = some (nx, r)) : nx ∈ vm.map (fun p => p.2.1) := by
  have aux : ∀ (l : BVarMap), l.lookup x = some (nx, r) → (x, (nx, r)) ∈ l := by
    intro l; induction l with
    | nil => intro h0; cases h0
    | cons hd tl ih =>
      intro h0; rcases hd with ⟨k, a⟩
      simp only [List.lookup_cons] at h0
      by_cases heq : (x == k) = true
      · simp only [heq, Option.some.injEq] at h0
        subst h0; rw [beq_iff_eq.mp heq]; exact List.mem_cons_self
      · have hf : (x == k) = false := Bool.eq_false_iff.mpr heq
        simp only [hf] at h0; exact List.mem_cons_of_mem _ (ih h0)
  exact List.mem_map.mpr ⟨(x, (nx, r)), aux vm h, rfl⟩

private theorem blookup_filter_ne_inv {α : Type} {l : List (Var × α)} {x y : Var} {v : α}
    (h : (l.filter (·.1 != x)).lookup y = some v) :
    y ≠ x ∧ l.lookup y = some v := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k, a⟩
    simp only [List.filter_cons] at h
    by_cases hkx : (k != x) = true
    · simp only [hkx, ↓reduceIte, List.lookup] at h ⊢
      by_cases hyk : (y == k) = true
      · simp only [hyk, Option.some.injEq] at h ⊢
        subst h; exact ⟨beq_iff_eq.mp hyk ▸ bne_iff_ne.mp hkx, rfl⟩
      · have hykf : (y == k) = false := Bool.eq_false_iff.mpr hyk
        simp only [hykf] at h ⊢; exact ih h
    · have hkxf : (k != x) = false := Bool.eq_false_iff.mpr hkx
      simp only [hkxf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hne, hl⟩ := ih h
      have hkx' : k = x := by simpa using hkxf
      have hykf : (y == k) = false := beq_false_of_ne (hkx' ▸ hne)
      exact ⟨hne, by simp [List.lookup, hykf, hl]⟩

private theorem bget?_bindAll_not_mem {ρ : Env} {y : Var} :
    ∀ {ps : List Var} {vs : List Fir.Val},
      y ∉ ps → (Fir.bindAll ρ ps vs).get? y = ρ.get? y
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: pt, v :: vt, hni => by
    simp only [List.mem_cons, not_or] at hni
    simp only [Fir.bindAll]
    rw [bget?_bindAll_not_mem hni.2, FirFacts.get?_insert_ne ρ v (Ne.symm hni.1)]

theorem lookup_bvmToTvmPub (vm : BVarMap) (x : Var) :
    (bvmToTvmPub vm).lookup x = (vm.lookup x).map fun p => (p.1, p.2.toBaseRep) := by
  induction vm with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, nm, br⟩
    have hcons : bvmToTvmPub ((k, nm, br) :: tl) = (k, nm, br.toBaseRep) :: bvmToTvmPub tl := rfl
    rw [hcons]
    simp only [List.lookup]
    cases (x == k) with
    | false => exact ih
    | true => rfl

/-- **Call-depth-relative Fir clock bound (`RelClockBound`):**
- `none`: unconstrained (`True`), used for unbounded backward simulation.
- `some (slope, slack)`: `k ≤ (slope + 1) * d + slack`.
Generalizes `TypedBackward.ClockBound (some B)` (`slope = 0`, `k ≤ d + B`) so recursive
precompile bindings (e.g., `addrNatInsert`, `skipBytesN`, `blake3Hash`) are satisfiable with
finite `slope` instead of requiring an unsatisfiable uniform `B`. -/
def RelClockBound (oB : Option (Nat × Nat)) (d k : Nat) : Prop :=
  match oB with
  | none => True
  | some (slope, slack) => k ≤ (slope + 1) * d + slack

theorem RelClockBound.zero {oB : Option (Nat × Nat)} {d : Nat} : RelClockBound oB d 0 := by
  cases oB with
  | none => trivial
  | some ss => exact Nat.zero_le _

theorem RelClockBound.of_le_slack {slope slack k : Nat} (h : k ≤ slack) :
    RelClockBound (some (slope, slack)) 0 k := by
  simpa [RelClockBound] using h

theorem RelClockBound.mono_bound {oB : Option (Nat × Nat)} {d₁ d₂ k : Nat}
    (hle : d₁ ≤ d₂) (h : RelClockBound oB d₁ k) : RelClockBound oB d₂ k := by
  cases oB with
  | none => trivial
  | some ss =>
    dsimp only [RelClockBound] at h ⊢
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left (ss.1 + 1) hle) ss.2)

theorem RelClockBound.max {oB : Option (Nat × Nat)} {d k₁ k₂ : Nat}
    (h₁ : RelClockBound oB d k₁) (h₂ : RelClockBound oB d k₂) :
    RelClockBound oB d (Nat.max k₁ k₂) := by
  cases oB with
  | none => trivial
  | some ss =>
    dsimp only [RelClockBound] at h₁ h₂ ⊢
    exact Nat.max_le.mpr ⟨h₁, h₂⟩

theorem RelClockBound.succ {oB : Option (Nat × Nat)} {d k : Nat}
    (h : RelClockBound oB d k) : RelClockBound oB (d + 1) (k + 1) := by
  cases oB with
  | none => trivial
  | some ss =>
    dsimp only [RelClockBound] at h ⊢
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem RelClockBound.succ_of_lt {oB : Option (Nat × Nat)} {d₁ d₂ k : Nat}
    (hlt : d₁ < d₂) (h : RelClockBound oB d₁ k) : RelClockBound oB d₂ (k + 1) :=
  (h.succ).mono_bound hlt

theorem RelClockBound.of_clockBound {B d k : Nat} (h : ClockBound (some B) d k) :
    RelClockBound (some (0, B)) d k := by
  simpa [ClockBound, RelClockBound] using h

theorem RelClockBound.mono_params {s₁ s₂ b₁ b₂ d k : Nat}
    (hs : s₁ ≤ s₂) (hb : b₁ ≤ b₂) (h : RelClockBound (some (s₁, b₁)) d k) :
    RelClockBound (some (s₂, b₂)) d k := by
  dsimp only [RelClockBound] at h ⊢
  have hm : (s₁ + 1) * d ≤ (s₂ + 1) * d := Nat.mul_le_mul_right d (Nat.add_le_add_right hs 1)
  omega

/-- Ambient upper-heap relation threaded through backward simulation so active `ptrEq` wrappers
can bound constructor depth via the final trace ROM heap without restricting intermediate heaps. -/
def HeapBelow {F : Type} (oH : Option (Heap F)) (h : Heap F) : Prop :=
  match oH with
  | none => True
  | some H => Heap.Extends h H

theorem HeapBelow.none {F : Type} (h : Heap F) : HeapBelow (none : Option (Heap F)) h := trivial

theorem HeapBelow.refl {F : Type} (H : Heap F) : HeapBelow (some H) H := Heap.Extends.refl H

theorem HeapBelow.of_extends {F : Type} {oH : Option (Heap F)} {h₁ h₂ : Heap F}
    (ext : Heap.Extends h₁ h₂) (hb : HeapBelow oH h₂) : HeapBelow oH h₁ := by
  cases oH with
  | none => trivial
  | some H => exact ext.trans hb

mutual

/-- Structural constructor depth of a `Fir.Val` (counting `.ctor` layers only; `.lit (.nat n)`
and `.lit (.str _)` have depth `0` since `natBeq`/`natBle` compare them in O(1) Fir steps). -/
def firValCtorDepth : Fir.Val → Nat
  | .erased => 0
  | .lit _ => 0
  | .ctor _ fs => 1 + firValCtorDepthList fs

def firValCtorDepthList : List Fir.Val → Nat
  | [] => 0
  | v :: vs => Nat.max (firValCtorDepth v) (firValCtorDepthList vs)

end

mutual

/-- Exact equivalence between `BigNatWholeProof.firValCtorDepth` and `PtrEqReflect.ctorDepth`. -/
theorem firValCtorDepth_eq_ctorDepth :
    ∀ v : Fir.Val, firValCtorDepth v = PtrEqReflect.ctorDepth v
  | .erased => rfl
  | .lit _ => rfl
  | .ctor _ fs => congrArg (1 + ·) (firValCtorDepthList_eq_ctorDepthList fs)

theorem firValCtorDepthList_eq_ctorDepthList :
    ∀ vs : List Fir.Val, firValCtorDepthList vs = PtrEqReflect.ctorDepthList vs
  | [] => rfl
  | v :: vs => by
    simp only [firValCtorDepthList, PtrEqReflect.ctorDepthList,
      firValCtorDepth_eq_ctorDepth v, firValCtorDepthList_eq_ctorDepthList vs]

end

variable {F : Type} [Field F]

/-- BigNat-aware lexical environment relation. Intentionally omits a fixed `rep_eq` field so
`withUnboxedWordArgs` can rebind a variable from `.base .obj` / `.bigNat` to `.base .w8`
without changing `ρ`. -/
structure BEnvRel (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv)
    (h : Heap F) (vm : BVarMap) (ρ : Env) (locals : Environment F Nat) : Prop where
  rel : ∀ x nx r w, vm.lookup x = some (nx, r) →
    locals.find? (·.1 == nx) = some (nx, w) →
    ∃ v, ρ.get? x = some v ∧ BTVR P cert plan fast h r v w

theorem BEnvRel.extend {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h h' : Heap F} (ext : Heap.Extends h h') {vm : BVarMap} {ρ : Env}
    {locals : Environment F Nat} (hr : BEnvRel P cert plan fast h vm ρ locals) :
    BEnvRel P cert plan fast h' vm ρ locals where
  rel x nx r w hlook hloc := by
    obtain ⟨v, hρ, hb⟩ := hr.rel x nx r w hlook hloc
    exact ⟨v, hρ, hb.extend ext⟩

theorem BEnvRel.cons_fresh {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {x : Var} {nx : String} {rx : BigRep} {v : Fir.Val} {w : SourceValue F}
    (hr : BEnvRel P cert plan fast h vm ρ locals)
    (hfresh : nx ∉ vm.map (fun p => p.2.1))
    (hb : BTVR P cert plan fast h rx v w) :
    BEnvRel P cert plan fast h ((x, nx, rx) :: vm) (ρ.insert x v) ((nx, w) :: locals) where
  rel y ny r wy hlook hloc := by
    by_cases hyx : y = x
    · subst hyx
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlook
      obtain ⟨rfl, rfl⟩ := hlook
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hloc
      obtain ⟨_, rfl⟩ := hloc
      exact ⟨v, Src.NatMap.get?_insert_self ρ y v, hb⟩
    · have hneB : (y == x) = false := beq_false_of_ne hyx
      simp only [List.lookup, hneB] at hlook
      have hne : nx ≠ ny := fun heq => hfresh (heq ▸ blookup_mem_names hlook)
      have hneNB : (nx == ny) = false := beq_false_of_ne hne
      simp only [List.find?_cons, hneNB] at hloc
      obtain ⟨vy, hρ, hby⟩ := hr.rel y ny r wy hlook hloc
      exact ⟨vy, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hyx)]; exact hρ, hby⟩

theorem BEnvRel.cons_rebind {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {x : Var} {ux : String} {rx : BigRep} {v : Fir.Val} {w : SourceValue F}
    (hr : BEnvRel P cert plan fast h vm ρ locals)
    (hfresh : ux ∉ vm.map (fun p => p.2.1))
    (hρx : ρ.get? x = some v)
    (hb : BTVR P cert plan fast h rx v w) :
    BEnvRel P cert plan fast h ((x, ux, rx) :: vm) ρ ((ux, w) :: locals) where
  rel y ny r wy hlook hloc := by
    by_cases hyx : y = x
    · subst hyx
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlook
      obtain ⟨rfl, rfl⟩ := hlook
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hloc
      obtain ⟨_, rfl⟩ := hloc
      exact ⟨v, hρx, hb⟩
    · have hneB : (y == x) = false := beq_false_of_ne hyx
      simp only [List.lookup, hneB] at hlook
      have hne : ux ≠ ny := fun heq => hfresh (heq ▸ blookup_mem_names hlook)
      have hneNB : (ux == ny) = false := beq_false_of_ne hne
      simp only [List.find?_cons, hneNB] at hloc
      exact hr.rel y ny r wy hlook hloc

theorem BEnvRel.cons_unused {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    {nm : String} {w : SourceValue F}
    (hr : BEnvRel P cert plan fast h vm ρ locals)
    (hfresh : nm ∉ vm.map (fun p => p.2.1)) :
    BEnvRel P cert plan fast h vm ρ ((nm, w) :: locals) where
  rel y ny r wy hlook hloc := by
    have hne : nm ≠ ny := fun heq => hfresh (heq ▸ blookup_mem_names hlook)
    have hneNB : (nm == ny) = false := beq_false_of_ne hne
    simp only [List.find?_cons, hneNB] at hloc
    exact hr.rel y ny r wy hlook hloc

theorem BEnvRel.of_capZip {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {vm : BVarMap} {ρ : Env} {localsDef : Environment F Nat}
    {capNames : List String} {capVals : List (SourceValue F)}
    (hr : BEnvRel P cert plan fast h vm ρ localsDef)
    (hnd : capNames.Nodup) (hcap : Backward.EvalCapArgs localsDef capNames capVals) :
    BEnvRel P cert plan fast h vm ρ (capNames.zip capVals) where
  rel y ny r wy hlook hloc := by
    have hmem : (ny, wy) ∈ capNames.zip capVals := List.mem_of_find?_eq_some hloc
    have hnyMem : ny ∈ capNames := (List.of_mem_zip hmem).1
    rw [Backward.find?_eq_of_evalCapArgs hnd hcap hnyMem] at hloc
    exact hr.rel y ny r wy hlook hloc

theorem BEnvRel.bBindVmPub_append {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} {fid : FunId} :
    ∀ {ps : List Var} {pns : List String} {vs : List Fir.Val} {ws : List (SourceValue F)}
      {vm : BVarMap} {ρ : Env} {base : Environment F Nat},
      ps.length = pns.length →
      pns.Nodup →
      (∀ p ∈ pns, p ∉ base.map Prod.fst) →
      (∀ p ∈ pns, p ∉ vm.map (fun q => q.2.1)) →
      BEnvRel P cert plan fast h vm ρ base →
      BTVRs P cert plan fast h (ps.map (varBigRep cert plan fast fid)) vs ws →
      BEnvRel P cert plan fast h
        (bBindVmPub vm ps (pns.zip (ps.map (varBigRep cert plan fast fid))))
        (Fir.bindAll ρ ps vs) (base ++ pns.zip ws) := by
  intro ps; induction ps with
  | nil =>
    intro pns vs ws vm ρ base hlen _ _ _ henv hbtvrs
    cases pns <;> cases hbtvrs <;> simp_all [bBindVmPub, Fir.bindAll]
  | cons x xs ih =>
    intro pns vs ws vm ρ base hlen hnd hdisjB hdisjV henv hbtvrs
    cases pns with
    | nil => simp at hlen
    | cons pn pnt =>
      cases hbtvrs with
      | @cons _ _ v vs' w ws' hb htl =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.zip_cons_cons, bBindVmPub, Fir.bindAll]
        have hlen' : xs.length = pnt.length := by simpa using hlen
        have hpnDisjB : pn ∉ base.map Prod.fst := hdisjB pn List.mem_cons_self
        have hpnDisjV : pn ∉ vm.map (fun q => q.2.1) := hdisjV pn List.mem_cons_self
        have hnoneBase : base.find? (·.1 == pn) = none := by
          rw [List.find?_eq_none]
          intro p hp; simp only [beq_iff_eq]; intro heq
          exact hpnDisjB (List.mem_map.mpr ⟨p, hp, heq⟩)
        have henv1 : BEnvRel P cert plan fast h
            ((x, pn, varBigRep cert plan fast fid x) :: vm) (ρ.insert x v) (base ++ [(pn, w)]) := by
          constructor
          intro y ny r wy hlook hloc
          by_cases hyx : y = x
          · subst hyx
            simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlook
            obtain ⟨rfl, rfl⟩ := hlook
            rw [List.find?_append, hnoneBase] at hloc
            simp only [Option.none_or, List.find?_cons, beq_self_eq_true, Option.some.injEq,
              Prod.mk.injEq] at hloc
            obtain ⟨_, rfl⟩ := hloc
            exact ⟨v, Src.NatMap.get?_insert_self ρ y v, hb⟩
          · have hneB : (y == x) = false := beq_false_of_ne hyx
            simp only [List.lookup, hneB] at hlook
            have hne : pn ≠ ny := fun heq => hpnDisjV (heq ▸ blookup_mem_names hlook)
            have hneNB : (pn == ny) = false := beq_false_of_ne hne
            rw [List.find?_append] at hloc
            cases hfb : base.find? (·.1 == ny) with
            | some p =>
              rw [hfb] at hloc; simp only [Option.some_or, Option.some.injEq] at hloc; subst hloc
              obtain ⟨vy, hρy, hby⟩ := henv.rel y ny r wy hlook hfb
              exact ⟨vy, by rw [FirFacts.get?_insert_ne ρ v (Ne.symm hyx)]; exact hρy, hby⟩
            | none =>
              rw [hfb] at hloc; simp [hneNB] at hloc
        have hdisjB' : ∀ p ∈ pnt, p ∉ (base ++ [(pn, w)]).map Prod.fst := by
          intro p hp hmem
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hmem
          rcases hmem with hm | rfl
          · exact hdisjB p (List.mem_cons_of_mem _ hp) hm
          · exact hnd.1 hp
        have hdisjV' : ∀ p ∈ pnt, p ∉ ((x, pn, varBigRep cert plan fast fid x) :: vm).map (fun q => q.2.1) := by
          intro p hp hmem
          simp only [List.map_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hm
          · exact hnd.1 hp
          · exact hdisjV p (List.mem_cons_of_mem _ hp) hm
        simpa [List.append_assoc] using ih hlen' hnd.2 hdisjB' hdisjV' henv1 htl

theorem OffsRel.of_initBigOffs {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} {fid : FunId} :
    ∀ {ps : List Var} {pns : List String} {vs : List Fir.Val} {ws : List (SourceValue F)}
      {ρ : Env} {base : Environment F Nat},
      ps.Nodup →
      ps.length = pns.length →
      pns.Nodup →
      (∀ p ∈ pns, p ∉ base.map Prod.fst) →
      BTVRs P cert plan fast h (ps.map (varBigRep cert plan fast fid)) vs ws →
      OffsRel (Fir.bindAll ρ ps vs) (base ++ pns.zip ws)
        ((ps.zip (pns.zip (ps.map (varBigRep cert plan fast fid)))).filterMap
          fun (p, nm, r) => match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none) := by
  intro ps; induction ps with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x _ _ hl; cases hl
  | cons x xs ih =>
    intro pns vs ws ρ base hpsNd hlen hpnsNd hdisjB hbtvrs
    cases pns with
    | nil => simp at hlen
    | cons pn pnt =>
      cases hbtvrs with
      | @cons _ _ v vs' w ws' hb htl =>
        rw [List.nodup_cons] at hpsNd hpnsNd
        have hlen' : xs.length = pnt.length := by simpa using hlen
        have hpnDisjB : pn ∉ base.map Prod.fst := hdisjB pn List.mem_cons_self
        have hnoneBase : base.find? (·.1 == pn) = none := by
          rw [List.find?_eq_none]
          intro p hp; simp only [beq_iff_eq]; intro heq
          exact hpnDisjB (List.mem_map.mpr ⟨p, hp, heq⟩)
        have hdisjB' : ∀ p ∈ pnt, p ∉ (base ++ [(pn, w)]).map Prod.fst := by
          intro p hp hmem
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hmem
          rcases hmem with hm | rfl
          · exact hdisjB p (List.mem_cons_of_mem _ hp) hm
          · exact hpnsNd.1 hp
        have htail : OffsRel (Fir.bindAll (ρ.insert x v) xs vs') (base ++ (pn, w) :: pnt.zip ws')
            ((xs.zip (pnt.zip (xs.map (varBigRep cert plan fast fid)))).filterMap
              fun (p, nm, r) => match r with | .base (.nat _) => some (p, (nm, 0)) | _ => none) := by
          simpa [List.append_assoc] using
            ih (ρ := ρ.insert x v) (base := base ++ [(pn, w)]) hpsNd.2 hlen' hpnsNd.2 hdisjB' htl
        simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, Fir.bindAll]
        cases hr : varBigRep cert plan fast fid x with
        | bigNat => exact htail
        | base rb =>
          cases rb with
          | nat b =>
            simp only []
            intro y baseNm d hl
            by_cases hyx : y = x
            · subst hyx
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨rfl, rfl⟩ := hl
              rw [hr] at hb
              obtain ⟨n, hmin, rfl, rfl⟩ := BTVR_nat_inv hb
              have hn : n < natLimit := (Nat.lt_min.mp hmin).2
              refine ⟨n, ?_, hn, fun w' hloc => ?_⟩
              · rw [bget?_bindAll_not_mem hpsNd.1, Src.NatMap.get?_insert_self]
              · rw [List.find?_append, hnoneBase] at hloc
                simp only [Option.none_or, List.find?_cons, beq_self_eq_true, Option.some.injEq,
                  Prod.mk.injEq] at hloc
                obtain ⟨_, rfl⟩ := hloc
                exact ⟨by omega, by simp⟩
            · have hneB : (y == x) = false := beq_false_of_ne hyx
              simp only [List.lookup, hneB] at hl
              exact htail y baseNm d hl
          | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => exact htail

/-- Loaded-node cache invariant for pointer-boxed `D<d>` values in `BigNatLower`. -/
def BLoadedRel (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv)
    (h : Heap F) (ρ : Env) (vm : BVarMap) (locals : Environment F Nat) (loaded : LoadedMap) : Prop :=
  ∀ x vx d, loaded.lookup x = some (vx, d) →
    ∃ nx v node,
      vm.lookup x = some (nx, .base (.data d)) ∧
      fast.isPtrData d = true ∧
      ρ.get? x = some v ∧
      locals.find? (·.1 == vx) = some (vx, node) ∧
      BTVRDataNode P cert plan fast h d v node

theorem BLoadedRel.nil {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {ρ : Env} {vm : BVarMap} {locals : Environment F Nat} :
    BLoadedRel P cert plan fast h ρ vm locals [] :=
  fun _ _ _ hl => by cases hl

theorem BLoadedRel.extend {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h h' : Heap F} {ρ : Env} {vm : BVarMap} {locals : Environment F Nat} {loaded : LoadedMap}
    (hld : BLoadedRel P cert plan fast h ρ vm locals loaded) (ext : Heap.Extends h h') :
    BLoadedRel P cert plan fast h' ρ vm locals loaded := by
  intro x vx d hl
  obtain ⟨nx, v, node, hvm, hptr, hρ, hloc, hnode⟩ := hld x vx d hl
  exact ⟨nx, v, node, hvm, hptr, hρ, hloc, hnode.extend ext⟩

omit [Field F] in
private theorem bloaded_mem_names {loaded : LoadedMap} {x : Var} {vx : String} {d : Nat}
    (h : loaded.lookup x = some (vx, d)) : vx ∈ loaded.map (fun p => p.2.1) := by
  have aux : ∀ (l : LoadedMap), l.lookup x = some (vx, d) → (x, (vx, d)) ∈ l := by
    intro l; induction l with
    | nil => intro h0; cases h0
    | cons hd tl ih =>
      intro h0; rcases hd with ⟨k, a⟩
      simp only [List.lookup_cons] at h0
      by_cases heq : (x == k) = true
      · simp only [heq, Option.some.injEq] at h0
        subst h0; rw [beq_iff_eq.mp heq]; exact List.mem_cons_self
      · have hf : (x == k) = false := Bool.eq_false_iff.mpr heq
        simp only [hf] at h0; exact List.mem_cons_of_mem _ (ih h0)
  exact List.mem_map.mpr ⟨(x, (vx, d)), aux loaded h, rfl⟩

theorem BLoadedRel.cons_unused {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} {ρ : Env} {vm : BVarMap} {locals : Environment F Nat}
    {loaded : LoadedMap} {nm : String} {w0 : SourceValue F}
    (hld : BLoadedRel P cert plan fast h ρ vm locals loaded)
    (hfresh : nm ∉ loaded.map (fun p => p.2.1)) :
    BLoadedRel P cert plan fast h ρ vm ((nm, w0) :: locals) loaded := by
  intro x vx d hl
  obtain ⟨nx, v, node, hvm, hptr, hρ, hloc, hnode⟩ := hld x vx d hl
  have hne : nm ≠ vx := fun heq => hfresh (heq ▸ bloaded_mem_names hl)
  have hneB : (nm == vx) = false := beq_false_of_ne hne
  refine ⟨nx, v, node, hvm, hptr, hρ, ?_, hnode⟩
  simp only [List.find?_cons, hneB]; exact hloc

theorem BLoadedRel.filter_bind {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} {ρ : Env} {vm : BVarMap} {locals : Environment F Nat}
    {loaded : LoadedMap} {x : Var} {nx : String} {rx : BigRep} {v : Fir.Val} {w1 : SourceValue F}
    (hld : BLoadedRel P cert plan fast h ρ vm locals loaded)
    (hfresh : nx ∉ loaded.map (fun p => p.2.1)) :
    BLoadedRel P cert plan fast h (ρ.insert x v) ((x, nx, rx) :: vm) ((nx, w1) :: locals)
      (loaded.filter (·.1 != x)) := by
  intro y vx d hl
  obtain ⟨hne, hlOld⟩ := blookup_filter_ne_inv hl
  obtain ⟨ny, vy, node, hvm, hptr, hρ, hloc, hnode⟩ := hld y vx d hlOld
  have hneNx : nx ≠ vx := fun heq => hfresh (heq ▸ bloaded_mem_names hlOld)
  have hneNxB : (nx == vx) = false := beq_false_of_ne hneNx
  have hneYB : (y == x) = false := beq_false_of_ne hne
  refine ⟨ny, vy, node, ?_, hptr, ?_, ?_, hnode⟩
  · simp only [List.lookup, hneYB]; exact hvm
  · rw [FirFacts.get?_insert_ne ρ v (Ne.symm hne)]; exact hρ
  · simp only [List.find?_cons, hneNxB]; exact hloc

theorem BLoadedRel.insert {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} {ρ : Env} {vm : BVarMap} {locals : Environment F Nat}
    {loaded : LoadedMap} {x : Var} {nx vx : String} {d : Nat} {v : Fir.Val} {node : SourceValue F}
    (hld : BLoadedRel P cert plan fast h ρ vm locals loaded)
    (hlook : vm.lookup x = some (nx, .base (.data d)))
    (hptr : fast.isPtrData d = true)
    (hρ : ρ.get? x = some v)
    (hnode : BTVRDataNode P cert plan fast h d v node)
    (hfresh : vx ∉ loaded.map (fun p => p.2.1)) :
    BLoadedRel P cert plan fast h ρ vm ((vx, node) :: locals)
      ((x, (vx, d)) :: loaded.filter (·.1 != x)) := by
  intro y vy d' hl
  by_cases hyx : y = x
  · subst hyx
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨nx, v, node, hlook, hptr, hρ, by simp, hnode⟩
  · have hneB : (y == x) = false := beq_false_of_ne hyx
    simp only [List.lookup, hneB] at hl
    obtain ⟨_, hlOld⟩ := blookup_filter_ne_inv hl
    obtain ⟨ny, vyVal, nd, hvm, hptrY, hρY, hloc, hnd⟩ := hld y vy d' hlOld
    have hneVx : vx ≠ vy := fun heq => hfresh (heq ▸ bloaded_mem_names hlOld)
    have hneVxB : (vx == vy) = false := beq_false_of_ne hneVx
    refine ⟨ny, vyVal, nd, hvm, hptrY, hρY, ?_, hnd⟩
    simp only [List.find?_cons, hneVxB]; exact hloc

/-- Depth-indexed BigNat-aware join-point stack relation with optional ambient heap `oH` and
relative Fir clock bound `oB`. -/
inductive BJEnvRel (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv)
    (world : World F) [DecidableEq F] (oH : Option (Heap F)) (oB : Option (Nat × Nat)) :
    Nat → Heap F → FunId → List BJEntry → List Fir.JEntry → Environment F Nat → Prop where
  | nil {d : Nat} {h : Heap F} {fid : FunId} {locals : Environment F Nat} :
      BJEnvRel P cert plan fast world oH oB d h fid [] [] locals
  | cons {d : Nat} {h : Heap F} {fid : FunId} {ji : BJEntry} {jrest : List BJEntry}
      {je : Fir.JEntry} {Jrest : List Fir.JEntry} {locals localsDef : Environment F Nat}
      (idEq : ji.id = je.id)
      (fnQual : qualifyName ji.fnName = qualified ji.fnName)
      (paramsOk : Fir.Shape.ParamsOk (cert.fn fid) je.params ((cert.fn fid).join je.id))
      (paramsRepEq : ∀ p ∈ je.params,
        fast.repOf ((cert.fn fid).var p) = repOf P cert (scanFeatures P) ((cert.fn fid).var p))
      (repsEq : ji.paramReps = je.params.map (varBigRep cert plan fast fid))
      (retEq : ji.retRep = retBigRep cert plan fast fid)
      (capAgree : CapAgree (ji.capVars.map Prod.fst) localsDef locals)
      (sound : ∀ d' < d, ∀ h1, Heap.Extends h h1 →
        ∀ capWs vs ws r h2,
          Backward.EvalCapArgs localsDef (ji.capVars.map Prod.fst) capWs →
          BTVRs P cert plan fast h1 ji.paramReps vs ws →
          Fir.Shape.ValsOk cert dummyEnc ((cert.fn fid).join je.id) vs →
          EvalFnN world d' (qualified ji.fnName) (capWs ++ ws) h1 r h2 →
          HeapBelow oH h2 →
          ∃ k v, RelClockBound oB d' k ∧
            Fir.eval P k (Fir.bindAll je.env je.params vs) (je.after Jrest) je.body = .ok v ∧
            BTVR P cert plan fast h2 (retBigRep cert plan fast fid) v r)
      (tail : BJEnvRel P cert plan fast world oH oB d h fid jrest Jrest locals) :
      BJEnvRel P cert plan fast world oH oB d h fid (ji :: jrest) (je :: Jrest) locals

variable [DecidableEq F]

theorem BJEnvRel.extend {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {world : World F} {oH : Option (Heap F)} {oB : Option (Nat × Nat)} {d : Nat} {h h' : Heap F}
    (ext : Heap.Extends h h')
    {fid : FunId} {jenv : List BJEntry} {J : List Fir.JEntry} {locals : Environment F Nat}
    (hr : BJEnvRel P cert plan fast world oH oB d h fid jenv J locals) :
    BJEnvRel P cert plan fast world oH oB d h' fid jenv J locals := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk pRep rEq retEq ca snd _ ih =>
    exact .cons idEq fnQual pOk pRep rEq retEq ca
      (fun d' hd' h1 ext1 => snd d' hd' h1 (ext.trans ext1)) ih

theorem BJEnvRel.mono_depth {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {world : World F} {oH : Option (Heap F)} {oB : Option (Nat × Nat)} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    {h : Heap F} {fid : FunId} {jenv : List BJEntry} {J : List Fir.JEntry}
    {locals : Environment F Nat}
    (hr : BJEnvRel P cert plan fast world oH oB d₂ h fid jenv J locals) :
    BJEnvRel P cert plan fast world oH oB d₁ h fid jenv J locals := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk pRep rEq retEq ca snd _ ih =>
    exact .cons idEq fnQual pOk pRep rEq retEq ca
      (fun d' hd' => snd d' (Nat.lt_of_lt_of_le hd' hle)) ih

theorem BJEnvRel.cons_unused {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {world : World F} {oH : Option (Heap F)} {oB : Option (Nat × Nat)} {d : Nat} {h : Heap F}
    {fid : FunId} {jenv : List BJEntry} {J : List Fir.JEntry} {locals : Environment F Nat}
    {nx : String} {wx : SourceValue F}
    (hfresh : nx ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst))
    (hr : BJEnvRel P cert plan fast world oH oB d h fid jenv J locals) :
    BJEnvRel P cert plan fast world oH oB d h fid jenv J ((nx, wx) :: locals) := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk pRep rEq retEq ca snd _ ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at hfresh
    exact .cons idEq fnQual pOk pRep rEq retEq (ca.cons_unused hfresh.1) snd (ih hfresh.2)

theorem BJEnvRel.of_capZip {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {world : World F} {oH : Option (Heap F)} {oB : Option (Nat × Nat)} {d : Nat} {h : Heap F}
    {fid : FunId} {jenv : List BJEntry} {J : List Fir.JEntry} {locals : Environment F Nat}
    {capNames : List String} {capVals : List (SourceValue F)}
    (hnd : capNames.Nodup) (hcap : Backward.EvalCapArgs locals capNames capVals)
    (hr : BJEnvRel P cert plan fast world oH oB d h fid jenv J locals) :
    BJEnvRel P cert plan fast world oH oB d h fid jenv J (capNames.zip capVals) := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk pRep rEq retEq ca snd _ ih =>
    exact .cons idEq fnQual pOk pRep rEq retEq (ca.of_capZip hnd hcap) snd (ih hcap)

theorem BJEnvRel.append_right {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {world : World F} {oH : Option (Heap F)} {oB : Option (Nat × Nat)}
    {d : Nat} {h : Heap F} {fid : FunId}
    {jenv : List BJEntry} {J : List Fir.JEntry} {base extra : Environment F Nat}
    (hdisj : ∀ p ∈ extra, p.1 ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst))
    (hr : BJEnvRel P cert plan fast world oH oB d h fid jenv J base) :
    BJEnvRel P cert plan fast world oH oB d h fid jenv J (base ++ extra) := by
  induction hr with
  | nil => exact .nil
  | cons idEq fnQual pOk pRep rEq retEq ca snd _ ih =>
    exact .cons idEq fnQual pOk pRep rEq retEq
      (ca.append_right (fun p hp hm => hdisj p hp (List.mem_append_left _ hm)))
      snd
      (ih (fun p hp hm => hdisj p hp (List.mem_append_right _ hm)))

theorem BJEnvRel.find_lookup {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {world : World F} {oH : Option (Heap F)} {oB : Option (Nat × Nat)}
    {d : Nat} {h : Heap F} {fid : FunId}
    {jenv : List BJEntry} {J : List Fir.JEntry} {locals : Environment F Nat}
    (hr : BJEnvRel P cert plan fast world oH oB d h fid jenv J locals)
    {j : JoinId} {ji : BJEntry} (hfind : jenv.find? (·.id == j) = some ji) :
    ∃ je Jrest localsDef,
      Fir.lookupJ j J = some (je, Jrest) ∧
      qualifyName ji.fnName = qualified ji.fnName ∧
      Fir.Shape.ParamsOk (cert.fn fid) je.params ((cert.fn fid).join j) ∧
      (∀ p ∈ je.params,
        fast.repOf ((cert.fn fid).var p) = repOf P cert (scanFeatures P) ((cert.fn fid).var p)) ∧
      ji.paramReps = je.params.map (varBigRep cert plan fast fid) ∧
      CapAgree (ji.capVars.map Prod.fst) localsDef locals ∧
      (∀ d' < d, ∀ h1, Heap.Extends h h1 →
        ∀ capWs vs ws r h2,
          Backward.EvalCapArgs localsDef (ji.capVars.map Prod.fst) capWs →
          BTVRs P cert plan fast h1 ji.paramReps vs ws →
          Fir.Shape.ValsOk cert dummyEnc ((cert.fn fid).join j) vs →
          EvalFnN world d' (qualified ji.fnName) (capWs ++ ws) h1 r h2 →
          HeapBelow oH h2 →
          ∃ k v, RelClockBound oB d' k ∧
            Fir.eval P k (Fir.bindAll je.env je.params vs) (je.after Jrest) je.body = .ok v ∧
            BTVR P cert plan fast h2 (retBigRep cert plan fast fid) v r) := by
  induction hr with
  | nil => simp at hfind
  | @cons ji' jrest je' Jrest loc' locDef' idEq fnQual pOk pRep rEq retEq ca snd _ ih =>
    simp only [List.find?_cons] at hfind
    by_cases hEq : ji'.id = j
    · have hb : (ji'.id == j) = true := beq_iff_eq.mpr hEq
      rw [hb] at hfind; simp only [Option.some.injEq] at hfind; subst hfind
      have hje : je'.id = j := idEq ▸ hEq
      rw [hje] at pOk snd
      exact ⟨je', Jrest, locDef', by simp [Fir.lookupJ, hje], fnQual, pOk, pRep, rEq, ca, snd⟩
    · have hb : (ji'.id == j) = false := beq_false_of_ne hEq
      rw [hb] at hfind
      have hneJe : je'.id ≠ j := idEq ▸ hEq
      obtain ⟨je, Jrest', locDef, hlook, hq, hpOk, hpRep, hrEq, hca, hsnd⟩ := ih hfind
      exact ⟨je, Jrest', locDef, by simp [Fir.lookupJ, hneJe, hlook], hq, hpOk, hpRep, hrEq, hca, hsnd⟩

/-! ### Shared Small Helpers (`ctorInfo?`, `boolEnum?`, `boolNames`, `matchListWith_proj_b`, `eval_projE_b`) -/

omit [Field F] [DecidableEq F] in
private theorem ctorInfo?_of_ctorEntry?_b {P : Program}
    (hkeys : (P.ctors.map (·.key)).Nodup) {k : CtorKey} {idx : Nat} {entry : Lam.CtorInfo}
    (hc : Lower.ctorEntry? P k = some (idx, entry)) :
    ∃ c, P.ctorInfo? k = some c ∧ c.key = k ∧ c.nobj = entry.arity := by
  obtain ⟨hget, hkey⟩ := ctorEntry?_sound hc
  unfold Program.ctorInfo? Fir.CtorInfo.ofKey
  cases hf : P.ctors.find? (·.key == k) with
  | none =>
    have hmem := List.mem_of_getElem? hget
    have := List.find?_eq_none.mp hf entry hmem
    simp [hkey] at this
  | some e' =>
    have hmem' := List.mem_of_find?_eq_some hf
    have hk' : e'.key = k := beq_iff_eq.mp (by simpa using List.find?_some hf)
    obtain ⟨j, hjLt, hjEq⟩ := List.mem_iff_getElem.mp hmem'
    have hget' : P.ctors[j]? = some e' := List.getElem?_eq_some_iff.mpr ⟨hjLt, hjEq⟩
    have hiLt : idx < P.ctors.length := (List.getElem?_eq_some_iff.mp hget).1
    have hEqIdx : idx = j := by
      have h1 : (P.ctors.map (·.key))[idx]'(by simp [hiLt]) = k := by
        simp [(List.getElem?_eq_some_iff.mp hget).2, hkey]
      have h2 : (P.ctors.map (·.key))[j]'(by simp [hjLt]) = k := by
        simp [hjEq, hk']
      have hfin : (⟨idx, by simp [hiLt]⟩ : Fin (P.ctors.map (·.key)).length) = ⟨j, by simp [hjLt]⟩ :=
        (List.nodup_iff_injective_getElem.mp hkeys) (h1.trans h2.symm)
      exact congrArg Fin.val hfin
    subst hEqIdx
    rw [hget] at hget'; cases hget'
    exact ⟨_, rfl, rfl, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem boolEnum?_sound_b {cx : TCx} {ind : Src.CId} {ttNm ffNm : String}
    (h : cx.boolEnum? = some (ind, ttNm, ffNm)) :
    ∃ tt ff it et if_ ef,
      cx.P.known.boolTrue = some tt ∧ cx.P.known.boolFalse = some ff ∧
      cx.ctorEntry? tt = some (it, et) ∧ cx.ctorEntry? ff = some (if_, ef) ∧
      et.arity = 0 ∧ ef.arity = 0 ∧
      ttNm = ctorNameOf it et.key ∧ ffNm = ctorNameOf if_ ef.key := by
  unfold TCx.boolEnum? at h
  cases htt : cx.P.known.boolTrue with
  | none => simp [htt] at h
  | some tt =>
    cases hff : cx.P.known.boolFalse with
    | none => simp [htt, hff] at h
    | some ff =>
      cases hct : cx.ctorEntry? tt with
      | none => simp [htt, hff, hct] at h
      | some pit =>
        rcases pit with ⟨it, et⟩
        cases hcf : cx.ctorEntry? ff with
        | none => simp [htt, hff, hcf] at h
        | some pif =>
          rcases pif with ⟨if_, ef⟩
          simp only [htt, hff, hct, hcf, bind, Option.bind] at h
          by_cases har : (et.arity == 0 && ef.arity == 0) = true
          · simp only [har, ↓reduceIte] at h
            cases hfind : cx.cert.enums.find? (fun e => validEnum cx.P cx.cert e.1 && e.2.contains tt && e.2.contains ff) with
            | none => rw [hfind] at h; cases h
            | some pk =>
              rw [hfind] at h
              simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, beq_iff_eq] at har
              exact ⟨tt, ff, it, et, if_, ef, rfl, rfl, hct, hcf, har.1, har.2, rfl, rfl⟩
          · simp [har] at h

omit [Field F] [DecidableEq F] in
private theorem boolNames_sound_b {P : Program} {ttNm ffNm : String}
    (h : (Lower.Cx.mk P).boolNames = some (ttNm, ffNm)) :
    ∃ tt ff it et if_ ef,
      P.known.boolTrue = some tt ∧ P.known.boolFalse = some ff ∧
      Lower.ctorEntry? P tt = some (it, et) ∧ Lower.ctorEntry? P ff = some (if_, ef) ∧
      et.arity = 0 ∧ ef.arity = 0 ∧
      ttNm = ctorNameOf it et.key ∧ ffNm = ctorNameOf if_ ef.key := by
  unfold Lower.Cx.boolNames at h
  cases htt : P.known.boolTrue with
  | none => simp [htt] at h
  | some tt =>
    cases hff : P.known.boolFalse with
    | none => simp [htt, hff] at h
    | some ff =>
      cases hct : (Lower.Cx.mk P).ctorEntry? tt with
      | none => simp [htt, hff, hct] at h
      | some pit =>
        rcases pit with ⟨it, et⟩
        cases hcf : (Lower.Cx.mk P).ctorEntry? ff with
        | none => simp [htt, hff, hcf] at h
        | some pif =>
          rcases pif with ⟨if_, ef⟩
          simp only [htt, hff, hct, hcf, bind, Option.bind] at h
          by_cases har : (et.arity == 0 && ef.arity == 0) = true
          · simp only [har, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Bool.and_eq_true, beq_iff_eq] at har
            exact ⟨tt, ff, it, et, if_, ef, rfl, rfl, hct, hcf, har.1, har.2, rfl, rfl⟩
          · simp [har] at h

omit [Field F] in
private theorem matchListWith_proj_b {world : World F} {h : Heap F} (q : String) :
    ∀ (n off i : Nat) (vs : List (SourceValue F)) (bs : Environment F Nat),
      vs.length = n →
      matchListWith (fun p v => world.matchPattern [] h p v)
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
      have h1 : world.matchPattern [] h (.bind q) v = .ok (some [(q, v)]) := by
        simp [World.matchPattern, matchPatternWith]
      simp only [↓reduceIte, matchListWith, h1, bind, Except.bind] at hm
      cases htl : matchListWith (fun p v0 => world.matchPattern [] h p v0)
          ((List.range n).map fun j => if (off + 1) + j = off then .bind q else .wildcard) vt with
      | error _ => rw [htl] at hm; cases hm
      | ok o => cases o with
        | none => rw [htl] at hm; simp only [pure, Except.pure] at hm; cases hm
        | some bt =>
          rw [htl] at hm
          simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
          subst hm
          have hbt : bt = [] := (matchListWith_proj_b q n (off + 1) off vt bt hlen' htl).1 (Or.inl (by omega))
          subst hbt
          exact ⟨fun h => by omega, fun _ _ => ⟨v, by simp, rfl⟩⟩
    · have h1 : world.matchPattern [] h .wildcard v = .ok (some []) := by
        simp [World.matchPattern, matchPatternWith]
      simp only [hoi, ↓reduceIte, matchListWith, h1, bind, Except.bind] at hm
      cases htl : matchListWith (fun p v0 => world.matchPattern [] h p v0)
          ((List.range n).map fun j => if (off + 1) + j = i then .bind q else .wildcard) vt with
      | error _ => rw [htl] at hm; cases hm
      | ok o => cases o with
        | none => rw [htl] at hm; simp only [pure, Except.pure] at hm; cases hm
        | some bt =>
          rw [htl] at hm
          simp only [pure, Except.pure, List.nil_append, Except.ok.injEq, Option.some.injEq] at hm
          subst hm
          have ih := matchListWith_proj_b q n (off + 1) i vt bt hlen' htl
          refine ⟨fun hout => ih.1 (by omega), fun h1 h2 => ?_⟩
          obtain ⟨w, hget, hbs⟩ := ih.2 (by omega) (by omega)
          have hpos : i - off = (i - (off + 1)) + 1 := by omega
          rw [hpos, List.getElem?_cons_succ]
          exact ⟨w, hget, hbs⟩

/-- Backward simulation of `Lower.projE` on `BVR` when `¬ (P.known.natSucc == some c && i == 0)`. -/
private theorem eval_projE_b {P : Program} {world : World F} {dDepth : Nat}
    (hnd : (objCtorNames P).Nodup)
    {nx : String} {c : CtorKey} {i : Nat} {v : Fir.Val} {wx r : SourceValue F}
    {locals : Environment F Nat} {h h' : Heap F}
    (hnotSucc : (P.known.natSucc == some c && i == 0) = false)
    (hloc : locals.find? (·.1 == nx) = some (nx, wx))
    (hbvr : BVR P objQName bytesQName h v wx)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F (Lower.projE ⟨P⟩ nx c i)) h r h') :
    ∃ c' fs vi, v.asCtor P.known = some (c', fs) ∧ c' = c ∧ fs[i]? = some vi ∧
      BVR P objQName bytesQName h' vi r ∧ h' = h := by
  unfold Lower.projE at ev
  dsimp only [Lower.Cx.ctorEntry?] at ev
  simp only [hnotSucc, Bool.false_eq_true, ↓reduceIte, List.append_nil] at ev
  cases hce : Lower.ctorEntry? P c with
  | none =>
    simp only [hce, List.isEmpty_nil, ↓reduceIte] at ev
    exact False.elim (evalExprN_assert01_elim ev)
  | some ie =>
    rcases ie with ⟨idx, entry⟩
    simp only [hce] at ev
    by_cases hi : i < entry.arity
    · simp only [hi, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true] at ev
      simp only [matchE, pC, vE, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨w0, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv ev
      obtain ⟨hlx, hhm⟩ := evalExprN_var_inv evX
      subst hm
      rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx
      obtain ⟨_, hwx⟩ := hlx
      subst w0
      have hqObj : qualifyName objName = objQName := rfl
      rw [hqObj] at hsel
      obtain ⟨hget, hkey⟩ := ctorEntry?_sound hce
      cases hbvr with
      | erased =>
        have hne := bne_iff_ne.mpr (Ne.symm (Lower.ctorNameOf_ne_E idx entry.key))
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName,
          Ty.toCore, Instance.symbol, hne] at hsel
      | nat _ =>
        have hne := bne_iff_ne.mpr (Ne.symm (Lower.ctorNameOf_ne_N idx entry.key))
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName,
          Ty.toCore, Instance.symbol, hne] at hsel
      | natBig _ =>
        have hne := bne_iff_ne.mpr (Ne.symm (ctorNameOf_ne_BN idx entry.key))
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName,
          Ty.toCore, Instance.symbol, hne] at hsel
      | str _ =>
        have hne := bne_iff_ne.mpr (Ne.symm (Lower.ctorNameOf_ne_S idx entry.key))
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName,
          Ty.toCore, Instance.symbol, hne] at hsel
      | @ctor c0 idx0 entry0 fs0 ps0 hget0 hkey0 hflen0 hvrs0 =>
        have hpatMap :
            List.map (Aiur.Generic.Pattern.map Nat.cast)
              (List.map qualifyPat
                (List.map (fun j => if j = i then (Aiur.Generic.Pattern.bind "q" : Lower.Pat) else .wildcard)
                  (List.range entry.arity))) =
            (List.range entry.arity).map fun j =>
              if 0 + j = i then (Aiur.Generic.Pattern.bind "q" : Aiur.Generic.Pattern F) else .wildcard := by
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          intro j _
          simp only [Function.comp_def, Nat.zero_add]
          split <;> simp [qualifyPat, Aiur.Generic.Pattern.map]
        simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName,
          Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte,
          bne_self_eq_false, Bool.false_or, hpatMap, List.length_map, List.length_range,
          bind, Except.bind, pure, Except.pure] at hsel
        by_cases hcond : (ctorNameOf idx0 c0.key != ctorNameOf idx entry.key || entry.arity != ps0.length) = true
        · simp [hcond] at hsel
        · have hcf0 : (ctorNameOf idx0 c0.key != ctorNameOf idx entry.key || entry.arity != ps0.length) = false :=
            Bool.eq_false_iff.mpr hcond
          rw [hcf0] at hsel
          simp only [Bool.false_eq_true, ↓reduceIte, matchListWith_attach_eq_b] at hsel
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
          obtain ⟨hnmEq, harEq⟩ := hcf0
          cases hml : matchListWith (fun p v0 => world.matchPattern [] h p v0)
              ((List.range entry.arity).map fun j =>
                if 0 + j = i then (Aiur.Generic.Pattern.bind "q" : Aiur.Generic.Pattern F) else .wildcard) ps0 with
          | error _ => rw [hml] at hsel; cases hsel
          | ok o => cases o with
            | none => rw [hml] at hsel; cases hsel
            | some bs0 =>
              rw [hml] at hsel
              simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨wPtr, hpGet, rfl⟩ :=
                (matchListWith_proj_b "q" entry.arity 0 i ps0 bs0 harEq.symm hml).2 (Nat.zero_le i) (by omega)
              simp only [Nat.sub_zero] at hpGet
              obtain ⟨rfl, hc0Eq⟩ := objCtorNames_idx_inj hnd hget0 hget hkey0 rfl hnmEq
              have hcKeyEq : c0.key = c := hc0Eq.trans hkey
              obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv evB
              obtain ⟨hlq, rfl⟩ := evalExprN_var_inv evV
              simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlq
              obtain ⟨_, rfl⟩ := hlq
              obtain ⟨vi, addr, wVal, hfsGet, rfl, hat, hbvrI⟩ := BVRs.getElem?_some hvrs0 hpGet
              have hty : wVal.type = .enum objQName := hbvrI.type_eq
              simp [loadValue, hat, hty] at hload
              subst hload
              exact ⟨c0.key, fs0, vi, rfl, hcKeyEq, hfsGet, hbvrI, rfl⟩
    · simp only [hi, ↓reduceIte, List.isEmpty_nil] at ev
      exact False.elim (evalExprN_assert01_elim ev)

end BigEnvs

/-! ### Section 5b: `eval_coerceE_base`, `eval_coerceBigE`, `eval_tArgBigRaw`, `eval_tArgBigE`, `eval_tArgBigEs`, `eval_wrapBigBool` -/

private theorem tBind_step_inv_b {α β : Type} {m : TLowerM α} {f : α → TLowerM β}
    {st st' : TState} {b : β} (h : (m >>= f) st = .ok (b, st')) :
    ∃ a st1, m st = .ok (a, st1) ∧ f a st1 = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases h1 : m st with
  | error _ => simp [h1] at h
  | ok r1 => rcases r1 with ⟨a, st1⟩; simp only [h1] at h; exact ⟨a, st1, rfl, h⟩

section BigCoerceAndArgs

variable {F : Type} [Field F] [DecidableEq F]

/-- Backward simulation of `TypedLower.coerceE` directly on `BTVR` and `BigLoweredWorld`
for any `isNatCoreRep` source and target representations (excluding `.obj → .w8`/`.w16`,
which `BigNatLower.coerceBigE` lowers via `obj_to_field` + `check_u8`/`check_u16`). -/
theorem eval_coerceE_base_ext {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {fromR toR : Rep} {e : Lower.Expr} {st st' : TState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Fir.Val → Prop}
    (hco : TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } fromR toR e st = .ok (res, st'))
    (hcf : isNatCoreRep fromR = true) (hct : isNatCoreRep toR = true)
    (hNotObjW : fromR = .obj → toR ≠ .w8 ∧ toR ≠ .w16)
    (hdem : DemandLe st'.demand lp.demand)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, Heap.Extends hm h' → EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) hm (.base fromR) v w0 ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Q v → BCoerceTargetOk P cert (scanFeatures P) (.base toR) v) :
    ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) h' (.base toR) v r ∧ Heap.Extends h h' := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : TCx := { P, cert, feat, sched }
  have hfok := bigCoreProgram_fastOk hbc
  have hnd := ps.namesNd
  unfold TypedLower.coerceE at hco
  by_cases heq : (fromR == toR) = true
  · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl⟩ := hco
    have hfrEq : fromR = toR := beq_iff_eq.mp heq
    subst hfrEq
    exact he r h' (Heap.Extends.refl _) ev
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hco
    have go : ∀ (fromR toR : Rep)
        {fL : {α : Type} → Except String α → TLowerM α}
        {fF : TLowerM String} {fM : (Demand → Demand) → TLowerM Unit},
        (match fromR, toR with
        | .nat a, .nat b => (if a ≤ b then pure e else pure e : TLowerM Lower.Expr)
        | .w8, .nat _ | .w8, .w16 => pure e
        | .w16, .nat _ => pure e
        | .nat a, .w8 =>
          if a ≤ 256 then pure e
          else do
            fM fun d => { d with needCheckU56 := true }
            let tmp ← fF
            return letE tmp e (seqE (callE "check_u8" [vE tmp]) (vE tmp))
        | .nat a, .w16 =>
          if a ≤ 65536 then pure e
          else do
            fM fun d => { d with needCheckU16 := true }
            let tmp ← fF
            return letE tmp e (seqE (callE "check_u16" [vE tmp]) (vE tmp))
        | .nat _, .w32 | .w8, .w32 | .w16, .w32 => do
          fM fun d => { d with needU32OfField := true }
          return callE "u32_of_field" [e]
        | .w32, .nat _ | .w32, .w8 | .w32, .w16 =>
          pure (callE "UInt32::compact_field" [callE "UInt32::compact" [e]])
        | .nat _, .w64 | .w8, .w64 | .w16, .w64 => do
          fM fun d => { d with needU64Bitwise := true }
          return callE "UInt64::from_field" [e]
        | .w64, .nat _ | .w64, .w8 | .w64, .w16 => do
          fM fun d => { d with needU64Bitwise := true }
          return callE "UInt64::to_field" [e]
        | .w32, .w64 => do
          fM fun d => { d with needU64Bitwise := true }
          return callE "UInt64::from_field" [callE "UInt32::compact_field" [callE "UInt32::compact" [e]]]
        | .w64, .w32 => do
          fM fun d => { d with needU64Bitwise := true }
          let tmp ← fF
          return letE tmp e <| callE "UInt32::from_bytes"
            [.array [.index (vE tmp) 0, .index (vE tmp) 1, .index (vE tmp) 2, .index (vE tmp) 3]]
        | .irr, .obj => do fM fun d => { d with needObj := true }; return seqE e erasedE
        | .nat _, .obj | .w8, .obj | .w16, .obj => do
          fM fun d => { d with needObj := true }; return natE e
        | .w32, .obj => do
          fM fun d => { d with needObj := true }
          return natE (callE "UInt32::compact_field" [callE "UInt32::compact" [e]])
        | .w64, .obj => do
          fM fun d => { d with needObj := true, needU64Bitwise := true }
          return natE (callE "UInt64::to_field" [e])
        | .enum ind, .obj => do
          fM fun d => { d with needObj := true }
          let some ks := cx.cert.enum? ind | fL (throw s!"coerce: unknown enum {ind}")
          let arms ← ks.mapM fun k => do
            let some (idx, entry) := cx.ctorEntry? k | fL (throw "coerce enum: missing ctor")
            let nm := ctorNameOf idx entry.key
            return (Aiur.Generic.Pattern.construct (.named (enumName ind) []) nm [], mk nm [])
          return matchE e arms
        | .data d, .obj =>
          if validData cx.P cx.cert d then do
            fM fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || TypedLower.datasHasW32 cx }
            return callE (dataToObjFnName d) [e]
          else fL (throw s!"coerce: invalid data {d}")
        | .obj, .irr => do
          fM fun d => { d with needObj := true }; return matchE e [(pC "E" [], .tuple [])]
        | .obj, .nat _ | .obj, .w8 | .obj, .w16 => do
          fM fun d => { d with needObj := true }
          let tmp ← fF; return matchE e [(pN (.bind tmp), vE tmp)]
        | .obj, .w32 => do
          fM fun d => { d with needObj := true, needU32OfField := true }
          let tmp ← fF; return matchE e [(pN (.bind tmp), callE "u32_of_field" [vE tmp])]
        | .obj, .w64 => do
          fM fun d => { d with needObj := true, needU64Bitwise := true }
          let tmp ← fF; return matchE e [(pN (.bind tmp), callE "UInt64::from_field" [vE tmp])]
        | .obj, .enum ind => do
          fM fun d => { d with needObj := true }
          let some ks := cx.cert.enum? ind | fL (throw s!"coerce: unknown enum {ind}")
          let arms ← ks.mapM fun k => do
            let some (idx, entry) := cx.ctorEntry? k | fL (throw "coerce obj→enum: missing ctor")
            let nm := ctorNameOf idx entry.key
            return (pC nm [], Aiur.Generic.Expr.construct (enumName ind) (some []) nm [])
          return matchE e arms
        | .obj, .data d =>
          if validData cx.P cx.cert d then do
            fM fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || TypedLower.datasHasW32 cx }
            return callE (objToDataFnName d) [e]
          else fL (throw s!"coerce: invalid data {d}")
        | _, _ => fL (throw s!"unsupported coercion from {reprStr fromR} to {reprStr toR}")) st = .ok (res, st') →
        (∀ {α} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error err => .error err) →
        (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        isNatCoreRep fromR = true →
        isNatCoreRep toR = true →
        (fromR = .obj → toR ≠ .w8 ∧ toR ≠ .w16) →
        (∀ w0 hm, Heap.Extends hm h' → EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
          ∃ v, Q v ∧ BTVR P cert plan fast hm (.base fromR) v w0 ∧ Heap.Extends h hm) →
        (∀ v, Q v → BCoerceTargetOk P cert feat (.base toR) v) →
        ∃ v, Q v ∧ BTVR P cert plan fast h' (.base toR) v r ∧ Heap.Extends h h' := by
      intro fromR toR fL fF fM h0 hfL hfF hfM hcf hct hNOW he hTarget
      cases fromR <;> cases toR
      all_goals try exact absurd hcf (by decide)
      all_goals try exact absurd hct (by decide)
      all_goals try (simp [hfL, throw, throwThe, MonadExceptOf.throw] at h0; done)
      · -- .irr, .obj
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        have hqObj : qualifyName objName = objQName := rfl
        simp only [seqE, erasedE, mk, qualifyExprF, qualifyExpr, qualifyPat, hqObj,
          Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        obtain ⟨w0, hm, evE, evEr⟩ := evalExprN_let_wildcard_inv ev
        obtain ⟨v, hvQ, hb, ext1⟩ := he w0 hm evEr.heap_extends evE
        obtain ⟨rfl, rfl⟩ := BTVR_irr_inv hb
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evEr
        cases hargs
        exact ⟨.erased, hvQ, .obj .erased, ext1⟩
      · -- .nat a, .nat b
        rename_i a b
        have hres : res = e := by
          by_cases hab : a ≤ b <;>
            (simp only [hab, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at h0; exact h0.1.symm)
        subst hres
        obtain ⟨v, hvQ, hb, ext⟩ := he r h' (Heap.Extends.refl _) ev
        obtain ⟨n, hmin, rfl, rfl⟩ := BTVR_nat_inv hb
        have hn : n < natLimit := (Nat.lt_min.mp hmin).2
        exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound hn), ext⟩
      · -- .nat a, .w8
        rename_i a
        by_cases ha : a ≤ 256
        · simp only [ha, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          obtain ⟨v, hvQ, hb, ext⟩ := he r h' (Heap.Extends.refl _) ev
          obtain ⟨n, hmin, rfl, rfl⟩ := BTVR_nat_inv hb
          have hsm : n < a := (Nat.lt_min.mp hmin).1
          exact ⟨.lit (.nat n), hvQ, .w8 (by omega), ext⟩
        · simp only [ha, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
            hfM, hfF, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          have hqU8 : qualifyName "check_u8" = qualified "check_u8" := rfl
          simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, hqU8,
            Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, evE, evBody⟩ := evalExprN_let_bind_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he w0 hm evBody.heap_extends evE
          obtain ⟨n, hmin, rfl, rfl⟩ := BTVR_nat_inv hb
          have hn : n < natLimit := (Nat.lt_min.mp hmin).2
          obtain ⟨_, hm2, evChk, evRet⟩ := evalExprN_let_wildcard_inv evBody
          obtain ⟨_, v1, hm1, _, ev1, hcal⟩ := evalExprN_call1_inv evChk
          obtain ⟨hl1, rfl⟩ := evalExprN_var_inv ev1
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
          obtain ⟨_, rfl⟩ := hl1
          have hneed56 : lp.demand.needCheckU56 = true := hdem.needCheckU56 rfl
          have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneed56])
          obtain ⟨_, rfl, b, hb8, hbEq⟩ :=
            eval_check_u8 (lw.byteCheck hneNone) (ps.hasCheckU8 lw (Or.inl hneed56)) hcal.toEvalFn
          have hnb : n = b := fc.natCast_inj56 hn (by unfold natLimit; omega) (Value.field.inj hbEq)
          subst hnb
          obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
          obtain ⟨_, rfl⟩ := hl2
          exact ⟨.lit (.nat n), hvQ, .w8 (by omega), ext1⟩
      · -- .nat a, .w16
        rename_i a
        by_cases ha : a ≤ 65536
        · simp only [ha, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          obtain ⟨v, hvQ, hb, ext⟩ := he r h' (Heap.Extends.refl _) ev
          obtain ⟨n, hmin, rfl, rfl⟩ := BTVR_nat_inv hb
          have hsm : n < a := (Nat.lt_min.mp hmin).1
          exact ⟨.lit (.nat n), hvQ, .w16 (by omega), ext⟩
        · simp only [ha, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
            hfM, hfF, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          have hqU16 : qualifyName "check_u16" = qualified "check_u16" := rfl
          simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, hqU16,
            Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, evE, evBody⟩ := evalExprN_let_bind_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he w0 hm evBody.heap_extends evE
          obtain ⟨n, hmin, rfl, rfl⟩ := BTVR_nat_inv hb
          have hn : n < natLimit := (Nat.lt_min.mp hmin).2
          obtain ⟨_, hm2, evChk, evRet⟩ := evalExprN_let_wildcard_inv evBody
          obtain ⟨_, v1, hm1, _, ev1, hcal⟩ := evalExprN_call1_inv evChk
          obtain ⟨hl1, rfl⟩ := evalExprN_var_inv ev1
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
          obtain ⟨_, rfl⟩ := hl1
          have hneed16 : lp.demand.needCheckU16 = true := hdem.needCheckU16 rfl
          have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneed16])
          obtain ⟨_, rfl, b, hb16, hbEq⟩ :=
            eval_check_u16 (lw.byteCheck hneNone) (ps.hasCheckU16 lw hneed16) hcal.toEvalFn
          have hnb : n = b := fc.natCast_inj56 hn (by unfold natLimit; omega) (Value.field.inj hbEq)
          subst hnb
          obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
          obtain ⟨_, rfl⟩ := hl2
          exact ⟨.lit (.nat n), hvQ, .w16 (by omega), ext1⟩
      · -- .nat a, .obj
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        have hqObj : qualifyName objName = objQName := rfl
        simp only [natE, mk, qualifyExprF, qualifyExpr, hqObj, Option.map_some,
          Aiur.Generic.Expr.map, List.map] at ev
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
        cases hargs with | cons evE htl =>
        cases htl
        obtain ⟨v, hvQ, hb, ext1⟩ := he _ h' (Heap.Extends.refl _) evE
        obtain ⟨n, hmin, rfl, rfl⟩ := BTVR_nat_inv hb
        have hn : n < natLimit := (Nat.lt_min.mp hmin).2
        exact ⟨.lit (.nat n), hvQ, .obj (.nat hn), ext1⟩
      · -- .w8, .nat b
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        obtain ⟨v, hvQ, hb, ext⟩ := he r h' (Heap.Extends.refl _) ev
        obtain ⟨n, hn8, rfl, rfl⟩ := BTVR_w8_inv hb
        exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound (lt_trans hn8 (by decide))), ext⟩
      · -- .w8, .w16
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        obtain ⟨v, hvQ, hb, ext⟩ := he r h' (Heap.Extends.refl _) ev
        obtain ⟨n, hn8, rfl, rfl⟩ := BTVR_w8_inv hb
        exact ⟨.lit (.nat n), hvQ, .w16 (by omega), ext⟩
      · -- .w8, .obj
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        have hqObj : qualifyName objName = objQName := rfl
        simp only [natE, mk, qualifyExprF, qualifyExpr, hqObj, Option.map_some,
          Aiur.Generic.Expr.map, List.map] at ev
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
        cases hargs with | cons evE htl =>
        cases htl
        obtain ⟨v, hvQ, hb, ext1⟩ := he _ h' (Heap.Extends.refl _) evE
        obtain ⟨n, hn8, rfl, rfl⟩ := BTVR_w8_inv hb
        exact ⟨.lit (.nat n), hvQ, .obj (.nat (lt_trans hn8 (by decide))), ext1⟩
      · -- .w16, .nat b
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        obtain ⟨v, hvQ, hb, ext⟩ := he r h' (Heap.Extends.refl _) ev
        obtain ⟨n, hn16, rfl, rfl⟩ := BTVR_w16_inv hb
        exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound (lt_trans hn16 (by decide))), ext⟩
      · -- .w16, .obj
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        have hqObj : qualifyName objName = objQName := rfl
        simp only [natE, mk, qualifyExprF, qualifyExpr, hqObj, Option.map_some,
          Aiur.Generic.Expr.map, List.map] at ev
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
        cases hargs with | cons evE htl =>
        cases htl
        obtain ⟨v, hvQ, hb, ext1⟩ := he _ h' (Heap.Extends.refl _) evE
        obtain ⟨n, hn16, rfl, rfl⟩ := BTVR_w16_inv hb
        exact ⟨.lit (.nat n), hvQ, .obj (.nat (lt_trans hn16 (by decide))), ext1⟩
      · -- .enum ind, .obj
        rename_i ind
        obtain ⟨_, s1, h1, h0⟩ := tBind_step_inv_b h0
        rw [hfM] at h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨_, rfl⟩ := h1
        cases hE : cx.cert.enum? ind with
        | none => simp [hE, hfL, throw, throwThe, MonadExceptOf.throw] at h0
        | some ks =>
          simp only [hE] at h0
          obtain ⟨arms, s2, hmap, h0⟩ := tBind_step_inv_b h0
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he w0 hm evB.heap_extends evE
          obtain ⟨ks', c, idx, entry, hE', hmemC, hget, hkey, har, rfl, rfl⟩ := BTVR_enum_inv hb
          have hksEq : ks = ks' := Option.some.inj (hE.symm.trans hE')
          subst hksEq
          have hselInv : ∀ (l : List CtorKey) (sa sb : TState) (as0 : List (Lower.Pat × Lower.Expr))
              (bs0 : Environment F Nat) (b0 : Aiur.Generic.Expr F),
              l.mapM (m := TLowerM) (fun k => do
                let some (idx', entry') := cx.ctorEntry? k | fL (throw "coerce enum: missing ctor")
                let nm := ctorNameOf idx' entry'.key
                pure (Aiur.Generic.Pattern.construct (.named (enumName ind) []) nm [], mk nm [])) sa = .ok (as0, sb) →
              SourceSemantics.selectArm world [] hm (.construct (enumQName ind) (ctorNameOf idx c.key) [])
                (as0.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs0, b0)) →
              ∃ idx' entry', P.ctors[idx']? = some entry' ∧ entry'.key = c.key ∧
                ctorNameOf idx' entry'.key = ctorNameOf idx c.key ∧
                b0 = qualifyExprF F (mk (ctorNameOf idx' entry'.key) []) := by
            intro l; induction l with
            | nil =>
              intro sa sb as0 bs0 b0 hm0 hs
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at hm0
              obtain ⟨rfl, _⟩ := hm0; cases hs
            | cons k kt ihl =>
              intro sa sb as0 bs0 b0 hm0 hs
              rw [List.mapM_cons] at hm0
              obtain ⟨hd, sMid, hhd, hm0⟩ := tBind_step_inv_b hm0
              obtain ⟨asT, sT, hrest, hm0⟩ := tBind_step_inv_b hm0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
              obtain ⟨rfl, _⟩ := hm0
              cases hce : cx.ctorEntry? k with
              | none => simp [hce, hfL, throw, throwThe, MonadExceptOf.throw] at hhd
              | some ie =>
                rcases ie with ⟨idx', entry'⟩
                simp only [hce, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hhd
                obtain ⟨rfl, hsMid⟩ := hhd
                subst sMid
                have hqE : qualifyName (enumName ind) = enumQName ind := qualifyName_enumName ind
                simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                  qualifyTy, hqE, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
                  constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
                  List.isEmpty_nil, ↓reduceIte, List.length_nil, bne_self_eq_false,
                  Bool.false_or, Bool.or_false, bind, Except.bind, pure, Except.pure] at hs
                by_cases hcn : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = true
                · simp only [hcn, ↓reduceIte] at hs; exact ihl sa sT asT bs0 b0 hrest hs
                · have hcnf : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = false :=
                    Bool.eq_false_iff.mpr hcn
                  rw [hcnf] at hs
                  simp [matchListWith] at hs
                  obtain ⟨_, rfl⟩ := hs
                  have hnmEq : ctorNameOf idx c.key = ctorNameOf idx' entry'.key := bne_eq_false_iff_eq.mp hcnf
                  obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
                  obtain ⟨_, hcEq⟩ := objCtorNames_idx_inj hnd hget hget' hkey rfl hnmEq
                  exact ⟨idx', entry', hget', hcEq.symm, hnmEq.symm, rfl⟩
          have hmap' : ∀ (l : List (Lower.Pat × Lower.Expr)),
              List.map ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
                fun a => (qualifyPat a.1, qualifyExpr a.2)) l =
              List.map (fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) l := fun _ => rfl
          rw [List.map_map, hmap'] at hsel
          obtain ⟨idx', entry', _, _, hnmEq, rfl⟩ := hselInv ks _ s2 arms bs body hmap hsel
          have hqObj : qualifyName objName = objQName := rfl
          simp only [mk, qualifyExprF, qualifyExpr, hqObj, Option.map_some,
            Aiur.Generic.Expr.map, List.map] at evB
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
          cases hargs
          rw [hnmEq]
          exact ⟨.ctor c [], hvQ, .obj (.ctor hget hkey (by simp [har]) .nil), ext1⟩
      · -- .data d, .obj
        rename_i d
        by_cases hv : validData cx.P cx.cert d = true
        · simp only [hv, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Except.bind,
            Except.pure, hfM, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          have hdemDC : lp.demand.needDataCoerce = true := hdem.needDataCoerce rfl
          have hqD : qualifyName (dataToObjFnName d) = qualified (dataToObjFnName d) := TypedGadgets.qualifyName_dataToObjFnName d
          simp only [callE, qualifyExprF, qualifyExpr, hqD, Option.map_some,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨d', w0, hm, _, evE, evCal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he w0 hm evCal.heap_extends evE
          have hvf : fast.validDataArr.getD d false = true := (fastRepEnvOk_validData hfok d).trans hv
          obtain ⟨hbObj, ext2⟩ := (eval_bigDataCoerce_N fc lw ps hbc hwf hdemDC d').1 d w0 r hm h' v hvf hb evCal
          exact ⟨v, hvQ, hbObj, ext1.trans ext2⟩
        · have hvf : validData cx.P cx.cert d = false := Bool.eq_false_iff.mpr hv
          simp [hvf, hfL, throw, throwThe, MonadExceptOf.throw] at h0
      · -- .obj, .irr
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        have hqObj : qualifyName objName = objQName := rfl
        simp only [matchE, pC, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy, hqObj,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
        obtain ⟨v, hvQ, hb, ext1⟩ := he w0 hm evB.heap_extends evE
        have hvr := BTVR_obj_inv hb
        have hcn := constructorName_objQName
        cases hvr with
        | erased =>
          simp [SourceSemantics.selectArm, matchPattern_obj_nil] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv evB
          exact ⟨.erased, hvQ, .irr, ext1⟩
        | nat _ | natBig _ | str _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
        | @ctor c idx _ _ _ _ _ _ _ =>
          have hne := bne_iff_ne.mpr (Lower.ctorNameOf_ne_E idx c.key)
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn, hne] at hsel
      · -- .obj, .nat b
        simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM, hfF,
          Except.ok.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        have hqObj : qualifyName objName = objQName := rfl
        simp only [matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy, hqObj,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
        obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
        obtain ⟨v, hvQ, hb, ext1⟩ := he w0 hm evB.heap_extends evE
        have hvr := BTVR_obj_inv hb
        have hcn := constructorName_objQName
        cases hvr with
        | @nat n hn =>
          simp [SourceSemantics.selectArm, matchPattern_obj_bind1] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
          simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨_, rfl⟩ := hl
          exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound hn), ext1⟩
        | erased =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn] at hsel
        | natBig _ =>
          rw [selectArm_obj_bind1_ne (by decide)] at hsel
          exact False.elim (selectArm_nil_ne_some hsel)
        | str _ =>
          rw [selectArm_obj_bind1_ne (by decide)] at hsel
          exact False.elim (selectArm_nil_ne_some hsel)
        | @ctor c idx _ _ _ _ _ _ _ =>
          have hne := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx c.key)
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hcn, hne] at hsel
      · -- .obj, .w8
        exact False.elim ((hNOW rfl).1 rfl)
      · -- .obj, .w16
        exact False.elim ((hNOW rfl).2 rfl)
      · -- .obj, .enum ind
        rename_i ind
        obtain ⟨_, s1, h1, h0⟩ := tBind_step_inv_b h0
        rw [hfM] at h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨_, rfl⟩ := h1
        cases hE : cx.cert.enum? ind with
        | none => simp [hE, hfL, throw, throwThe, MonadExceptOf.throw] at h0
        | some ks =>
          simp only [hE] at h0
          obtain ⟨arms, s2, hmap, h0⟩ := tBind_step_inv_b h0
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
          obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he w0 hm evB.heap_extends evE
          have hvr := BTVR_obj_inv hb
          have hselInv : ∀ (l : List CtorKey) (sa sb : TState) (as0 : List (Lower.Pat × Lower.Expr))
              (bs0 : Environment F Nat) (b0 : Aiur.Generic.Expr F),
              (∀ k ∈ l, k ∈ ks) →
              l.mapM (m := TLowerM) (fun k => do
                let some (idx', entry') := cx.ctorEntry? k | fL (throw "coerce obj→enum: missing ctor")
                let nm := ctorNameOf idx' entry'.key
                pure (pC nm [], Aiur.Generic.Expr.construct (enumName ind) (some []) nm [])) sa = .ok (as0, sb) →
              SourceSemantics.selectArm world [] hm w0
                (as0.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs0, b0)) →
              ∃ k idx' entry', k ∈ ks ∧ P.ctors[idx']? = some entry' ∧ entry'.key = k ∧
                w0 = .construct objQName (ctorNameOf idx' entry'.key) [] ∧
                b0 = qualifyExprF F (.construct (enumName ind) (some []) (ctorNameOf idx' entry'.key) []) := by
            intro l; induction l with
            | nil =>
              intro sa sb as0 bs0 b0 _ hm0 hs
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at hm0
              obtain ⟨rfl, _⟩ := hm0; cases hs
            | cons k kt ihl =>
              intro sa sb as0 bs0 b0 hsub hm0 hs
              rw [List.mapM_cons] at hm0
              obtain ⟨hd, sMid, hhd, hm0⟩ := tBind_step_inv_b hm0
              obtain ⟨asT, sT, hrest, hm0⟩ := tBind_step_inv_b hm0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
              obtain ⟨rfl, _⟩ := hm0
              cases hce : cx.ctorEntry? k with
              | none => simp [hce, hfL, throw, throwThe, MonadExceptOf.throw] at hhd
              | some ie =>
                rcases ie with ⟨idx', entry'⟩
                simp only [hce, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hhd
                obtain ⟨rfl, hsMid⟩ := hhd
                subst sMid
                have hqObj : qualifyName objName = objQName := rfl
                cases w0 with
                | field _ | tuple _ | ptr _ _ =>
                  simp only [List.map_cons, SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat,
                    qualifyTy, objTy, hqObj, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, bind, Except.bind, pure, Except.pure] at hs
                  exact ihl sa sT asT bs0 b0 (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest hs
                | construct en cn ps0 =>
                  simp only [List.map_cons, SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat,
                    qualifyTy, objTy, hqObj, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                    List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil,
                    bind, Except.bind, pure, Except.pure] at hs
                  by_cases hcond : (en != objQName || cn != ctorNameOf idx' entry'.key || 0 != ps0.length) = true
                  · simp only [hcond, ↓reduceIte] at hs
                    exact ihl sa sT asT bs0 b0 (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest hs
                  · have hcf0 : (en != objQName || cn != ctorNameOf idx' entry'.key || 0 != ps0.length) = false :=
                      Bool.eq_false_iff.mpr hcond
                    rw [hcf0] at hs
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs
                    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
                    obtain ⟨⟨rfl, rfl⟩, hlen0⟩ := hcf0
                    have hpsNil : ps0 = [] := List.eq_nil_of_length_eq_zero hlen0.symm
                    subst hpsNil
                    simp [matchListWith] at hs
                    obtain ⟨_, rfl⟩ := hs
                    obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
                    exact ⟨k, idx', entry', hsub k List.mem_cons_self, hget', hkey', rfl, rfl⟩
          have hmap' : ∀ (l : List (Lower.Pat × Lower.Expr)),
              List.map ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
                fun a => (qualifyPat a.1, qualifyExpr a.2)) l =
              List.map (fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) l := fun _ => rfl
          rw [List.map_map, hmap'] at hsel
          obtain ⟨k, idx', entry', hkMem, hget', hkey', rfl, rfl⟩ :=
            hselInv ks _ s2 arms bs body (fun _ hx => hx) hmap hsel
          obtain ⟨c, fs, rfl, hckey, hflen, hvrs⟩ := BVR_ctor_inv hnd hget' hvr
          cases hvrs
          have hqE : qualifyName (enumName ind) = enumQName ind := qualifyName_enumName ind
          simp only [qualifyExprF, qualifyExpr, hqE, Option.map_some,
            Aiur.Generic.Expr.map, List.map_nil] at evB
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
          cases hargs
          have har0 : entry'.arity = 0 := by simpa using hflen.symm
          have hkeyEq : entry'.key = c.key := hckey.symm
          refine ⟨.ctor c [], hvQ, ?_, ext1⟩
          rw [hkeyEq]
          exact .enumVal hE (by rw [← hkeyEq, hkey']; exact hkMem) hget' hkeyEq har0
      · -- .obj, .data d
        rename_i d
        by_cases hv : validData cx.P cx.cert d = true
        · simp only [hv, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Except.bind,
            Except.pure, hfM, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          have hdemDC : lp.demand.needDataCoerce = true := hdem.needDataCoerce rfl
          have hqD : qualifyName (objToDataFnName d) = qualified (objToDataFnName d) := TypedGadgets.qualifyName_objToDataFnName d
          simp only [callE, qualifyExprF, qualifyExpr, hqD, Option.map_some,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨d', w0, hm, _, evE, evCal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he w0 hm evCal.heap_extends evE
          have hvf : fast.validDataArr.getD d false = true := (fastRepEnvOk_validData hfok d).trans hv
          obtain ⟨hbD, ext2⟩ := (eval_bigDataCoerce_N fc lw ps hbc hwf hdemDC d').2 d w0 r hm h' v hvf hb
            (hTarget v hvQ) evCal
          exact ⟨v, hvQ, hbD, ext1.trans ext2⟩
        · have hvf : validData cx.P cx.cert d = false := Bool.eq_false_iff.mpr hv
          simp [hvf, hfL, throw, throwThe, MonadExceptOf.throw] at h0
    exact go fromR toR hco (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) hcf hct hNotObjW he hTarget

theorem eval_coerceE_base {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {fromR toR : Rep} {e : Lower.Expr} {st st' : TState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Fir.Val → Prop}
    (hco : TypedLower.coerceE { P, cert, feat := scanFeatures P, sched } fromR toR e st = .ok (res, st'))
    (hcf : isNatCoreRep fromR = true) (hct : isNatCoreRep toR = true)
    (hNotObjW : fromR = .obj → toR ≠ .w8 ∧ toR ≠ .w16)
    (hdem : DemandLe st'.demand lp.demand)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) hm (.base fromR) v w0 ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Q v → BCoerceTargetOk P cert (scanFeatures P) (.base toR) v) :
    ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) h' (.base toR) v r ∧ Heap.Extends h h' :=
  eval_coerceE_base_ext fc lw ps hbc hwf hco hcf hct hNotObjW hdem ev (fun w0 hm _ evE => he w0 hm evE) hTarget

/-- Full backward simulation of `BigNatLower.coerceBigE` for all `isBigCoreRep` pairs
(covering `.bigNat ↔ .base _`, `.obj ↔ .nat/.w8/.w16/.data`, and all base coercions),
providing `Heap.Extends hm h'` to the inner expression hypothesis `he`. -/
theorem eval_coerceBigE_ext {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {fromR toR : BigRep} {e : Lower.Expr} {st st' : BState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Fir.Val → Prop}
    (hco : coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fromR toR e st = .ok (res, st'))
    (hcf : isBigCoreRep fromR = true) (hct : isBigCoreRep toR = true)
    (hdem : DemandLe st'.base.demand lp.demand) (hfl : BFlagsLe st' ps.stFinal)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, Heap.Extends hm h' → EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) hm fromR v w0 ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Q v → BCoerceTargetOk P cert (scanFeatures P) toR v) :
    ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) h' toR v r ∧ Heap.Extends h h' := by
  let feat := scanFeatures P
  let fast := bigFast P cert
  let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
  have kp : KernelPrimContracts world := lw.kprim ps.planNe
  unfold coerceBigE at hco
  by_cases heq : (fromR == toR) = true
  · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl⟩ := hco
    have hfrEq : fromR = toR := beq_iff_eq.mp heq
    subst hfrEq
    exact he r h' (Heap.Extends.refl _) ev
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hco
    have hMarkObj2F : ∀ {fM : BLowerM Unit} {s0 s1 : BState},
        fM s0 = .ok ((), s1) →
        (∀ s, fM s = .ok ((), { s with
          needBigNat := true, needObjToField := true,
          base := { s.base with demand := { s.base.demand with needObj := true, needU64Bitwise := true } } })) →
        s1.needObjToField = true := fun hf hd => by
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
    cases fromR with
    | bigNat =>
      cases toR with
      | bigNat => simp at heq
      | base rb =>
        cases rb with
        | w32 | w64 => simp [isBigCoreRep, isNatCoreRep] at hct
        | irr | «enum» _ | data _ => exact False.elim (except_err_elim hco rfl)
        | nat b =>
          obtain ⟨_, s1, _, hco⟩ := bBind_step_inv hco
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
          obtain ⟨rfl, rfl⟩ := hco
          have hqK2F : qualifyName "KernelPrim::klimbs_to_field" = "KernelPrim::klimbs_to_field" := rfl
          simp only [callE, qualifyExprF, qualifyExpr, hqK2F, Option.map_some,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, vp, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he vp hm cal.heap_extends evE
          obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hb
          obtain ⟨ext2, hn, rfl⟩ := kp.klimbs_to_field n vp hm _ _ hp cal.toEvalFn
          exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound hn), ext1.trans ext2⟩
        | w8 =>
          obtain ⟨_, s1, _, hco⟩ := bBind_step_inv hco
          obtain ⟨_, s2, hm2, hco⟩ := bBind_step_inv hco
          obtain ⟨tmp, s3, htmp, hco⟩ := bBind_step_inv hco
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
          obtain ⟨rfl, rfl⟩ := hco
          have hneed56 : lp.demand.needCheckU56 = true := by
            have hst2 : ∀ (fM : (Demand → Demand) → BLowerM Unit) (u : Demand → Demand),
                fM u s1 = .ok ((), s2) →
                (∀ u' s, fM u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
                s2.base.demand = u s1.base.demand := fun _ _ hf hd => by
              rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
            have hs2 := hst2 _ _ hm2 (fun _ _ => rfl)
            obtain ⟨_, rfl⟩ := bFreshLocal_poly htmp (fun _ => rfl)
            exact hdem.needCheckU56 (by simp [hs2])
          have hqK2F : qualifyName "KernelPrim::klimbs_to_field" = "KernelPrim::klimbs_to_field" := rfl
          have hqU8 : qualifyName "check_u8" = qualified "check_u8" := rfl
          simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, hqK2F, hqU8,
            Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, evK2F, evBody⟩ := evalExprN_let_bind_inv ev
          obtain ⟨_, vp, hm0, _, evE, calK⟩ := evalExprN_call1_inv evK2F
          obtain ⟨v, hvQ, hb, ext1⟩ := he vp hm0 (calK.heap_extends.trans evBody.heap_extends) evE
          obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hb
          obtain ⟨ext2, hn, rfl⟩ := kp.klimbs_to_field n vp hm0 _ _ hp calK.toEvalFn
          obtain ⟨_, hm2, evChk, evRet⟩ := evalExprN_let_wildcard_inv evBody
          obtain ⟨_, v1, hm1, _, ev1, calU8⟩ := evalExprN_call1_inv evChk
          obtain ⟨hl1, rfl⟩ := evalExprN_var_inv ev1
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
          obtain ⟨_, rfl⟩ := hl1
          have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneed56])
          obtain ⟨_, rfl, b, hb8, hbEq⟩ :=
            eval_check_u8 (lw.byteCheck hneNone) (ps.hasCheckU8 lw (Or.inl hneed56)) calU8.toEvalFn
          have hnb : n = b := fc.natCast_inj56 hn (by unfold natLimit; omega) (Value.field.inj hbEq)
          subst hnb
          obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
          obtain ⟨_, rfl⟩ := hl2
          exact ⟨.lit (.nat n), hvQ, .w8 (by omega), ext1.trans ext2⟩
        | w16 =>
          obtain ⟨_, s1, _, hco⟩ := bBind_step_inv hco
          obtain ⟨_, s2, hm2, hco⟩ := bBind_step_inv hco
          obtain ⟨tmp, s3, htmp, hco⟩ := bBind_step_inv hco
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
          obtain ⟨rfl, rfl⟩ := hco
          have hneed16 : lp.demand.needCheckU16 = true := by
            have hst2 : ∀ (fM : (Demand → Demand) → BLowerM Unit) (u : Demand → Demand),
                fM u s1 = .ok ((), s2) →
                (∀ u' s, fM u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
                s2.base.demand = u s1.base.demand := fun _ _ hf hd => by
              rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
            have hs2 := hst2 _ _ hm2 (fun _ _ => rfl)
            obtain ⟨_, rfl⟩ := bFreshLocal_poly htmp (fun _ => rfl)
            exact hdem.needCheckU16 (by simp [hs2])
          have hqK2F : qualifyName "KernelPrim::klimbs_to_field" = "KernelPrim::klimbs_to_field" := rfl
          have hqU16 : qualifyName "check_u16" = qualified "check_u16" := rfl
          simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, hqK2F, hqU16,
            Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, evK2F, evBody⟩ := evalExprN_let_bind_inv ev
          obtain ⟨_, vp, hm0, _, evE, calK⟩ := evalExprN_call1_inv evK2F
          obtain ⟨v, hvQ, hb, ext1⟩ := he vp hm0 (calK.heap_extends.trans evBody.heap_extends) evE
          obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hb
          obtain ⟨ext2, hn, rfl⟩ := kp.klimbs_to_field n vp hm0 _ _ hp calK.toEvalFn
          obtain ⟨_, hm2, evChk, evRet⟩ := evalExprN_let_wildcard_inv evBody
          obtain ⟨_, v1, hm1, _, ev1, calU16⟩ := evalExprN_call1_inv evChk
          obtain ⟨hl1, rfl⟩ := evalExprN_var_inv ev1
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
          obtain ⟨_, rfl⟩ := hl1
          have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneed16])
          obtain ⟨_, rfl, b, hb16, hbEq⟩ :=
            eval_check_u16 (lw.byteCheck hneNone) (ps.hasCheckU16 lw hneed16) calU16.toEvalFn
          have hnb : n = b := fc.natCast_inj56 hn (by unfold natLimit; omega) (Value.field.inj hbEq)
          subst hnb
          obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
          obtain ⟨_, rfl⟩ := hl2
          exact ⟨.lit (.nat n), hvQ, .w16 (by omega), ext1.trans ext2⟩
        | obj =>
          obtain ⟨_, s1, hm1, hco⟩ := bBind_step_inv hco
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
          obtain ⟨rfl, rfl⟩ := hco
          have hneedK2O : ps.stFinal.needKlimbsToObj = true := hfl.needKlimbsToObj (hMarkK2Obj hm1 (fun _ => rfl))
          have hqK2O : qualifyName "klimbs_to_obj" = qualified "klimbs_to_obj" := rfl
          simp only [callE, qualifyExprF, qualifyExpr, hqK2O, Option.map_some,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, vp, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he vp hm cal.heap_extends evE
          obtain ⟨n, rfl, hp⟩ := BTVR_bigNat_inv hb
          obtain ⟨rfl, hbvr⟩ := eval_klimbsToObj kp
            (ps.hasKlimbsSingleToObj lw (Or.inl hneedK2O))
            (ps.hasKlimbsToObj lw (Or.inl hneedK2O)) hp cal.toEvalFn
          exact ⟨.lit (.nat n), hvQ, .obj hbvr, ext1⟩
    | base r1 =>
      cases toR with
      | bigNat =>
        cases r1 with
        | w32 | w64 => simp [isBigCoreRep, isNatCoreRep] at hcf
        | irr | «enum» _ | data _ => exact False.elim (except_err_elim hco rfl)
        | nat _ | w8 | w16 =>
          obtain ⟨_, s1, _, hco⟩ := bBind_step_inv hco
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
          obtain ⟨rfl, rfl⟩ := hco
          have hqF2K : qualifyName "KernelPrim::klimbs_of_field" = "KernelPrim::klimbs_of_field" := rfl
          simp only [callE, qualifyExprF, qualifyExpr, hqF2K, Option.map_some,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, vf, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he vf hm cal.heap_extends evE
          obtain ⟨n, _, hn, rfl, rfl⟩ := hb.fieldNat_inv rfl
          obtain ⟨ext2, n', hn', hfeq, hlimbs⟩ := kp.klimbs_of_field _ _ _ _ cal.toEvalFn
          have hnn : n = n' := fc.natCast_inj56 hn hn' (Value.field.inj hfeq)
          subst hnn
          exact ⟨.lit (.nat n), hvQ, .bigNat hlimbs.toRepLimbs, ext1.trans ext2⟩
        | obj =>
          obtain ⟨_, s1, hm1, hco⟩ := bBind_step_inv hco
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
          obtain ⟨rfl, rfl⟩ := hco
          have hneedO2K : ps.stFinal.needObjToKlimbs = true := hfl.needObjToKlimbs (hMarkObj2K hm1 (fun _ => rfl))
          have hqO2K : qualifyName "obj_to_klimbs" = qualified "obj_to_klimbs" := rfl
          simp only [callE, qualifyExprF, qualifyExpr, hqO2K, Option.map_some,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, vo, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
          obtain ⟨v, hvQ, hb, ext1⟩ := he vo hm cal.heap_extends evE
          obtain ⟨n, rfl, ext2, hlimbs⟩ := eval_objToKlimbs fc kp
            (ps.hasObjToKlimbs lw (Or.inl hneedO2K)) (BTVR_obj_inv hb) cal.toEvalFn
          exact ⟨.lit (.nat n), hvQ, .bigNat hlimbs, ext1.trans ext2⟩
      | base r2 =>
        have hcfB : isNatCoreRep r1 = true := hcf
        have hctB : isNatCoreRep r2 = true := hct
        cases r1 with
        | w32 | w64 => simp [isNatCoreRep] at hcfB
        | irr | nat _ | w8 | w16 | «enum» _ =>
          cases r2 with
          | w32 | w64 => simp [isNatCoreRep] at hctB
          | irr | nat _ | w8 | w16 | «enum» _ | data _ | obj =>
            dsimp only at hco
            obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hco (fun _ _ => rfl)
            exact eval_coerceE_base_ext fc lw ps hbc hwf hm hcfB hctB (fun h0 => by cases h0) hdem ev he hTarget
        | data d =>
          cases r2 with
          | obj =>
            by_cases hv : (bigFast P cert).validDataArr.getD d false = true
            · simp only [hv, ↓reduceIte] at hco
              obtain ⟨_, s1, hm1, hco⟩ := bBind_step_inv hco
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
              obtain ⟨rfl, rfl⟩ := hco
              have hdemDC : lp.demand.needDataCoerce = true := by
                have hst1 : ∀ (fM : (Demand → Demand) → BLowerM Unit) (u : Demand → Demand),
                    fM u st = .ok ((), s1) →
                    (∀ u' s, fM u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
                    s1.base.demand = u st.base.demand := fun _ _ hf hd => by
                  rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
                have hs1 := hst1 _ _ hm1 (fun _ _ => rfl)
                exact hdem.needDataCoerce (by simp [hs1])
              have hqD : qualifyName (dataToObjFnName d) = qualified (dataToObjFnName d) := TypedGadgets.qualifyName_dataToObjFnName d
              simp only [callE, qualifyExprF, qualifyExpr, hqD, Option.map_some,
                Aiur.Generic.Expr.map, List.map] at ev
              obtain ⟨d', w0, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
              obtain ⟨v, hvQ, hb, ext1⟩ := he w0 hm cal.heap_extends evE
              obtain ⟨hbObj, ext2⟩ := (eval_bigDataCoerce_N fc lw ps hbc hwf hdemDC d').1 d w0 r hm h' v hv hb cal
              exact ⟨v, hvQ, hbObj, ext1.trans ext2⟩
            · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hco
              exact False.elim (except_err_elim hco rfl)
          | w32 | w64 => simp [isNatCoreRep] at hctB
          | irr | nat _ | w8 | w16 | «enum» _ | data _ =>
            dsimp only at hco
            obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hco (fun _ _ => rfl)
            exact eval_coerceE_base_ext fc lw ps hbc hwf hm hcfB hctB (fun h0 => by cases h0) hdem ev he hTarget
        | obj =>
          cases r2 with
          | w32 | w64 => simp [isNatCoreRep] at hctB
          | irr | «enum» _ | obj =>
            dsimp only at hco
            obtain ⟨b', hm, rfl⟩ := liftBase_ok_inv hco (fun _ _ => rfl)
            exact eval_coerceE_base_ext fc lw ps hbc hwf hm hcfB hctB (fun _ => ⟨by simp, by simp⟩) hdem ev he hTarget
          | nat b =>
            obtain ⟨_, s1, hm1, hco⟩ := bBind_step_inv hco
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            have hneedO2F : ps.stFinal.needObjToField = true := hfl.needObjToField (hMarkObj2F hm1 (fun _ => rfl))
            have hqO2F : qualifyName "obj_to_field" = qualified "obj_to_field" := rfl
            simp only [callE, qualifyExprF, qualifyExpr, hqO2F, Option.map_some,
              Aiur.Generic.Expr.map, List.map] at ev
            obtain ⟨_, vo, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
            obtain ⟨v, hvQ, hb, ext1⟩ := he vo hm cal.heap_extends evE
            obtain ⟨n, rfl, hn, rfl, ext2⟩ := eval_objToField kp
              (ps.hasObjToField lw (Or.inl hneedO2F)) (BTVR_obj_inv hb) cal.toEvalFn
            exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound hn), ext1.trans ext2⟩
          | w8 =>
            obtain ⟨_, s1, hm1, hco⟩ := bBind_step_inv hco
            obtain ⟨_, s2, hm2, hco⟩ := bBind_step_inv hco
            obtain ⟨tmp, s3, htmp, hco⟩ := bBind_step_inv hco
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            have hst2 : ∀ (fM : (Demand → Demand) → BLowerM Unit) (u : Demand → Demand),
                fM u s1 = .ok ((), s2) →
                (∀ u' s, fM u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
                s2 = { s1 with base := { s1.base with demand := u s1.base.demand } } := fun _ _ hf hd => by
              rw [hd] at hf; exact (Prod.mk.inj (Except.ok.inj hf)).2.symm
            have hs2Eq := hst2 _ _ hm2 (fun _ _ => rfl)
            obtain ⟨_, rfl⟩ := bFreshLocal_poly htmp (fun _ => rfl)
            have hneedO2F : ps.stFinal.needObjToField = true := by
              apply hfl.needObjToField
              simpa [hs2Eq] using hMarkObj2F hm1 (fun _ => rfl)
            have hneed56 : lp.demand.needCheckU56 = true :=
              hdem.needCheckU56 (by simp [hs2Eq])
            have hqO2F : qualifyName "obj_to_field" = qualified "obj_to_field" := rfl
            have hqU8 : qualifyName "check_u8" = qualified "check_u8" := rfl
            simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, hqO2F, hqU8,
              Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, evO2F, evBody⟩ := evalExprN_let_bind_inv ev
            obtain ⟨_, vo, hm0, _, evE, calO⟩ := evalExprN_call1_inv evO2F
            obtain ⟨v, hvQ, hb, ext1⟩ := he vo hm0 (calO.heap_extends.trans evBody.heap_extends) evE
            obtain ⟨n, rfl, hn, rfl, ext2⟩ := eval_objToField kp
              (ps.hasObjToField lw (Or.inl hneedO2F)) (BTVR_obj_inv hb) calO.toEvalFn
            obtain ⟨_, hm2, evChk, evRet⟩ := evalExprN_let_wildcard_inv evBody
            obtain ⟨_, v1, hm1, _, ev1, calU8⟩ := evalExprN_call1_inv evChk
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv ev1
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
            obtain ⟨_, rfl⟩ := hl1
            have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneed56])
            obtain ⟨_, rfl, b, hb8, hbEq⟩ :=
              eval_check_u8 (lw.byteCheck hneNone) (ps.hasCheckU8 lw (Or.inl hneed56)) calU8.toEvalFn
            have hnb : n = b := fc.natCast_inj56 hn (by unfold natLimit; omega) (Value.field.inj hbEq)
            subst hnb
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            exact ⟨.lit (.nat n), hvQ, .w8 (by omega), ext1.trans ext2⟩
          | w16 =>
            obtain ⟨_, s1, hm1, hco⟩ := bBind_step_inv hco
            obtain ⟨_, s2, hm2, hco⟩ := bBind_step_inv hco
            obtain ⟨tmp, s3, htmp, hco⟩ := bBind_step_inv hco
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
            obtain ⟨rfl, rfl⟩ := hco
            have hst2 : ∀ (fM : (Demand → Demand) → BLowerM Unit) (u : Demand → Demand),
                fM u s1 = .ok ((), s2) →
                (∀ u' s, fM u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
                s2 = { s1 with base := { s1.base with demand := u s1.base.demand } } := fun _ _ hf hd => by
              rw [hd] at hf; exact (Prod.mk.inj (Except.ok.inj hf)).2.symm
            have hs2Eq := hst2 _ _ hm2 (fun _ _ => rfl)
            obtain ⟨_, rfl⟩ := bFreshLocal_poly htmp (fun _ => rfl)
            have hneedO2F : ps.stFinal.needObjToField = true := by
              apply hfl.needObjToField
              simpa [hs2Eq] using hMarkObj2F hm1 (fun _ => rfl)
            have hneed16 : lp.demand.needCheckU16 = true :=
              hdem.needCheckU16 (by simp [hs2Eq])
            have hqO2F : qualifyName "obj_to_field" = qualified "obj_to_field" := rfl
            have hqU16 : qualifyName "check_u16" = qualified "check_u16" := rfl
            simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, hqO2F, hqU16,
              Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, evO2F, evBody⟩ := evalExprN_let_bind_inv ev
            obtain ⟨_, vo, hm0, _, evE, calO⟩ := evalExprN_call1_inv evO2F
            obtain ⟨v, hvQ, hb, ext1⟩ := he vo hm0 (calO.heap_extends.trans evBody.heap_extends) evE
            obtain ⟨n, rfl, hn, rfl, ext2⟩ := eval_objToField kp
              (ps.hasObjToField lw (Or.inl hneedO2F)) (BTVR_obj_inv hb) calO.toEvalFn
            obtain ⟨_, hm2, evChk, evRet⟩ := evalExprN_let_wildcard_inv evBody
            obtain ⟨_, v1, hm1, _, ev1, calU16⟩ := evalExprN_call1_inv evChk
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv ev1
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
            obtain ⟨_, rfl⟩ := hl1
            have hneNone := ps.tier_ne_none_of_usesRangeCheck (by simp [hneed16])
            obtain ⟨_, rfl, b, hb16, hbEq⟩ :=
              eval_check_u16 (lw.byteCheck hneNone) (ps.hasCheckU16 lw hneed16) calU16.toEvalFn
            have hnb : n = b := fc.natCast_inj56 hn (by unfold natLimit; omega) (Value.field.inj hbEq)
            subst hnb
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            exact ⟨.lit (.nat n), hvQ, .w16 (by omega), ext1.trans ext2⟩
          | data d =>
            by_cases hv : (bigFast P cert).validDataArr.getD d false = true
            · simp only [hv, ↓reduceIte] at hco
              obtain ⟨_, s1, hm1, hco⟩ := bBind_step_inv hco
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
              obtain ⟨rfl, rfl⟩ := hco
              have hdemDC : lp.demand.needDataCoerce = true := by
                have hst1 : ∀ (fM : (Demand → Demand) → BLowerM Unit) (u : Demand → Demand),
                    fM u st = .ok ((), s1) →
                    (∀ u' s, fM u' s = .ok ((), { s with base := { s.base with demand := u' s.base.demand } })) →
                    s1.base.demand = u st.base.demand := fun _ _ hf hd => by
                  rw [hd] at hf; obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hf); rfl
                have hs1 := hst1 _ _ hm1 (fun _ _ => rfl)
                exact hdem.needDataCoerce (by simp [hs1])
              have hqD : qualifyName (objToDataFnName d) = qualified (objToDataFnName d) := TypedGadgets.qualifyName_objToDataFnName d
              simp only [callE, qualifyExprF, qualifyExpr, hqD, Option.map_some,
                Aiur.Generic.Expr.map, List.map] at ev
              obtain ⟨d', w0, hm, _, evE, cal⟩ := evalExprN_call1_inv ev
              obtain ⟨v, hvQ, hb, ext1⟩ := he w0 hm cal.heap_extends evE
              obtain ⟨hbD, ext2⟩ := (eval_bigDataCoerce_N fc lw ps hbc hwf hdemDC d').2 d w0 r hm h' v hv hb
                (hTarget v hvQ) cal
              exact ⟨v, hvQ, hbD, ext1.trans ext2⟩
            · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hco
              exact False.elim (except_err_elim hco rfl)

/-- Full backward simulation of `BigNatLower.coerceBigE` for all `isBigCoreRep` pairs
(covering `.bigNat ↔ .base _`, `.obj ↔ .nat/.w8/.w16/.data`, and all base coercions). -/
theorem eval_coerceBigE {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {fromR toR : BigRep} {e : Lower.Expr} {st st' : BState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Fir.Val → Prop}
    (hco : coerceBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      fromR toR e st = .ok (res, st'))
    (hcf : isBigCoreRep fromR = true) (hct : isBigCoreRep toR = true)
    (hdem : DemandLe st'.base.demand lp.demand) (hfl : BFlagsLe st' ps.stFinal)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) hm fromR v w0 ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Q v → BCoerceTargetOk P cert (scanFeatures P) toR v) :
    ∃ v, Q v ∧ BTVR P cert plan (bigFast P cert) h' toR v r ∧ Heap.Extends h h' :=
  eval_coerceBigE_ext fc lw ps hbc hwf hco hcf hct hdem hfl ev (fun w0 hm _ evE => he w0 hm evE) hTarget

/-- Backward simulation of `BigNatLower.tArgBigRaw`. -/
theorem eval_tArgBigRaw {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {world : World F}
    (fc : FieldCompatible64 F) (kp : KernelPrimContracts world)
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {st st' : BState} {e : Lower.Expr} {r : BigRep}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (ha : tArgBigRaw vm a st = .ok ((e, r), st'))
    (henv : BEnvRel P cert plan fast h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ v, a.eval ρ = some v ∧ BTVR P cert plan fast h' r v w ∧ Heap.Extends h h' := by
  cases a with
  | var x =>
    unfold tArgBigRaw at ha
    cases hl : vm.lookup x with
    | none => simp only [hl] at ha; exact False.elim (except_err_elim ha rfl)
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨hloc, rfl⟩ := evalExprN_var_inv ev
      obtain ⟨v, hρ, hb⟩ := henv.rel x nx rx w hl hloc
      exact ⟨v, hρ, hb, Heap.Extends.refl _⟩
  | lit l =>
    cases l with
    | nat n =>
      unfold tArgBigRaw at ha
      by_cases hn : n < natLimit
      · simp only [hn, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
        exact ⟨.lit (.nat n), rfl, .nat (Nat.lt_min.mpr ⟨Nat.lt_succ_self _, hn⟩), Heap.Extends.refl _⟩
      · simp only [hn, ↓reduceIte] at ha
        obtain ⟨_, s1, _, ha⟩ := bBind_step_inv ha
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
        obtain ⟨ext, hlimbs⟩ := evalExprN_bigNatLit_sound fc.toFieldCompatible kp n ev
        exact ⟨.lit (.nat n), rfl, .bigNat hlimbs.toRepLimbs, ext⟩
    | str s =>
      unfold tArgBigRaw at ha
      obtain ⟨_, s1, _, ha⟩ := bBind_step_inv ha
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
    unfold tArgBigRaw at ha
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv ev
    exact ⟨.erased, rfl, .irr, Heap.Extends.refl _⟩

/-- Backward simulation of `BigNatLower.tArgBigE`. -/
theorem eval_tArgBigE {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {vm : BVarMap} {a : Arg} {target : BigRep}
    {st st' : BState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (ha : tArgBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
      vm a target st = .ok (e, st'))
    (hvmCore : ∀ p ∈ vm, isBigCoreRep p.2.2 = true)
    (htCore : isBigCoreRep target = true)
    (hdem : DemandLe st'.base.demand lp.demand) (hfl : BFlagsLe st' ps.stFinal)
    (henv : BEnvRel P cert plan (bigFast P cert) h vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hTarget : ∀ v, a.eval ρ = some v → BCoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, a.eval ρ = some v ∧ BTVR P cert plan (bigFast P cert) h' target v w ∧ Heap.Extends h h' := by
  have kp : KernelPrimContracts world := lw.kprim ps.planNe
  unfold tArgBigE at ha
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      cases target with
      | bigNat =>
        obtain ⟨_, s1, _, ha⟩ := bBind_step_inv ha
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨ext, hlimbs⟩ := evalExprN_bigNatLit_sound fc.toFieldCompatible kp n ev
        exact ⟨.lit (.nat n), rfl, .bigNat hlimbs.toRepLimbs, ext⟩
      | base tr =>
        cases tr with
        | w64 => simp [isBigCoreRep, isNatCoreRep] at htCore
        | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj =>
          obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := bBind_step_inv ha
          have hraCore : isBigCoreRep ra = true := (tArgBigRaw_spec hraw).2.2 hvmCore
          exact eval_coerceBigE fc lw ps hbc hwf hco hraCore htCore hdem hfl ev
            (fun w0 hm ev0 => eval_tArgBigRaw fc kp hraw henv ev0) hTarget
    | str _ =>
      obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := bBind_step_inv ha
      have hraCore : isBigCoreRep ra = true := (tArgBigRaw_spec hraw).2.2 hvmCore
      exact eval_coerceBigE fc lw ps hbc hwf hco hraCore htCore hdem hfl ev
        (fun w0 hm ev0 => eval_tArgBigRaw fc kp hraw henv ev0) hTarget
  | var _ | erased =>
    obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := bBind_step_inv ha
    have hraCore : isBigCoreRep ra = true := (tArgBigRaw_spec hraw).2.2 hvmCore
    exact eval_coerceBigE fc lw ps hbc hwf hco hraCore htCore hdem hfl ev
      (fun w0 hm ev0 => eval_tArgBigRaw fc kp hraw henv ev0) hTarget

/-- Backward evaluation of a sequence `(as.zip rs).mapM tArgBigE`. -/
theorem eval_tArgBigEs {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hbc : bigCoreProgram P cert plan = true) (hwf : cert.WF)
    {dDepth : Nat} {fsh : FunShapes} {vm : BVarMap} {ρ : Env} {locals : Environment F Nat}
    (hvmCore : ∀ p ∈ vm, isBigCoreRep p.2.2 = true)
    (hEnvOk : Fir.Shape.EnvOk cert dummyEnc fsh ρ) :
    ∀ {as : List Arg} {σs : List Shape} {rs : List BigRep} {st st' : BState}
      {argEs : List Lower.Expr} {h h' : Heap F} {ws : List (SourceValue F)},
      Fir.Shape.ArgsOk fsh as σs →
      rs.length = σs.length →
      (∀ r ∈ rs, isBigCoreRep r = true) →
      (∀ (i : Nat) σ r, σs[i]? = some σ → rs[i]? = some r →
        ∀ v, Fir.Shape.ValOk cert dummyEnc σ v → BCoerceTargetOk P cert (scanFeatures P) r v) →
      ((as.zip rs).mapM (m := BLowerM) fun (a, pr) =>
        tArgBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
          vm a pr) st = .ok (argEs, st') →
      DemandLe st'.base.demand lp.demand →
      BFlagsLe st' ps.stFinal →
      BEnvRel P cert plan (bigFast P cert) h vm ρ locals →
      EvalArgsN world dDepth [] locals (argEs.map (qualifyExprF F)) h ws h' →
      ∃ vs, Fir.evalArgs ρ as = some vs ∧
        Fir.Shape.ValsOk cert dummyEnc σs vs ∧
        BTVRs P cert plan (bigFast P cert) h' rs vs ws ∧
        Heap.Extends h h' := by
  intro as; induction as with
  | nil =>
    intro σs rs st st' argEs h h' ws hargs hlen _ _ hmap _ _ _ ev
    cases hargs
    cases rs with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.zip_nil_left, List.mapM, List.mapM.loop, pure, StateT.pure,
        Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      cases ev
      exact ⟨[], rfl, .nil, .nil, Heap.Extends.refl _⟩
  | cons a at_ ih =>
    intro σs rs st st' argEs h h' ws hargs hlen hcore htok hmap hdem hfl henv ev
    cases hargs with
    | cons ha htl =>
      rename_i σ σt
      cases rs with
      | nil => simp at hlen
      | cons r rt =>
        simp only [List.zip_cons_cons, List.mapM_cons] at hmap
        obtain ⟨e1, s1, h1, hmap⟩ := bBind_step_inv hmap
        obtain ⟨et, s2, h2, hmap⟩ := bBind_step_inv hmap
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
        obtain ⟨rfl, rfl⟩ := hmap
        have hstepLe : ∀ p ∈ at_.zip rt, ∀ s0 e0 s1',
            tArgBigE { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
              vm p.1 p.2 s0 = .ok (e0, s1') → BStateLe s0 s1' :=
          fun _ _ _ _ _ hm => (tArgBigE_spec hm).1
        obtain ⟨hle2, _, _⟩ := mem_mapM_stateT_B hstepLe h2
        simp only [List.map_cons] at ev
        cases ev with
        | cons ev1 evRest =>
          rename_i w1 hm1 wt
          obtain ⟨v1, hv1, hb1, ext1⟩ :=
            eval_tArgBigE fc lw ps hbc hwf h1 hvmCore (hcore r List.mem_cons_self)
              (hle2.base.demand.trans hdem) (hle2.flags.trans hfl) henv ev1
              (fun v hv => htok 0 σ r rfl rfl v (Fir.Proof.Shape.argSound hEnvOk ha hv))
          have hvok1 := Fir.Proof.Shape.argSound hEnvOk ha hv1
          obtain ⟨vst, hvst, hvokRest, hbtvrsRest, ext2⟩ :=
            ih htl (by simpa using hlen) (fun r' hr' => hcore r' (List.mem_cons_of_mem _ hr'))
              (fun i σ' r' hσ hr => htok (i + 1) σ' r' (by simpa using hσ) (by simpa using hr))
              h2 hdem hfl (henv.extend ext1) evRest
          refine ⟨v1 :: vst, ?_, .cons hvok1 hvokRest, .cons (hb1.extend ext2) hbtvrsRest, ext1.trans ext2⟩
          rw [Fir.evalArgs_cons, hv1, hvst]; rfl

/-- Backward simulation of `BigNatLower.wrapBigBool` (and polymorphically `TypedLower.wrapBool`)
on `BTVR` for `.base (.enum ind)` and `.base .obj`. -/
theorem eval_wrapBigBool_poly {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F}
    (hkeys : (P.ctors.map (·.key)).Nodup)
    {dDepth : Nat} {locals : Environment F Nat} {condExpr res : Lower.Expr}
    {target : BigRep} {st st' : BState} {h h' : Heap F} {r : SourceValue F} {b : Bool}
    {fL : {α : Type} → Except String α → BLowerM α}
    {fM : (Demand → Demand) → BLowerM Unit}
    (hw : (let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast }
           match target with
           | .base (.enum ind) =>
             match cx.base.boolEnum? with
             | some (bind_, tt, ff) =>
               if bind_ == ind then
                 pure (matchE condExpr
                   [(.literal 0, .construct (enumName ind) (some []) ff []),
                    (.wildcard, .construct (enumName ind) (some []) tt [])])
               else fL (throw "wrapBigBool: enum mismatch")
             | none => fL (throw "wrapBigBool: Bool enum missing")
           | .base .obj => do
             fM fun d => { d with needObj := true }
             let some (tt, ff) := (Lower.Cx.mk cx.base.P).boolNames
               | fL (throw "wrapBigBool: Bool pins missing")
             pure (matchE condExpr [(.literal 0, mk ff []), (.wildcard, mk tt [])])
           | _ => fL (throw s!"wrapBigBool: unexpected target rep {reprStr target}")) st = .ok (res, st'))
    (hfL : ∀ {α} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error err => .error err)
    (hfM : ∀ u s, fM u s = .ok ((), { s with base := { s.base with demand := u s.base.demand } }))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hcond : ∀ v hm, EvalExprN world dDepth [] locals (qualifyExprF F condExpr) h v hm →
      v = .field (if b then (1 : F) else 0) ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Fir.boolVal P b = some v → BCoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, Fir.boolVal P b = some v ∧ BTVR P cert plan fast h' target v r ∧ Heap.Extends h h' := by
  set cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast }
  cases target with
  | bigNat => simp [hfL, throw, throwThe, MonadExceptOf.throw] at hw
  | base tr =>
    cases tr with
    | «enum» ind =>
      cases hbe : cx.base.boolEnum? with
      | none => simp [hbe, hfL, throw, throwThe, MonadExceptOf.throw] at hw
      | some p =>
        rcases p with ⟨bind_, ttNm, ffNm⟩
        simp only [hbe] at hw
        by_cases hbi : (bind_ == ind) = true
        · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          have hbiEq : bind_ = ind := beq_iff_eq.mp hbi
          subst bind_
          obtain ⟨tt, ff, it, et, if_, ef, htt, hff, hct, hcf, hetAr, hefAr, rfl, rfl⟩ :=
            boolEnum?_sound_b hbe
          dsimp only [cx] at htt hff
          obtain ⟨vc, hm, evC, hbr⟩ := evalExprN_match_lit_wild_inv ev
          obtain ⟨rfl, ext1⟩ := hcond vc hm evC
          have hqE : qualifyName (enumName ind) = enumQName ind := qualifyName_enumName ind
          cases b with
          | false =>
            rcases hbr with ⟨_, evF⟩ | ⟨hne, _⟩
            · simp only [qualifyExprF, qualifyExpr, hqE, Option.map_some,
                Aiur.Generic.Expr.map, List.map_nil] at evF
              obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evF
              cases hargs
              obtain ⟨cf, hcfInfo, hcfKey, _⟩ := ctorInfo?_of_ctorEntry?_b hkeys hcf
              have hbv : Fir.boolVal P false = some (.ctor cf []) := by
                simp [Fir.boolVal, hff, hcfInfo]
              obtain ⟨ks, c', hE, hmem, hcEq⟩ := (hTarget _ hbv).enum_inv
              cases hcEq
              obtain ⟨hgetF, hkeyF⟩ := ctorEntry?_sound hcf
              refine ⟨.ctor cf [], hbv, ?_, ext1⟩
              rw [hkeyF, ← hcfKey]
              exact .enumVal hE hmem hgetF (hkeyF.trans hcfKey.symm) hefAr
            · exact False.elim (hne (by simp))
          | true =>
            rcases hbr with ⟨heq, _⟩ | ⟨_, evT⟩
            · exact False.elim ((one_ne_zero (α := F)) (by simpa using Value.field.inj heq))
            · simp only [qualifyExprF, qualifyExpr, hqE, Option.map_some,
                Aiur.Generic.Expr.map, List.map_nil] at evT
              obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evT
              cases hargs
              obtain ⟨ct, hctInfo, hctKey, _⟩ := ctorInfo?_of_ctorEntry?_b hkeys hct
              have hbv : Fir.boolVal P true = some (.ctor ct []) := by
                simp [Fir.boolVal, htt, hctInfo]
              obtain ⟨ks, c', hE, hmem, hcEq⟩ := (hTarget _ hbv).enum_inv
              cases hcEq
              obtain ⟨hgetT, hkeyT⟩ := ctorEntry?_sound hct
              refine ⟨.ctor ct [], hbv, ?_, ext1⟩
              rw [hkeyT, ← hctKey]
              exact .enumVal hE hmem hgetT (hkeyT.trans hctKey.symm) hetAr
        · simp [hbi, hfL, throw, throwThe, MonadExceptOf.throw] at hw
    | obj =>
      simp only [bind, StateT.bind, Except.bind, hfM] at hw
      cases hbn : (Lower.Cx.mk cx.base.P).boolNames with
      | none => simp [hbn, hfL, throw, throwThe, MonadExceptOf.throw] at hw
      | some p =>
        rcases p with ⟨ttNm, ffNm⟩
        simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        obtain ⟨tt, ff, it, et, if_, ef, htt, hff, hct, hcf, hetAr, hefAr, rfl, rfl⟩ :=
          boolNames_sound_b hbn
        dsimp only [cx] at htt hff
        obtain ⟨vc, hm, evC, hbr⟩ := evalExprN_match_lit_wild_inv ev
        obtain ⟨rfl, ext1⟩ := hcond vc hm evC
        have hqObj : qualifyName objName = objQName := rfl
        cases b with
        | false =>
          rcases hbr with ⟨_, evF⟩ | ⟨hne, _⟩
          · simp only [mk, qualifyExprF, qualifyExpr, hqObj, Option.map_some,
              Aiur.Generic.Expr.map, List.map_nil] at evF
            obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evF
            cases hargs
            obtain ⟨cf, hcfInfo, hcfKey, _⟩ := ctorInfo?_of_ctorEntry?_b hkeys hcf
            have hbv : Fir.boolVal P false = some (.ctor cf []) := by
              simp [Fir.boolVal, hff, hcfInfo]
            obtain ⟨hgetF, hkeyF⟩ := ctorEntry?_sound hcf
            refine ⟨.ctor cf [], hbv, .obj ?_, ext1⟩
            rw [hkeyF, ← hcfKey]
            exact .ctor hgetF (hkeyF.trans hcfKey.symm) (by simp [hefAr]) .nil
          · exact False.elim (hne (by simp))
        | true =>
          rcases hbr with ⟨heq, _⟩ | ⟨_, evT⟩
          · exact False.elim ((one_ne_zero (α := F)) (by simpa using Value.field.inj heq))
          · simp only [mk, qualifyExprF, qualifyExpr, hqObj, Option.map_some,
              Aiur.Generic.Expr.map, List.map_nil] at evT
            obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evT
            cases hargs
            obtain ⟨ct, hctInfo, hctKey, _⟩ := ctorInfo?_of_ctorEntry?_b hkeys hct
            have hbv : Fir.boolVal P true = some (.ctor ct []) := by
              simp [Fir.boolVal, htt, hctInfo]
            obtain ⟨hgetT, hkeyT⟩ := ctorEntry?_sound hct
            refine ⟨.ctor ct [], hbv, .obj ?_, ext1⟩
            rw [hkeyT, ← hctKey]
            exact .ctor hgetT (hkeyT.trans hctKey.symm) (by simp [hetAr]) .nil
    | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
      simp [hfL, throw, throwThe, MonadExceptOf.throw] at hw

theorem eval_wrapBool_base {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {plan : BigNatPlan} {fast : FastRepEnv} {world : World F}
    (hkeys : (P.ctors.map (·.key)).Nodup)
    {dDepth : Nat} {locals : Environment F Nat} {condExpr res : Lower.Expr}
    {target : Rep} {st st' : TState} {h h' : Heap F} {r : SourceValue F} {b : Bool}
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
    (hfL : ∀ {α} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error err => .error err)
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand }))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hcond : ∀ v hm, EvalExprN world dDepth [] locals (qualifyExprF F condExpr) h v hm →
      v = .field (if b then (1 : F) else 0) ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Fir.boolVal P b = some v → BCoerceTargetOk P cert (scanFeatures P) (.base target) v) :
    ∃ v, Fir.boolVal P b = some v ∧ BTVR P cert plan fast h' (.base target) v r ∧ Heap.Extends h h' := by
  let stB : BState := { base := st }
  let stB' : BState := { base := st' }
  let fLB : {α : Type} → Except String α → BLowerM α := fun x s =>
    match x with | .ok a => .ok (a, s) | .error e => .error e
  let fMB : (Demand → Demand) → BLowerM Unit := fun u s =>
    .ok ((), { s with base := { s.base with demand := u s.base.demand } })
  have hwB : (let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast }
      match (BigRep.base target) with
      | .base (.enum ind) =>
        match cx.base.boolEnum? with
        | some (bind_, tt, ff) =>
          if bind_ == ind then
            pure (matchE condExpr
              [(.literal 0, .construct (enumName ind) (some []) ff []),
               (.wildcard, .construct (enumName ind) (some []) tt [])])
          else fLB (throw "wrapBigBool: enum mismatch")
        | none => fLB (throw "wrapBigBool: Bool enum missing")
      | .base .obj => do
        fMB fun d => { d with needObj := true }
        let some (tt, ff) := (Lower.Cx.mk cx.base.P).boolNames
          | fLB (throw "wrapBigBool: Bool pins missing")
        pure (matchE condExpr [(.literal 0, mk ff []), (.wildcard, mk tt [])])
      | _ => fLB (throw s!"wrapBigBool: unexpected target rep {reprStr (BigRep.base target)}")) stB = .ok (res, stB') := by
    cases target with
    | «enum» ind =>
      cases hbe : ({ P, cert, feat := scanFeatures P, sched } : TCx).boolEnum? with
      | none => simp [hbe, hfL, throw, throwThe, MonadExceptOf.throw] at hw
      | some p =>
        rcases p with ⟨bind_, tt, ff⟩
        simp only [hbe] at hw ⊢
        by_cases hbi : (bind_ == ind) = true
        · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw ⊢
          obtain ⟨rfl, rfl⟩ := hw; exact ⟨rfl, rfl⟩
        · simp [hbi, hfL, throw, throwThe, MonadExceptOf.throw] at hw
    | obj =>
      simp only [bind, StateT.bind, Except.bind, hfM, fMB] at hw ⊢
      cases hbn : (Lower.Cx.mk P).boolNames with
      | none => simp [hbn, hfL, throw, throwThe, MonadExceptOf.throw] at hw
      | some p =>
        rcases p with ⟨tt, ff⟩
        simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw ⊢
        obtain ⟨rfl, rfl⟩ := hw; exact ⟨rfl, rfl⟩
    | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
      simp [hfL, throw, throwThe, MonadExceptOf.throw] at hw
  exact eval_wrapBigBool_poly hkeys hwB (fun _ _ => rfl) (fun _ _ => rfl) ev hcond hTarget

end BigCoerceAndArgs



end IxCC.AiurBackend.BigNatWholeProof
