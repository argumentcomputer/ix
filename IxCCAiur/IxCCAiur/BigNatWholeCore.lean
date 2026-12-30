import IxCCAiur.BigNatFragment
import IxCCAiur.BigNatBindingContracts
import IxCCAiur.BigNatProofCore
import IxCCAiur.TypedBackwardCore
import IxCCAiur.KernelPrimCore
import IxCCAiur.KernelPrimWorldCheck

set_option linter.unusedTactic false

/-! # Whole-Program Backward Soundness for Non-Empty `BigNat` Lowering (`IxCCAiur.BigNatWholeProof`)

Proves end-to-end backward simulation from `Aiur.Generic.SourceSemantics.EvalFn` on
programs lowered by `IxCC.AiurBackend.BigNatLower.lowerProgramWithBigNat` (covering
both the empty-plan fast path and the full non-empty `BigNat` lowering with
`KernelPrim::Limbs` slots, `Obj::BN`, per-`(d, ci, fi)` `BigNat` data fields,
pointer-boxed `&D<d>` structs, `LoadedMap` single-load reuse, `OffMap` + `nz`
countdowns, join-point capture filtering, `ptrEq` fast-path wrappers, and
`Peephole.rewriteFn` stripping) back to `IxCC.Fir.run`.

Major components:
1. **Extended Value Relations (`BVR`, `BVRs`, `BTVR`, `BTVRDataFields`, `BTVRScrut`,
   `BTVRs`)**: extends `TypedBackward.TVR` with `BigRep.bigNat` (via
   `KernelPrimSpec.RepLimbs`), `Obj::BN` boxing in `BVR`, and per-constructor-field
   `(d, ci, fi)` data representations, together with heap monotonicity, inversions,
   and `HeapValueEq` injectivity.
2. **World & Fragment Infrastructure (`BigLoweredWorld`, `bigLoweredWorld_of_check`,
   `bigLoweredWorld_of_linkedCheck`, `bigLowerProgram_inv`, `bigCoreProgram`)**:
   discharges all typed, `UInt64`, `UInt32`, and `KernelPrim` contracts from
   executable world checks, and provides a decidable fragment predicate
   (without requiring `exportParamsOk` at the function level).
3. **Plainness & `isCleanNoU32` Preservation**: proves every function and lifted join
   point emitted by `BigNatLower` is `isCleanNoU32 = true`, allowing direct stripping
   of `Peephole.rewriteFn` via `TypedBackward.evalFnN_rewritten_clean_inv`.
4. **Operational Soundness of Non-Inline `Obj ↔ BigNat/Scalar` & Fast-Path Helpers**:
   proves every helper in `BigNatLower` (`klimbs_single_to_obj`, `klimbs_to_obj`,
   `obj_to_klimbs`, `obj_to_field`, `obj_nat_{beq,ble,blt,pred,add_nn,add,sub,mul_u32,
   mul_nn,mul,div_nn,div,mod_nn,mod,gcd,land,lor,xor,shr}`, `obj_low_u{8,16}`) and
   the mutually recursive `bigDataToObjFn` / `bigObjToDataFn` coercions.
5. **Expression, Case, and Whole-Program Induction**: proves `eval_coerceBigE`,
   `eval_tArgBigRaw`, `eval_tArgBigE`, `eval_tPrimBigE` (all 16 `Nat` primitives
   plus `UInt8.{ofNat,toNat,land,lor,xor}`), `eval_tRhsBigE_noncall`, `eval_tCaseBigE`,
   `bFunSoundN_of_bCodeSound`, and `eval_tCodeBigE_sound_N`.
6. **Headline Whole-Program & Circuit Theorems**: `typed_backward_sound_big_nonempty`,
   `typed_backward_sound_big`, `typed_entry_backward_sound_big`,
   `typed_circuit_sound_big`, and `typed_circuit_sound_big_goldilocks`, with
   `#guard_msgs` `#print axioms` fences.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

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

/-! ## Section 1: BigNat-Aware Value Relations (`BVR`, `BTVR`, `BTVRDataFields`, `BTVRs`) -/

section BigValueRel

/-- Every Fir constructor name emitted by `ctorNameOf` is distinct from `"BN"`. -/
theorem ctorNameOf_ne_BN (idx : Nat) (k : CtorKey) : ctorNameOf idx k ≠ "BN" := by
  cases k <;> intro h <;> have h' := congrArg String.toList h <;> simp [ctorNameOf] at h'

variable {F : Type} [Field F]


mutual

theorem BVR.ofVR {P : Program} {e be : String} {h : Heap F} :
    ∀ {v : Fir.Val} {w : SourceValue F}, VR P e be h v w → BVR P e be h v w
  | _, _, .erased => .erased
  | _, _, .nat hs => .nat hs
  | _, _, .str hbs => .str hbs
  | _, _, .ctor hi hk ha hfs => .ctor hi hk ha (BVRs.ofVRs hfs)

theorem BVRs.ofVRs {P : Program} {e be : String} {h : Heap F} :
    ∀ {vs : List Fir.Val} {ps : List (SourceValue F)}, VRs P e be h vs ps → BVRs P e be h vs ps
  | _, _, .nil => .nil
  | _, _, .cons ha hd tl => .cons ha (BVR.ofVR hd) (BVRs.ofVRs tl)

end

mutual

theorem BVR.extend {P : Program} {e be : String} {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {v : Fir.Val} {w : SourceValue F}, BVR P e be h v w → BVR P e be h' v w
  | _, _, .erased => .erased
  | _, _, .nat hs => .nat hs
  | _, _, .natBig hp => .natBig (repLimbs_mono ext hp)
  | _, _, .str hbs => .str (hbs.extend ext)
  | _, _, .ctor hi hk ha hfs => .ctor hi hk ha (BVRs.extend ext hfs)

theorem BVRs.extend {P : Program} {e be : String} {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {vs : List Fir.Val} {ps : List (SourceValue F)}, BVRs P e be h vs ps → BVRs P e be h' vs ps
  | _, _, .nil => .nil
  | _, _, .cons ha hd tl => .cons (ext.getElem?_eq ha) (BVR.extend ext hd) (BVRs.extend ext tl)

end

theorem BVR.type_eq {P : Program} {e be : String} {h : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hb : BVR P e be h v w) : w.type = .enum e := by
  cases hb <;> simp

theorem BVRs.length_eq {P : Program} {e be : String} {h : Heap F} :
    ∀ {vs : List Fir.Val} {ps : List (SourceValue F)}, BVRs P e be h vs ps → vs.length = ps.length
  | _, _, .nil => rfl
  | _, _, .cons _ _ tl => congrArg Nat.succ tl.length_eq

theorem BVRs.getElem?_some {P : Program} {e be : String} {h : Heap F} :
    ∀ {vs : List Fir.Val} {ps : List (SourceValue F)} {i : Nat} {p : SourceValue F},
      BVRs P e be h vs ps → ps[i]? = some p →
      ∃ v addr w, vs[i]? = some v ∧ p = .ptr (.enum e) addr ∧ h[addr]? = some w ∧ BVR P e be h v w
  | _, _, _, _, .nil, hp => by cases hp
  | _, _, 0, _, .cons ha hd _, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    exact ⟨_, _, _, rfl, rfl, ha, hd⟩
  | _, _, i + 1, _, .cons _ _ tl, hp => by
    simp only [List.getElem?_cons_succ] at hp ⊢
    exact tl.getElem?_some hp

omit [Field F] in
private theorem objCtorNames_idx_inj {P : Program} (hnd : (objCtorNames P).Nodup)
    {idx₁ idx₂ : Nat} {e₁ e₂ : Lam.CtorInfo} {k₁ k₂ : CtorKey}
    (h1 : P.ctors[idx₁]? = some e₁) (h2 : P.ctors[idx₂]? = some e₂)
    (hk1 : e₁.key = k₁) (hk2 : e₂.key = k₂)
    (hnm : ctorNameOf idx₁ k₁ = ctorNameOf idx₂ k₂) : idx₁ = idx₂ ∧ k₁ = k₂ := by
  have hi1 : idx₁ < P.ctors.length := (List.getElem?_eq_some_iff.mp h1).1
  have hi2 : idx₂ < P.ctors.length := (List.getElem?_eq_some_iff.mp h2).1
  have hlen : (objCtorNames P).length = P.ctors.length := by simp [objCtorNames]
  have he1 : (objCtorNames P)[idx₁]'(by omega) = ctorNameOf idx₁ k₁ := by
    have hg := (List.getElem?_eq_some_iff.mp h1).2
    simp [objCtorNames, hg, hk1]
  have he2 : (objCtorNames P)[idx₂]'(by omega) = ctorNameOf idx₂ k₂ := by
    have hg := (List.getElem?_eq_some_iff.mp h2).2
    simp [objCtorNames, hg, hk2]
  have hidx : idx₁ = idx₂ := (List.Nodup.getElem_inj_iff hnd).mp (by rw [he1, he2]; exact hnm)
  subst hidx
  rw [h1, Option.some.injEq] at h2
  subst h2
  exact ⟨rfl, hk1.symm.trans hk2⟩

theorem BVR_erased_inv {P : Program} {e be : String} {h : Heap F} {v : Fir.Val}
    (hb : BVR P e be h v (.construct e "E" [])) : v = .erased := by
  generalize hw : (Value.construct e "E" [] : SourceValue F) = w at hb
  cases hb with
  | erased => rfl
  | nat _ | natBig _ | str _ =>
    simp only [Value.construct.injEq] at hw
    exact absurd hw.2.1 (by decide)
  | ctor _ _ _ _ =>
    simp only [Value.construct.injEq] at hw
    exact False.elim (Lower.ctorNameOf_ne_E _ _ hw.2.1.symm)

theorem BVR_nat_inv {P : Program} {e be : String} {h : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hb : BVR P e be h v (.construct e "N" [w])) :
    ∃ n : Nat, n < natLimit ∧ v = .lit (.nat n) ∧ w = .field (n : F) := by
  generalize hw : (Value.construct e "N" [w] : SourceValue F) = w0 at hb
  cases hb with
  | nat hs =>
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hw
    exact ⟨_, hs, rfl, hw.2.2⟩
  | erased | natBig _ | str _ =>
    simp only [Value.construct.injEq] at hw
    exact absurd hw.2.1 (by decide)
  | ctor _ _ _ _ =>
    simp only [Value.construct.injEq] at hw
    exact False.elim (Lower.ctorNameOf_ne_N _ _ hw.2.1.symm)

theorem BVR_natBig_inv {P : Program} {e be : String} {h : Heap F} {v : Fir.Val} {p : SourceValue F}
    (hb : BVR P e be h v (.construct e "BN" [p])) :
    ∃ n : Nat, v = .lit (.nat n) ∧ RepLimbs h n p := by
  generalize hw : (Value.construct e "BN" [p] : SourceValue F) = w0 at hb
  cases hb with
  | natBig hp =>
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hw
    rw [hw.2.2]
    exact ⟨_, rfl, hp⟩
  | erased | nat _ | str _ =>
    simp only [Value.construct.injEq] at hw
    exact absurd hw.2.1 (by decide)
  | ctor _ _ _ _ =>
    simp only [Value.construct.injEq] at hw
    exact False.elim (ctorNameOf_ne_BN _ _ hw.2.1.symm)

theorem BVR_ctor_inv {P : Program} {e be : String} {h : Heap F} {v : Fir.Val}
    {idx : Nat} {entry : Lam.CtorInfo} {ps : List (SourceValue F)}
    (hnd : (objCtorNames P).Nodup)
    (hget : P.ctors[idx]? = some entry)
    (hb : BVR P e be h v (.construct e (ctorNameOf idx entry.key) ps)) :
    ∃ c fs, v = .ctor c fs ∧ c.key = entry.key ∧ fs.length = entry.arity ∧
      BVRs P e be h fs ps := by
  generalize hw : (Value.construct e (ctorNameOf idx entry.key) ps : SourceValue F) = w0 at hb
  cases hb with
  | erased =>
    simp only [Value.construct.injEq] at hw
    exact False.elim (Lower.ctorNameOf_ne_E _ _ hw.2.1)
  | nat _ =>
    simp only [Value.construct.injEq] at hw
    exact False.elim (Lower.ctorNameOf_ne_N _ _ hw.2.1)
  | natBig _ =>
    simp only [Value.construct.injEq] at hw
    exact False.elim (ctorNameOf_ne_BN _ _ hw.2.1)
  | str _ =>
    simp only [Value.construct.injEq] at hw
    exact False.elim (Lower.ctorNameOf_ne_S _ _ hw.2.1)
  | @ctor c idx' entry' fs ps' hget' hkey' har hfs =>
    simp only [Value.construct.injEq] at hw
    obtain ⟨_, hnmEq, hpsEq⟩ := hw
    subst hpsEq
    obtain ⟨rfl, hkeq⟩ := objCtorNames_idx_inj hnd hget hget' rfl hkey' hnmEq
    rw [hget, Option.some.injEq] at hget'
    subst hget'
    exact ⟨c, fs, rfl, hkeq.symm, har, hfs⟩


mutual

theorem BTVR.extend {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {r : BigRep} {v : Fir.Val} {w : SourceValue F},
      BTVR P cert plan fast h r v w → BTVR P cert plan fast h' r v w
  | _, _, _, .bigNat hp => .bigNat (repLimbs_mono ext hp)
  | _, _, _, .irr => .irr
  | _, _, _, .nat hs => .nat hs
  | _, _, _, .w8 hs => .w8 hs
  | _, _, _, .w16 hs => .w16 hs
  | _, _, _, .w32 hw => .w32 hw
  | _, _, _, .w64 hw => .w64 hw
  | _, _, _, .enumVal he hm hi hk ha => .enumVal he hm hi hk ha
  | _, _, _, .dataVal hnp hd hc hi hk ha hfl hfs =>
    .dataVal hnp hd hc hi hk ha hfl (BTVRDataFields.extend ext hfs)
  | _, _, _, .dataPtrVal hp hat hd hc hi hk ha hfl hfs =>
    .dataPtrVal hp (ext.getElem?_eq hat) hd hc hi hk ha hfl (BTVRDataFields.extend ext hfs)
  | _, _, _, .obj hbvr => .obj (hbvr.extend ext)

theorem BTVRDataFields.extend {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {owner ci fi : Nat} {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)},
      BTVRDataFields P cert plan fast h owner ci fi fl vs ws →
      BTVRDataFields P cert plan fast h' owner ci fi fl vs ws
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .consInline hnp hd tl =>
    .consInline hnp (BTVR.extend ext hd) (BTVRDataFields.extend ext tl)
  | _, _, _, _, _, _, .consPtr hp ha hd tl =>
    .consPtr hp (ext.getElem?_eq ha) (BTVR.extend ext hd) (BTVRDataFields.extend ext tl)

end

theorem BTVRDataFields.length_eq {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} {owner ci : Nat} :
    ∀ {fi : Nat} {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)},
      BTVRDataFields P cert plan fast h owner ci fi fl vs ws →
      vs.length = fl.length ∧ ws.length = fl.length
  | _, _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, _, .consInline _ _ tl =>
    let ⟨h1, h2⟩ := tl.length_eq
    ⟨congrArg Nat.succ h1, congrArg Nat.succ h2⟩
  | _, _, _, _, .consPtr _ _ _ tl =>
    let ⟨h1, h2⟩ := tl.length_eq
    ⟨congrArg Nat.succ h1, congrArg Nat.succ h2⟩

theorem BTVRDataFields.getElem?_some {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} {owner ci : Nat} :
    ∀ {fi : Nat} {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)}
      {i : Nat} {sh : Shape} {wRaw : SourceValue F},
      BTVRDataFields P cert plan fast h owner ci fi fl vs ws →
      fl[i]? = some sh → ws[i]? = some wRaw →
      ∃ v, vs[i]? = some v ∧
        ((bigDataFieldNeedsPtr fast owner (bigDataFieldRep plan fast owner ci (fi + i) sh) = false ∧
          BTVR P cert plan fast h (bigDataFieldRep plan fast owner ci (fi + i) sh) v wRaw) ∨
         (bigDataFieldNeedsPtr fast owner (bigDataFieldRep plan fast owner ci (fi + i) sh) = true ∧
          ∃ addr w, wRaw = .ptr w.type addr ∧ h[addr]? = some w ∧
            BTVR P cert plan fast h (bigDataFieldRep plan fast owner ci (fi + i) sh) v w))
  | _, _, _, _, _, _, _, .nil, hsh, _ => by cases hsh
  | fi, _, _, _, 0, _, _, .consInline hnp hd _, hsh, hws => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hsh hws
    subst hsh; subst hws
    exact ⟨_, rfl, Or.inl ⟨by simpa using hnp, by simpa using hd⟩⟩
  | fi, _, _, _, 0, _, _, .consPtr hp ha hd _, hsh, hws => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hsh hws
    subst hsh; subst hws
    exact ⟨_, rfl, Or.inr ⟨by simpa using hp, _, _, rfl, ha, by simpa using hd⟩⟩
  | fi, _, _, _, i + 1, _, _, .consInline _ _ tl, hsh, hws => by
    simp only [List.getElem?_cons_succ] at hsh hws ⊢
    have hres := tl.getElem?_some hsh hws
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using hres
  | fi, _, _, _, i + 1, _, _, .consPtr _ _ _ tl, hsh, hws => by
    simp only [List.getElem?_cons_succ] at hsh hws ⊢
    have hres := tl.getElem?_some hsh hws
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using hres

theorem BTVR_irr_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hr : BTVR P cert plan fast h (.base .irr) v w) : v = .erased ∧ w = .tuple [] := by
  cases hr; exact ⟨rfl, rfl⟩

theorem BTVR_nat_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {b : Nat} {v : Fir.Val} {w : SourceValue F}
    (hr : BTVR P cert plan fast h (.base (.nat b)) v w) :
    ∃ n : Nat, n < min b natLimit ∧ v = .lit (.nat n) ∧ w = .field (n : F) := by
  cases hr with | nat hs => exact ⟨_, hs, rfl, rfl⟩

theorem BTVR_w8_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hr : BTVR P cert plan fast h (.base .w8) v w) :
    ∃ n : Nat, n < 256 ∧ v = .lit (.nat n) ∧ w = .field (n : F) := by
  cases hr with | w8 hs => exact ⟨_, hs, rfl, rfl⟩

theorem BTVR_w16_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hr : BTVR P cert plan fast h (.base .w16) v w) :
    ∃ n : Nat, n < 65536 ∧ v = .lit (.nat n) ∧ w = .field (n : F) := by
  cases hr with | w16 hs => exact ⟨_, hs, rfl, rfl⟩

theorem BTVR_w32_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hr : BTVR P cert plan fast h (.base .w32) v w) :
    ∃ n : Nat, isU32Val n w ∧ v = .lit (.nat n) := by
  cases hr with | w32 hw => exact ⟨_, hw, rfl⟩

theorem BTVR_w64_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hr : BTVR P cert plan fast h (.base .w64) v w) :
    ∃ n : Nat, isU64Val n w ∧ v = .lit (.nat n) := by
  cases hr with | w64 hw => exact ⟨_, hw, rfl⟩

theorem BTVR_enum_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {ind : Src.CId} {v : Fir.Val} {w : SourceValue F}
    (hr : BTVR P cert plan fast h (.base (.enum ind)) v w) :
    ∃ ks c idx entry,
      cert.enum? ind = some ks ∧ c.key ∈ ks ∧ P.ctors[idx]? = some entry ∧
      entry.key = c.key ∧ entry.arity = 0 ∧
      v = .ctor c [] ∧ w = .construct (enumQName ind) (ctorNameOf idx c.key) [] := by
  cases hr with
  | enumVal he hm hi hk ha => exact ⟨_, _, _, _, he, hm, hi, hk, ha, rfl, rfl⟩

/-- Unboxed `D<d>` constructor node relation (always `.construct (dataQName d) ...`). -/
def BTVRDataNode (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv)
    (h : Heap F) (d : Nat) (v : Fir.Val) (w : SourceValue F) : Prop :=
  ∃ ci D c fl idx entry fs ws,
    cert.data? d = some D ∧ D.ctors[ci]? = some (c.key, fl) ∧ P.ctors[idx]? = some entry ∧
    entry.key = c.key ∧ fs.length = entry.arity ∧ fl.length = entry.arity ∧
    BTVRDataFields P cert plan fast h d ci 0 fl fs ws ∧
    v = .ctor c fs ∧ w = .construct (dataQName d) (ctorNameOf idx c.key) ws

theorem BTVRDataNode.extend {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h h' : Heap F} (ext : Heap.Extends h h')
    {d : Nat} {v : Fir.Val} {w : SourceValue F}
    (hn : BTVRDataNode P cert plan fast h d v w) :
    BTVRDataNode P cert plan fast h' d v w := by
  obtain ⟨ci, D, c, fl, idx, entry, fs, ws, hD, hct, hget, hkey, hflen, hflLen, hfields, hv, hw⟩ := hn
  exact ⟨ci, D, c, fl, idx, entry, fs, ws, hD, hct, hget, hkey, hflen, hflLen, hfields.extend ext, hv, hw⟩

/-- Scrutinee value relation for `tCaseBigE`: on `.base (.data d)` the scrutinee has already
been dereferenced when `fast.isPtrData d = true`. -/
def BTVRScrut (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fast : FastRepEnv)
    (h : Heap F) : BigRep → Fir.Val → SourceValue F → Prop
  | .base (.data d), v, w => BTVRDataNode P cert plan fast h d v w
  | r, v, w => BTVR P cert plan fast h r v w

theorem BTVR_data_unbox {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {d : Nat} {v : Fir.Val} {w : SourceValue F}
    (hr : BTVR P cert plan fast h (.base (.data d)) v w) :
    (fast.isPtrData d = false ∧ BTVRDataNode P cert plan fast h d v w) ∨
    (fast.isPtrData d = true ∧ ∃ addr wNode,
      w = .ptr (.enum (dataQName d)) addr ∧ h[addr]? = some wNode ∧
      BTVRDataNode P cert plan fast h d v wNode) := by
  cases hr with
  | dataVal hnp hD hc hi hk ha hfl hfs =>
    exact Or.inl ⟨hnp, _, _, _, _, _, _, _, _, hD, hc, hi, hk, ha, hfl, hfs, rfl, rfl⟩
  | dataPtrVal hp hat hD hc hi hk ha hfl hfs =>
    exact Or.inr ⟨hp, _, _, rfl, hat, _, _, _, _, _, _, _, _, hD, hc, hi, hk, ha, hfl, hfs, rfl, rfl⟩

theorem BTVR_data_noPtr_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {d : Nat} {v : Fir.Val} {w : SourceValue F}
    (hnp : fast.isPtrData d = false) (hr : BTVR P cert plan fast h (.base (.data d)) v w) :
    BTVRDataNode P cert plan fast h d v w := by
  rcases BTVR_data_unbox hr with ⟨_, hn⟩ | ⟨hp, _⟩
  · exact hn
  · rw [hnp] at hp; cases hp

theorem BTVR_data_ptr_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {d : Nat} {v : Fir.Val} {w : SourceValue F}
    (hp : fast.isPtrData d = true) (hr : BTVR P cert plan fast h (.base (.data d)) v w) :
    ∃ addr wNode, w = .ptr (.enum (dataQName d)) addr ∧ h[addr]? = some wNode ∧
      BTVRDataNode P cert plan fast h d v wNode := by
  rcases BTVR_data_unbox hr with ⟨hnp, _⟩ | ⟨_, hres⟩
  · rw [hp] at hnp; cases hnp
  · exact hres

theorem BTVR_obj_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hr : BTVR P cert plan fast h (.base .obj) v w) :
    BVR P objQName bytesQName h v w := by
  cases hr with | obj hbvr => exact hbvr

theorem BTVR.fieldNat_inv {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {r : BigRep} {v : Fir.Val} {w : SourceValue F}
    (hfn : r.isFieldNat = true) (hr : BTVR P cert plan fast h r v w) :
    ∃ n : Nat, n < r.fieldBound ∧ n < natLimit ∧ v = .lit (.nat n) ∧ w = .field (n : F) := by
  cases r with
  | bigNat => simp [BigRep.isFieldNat] at hfn
  | base rb =>
    cases rb with
    | nat b =>
      obtain ⟨n, hsm, rfl, rfl⟩ := BTVR_nat_inv hr
      exact ⟨n, hsm, (Nat.lt_min.mp hsm).2, rfl, rfl⟩
    | w8 =>
      obtain ⟨n, hsm, rfl, rfl⟩ := BTVR_w8_inv hr
      exact ⟨n, hsm, lt_trans hsm (by decide), rfl, rfl⟩
    | w16 =>
      obtain ⟨n, hsm, rfl, rfl⟩ := BTVR_w16_inv hr
      exact ⟨n, hsm, lt_trans hsm (by decide), rfl, rfl⟩
    | irr | w32 | w64 | «enum» _ | data _ | obj =>
      simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn

theorem BTVR.of_fieldNat {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} {r : BigRep} {n : Nat}
    (hfn : r.isFieldNat = true) (hlt : n < r.fieldBound) :
    BTVR P cert plan fast h r (.lit (.nat n)) (.field (n : F)) := by
  cases r with
  | bigNat => simp [BigRep.isFieldNat] at hfn
  | base rb =>
    cases rb with
    | nat b => exact .nat hlt
    | w8 => exact .w8 hlt
    | w16 => exact .w16 hlt
    | irr | w32 | w64 | «enum» _ | data _ | obj =>
      simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn

theorem BTVRs.extend {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {rs : List BigRep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      BTVRs P cert plan fast h rs vs ws → BTVRs P cert plan fast h' rs vs ws
  | _, _, _, .nil => .nil
  | _, _, _, .cons hd tl => .cons (hd.extend ext) (tl.extend ext)

theorem BTVRs.length_eq {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} :
    ∀ {rs : List BigRep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      BTVRs P cert plan fast h rs vs ws → rs.length = vs.length ∧ vs.length = ws.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .cons _ tl =>
    let ⟨h1, h2⟩ := tl.length_eq
    ⟨congrArg Nat.succ h1, congrArg Nat.succ h2⟩

theorem BTVRs.drop {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {h : Heap F} :
    ∀ (k : Nat) {rs : List BigRep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      BTVRs P cert plan fast h rs vs ws →
      BTVRs P cert plan fast h (rs.drop k) (vs.drop k) (ws.drop k)
  | 0, _, _, _, h => by simpa using h
  | _ + 1, _, _, _, .nil => .nil
  | k + 1, _, _, _, .cons _ tl => by simpa using BTVRs.drop k tl

/-! ### `HeapValueEq` Injectivity on `BVR`, `BTVR`, and `BTVRDataFields` -/

private theorem bytesRep_heapValueEq_inj (fc : FieldCompatible F) {be : String} {h : Heap F} :
    ∀ {bs₁ bs₂ : List UInt8} {v₁ v₂ : SourceValue F},
      BytesRep be h bs₁ v₁ → BytesRep be h bs₂ v₂ → HeapValueEq h v₁ v₂ → bs₁ = bs₂
  | _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, .nil, .cons _ _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact absurd hc (by decide)
  | _, _, _, _, .cons _ _, .nil, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact absurd hc (by decide)
  | _, _, _, _, .cons (b := b₁) ha₁ htl₁, .cons (b := b₂) ha₂ htl₂, heq => by
    obtain ⟨_, _, hfor⟩ := heapValueEq_construct_inv heq
    cases hfor with | cons eB hfor =>
    cases hfor with | cons eP hfor =>
    cases hfor
    have hbeq : (b₁.toNat : F) = (b₂.toNat : F) := heapValueEq_field_inv eB
    have hnat : b₁.toNat = b₂.toNat :=
      fc.natCast_inj56 (lt_trans b₁.toNat_lt (by decide)) (lt_trans b₂.toNat_lt (by decide)) hbeq
    have hb : b₁ = b₂ := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)
    have ⟨_, hrest⟩ := heapValueEq_ptr_inv eP ha₁ ha₂
    rw [hb, bytesRep_heapValueEq_inj fc htl₁ htl₂ hrest]

omit [Field F] in
private theorem byteArray_toList_loop_big (bs : ByteArray) :
    ∀ (k i : Nat) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, h => by
    unfold ByteArray.toList.loop
    rw [ite_eq_right (show ¬ i < bs.size by omega)]
    rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; change bs.size ≤ i; omega),
      List.append_nil]
  | k + 1, i, r, h => by
    have hi : i < bs.size := by omega
    unfold ByteArray.toList.loop
    rw [ite_eq_left hi, byteArray_toList_loop_big bs k (i + 1) _ (by omega),
      List.drop_eq_getElem_cons (i := i) (by rw [Array.length_toList]; exact hi)]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    congr 2
    simp [ByteArray.get!, getElem!_pos bs.data i hi]

omit [Field F] in
private theorem str_toUTF8_toList_inj_big {s₁ s₂ : String}
    (h : s₁.toUTF8.toList = s₂.toUTF8.toList) : s₁ = s₂ := by
  have hbaEq : ∀ bs : ByteArray, bs.toList = bs.data.toList := fun bs => by
    unfold ByteArray.toList; rw [byteArray_toList_loop_big bs _ 0 [] rfl]; simp
  rw [hbaEq, hbaEq] at h
  have hd : s₁.toUTF8.data = s₂.toUTF8.data := Array.toList_inj.mp h
  have hba : s₁.toByteArray = s₂.toByteArray := by
    cases h1 : s₁.toByteArray
    cases h2 : s₂.toByteArray
    have : s₁.toUTF8 = s₁.toByteArray := rfl
    have : s₂.toUTF8 = s₂.toByteArray := rfl
    simp_all
  exact String.toByteArray_inj.mp hba

mutual

theorem BVR_heapValueEq_inj (fc : FieldCompatible F) {P : Program} {e be : String} {h : Heap F}
    (hnd : (objCtorNames P).Nodup) :
    ∀ {v₁ v₂ : Fir.Val} {w₁ w₂ : SourceValue F},
      BVR P e be h v₁ w₁ → BVR P e be h v₂ w₂ → HeapValueEq h w₁ w₂ →
      PtrEqReflect.FirValKeyEq v₁ v₂
  | _, _, _, _, .erased, .erased, _ => .erased
  | _, _, _, _, .nat hs₁, .nat hs₂, heq => by
    obtain ⟨_, _, hfor⟩ := heapValueEq_construct_inv heq
    cases hfor with | cons eF hfor =>
    cases hfor
    have hnat := fc.natCast_inj56 hs₁ hs₂ (heapValueEq_field_inv eF)
    subst hnat
    exact .lit _
  | _, _, _, _, .natBig hp₁, .natBig hp₂, heq => by
    obtain ⟨_, _, hfor⟩ := heapValueEq_construct_inv heq
    cases hfor with | cons eP hfor =>
    cases hfor
    have hnat := RepLimbs_heapValueEq_inj fc hp₁ hp₂ eP
    subst hnat
    exact .lit _
  | _, _, _, _, .str hbs₁, .str hbs₂, heq => by
    obtain ⟨_, _, hfor⟩ := heapValueEq_construct_inv heq
    cases hfor with | cons eS hfor =>
    cases hfor
    have hstr := str_toUTF8_toList_inj_big (bytesRep_heapValueEq_inj fc hbs₁ hbs₂ eS)
    subst hstr
    exact .lit _
  | _, _, _, _, .ctor hi₁ hk₁ _ hfs₁, .ctor hi₂ hk₂ _ hfs₂, heq => by
    obtain ⟨_, hcn, hfor⟩ := heapValueEq_construct_inv heq
    obtain ⟨_, hkeq⟩ := objCtorNames_idx_inj hnd hi₁ hi₂ hk₁ hk₂ hcn
    exact .ctor hkeq (BVRs_heapValueEq_inj fc hnd hfs₁ hfs₂ hfor)
  | _, _, _, _, .erased, .nat _, heq | _, _, _, _, .erased, .natBig _, heq
  | _, _, _, _, .erased, .str _, heq | _, _, _, _, .nat _, .erased, heq
  | _, _, _, _, .nat _, .natBig _, heq | _, _, _, _, .nat _, .str _, heq
  | _, _, _, _, .natBig _, .erased, heq | _, _, _, _, .natBig _, .nat _, heq
  | _, _, _, _, .natBig _, .str _, heq | _, _, _, _, .str _, .erased, heq
  | _, _, _, _, .str _, .nat _, heq | _, _, _, _, .str _, .natBig _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact absurd hc (by decide)
  | _, _, _, _, .erased, .ctor _ _ _ _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (Lower.ctorNameOf_ne_E _ _ hc.symm)
  | _, _, _, _, .ctor _ _ _ _, .erased, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (Lower.ctorNameOf_ne_E _ _ hc)
  | _, _, _, _, .nat _, .ctor _ _ _ _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (Lower.ctorNameOf_ne_N _ _ hc.symm)
  | _, _, _, _, .ctor _ _ _ _, .nat _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (Lower.ctorNameOf_ne_N _ _ hc)
  | _, _, _, _, .natBig _, .ctor _ _ _ _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (ctorNameOf_ne_BN _ _ hc.symm)
  | _, _, _, _, .ctor _ _ _ _, .natBig _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (ctorNameOf_ne_BN _ _ hc)
  | _, _, _, _, .str _, .ctor _ _ _ _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (Lower.ctorNameOf_ne_S _ _ hc.symm)
  | _, _, _, _, .ctor _ _ _ _, .str _, heq => by
    obtain ⟨_, hc, _⟩ := heapValueEq_construct_inv heq
    exact False.elim (Lower.ctorNameOf_ne_S _ _ hc)

theorem BVRs_heapValueEq_inj (fc : FieldCompatible F) {P : Program} {e be : String} {h : Heap F}
    (hnd : (objCtorNames P).Nodup) :
    ∀ {vs₁ vs₂ : List Fir.Val} {ps₁ ps₂ : List (SourceValue F)},
      BVRs P e be h vs₁ ps₁ → BVRs P e be h vs₂ ps₂ →
      List.Forall₂ (HeapValueEq h) ps₁ ps₂ →
      List.Forall₂ PtrEqReflect.FirValKeyEq vs₁ vs₂
  | _, _, _, _, .nil, .nil, _ => .nil
  | _, _, _, _, .cons ha₁ hd₁ tl₁, .cons ha₂ hd₂ tl₂, .cons eP eRest => by
    have ⟨_, hval⟩ := heapValueEq_ptr_inv eP ha₁ ha₂
    exact .cons (BVR_heapValueEq_inj fc hnd hd₁ hd₂ hval) (BVRs_heapValueEq_inj fc hnd tl₁ tl₂ eRest)

end

omit [Field F] in
theorem dataCtorsNodup_idx_eq {cert : ShapeCert} (hdn : dataCtorsNodup cert = true)
    {d ci₁ ci₂ : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl₁ fl₂ : List Shape}
    (hD : cert.data? d = some D)
    (hc₁ : D.ctors[ci₁]? = some (k, fl₁)) (hc₂ : D.ctors[ci₂]? = some (k, fl₂)) :
    ci₁ = ci₂ ∧ fl₁ = fl₂ := by
  have hmemD : D ∈ cert.datas := List.mem_of_getElem? hD
  have hnd : (D.ctors.map Prod.fst).Nodup :=
    (allDistinct_iff_nodup _).mp (List.all_eq_true.mp hdn D hmemD)
  have hi₁ : ci₁ < D.ctors.length := (List.getElem?_eq_some_iff.mp hc₁).1
  have hi₂ : ci₂ < D.ctors.length := (List.getElem?_eq_some_iff.mp hc₂).1
  have hg₁ := (List.getElem?_eq_some_iff.mp hc₁).2
  have hg₂ := (List.getElem?_eq_some_iff.mp hc₂).2
  have heq : (D.ctors.map Prod.fst)[ci₁]'(by simp [hi₁]) =
      (D.ctors.map Prod.fst)[ci₂]'(by simp [hi₂]) := by
    simp [hg₁, hg₂]
  have hci : ci₁ = ci₂ := (List.Nodup.getElem_inj_iff hnd).mp heq
  subst hci
  rw [hc₁, Option.some.injEq, Prod.mk.injEq] at hc₂
  exact ⟨rfl, hc₂.2⟩

mutual

theorem BTVR_heapValueEq_inj (fc : FieldCompatible F)
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hdn : dataCtorsNodup cert = true) (hnd : (objCtorNames P).Nodup) :
    ∀ {r : BigRep} {v₁ v₂ : Fir.Val} {w₁ w₂ : SourceValue F},
      BTVR P cert plan fast h r v₁ w₁ → BTVR P cert plan fast h r v₂ w₂ →
      HeapValueEq h w₁ w₂ → PtrEqReflect.FirValKeyEq v₁ v₂
  | _, _, _, _, _, .bigNat hp₁, .bigNat hp₂, heq => by
    have hnat := RepLimbs_heapValueEq_inj fc hp₁ hp₂ heq
    subst hnat; exact .lit _
  | _, _, _, _, _, .irr, .irr, _ => .erased
  | _, _, _, _, _, .nat hs₁, .nat hs₂, heq => by
    have hnat := fc.natCast_inj56 (Nat.lt_min.mp hs₁).2 (Nat.lt_min.mp hs₂).2 (heapValueEq_field_inv heq)
    subst hnat; exact .lit _
  | _, _, _, _, _, .w8 hs₁, .w8 hs₂, heq => by
    have hnat := fc.natCast_inj56 (lt_trans hs₁ (by decide)) (lt_trans hs₂ (by decide)) (heapValueEq_field_inv heq)
    subst hnat; exact .lit _
  | _, _, _, _, _, .w16 hs₁, .w16 hs₂, heq => by
    have hnat := fc.natCast_inj56 (lt_trans hs₁ (by decide)) (lt_trans hs₂ (by decide)) (heapValueEq_field_inv heq)
    subst hnat; exact .lit _
  | _, _, _, _, _, .w32 hw₁, .w32 hw₂, heq => by
    have hnat := isU32Val_heapValueEq_unique fc hw₁ hw₂ heq
    subst hnat; exact .lit _
  | _, _, _, _, _, .w64 hw₁, .w64 hw₂, heq => by
    have hnat := isU64Val_heapValueEq_unique fc hw₁ hw₂ heq
    subst hnat; exact .lit _
  | _, _, _, _, _, .enumVal _ _ hi₁ hk₁ _, .enumVal _ _ hi₂ hk₂ _, heq => by
    obtain ⟨_, hcn, _⟩ := heapValueEq_construct_inv heq
    obtain ⟨_, hkeq⟩ := objCtorNames_idx_inj hnd hi₁ hi₂ hk₁ hk₂ hcn
    exact .ctor hkeq .nil
  | _, _, _, _, _, .dataVal _ hD₁ hc₁ hi₁ hk₁ _ _ hfs₁, .dataVal _ hD₂ hc₂ hi₂ hk₂ _ _ hfs₂, heq => by
    obtain ⟨_, hcn, hfor⟩ := heapValueEq_construct_inv heq
    obtain ⟨_, hkeq⟩ := objCtorNames_idx_inj hnd hi₁ hi₂ hk₁ hk₂ hcn
    rw [hD₁, Option.some.injEq] at hD₂; subst hD₂
    obtain ⟨rfl, rfl⟩ := dataCtorsNodup_idx_eq hdn hD₁ hc₁ (hkeq ▸ hc₂)
    exact .ctor hkeq (BTVRDataFields_heapValueEq_inj fc hdn hnd hfs₁ hfs₂ hfor)
  | _, _, _, _, _, .dataPtrVal _ hat₁ hD₁ hc₁ hi₁ hk₁ _ _ hfs₁,
      .dataPtrVal _ hat₂ hD₂ hc₂ hi₂ hk₂ _ _ hfs₂, heq => by
    have ⟨_, hnode⟩ := heapValueEq_ptr_inv heq hat₁ hat₂
    obtain ⟨_, hcn, hfor⟩ := heapValueEq_construct_inv hnode
    obtain ⟨_, hkeq⟩ := objCtorNames_idx_inj hnd hi₁ hi₂ hk₁ hk₂ hcn
    rw [hD₁, Option.some.injEq] at hD₂; subst hD₂
    obtain ⟨rfl, rfl⟩ := dataCtorsNodup_idx_eq hdn hD₁ hc₁ (hkeq ▸ hc₂)
    exact .ctor hkeq (BTVRDataFields_heapValueEq_inj fc hdn hnd hfs₁ hfs₂ hfor)
  | _, _, _, _, _, .dataVal hnp _ _ _ _ _ _ _, .dataPtrVal hp _ _ _ _ _ _ _ _, _ => by
    rw [hnp] at hp; cases hp
  | _, _, _, _, _, .dataPtrVal hp _ _ _ _ _ _ _ _, .dataVal hnp _ _ _ _ _ _ _, _ => by
    rw [hnp] at hp; cases hp
  | _, _, _, _, _, .obj hvr₁, .obj hvr₂, heq =>
    BVR_heapValueEq_inj fc hnd hvr₁ hvr₂ heq

theorem BTVRDataFields_heapValueEq_inj (fc : FieldCompatible F)
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hdn : dataCtorsNodup cert = true) (hnd : (objCtorNames P).Nodup) :
    ∀ {owner ci fi : Nat} {fl : List Shape} {vs₁ vs₂ : List Fir.Val} {ws₁ ws₂ : List (SourceValue F)},
      BTVRDataFields P cert plan fast h owner ci fi fl vs₁ ws₁ →
      BTVRDataFields P cert plan fast h owner ci fi fl vs₂ ws₂ →
      List.Forall₂ (HeapValueEq h) ws₁ ws₂ →
      List.Forall₂ PtrEqReflect.FirValKeyEq vs₁ vs₂
  | _, _, _, _, _, _, _, _, .nil, .nil, _ => .nil
  | _, _, _, _, _, _, _, _, .consInline _ hd₁ tl₁, .consInline _ hd₂ tl₂, .cons eH eT =>
    .cons (BTVR_heapValueEq_inj fc hdn hnd hd₁ hd₂ eH)
      (BTVRDataFields_heapValueEq_inj fc hdn hnd tl₁ tl₂ eT)
  | _, _, _, _, _, _, _, _, .consPtr _ ha₁ hd₁ tl₁, .consPtr _ ha₂ hd₂ tl₂, .cons eH eT => by
    have ⟨_, hval⟩ := heapValueEq_ptr_inv eH ha₁ ha₂
    exact .cons (BTVR_heapValueEq_inj fc hdn hnd hd₁ hd₂ hval)
      (BTVRDataFields_heapValueEq_inj fc hdn hnd tl₁ tl₂ eT)
  | _, _, _, _, _, _, _, _, .consInline hnp _ _, .consPtr hp _ _ _, _ => by
    rw [hnp] at hp; cases hp
  | _, _, _, _, _, _, _, _, .consPtr hp _ _ _, .consInline hnp _ _, _ => by
    rw [hnp] at hp; cases hp

end

end BigValueRel

/-! ## Section 2: `BState` Monotonicity, `BigLoweredWorld`, Helper Membership, and `bigCoreProgram` -/

section WorldAndFragment

/-- Monotonicity on the 25 BigNat-specific boolean demand flags in `BigNatLower.BState`. -/
structure BFlagsLe (s₁ s₂ : BState) : Prop where
  needBigNat : s₁.needBigNat = true → s₂.needBigNat = true
  needKlimbsToObj : s₁.needKlimbsToObj = true → s₂.needKlimbsToObj = true
  needU64ToObj : s₁.needU64ToObj = true → s₂.needU64ToObj = true
  needObjToKlimbs : s₁.needObjToKlimbs = true → s₂.needObjToKlimbs = true
  needObjToField : s₁.needObjToField = true → s₂.needObjToField = true
  needObjToU32 : s₁.needObjToU32 = true → s₂.needObjToU32 = true
  needObjToU64 : s₁.needObjToU64 = true → s₂.needObjToU64 = true
  needObjNatBeq : s₁.needObjNatBeq = true → s₂.needObjNatBeq = true
  needObjNatBle : s₁.needObjNatBle = true → s₂.needObjNatBle = true
  needObjNatBlt : s₁.needObjNatBlt = true → s₂.needObjNatBlt = true
  needObjNatPred : s₁.needObjNatPred = true → s₂.needObjNatPred = true
  needObjNatAdd : s₁.needObjNatAdd = true → s₂.needObjNatAdd = true
  needObjNatSub : s₁.needObjNatSub = true → s₂.needObjNatSub = true
  needObjNatMul : s₁.needObjNatMul = true → s₂.needObjNatMul = true
  needObjNatDiv : s₁.needObjNatDiv = true → s₂.needObjNatDiv = true
  needObjNatMod : s₁.needObjNatMod = true → s₂.needObjNatMod = true
  needObjNatGcd : s₁.needObjNatGcd = true → s₂.needObjNatGcd = true
  needObjNatLand : s₁.needObjNatLand = true → s₂.needObjNatLand = true
  needObjNatLor : s₁.needObjNatLor = true → s₂.needObjNatLor = true
  needObjNatXor : s₁.needObjNatXor = true → s₂.needObjNatXor = true
  needObjNatShr : s₁.needObjNatShr = true → s₂.needObjNatShr = true
  needObjLowU8 : s₁.needObjLowU8 = true → s₂.needObjLowU8 = true
  needObjLowU16 : s₁.needObjLowU16 = true → s₂.needObjLowU16 = true
  needObjLowU32 : s₁.needObjLowU32 = true → s₂.needObjLowU32 = true
  needObjLowU64 : s₁.needObjLowU64 = true → s₂.needObjLowU64 = true

theorem BFlagsLe.refl (s : BState) : BFlagsLe s s where
  needBigNat := id; needKlimbsToObj := id; needU64ToObj := id; needObjToKlimbs := id
  needObjToField := id; needObjToU32 := id; needObjToU64 := id; needObjNatBeq := id
  needObjNatBle := id; needObjNatBlt := id; needObjNatPred := id; needObjNatAdd := id
  needObjNatSub := id; needObjNatMul := id; needObjNatDiv := id; needObjNatMod := id
  needObjNatGcd := id; needObjNatLand := id; needObjNatLor := id; needObjNatXor := id
  needObjNatShr := id; needObjLowU8 := id; needObjLowU16 := id; needObjLowU32 := id
  needObjLowU64 := id

theorem BFlagsLe.withBase (s : BState) (b : TState) : BFlagsLe s { s with base := b } where
  needBigNat := id; needKlimbsToObj := id; needU64ToObj := id; needObjToKlimbs := id
  needObjToField := id; needObjToU32 := id; needObjToU64 := id; needObjNatBeq := id
  needObjNatBle := id; needObjNatBlt := id; needObjNatPred := id; needObjNatAdd := id
  needObjNatSub := id; needObjNatMul := id; needObjNatDiv := id; needObjNatMod := id
  needObjNatGcd := id; needObjNatLand := id; needObjNatLor := id; needObjNatXor := id
  needObjNatShr := id; needObjLowU8 := id; needObjLowU16 := id; needObjLowU32 := id
  needObjLowU64 := id

theorem BFlagsLe.withBase2 (s : BState) (b₁ b₂ : TState) :
    BFlagsLe { s with base := b₁ } { s with base := b₂ } where
  needBigNat := id; needKlimbsToObj := id; needU64ToObj := id; needObjToKlimbs := id
  needObjToField := id; needObjToU32 := id; needObjToU64 := id; needObjNatBeq := id
  needObjNatBle := id; needObjNatBlt := id; needObjNatPred := id; needObjNatAdd := id
  needObjNatSub := id; needObjNatMul := id; needObjNatDiv := id; needObjNatMod := id
  needObjNatGcd := id; needObjNatLand := id; needObjNatLor := id; needObjNatXor := id
  needObjNatShr := id; needObjLowU8 := id; needObjLowU16 := id; needObjLowU32 := id
  needObjLowU64 := id

theorem BFlagsLe.trans {s₁ s₂ s₃ : BState} (h12 : BFlagsLe s₁ s₂) (h23 : BFlagsLe s₂ s₃) :
    BFlagsLe s₁ s₃ where
  needBigNat := fun h => h23.needBigNat (h12.needBigNat h)
  needKlimbsToObj := fun h => h23.needKlimbsToObj (h12.needKlimbsToObj h)
  needU64ToObj := fun h => h23.needU64ToObj (h12.needU64ToObj h)
  needObjToKlimbs := fun h => h23.needObjToKlimbs (h12.needObjToKlimbs h)
  needObjToField := fun h => h23.needObjToField (h12.needObjToField h)
  needObjToU32 := fun h => h23.needObjToU32 (h12.needObjToU32 h)
  needObjToU64 := fun h => h23.needObjToU64 (h12.needObjToU64 h)
  needObjNatBeq := fun h => h23.needObjNatBeq (h12.needObjNatBeq h)
  needObjNatBle := fun h => h23.needObjNatBle (h12.needObjNatBle h)
  needObjNatBlt := fun h => h23.needObjNatBlt (h12.needObjNatBlt h)
  needObjNatPred := fun h => h23.needObjNatPred (h12.needObjNatPred h)
  needObjNatAdd := fun h => h23.needObjNatAdd (h12.needObjNatAdd h)
  needObjNatSub := fun h => h23.needObjNatSub (h12.needObjNatSub h)
  needObjNatMul := fun h => h23.needObjNatMul (h12.needObjNatMul h)
  needObjNatDiv := fun h => h23.needObjNatDiv (h12.needObjNatDiv h)
  needObjNatMod := fun h => h23.needObjNatMod (h12.needObjNatMod h)
  needObjNatGcd := fun h => h23.needObjNatGcd (h12.needObjNatGcd h)
  needObjNatLand := fun h => h23.needObjNatLand (h12.needObjNatLand h)
  needObjNatLor := fun h => h23.needObjNatLor (h12.needObjNatLor h)
  needObjNatXor := fun h => h23.needObjNatXor (h12.needObjNatXor h)
  needObjNatShr := fun h => h23.needObjNatShr (h12.needObjNatShr h)
  needObjLowU8 := fun h => h23.needObjLowU8 (h12.needObjLowU8 h)
  needObjLowU16 := fun h => h23.needObjLowU16 (h12.needObjLowU16 h)
  needObjLowU32 := fun h => h23.needObjLowU32 (h12.needObjLowU32 h)
  needObjLowU64 := fun h => h23.needObjLowU64 (h12.needObjLowU64 h)

/-- State monotonicity for `BLowerM` computations that do not emit lifted join points. -/
structure BStateLe (s₁ s₂ : BState) : Prop where
  base : TStateLe s₁.base s₂.base
  flags : BFlagsLe s₁ s₂

theorem BStateLe.refl (s : BState) : BStateLe s s :=
  ⟨TStateLe.refl _, BFlagsLe.refl _⟩

theorem BStateLe.trans {s₁ s₂ s₃ : BState} (h1 : BStateLe s₁ s₂) (h2 : BStateLe s₂ s₃) :
    BStateLe s₁ s₃ :=
  ⟨h1.base.trans h2.base, h1.flags.trans h2.flags⟩

/-- State monotonicity for `BLowerM` code computations that may append lifted join points. -/
structure BCodeStateLe (s₁ s₂ : BState) : Prop where
  base : TCodeStateLe s₁.base s₂.base
  flags : BFlagsLe s₁ s₂

theorem BCodeStateLe.refl (s : BState) : BCodeStateLe s s :=
  ⟨TCodeStateLe.refl _, BFlagsLe.refl _⟩

theorem BCodeStateLe.trans {s₁ s₂ s₃ : BState}
    (h1 : BCodeStateLe s₁ s₂) (h2 : BCodeStateLe s₂ s₃) : BCodeStateLe s₁ s₃ :=
  ⟨h1.base.trans h2.base, h1.flags.trans h2.flags⟩

theorem BStateLe.toCodeLe {s₁ s₂ : BState} (h : BStateLe s₁ s₂) : BCodeStateLe s₁ s₂ :=
  ⟨h.base.toCodeLe, h.flags⟩

/-- Exact list of non-inline `Obj ↔ BigNat/Scalar` and fast-path helpers appended by
`BigNatLower.lowerProgramWithBigNat` on a non-empty plan. -/
def objUnboxHelpersOf (st : BState) : List Lower.Fn :=
  let d := st.base.demand
  let needBigNat := st.needBigNat
  (if st.needKlimbsToObj || (d.needDataCoerce && needBigNat) then [klimbsSingleToObjFn, klimbsToObjFn] else []) ++
  (if st.needU64ToObj || (d.needDataCoerce && needBigNat) then [u64ToObjFn] else []) ++
  (if st.needObjToKlimbs || (d.needDataCoerce && needBigNat) then [objToKlimbsFn] else []) ++
  (if st.needObjToField || (d.needDataCoerce && needBigNat) then [objToFieldFn] else []) ++
  (if st.needObjToU32 || (d.needDataCoerce && needBigNat && d.needU32OfField) then [objToU32Fn] else []) ++
  (if st.needObjToU64 || (d.needDataCoerce && needBigNat) then [objToU64Fn] else []) ++
  (if st.needObjNatBeq then [objNatBeqFn] else []) ++
  (if st.needObjNatBle then [objNatBleFn] else []) ++
  (if st.needObjNatBlt then [objNatBltFn] else []) ++
  (if st.needObjNatPred then [objNatPredFn] else []) ++
  (if st.needObjNatAdd then [objAddNNFn, objNatAddFn] else []) ++
  (if st.needObjNatSub then [objNatSubFn] else []) ++
  (if st.needObjNatMul then [objMulU32Fn, objMulNNFn, objNatMulFn] else []) ++
  (if st.needObjNatDiv then [objDivNNFn, objNatDivFn] else []) ++
  (if st.needObjNatMod then [objModNNFn, objNatModFn] else []) ++
  (if st.needObjNatGcd then [objNatGcdFn] else []) ++
  (if st.needObjNatLand then [objNatBitFn "obj_nat_land" "UInt64::and" "KernelPrim::klimbs_land"] else []) ++
  (if st.needObjNatLor then [objNatBitFn "obj_nat_lor" "UInt64::or" "KernelPrim::klimbs_lor"] else []) ++
  (if st.needObjNatXor then [objNatBitFn "obj_nat_xor" "UInt64::xor" "KernelPrim::klimbs_xor"] else []) ++
  (if st.needObjNatShr then [objNatShrFn] else []) ++
  (if st.needObjLowU8 then [objLowU8Fn] else []) ++
  (if st.needObjLowU16 then [objLowU16Fn] else []) ++
  (if st.needObjLowU32 then [objLowU32Fn] else []) ++
  (if st.needObjLowU64 then [objLowU64Fn] else [])

section BigLoweredWorldDef

/-- Predicate deciding whether a lowered function name is NOT replaced by an external
bound chip (`funName fid` or `slowFunName fid` for some `fid ∈ boundFids`). -/
def isUnboundFnName (boundFids : List FunId) (nm : String) : Prop :=
  ∀ fid ∈ boundFids, nm ≠ funName fid ∧ nm ≠ slowFunName fid

theorem isUnboundFnName_nil (nm : String) : isUnboundFnName [] nm :=
  fun _ h => nomatch h

theorem isUnboundFnName_of_head?_ne_f {boundFids : List FunId} {nm : String}
    (hne : nm.toList.head? ≠ some 'f') : isUnboundFnName boundFids nm := by
  intro fid _
  constructor
  · intro h; subst h; simp [funName, String.toList_ofList] at hne
  · intro h; subst h; simp [slowFunName, String.toList_ofList] at hne

private theorem natDigits_inj_b {i j : Nat} (h : natDigits i = natDigits j) : i = j :=
  localName_inj (by unfold localName; rw [h])

private theorem natDigits_ne_w_b : ∀ n c, c ∈ natDigits n → c ≠ 'w' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    have hdig : ∀ k : Fin 10, Nat.digitChar k.1 ≠ 'w' := by decide
    unfold natDigits at hc
    split at hc
    · rename_i hlt
      simp only [List.mem_singleton] at hc
      subst hc
      exact hdig ⟨n, hlt⟩
    · rename_i hge
      rcases List.mem_append.mp hc with h1 | h2
      · exact ih (n / 10) (by omega) c h1
      · simp only [List.mem_singleton] at h2
        subst h2
        exact hdig ⟨n % 10, Nat.mod_lt _ (by omega)⟩

theorem funName_inj_b {f g : FunId} (h : funName f = funName g) : f = g := by
  have h1 := congrArg String.toList h
  simp only [funName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj_b h1

theorem slowFunName_inj_b {f g : FunId} (h : slowFunName f = slowFunName g) : f = g := by
  have h1 := congrArg String.toList h
  simp only [slowFunName, String.toList_ofList, List.cons_append, List.cons.injEq, true_and] at h1
  exact natDigits_inj_b (List.append_cancel_right h1)

theorem funName_ne_slowFunName_b (f g : FunId) : funName f ≠ slowFunName g := by
  intro h
  have h1 := congrArg String.toList h
  simp only [funName, slowFunName, String.toList_ofList, List.cons_append, List.cons.injEq, true_and] at h1
  have hw : 'w' ∈ natDigits g ++ ['_', 's', 'l', 'o', 'w'] := by simp
  rw [← h1] at hw
  exact natDigits_ne_w_b f 'w' hw rfl

theorem isUnboundFnName_funName_of_not_mem {boundFids : List FunId} {f : FunId}
    (hf : f ∉ boundFids) : isUnboundFnName boundFids (funName f) := by
  intro g hg
  exact ⟨fun heq => hf (funName_inj_b heq ▸ hg), funName_ne_slowFunName_b f g⟩

theorem isUnboundFnName_slowFunName_of_not_mem {boundFids : List FunId} {f : FunId}
    (hf : f ∉ boundFids) : isUnboundFnName boundFids (slowFunName f) := by
  intro g hg
  exact ⟨fun heq => funName_ne_slowFunName_b g f heq.symm, fun heq => hf (slowFunName_inj_b heq ▸ hg)⟩

variable {F : Type} [Field F] [DecidableEq F]

/-- Tier- and BigNat-aware world hypothesis for a program lowered by
`BigNatLower.lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan)` for some PGO
`profileRows` (untrusted advice: the profile only prunes `ptrEq` fast-path wrappers):
* `byteCheck` whenever `lp.tier ≠ .none`;
* `u64` and `u32Lib` whenever `lp.tier = .u64`;
* `kprim : KernelPrimContracts world` whenever `plan.isEmpty = false`;
* every unbound function in `lp.program.functions` (all functions when `boundFids = []`)
  is bound in `world` under `Prog::<name>`. -/
structure BigLoweredWorld (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan) (world : World F)
    (boundFids : List FunId := []) : Prop where
  lowered : ∃ profileRows : Std.HashMap String Nat,
    lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan)
  byteCheck : lp.tier ≠ .none → ByteCheckSpec world (lp.tier == .u32 || lp.tier == .u64)
  u64 : lp.tier = .u64 → U64Contracts world
  u32Lib : lp.tier = .u64 → U32LibraryContracts world
  kprim : plan.isEmpty = false → KernelPrimContracts world
  hasFn : ∀ g ∈ lp.program.functions, isUnboundFnName boundFids g.name →
    WorldHasFn world (qualified g.name) (g.params.map Prod.fst) (qualifyExprF F g.body)

/-- Discharge `BigLoweredWorld` directly from `TypedWorld.checkTypedWorld` and
`KernelPrimSpec.checkKernelPrimWorld`. -/
theorem bigLoweredWorld_of_check (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {profileRows : Std.HashMap String Nat}
    (hlow : lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan))
    (s : Generic.Source F)
    (hTyped : checkTypedWorld s lp = true)
    (hKp : plan.isEmpty = false → checkKernelPrimWorld s = true) :
    BigLoweredWorld P cert sched lp plan s.world := by
  unfold checkTypedWorld at hTyped
  simp only [Bool.and_eq_true] at hTyped
  obtain ⟨htables, hfuncs⟩ := hTyped
  have hall : ∀ g ∈ lp.program.functions, World.checkFunction s g = true := List.all_eq_true.mp hfuncs
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    cases ht : lp.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htables
      exact TypedGadgets.byteCheckSpec_false_of_check htables
    | u32 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      exact (TypedWorld.u32Contracts_of_check fc.toU32Compatible htables.1 htables.2).u8_from_fields
    | u64 =>
      rw [ht] at htables
      simp only [Bool.and_eq_true] at htables
      exact TypedGadgets.byteCheckSpec_true_of_u64LibraryWorld
        (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htables.1.1) htables.2)
  · intro hu64
    rw [hu64] at htables
    simp only [Bool.and_eq_true] at htables
    exact U64Contracts.ofLibraryWorld
      (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htables.1.1) htables.2)
      fc.toFieldCompatible
  · intro hu64
    rw [hu64] at htables
    simp only [Bool.and_eq_true] at htables
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htables.1.1 htables.1.2
  · intro hne
    exact KernelPrimContracts.ofCheck fc.toFieldCompatible (hKp hne)
  · intro g hg _
    obtain ⟨f, hfind, htp, hparams, hbody⟩ := World.checkFunction_sound (hall g hg)
    have hnoDollar : (qualified g.name).toList.head? ≠ some '$' := by
      simp [qualified, Lower.moduleName]
    have hwf := Gadgets.worldHasFn_of_findFunction? s hnoDollar hfind htp
    rwa [hparams, hbody] at hwf

/-- Discharge `BigLoweredWorld` from `TypedWorld.checkTypedWorld` and
`KernelPrimLink.checkKernelPrimLinkedWorld` (whenever a non-empty plan references `KernelPrim::*`). -/
theorem bigLoweredWorld_of_linkedCheck (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec}
    {profileRows : Std.HashMap String Nat}
    (hlow : lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan))
    (s : Generic.Source F)
    (hTyped : checkTypedWorld s lp = true)
    (hLink : checkKernelPrimLinkedWorld s lp aliasSpec? = true)
    (hUses : plan.isEmpty = false → usesKernelPrimLibrary lp.program.functions = true) :
    BigLoweredWorld P cert sched lp plan s.world :=
  bigLoweredWorld_of_check fc hlow s hTyped fun hne =>
    (checkKernelPrimLinkedWorld_sound hLink).2 (hUses hne)

/-- On the empty-plan fast path (`plan.isEmpty = true`), `BigLoweredWorld` lowers directly
to `TypedBackward.TypedLoweredWorld`. -/
theorem BigLoweredWorld.toTypedLoweredWorld {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan} {world : World F}
    (lw : BigLoweredWorld P cert sched lp plan world) (hEmpty : plan.isEmpty = true) :
    TypedLoweredWorld P cert sched lp world :=
  ⟨lw.lowered.elim fun _ hlowE =>
     ⟨_, BigNatProof.lowerProgramWithBigNat_lowered_of_planEmpty hlowE hEmpty⟩,
   lw.byteCheck, lw.u64, lw.u32Lib, fun g hg => lw.hasFn g hg (isUnboundFnName_nil g.name)⟩

end BigLoweredWorldDef

/-! ### Unpacking `BigNatLower.lowerProgramWithBigNat` on a Non-Empty Plan -/

/-- Exact structural unpacking of `lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan)`
when `plan.isEmpty = false` (for any PGO `profileRows`; the wrapper list is the one pruned by
that profile). -/
theorem bigLowerProgram_inv {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {profileRows : Std.HashMap String Nat}
    (h : lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan))
    (hne : plan.isEmpty = false) :
    let feat := scanFeatures P
    let fast := buildFastRepEnv P cert feat
    let bigPlan := inferBigNatPlanFast P cert sched fast
    let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan, fast }
    let ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
    let repDataId : Shape → Option Nat := fun s => match fast.repOf s with | .data d => some d | _ => none
    let repEnumId : Shape → Option Src.CId := fun s => match fast.repOf s with | .enum ind => some ind | _ => none
    let ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands profileRows
    plan = bigPlan ∧
    bigPlan.isEmpty = false ∧
    (P.ctors.map (·.key)).Nodup ∧
    (objCtorNames P).Nodup ∧
    ∃ (stDatas stFuns stFinal : BState) (fnGroups : List (List Lower.Fn)) (entries : List (Lower.Fn × Rep)),
      stDatas.base.lifted = [] ∧
      (∀ d D ci k fl fi sh, cert.data? d = some D → fast.validDataArr.getD d false = true →
        D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh → cx.dataFieldRep d ci fi sh = .bigNat →
        stDatas.needBigNat = true) ∧
      P.funList.mapM (m := BLowerM)
        (fun (f, fd) => tFunBigE cx f fd (ptrEqWraps.find? (·.fid == f))) stDatas = .ok (fnGroups, stFuns) ∧
      ((List.range P.exports.length).zip P.exports).mapM (m := BLowerM)
        (fun (i, f) => tEntryBigE cx i f) stFuns = .ok (entries, stFinal) ∧
      lp.demand = stFinal.base.demand ∧
      lp.cert = cert ∧
      lp.exportReps = entries.map Prod.snd ∧
      (let d := stFinal.base.demand
       let usesRangeCheck :=
         d.needCheckU56 || d.needCheckU16 || d.needCheckU24 || d.needSubBorrow56 ||
         d.needMul56 || d.needDivMod56
       lp.tier =
         (if !sched.demandLink then .u64
          else if d.needU64Bitwise || stFinal.needBigNat then .u64
          else tableTier feat sched usesRangeCheck)) ∧
      lp.program.functions =
        entries.map Prod.fst ++
        fnGroups.flatten.map Peephole.rewriteFn ++
        (demandedHelpers stFinal.base.demand (lp.tier == .u32 || lp.tier == .u64) ++
          objUnboxHelpersOf stFinal ++
          bigDemandedDataCoerceFns cx stFinal.needBigNat stFinal.base.demand) := by
  let feat := scanFeatures P
  let fast := buildFastRepEnv P cert feat
  let bigPlan := inferBigNatPlanFast P cert sched fast
  have hStep :
      ∀ (fMark : BigRep → BLowerM Unit),
        (∀ r s, ∃ s', fMark r s = .ok ((), s') ∧ s'.base.lifted = s.base.lifted ∧
          (s.needBigNat = true → s'.needBigNat = true) ∧
          (r = .bigNat → s'.needBigNat = true)) →
        (do
          if bigPlan.isEmpty then
            return (← TypedLower.lowerProgram P cert sched profileRows, .empty)
          unless allDistinct (P.ctors.map (·.key)) do
            throw "duplicate constructor key in constructor table"
          unless allDistinct (objCtorNames P) do
            throw "duplicate constructor name in constructor table"
          let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan, fast }
          let ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
          let repDataId (s : Shape) : Option Nat :=
            match fast.repOf s with | .data d => some d | _ => none
          let repEnumId (s : Shape) : Option Src.CId :=
            match fast.repOf s with | .enum ind => some ind | _ => none
          let ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands profileRows
          let ((fns, entriesWithReps), st) ← (do
            for entry in cx.base.cert.datas.zipIdx do
              let D : IxCC.Shape.DataDecl CtorKey := entry.1
              let d : Nat := entry.2
              if cx.fast.validDataArr.getD d false then
                for ((_, fl), ci) in D.ctors.zipIdx do
                  for (sh, fi) in fl.zipIdx do
                    fMark (cx.dataFieldRep d ci fi sh)
            let fnGroups ← P.funList.mapM fun (f, fd) =>
              tFunBigE cx f fd (ptrEqWraps.find? (·.fid == f))
            let entries ← ((List.range P.exports.length).zip P.exports).mapM fun (i, f) => tEntryBigE cx i f
            pure (fnGroups.flatten, entries) : BLowerM _).run {}
          let d := st.base.demand
          let needBigNat := st.needBigNat
          let usesRangeCheck :=
            d.needCheckU56 || d.needCheckU16 || d.needCheckU24 || d.needSubBorrow56 ||
            d.needMul56 || d.needDivMod56
          let tier :=
            if !sched.demandLink then .u64
            else if d.needU64Bitwise || needBigNat then .u64
            else tableTier feat sched usesRangeCheck
          let usePair := tier == .u32 || tier == .u64
          let helpers := demandedHelpers d usePair ++ objUnboxHelpersOf st ++ bigDemandedDataCoerceFns cx needBigNat d
          let enums :=
            TypedLower.enumDecls cx.base ++
            bigDataDecls cx ++
            (if d.needBytes || d.needObj then [Lower.bytesEnumDecl] else []) ++
            (if d.needObj then
              [if needBigNat then objEnumDeclWithBigNat P else Lower.objEnumDecl P]
             else [])
          let fns := fns.map Peephole.rewriteFn
          return ({
            program := { functions := entriesWithReps.map Prod.fst ++ fns ++ helpers, enums }
            tier
            exportReps := entriesWithReps.map Prod.snd
            demand := d
            cert
            exportIsBigNat := P.exports.map fun f => cx.retRep f == .bigNat
          }, bigPlan) : Except String (LoweredProgram × BigNatPlan)) = .ok (lp, plan) →
        let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan, fast }
        let ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
        let repDataId : Shape → Option Nat := fun s => match fast.repOf s with | .data d => some d | _ => none
        let repEnumId : Shape → Option Src.CId := fun s => match fast.repOf s with | .enum ind => some ind | _ => none
        let ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands profileRows
        plan = bigPlan ∧
        bigPlan.isEmpty = false ∧
        (P.ctors.map (·.key)).Nodup ∧
        (objCtorNames P).Nodup ∧
        ∃ (stDatas stFuns stFinal : BState) (fnGroups : List (List Lower.Fn)) (entries : List (Lower.Fn × Rep)),
          stDatas.base.lifted = [] ∧
          (∀ d D ci k fl fi sh, cert.data? d = some D → fast.validDataArr.getD d false = true →
            D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh → cx.dataFieldRep d ci fi sh = .bigNat →
            stDatas.needBigNat = true) ∧
          P.funList.mapM (m := BLowerM)
            (fun (f, fd) => tFunBigE cx f fd (ptrEqWraps.find? (·.fid == f))) stDatas = .ok (fnGroups, stFuns) ∧
          ((List.range P.exports.length).zip P.exports).mapM (m := BLowerM)
            (fun (i, f) => tEntryBigE cx i f) stFuns = .ok (entries, stFinal) ∧
          lp.demand = stFinal.base.demand ∧
          lp.cert = cert ∧
          lp.exportReps = entries.map Prod.snd ∧
          (let d := stFinal.base.demand
           let usesRangeCheck :=
             d.needCheckU56 || d.needCheckU16 || d.needCheckU24 || d.needSubBorrow56 ||
             d.needMul56 || d.needDivMod56
           lp.tier =
             (if !sched.demandLink then .u64
              else if d.needU64Bitwise || stFinal.needBigNat then .u64
              else tableTier feat sched usesRangeCheck)) ∧
          lp.program.functions =
            entries.map Prod.fst ++
            fnGroups.flatten.map Peephole.rewriteFn ++
            (demandedHelpers stFinal.base.demand (lp.tier == .u32 || lp.tier == .u64) ++
              objUnboxHelpersOf stFinal ++
              bigDemandedDataCoerceFns cx stFinal.needBigNat stFinal.base.demand) := by
    intro fMark hMark hrun
    cases hemp : bigPlan.isEmpty with
    | true =>
      simp only [hemp, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hrun
      cases htl : TypedLower.lowerProgram P cert sched profileRows with
      | error e => simp [htl] at hrun
      | ok lp0 =>
        simp only [htl, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨_, rfl⟩ := hrun
        have hemp0 : BigNatPlan.empty.isEmpty = true := rfl
        rw [hemp0] at hne; cases hne
    | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hrun
      by_cases hk : allDistinct (P.ctors.map (·.key)) = true
      · simp only [hk, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hrun
        by_cases hn : allDistinct (objCtorNames P) = true
        · simp only [hn, ↓reduceIte] at hrun
          set cx : BigCx := { base := { P, cert, feat, sched }, bigPlan, fast }
          set ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
          set repDataId : Shape → Option Nat := fun s => match fast.repOf s with | .data d => some d | _ => none
          set repEnumId : Shape → Option Src.CId := fun s => match fast.repOf s with | .enum ind => some ind | _ => none
          set ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands profileRows
          have hForS : ∀ {α : Type} (xs : List α) (hit : α → Prop) (body : α → BLowerM (ForInStep PUnit)),
              (∀ a s, ∃ s', body a s = .ok (ForInStep.yield PUnit.unit, s') ∧
                s'.base.lifted = s.base.lifted ∧
                (s.needBigNat = true → s'.needBigNat = true) ∧
                (hit a → s'.needBigNat = true)) →
              ∀ s, ∃ s', (forIn xs PUnit.unit (fun a _ => body a) : BLowerM PUnit) s =
                .ok (PUnit.unit, s') ∧ s'.base.lifted = s.base.lifted ∧
                (s.needBigNat = true → s'.needBigNat = true) ∧
                ((∃ a ∈ xs, hit a) → s'.needBigNat = true) := by
            intro α xs hit body hbody
            induction xs with
            | nil => intro s; exact ⟨s, rfl, rfl, id, fun ⟨_, hm, _⟩ => by cases hm⟩
            | cons a tl ih =>
              intro s
              obtain ⟨s1, h1, hlf1, hm1, hh1⟩ := hbody a s
              obtain ⟨s2, h2, hlf2, hm2, hh2⟩ := ih s1
              refine ⟨s2, ?_, hlf2.trans hlf1, fun hb => hm2 (hm1 hb), ?_⟩
              · simp only [forIn, List.forIn'_cons, bind, StateT.bind, Except.bind, h1]
                exact h2
              · rintro ⟨x, hx, hhit⟩
                rcases List.mem_cons.mp hx with rfl | htl
                · exact hm2 (hh1 hhit)
                · exact hh2 ⟨x, htl, hhit⟩
          have hDatas : ∃ stDatas : BState,
              (forIn (cert.datas.zipIdx) PUnit.unit fun entry _ =>
                if fast.validDataArr.getD entry.2 false = true then
                  StateT.bind
                    (forIn entry.1.ctors.zipIdx PUnit.unit fun x _ =>
                      match x with
                      | ((_, fl), ci) =>
                        StateT.bind
                          (forIn fl.zipIdx PUnit.unit fun sf _ =>
                            match sf with
                            | (sh, fi) =>
                              StateT.bind (fMark (cx.dataFieldRep entry.2 ci fi sh)) fun _ =>
                                StateT.pure (ForInStep.yield PUnit.unit))
                          fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                    fun _ => StateT.pure (ForInStep.yield PUnit.unit)
                else StateT.pure (ForInStep.yield PUnit.unit) : BLowerM PUnit) {} =
                .ok (PUnit.unit, stDatas) ∧
              stDatas.base.lifted = [] ∧
              (∀ d D ci k fl fi sh, cert.data? d = some D → fast.validDataArr.getD d false = true →
                D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh → cx.dataFieldRep d ci fi sh = .bigNat →
                stDatas.needBigNat = true) := by
            obtain ⟨stDatas, hEq, hlf, _, hhit⟩ := hForS cert.datas.zipIdx
              (fun entry => fast.validDataArr.getD entry.2 false = true ∧
                ∃ x ∈ entry.1.ctors.zipIdx, ∃ sf ∈ x.1.2.zipIdx,
                  cx.dataFieldRep entry.2 x.2 sf.2 sf.1 = .bigNat)
              (fun entry =>
                if fast.validDataArr.getD entry.2 false = true then
                  StateT.bind
                    (forIn entry.1.ctors.zipIdx PUnit.unit fun x _ =>
                      match x with
                      | ((_, fl), ci) =>
                        StateT.bind
                          (forIn fl.zipIdx PUnit.unit fun sf _ =>
                            match sf with
                            | (sh, fi) =>
                              StateT.bind (fMark (cx.dataFieldRep entry.2 ci fi sh)) fun _ =>
                                StateT.pure (ForInStep.yield PUnit.unit))
                          fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                    fun _ => StateT.pure (ForInStep.yield PUnit.unit)
                else StateT.pure (ForInStep.yield PUnit.unit))
              (fun entry s => by
                by_cases hv : fast.validDataArr.getD entry.2 false = true
                · simp only [hv, ↓reduceIte]
                  obtain ⟨s2, h2eq, hlf2, hm2, hh2⟩ := hForS entry.1.ctors.zipIdx
                    (fun x => ∃ sf ∈ x.1.2.zipIdx, cx.dataFieldRep entry.2 x.2 sf.2 sf.1 = .bigNat)
                    (fun x => match x with
                      | ((_, fl), ci) =>
                        StateT.bind
                          (forIn fl.zipIdx PUnit.unit fun sf _ =>
                            match sf with
                            | (sh, fi) =>
                              StateT.bind (fMark (cx.dataFieldRep entry.2 ci fi sh)) fun _ =>
                                StateT.pure (ForInStep.yield PUnit.unit))
                          fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                    (fun x s0 => by
                      rcases x with ⟨⟨k0, fl⟩, ci⟩
                      obtain ⟨s3, h3eq, hlf3, hm3, hh3⟩ := hForS fl.zipIdx
                        (fun sf => cx.dataFieldRep entry.2 ci sf.2 sf.1 = .bigNat)
                        (fun sf => match sf with
                          | (sh, fi) =>
                            StateT.bind (fMark (cx.dataFieldRep entry.2 ci fi sh)) fun _ =>
                              StateT.pure (ForInStep.yield PUnit.unit))
                        (fun sf s1 => by
                          rcases sf with ⟨sh, fi⟩
                          obtain ⟨s4, hm, hlf4, hmo4, hbn4⟩ := hMark (cx.dataFieldRep entry.2 ci fi sh) s1
                          exact ⟨s4, by simp [StateT.bind, StateT.pure, hm], hlf4, hmo4, hbn4⟩) s0
                      exact ⟨s3, by simp [StateT.bind, StateT.pure, h3eq], hlf3, hm3, hh3⟩) s
                  exact ⟨s2, by simp [StateT.bind, StateT.pure, h2eq], hlf2, hm2, fun ⟨_, hex⟩ => hh2 hex⟩
                · refine ⟨s, ?_, rfl, id, fun ⟨hv', _⟩ => False.elim (hv hv')⟩
                  rw [ite_eq_right hv]; rfl) {}
            refine ⟨stDatas, hEq, hlf, fun d D ci k fl fi sh hD hv hc hsh hbig => ?_⟩
            have hdLt : d < cert.datas.length := (List.getElem?_eq_some_iff.mp hD).1
            have hdGet := (List.getElem?_eq_some_iff.mp hD).2
            have hmemD : (D, d) ∈ cert.datas.zipIdx :=
              List.mem_of_getElem? (show (cert.datas.zipIdx)[d]? = some (D, d) by simp [hdLt, hdGet])
            have hciLt : ci < D.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
            have hciGet := (List.getElem?_eq_some_iff.mp hc).2
            have hmemC : ((k, fl), ci) ∈ D.ctors.zipIdx :=
              List.mem_of_getElem? (show (D.ctors.zipIdx)[ci]? = some ((k, fl), ci) by simp [hciLt, hciGet])
            have hfiLt : fi < fl.length := (List.getElem?_eq_some_iff.mp hsh).1
            have hfiGet := (List.getElem?_eq_some_iff.mp hsh).2
            have hmemF : (sh, fi) ∈ fl.zipIdx :=
              List.mem_of_getElem? (show (fl.zipIdx)[fi]? = some (sh, fi) by simp [hfiLt, hfiGet])
            exact hhit ⟨(D, d), hmemD, hv, ((k, fl), ci), hmemC, (sh, fi), hmemF, hbig⟩
          obtain ⟨stDatas, hDatasEq, hDatasLifted, hDatasMarkBig⟩ := hDatas
          simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at hrun
          rw [hDatasEq] at hrun
          simp only at hrun
          cases hfg : P.funList.mapM (m := BLowerM)
              (fun (f, fd) => tFunBigE cx f fd (ptrEqWraps.find? (·.fid == f))) stDatas with
          | error err => simp [hfg] at hrun
          | ok res1 =>
            rcases res1 with ⟨fnGroups, stFuns⟩
            simp only [hfg] at hrun
            cases hen : ((List.range P.exports.length).zip P.exports).mapM (m := BLowerM)
                (fun (i, f) => tEntryBigE cx i f) stFuns with
            | error err => simp [hen] at hrun
            | ok res2 =>
              rcases res2 with ⟨entries, stFinal⟩
              simp only [hen, Except.ok.injEq, Prod.mk.injEq] at hrun
              obtain ⟨rfl, rfl⟩ := hrun
              exact ⟨rfl, rfl, (allDistinct_iff_nodup _).mp hk, (allDistinct_iff_nodup _).mp hn,
                stDatas, stFuns, stFinal, fnGroups, entries, hDatasLifted, hDatasMarkBig, hfg, hen,
                rfl, rfl, rfl, rfl, rfl⟩
        · have hnf : allDistinct (objCtorNames P) = false := Bool.eq_false_iff.mpr hn
          simp [hnf, throw, throwThe, MonadExceptOf.throw] at hrun
      · have hkf : allDistinct (P.ctors.map (·.key)) = false := Bool.eq_false_iff.mpr hk
        simp [hkf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrun
  exact hStep _ (fun r s => by cases r with
    | bigNat => exact ⟨_, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    | base rb => cases rb <;> exact ⟨_, rfl, rfl, id, fun h => by cases h⟩) h

/-- Bundled final lowering witness extracted from `bigLowerProgram_inv`. -/
structure BigProgramState (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (plan : BigNatPlan) where
  stDatas : BState
  stFuns : BState
  stFinal : BState
  fnGroups : List (List Lower.Fn)
  entries : List (Lower.Fn × Rep)
  /-- The PGO profile the program was lowered under (untrusted advice: it only prunes `ptrEq`
  fast-path wrappers, see `PtrEqReflect.buildPtrEqWraps_mem_of_profileRows`). -/
  profileRows : Std.HashMap String Nat := {}
  planEq : plan = inferBigNatPlanFast P cert sched (bigFast P cert)
  planNe : plan.isEmpty = false
  keysNd : (P.ctors.map (·.key)).Nodup
  namesNd : (objCtorNames P).Nodup
  liftedDatas : stDatas.base.lifted = []
  hDatasMarkBig :
    ∀ d D ci k fl fi sh, cert.data? d = some D → (bigFast P cert).validDataArr.getD d false = true →
      D.ctors[ci]? = some (k, fl) → fl[fi]? = some sh →
      bigDataFieldRep plan (bigFast P cert) d ci fi sh = .bigNat →
      stDatas.needBigNat = true
  hFuns :
    let feat := scanFeatures P
    let fast := bigFast P cert
    let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    let ptrEqCands := PtrEqReflect.discoverPtrEqCands P cert
    let repDataId : Shape → Option Nat := fun s => match fast.repOf s with | .data d => some d | _ => none
    let repEnumId : Shape → Option Src.CId := fun s => match fast.repOf s with | .enum ind => some ind | _ => none
    let ptrEqWraps := PtrEqReflect.buildPtrEqWraps P cert sched fast.isPtrData repDataId repEnumId ptrEqCands profileRows
    P.funList.mapM (m := BLowerM)
      (fun (f, fd) => tFunBigE cx f fd (ptrEqWraps.find? (·.fid == f))) stDatas = .ok (fnGroups, stFuns)
  hEntries :
    let feat := scanFeatures P
    let fast := bigFast P cert
    let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    ((List.range P.exports.length).zip P.exports).mapM (m := BLowerM)
      (fun (i, f) => tEntryBigE cx i f) stFuns = .ok (entries, stFinal)
  hDemand : lp.demand = stFinal.base.demand
  hCert : lp.cert = cert
  hExportReps : lp.exportReps = entries.map Prod.snd
  hTier :
    let d := stFinal.base.demand
    let usesRangeCheck :=
      d.needCheckU56 || d.needCheckU16 || d.needCheckU24 || d.needSubBorrow56 ||
      d.needMul56 || d.needDivMod56
    lp.tier =
      (if !sched.demandLink then .u64
       else if d.needU64Bitwise || stFinal.needBigNat then .u64
       else tableTier (scanFeatures P) sched usesRangeCheck)
  hFuncs :
    let feat := scanFeatures P
    let fast := bigFast P cert
    let cx : BigCx := { base := { P, cert, feat, sched }, bigPlan := plan, fast }
    lp.program.functions =
      entries.map Prod.fst ++
      fnGroups.flatten.map Peephole.rewriteFn ++
      (demandedHelpers stFinal.base.demand (lp.tier == .u32 || lp.tier == .u64) ++
        objUnboxHelpersOf stFinal ++
        bigDemandedDataCoerceFns cx stFinal.needBigNat stFinal.base.demand)

theorem bigProgramState_of_lowered {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (h : ∃ profileRows : Std.HashMap String Nat,
      lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan))
    (hne : plan.isEmpty = false) : Nonempty (BigProgramState P cert sched lp plan) := by
  obtain ⟨profileRows, h⟩ := h
  obtain ⟨hplan, hne', hkeys, hnd, stDatas, stFuns, stFinal, fnGroups, entries,
    hlf, hdm, hfg, hen, hdem, hcert, hexp, htier, hfuncs⟩ := bigLowerProgram_inv h hne
  subst hplan
  exact ⟨⟨stDatas, stFuns, stFinal, fnGroups, entries, profileRows, rfl, hne', hkeys, hnd, hlf,
    hdm, hfg, hen, hdem, hcert, hexp, htier, hfuncs⟩⟩

/-! ### Tier Consequences and Helper Membership on `BigProgramState` -/

theorem BigProgramState.tier_ne_none_of_usesRangeCheck {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (ps : BigProgramState P cert sched lp plan)
    (hrc : (lp.demand.needCheckU56 || lp.demand.needCheckU16 || lp.demand.needCheckU24 ||
            lp.demand.needSubBorrow56 || lp.demand.needMul56 || lp.demand.needDivMod56) = true) :
    lp.tier ≠ .none := by
  have ht := ps.hTier
  dsimp only at ht
  rw [← ps.hDemand, hrc] at ht
  rw [ht]
  by_cases hdl : sched.demandLink = true
  · simp only [hdl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : (lp.demand.needU64Bitwise || ps.stFinal.needBigNat) = true
    · simp [hu]
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, tableTier]
      split
      · simp
      · split
        · simp
        · simp only [Bool.or_true, ↓reduceIte]
          cases sched.rangeCheck <;> simp
  · simp [hdl]

theorem BigProgramState.tier_eq_u64_of_needU64 {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (ps : BigProgramState P cert sched lp plan)
    (hu : lp.demand.needU64Bitwise = true ∨ ps.stFinal.needBigNat = true) :
    lp.tier = .u64 := by
  have ht := ps.hTier
  dsimp only at ht
  rw [← ps.hDemand] at ht
  have hor : (lp.demand.needU64Bitwise || ps.stFinal.needBigNat) = true := by
    rcases hu with h | h <;> simp [h]
  rw [ht, hor]
  by_cases hdl : sched.demandLink = true <;> simp [hdl]

theorem BigProgramState.hasHelper {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {g : Lower.Fn} (hg : g ∈ demandedHelpers lp.demand (lp.tier == .u32 || lp.tier == .u64))
    (hhead : g.name.toList.head? ≠ some 'f' := by decide) :
    WorldHasFn world (qualified g.name) (g.params.map Prod.fst) (qualifyExprF F g.body) := by
  apply lw.hasFn g _ (isUnboundFnName_of_head?_ne_f hhead)
  rw [ps.hFuncs, ← ps.hDemand]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hg))

theorem BigProgramState.hasObjHelper {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    {g : Lower.Fn} (hg : g ∈ objUnboxHelpersOf ps.stFinal)
    (hhead : g.name.toList.head? ≠ some 'f' := by decide) :
    WorldHasFn world (qualified g.name) (g.params.map Prod.fst) (qualifyExprF F g.body) := by
  apply lw.hasFn g _ (isUnboundFnName_of_head?_ne_f hhead)
  rw [ps.hFuncs]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hg))

private theorem mem_demandedHelpers_checkU8 {d : Demand} {usePair : Bool}
    (h : d.needCheckU56 = true ∨ d.needMul56 = true ∨ d.needDivMod56 = true) :
    checkU8Fn usePair ∈ demandedHelpers d usePair := by
  have hor : (d.needCheckU56 || d.needMul56 || d.needDivMod56) = true := by
    rcases h with h | h | h <;> simp [h]
  unfold demandedHelpers; simp [hor]

private theorem mem_demandedHelpers_checkU56 {d : Demand} {usePair : Bool}
    (h : d.needCheckU56 = true ∨ d.needMul56 = true ∨ d.needDivMod56 = true) :
    checkU56Fn usePair ∈ demandedHelpers d usePair := by
  have hor : (d.needCheckU56 || d.needMul56 || d.needDivMod56) = true := by
    rcases h with h | h | h <;> simp [h]
  unfold demandedHelpers; simp [hor]

private theorem mem_demandedHelpers_checkU16 {d : Demand} {usePair : Bool}
    (h : d.needCheckU16 = true) :
    checkU16Fn usePair ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_checkU24 {d : Demand} {usePair : Bool}
    (h : d.needCheckU24 = true ∨ d.needMul56 = true) :
    checkU24Fn usePair ∈ demandedHelpers d usePair := by
  have hor : (d.needCheckU24 || d.needMul56) = true := by
    rcases h with h | h <;> simp [h]
  unfold demandedHelpers; simp [hor]

private theorem mem_demandedHelpers_subBorrow56 {d : Demand} {usePair : Bool}
    (h : d.needSubBorrow56 = true) :
    subBorrow56Fn usePair ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_subBorrowU8 {d : Demand} {usePair : Bool}
    (h : d.needSubBorrow56 = true) :
    subBorrowU8Fn usePair ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_subBorrowU16 {d : Demand} {usePair : Bool}
    (h : d.needSubBorrow56 = true) :
    subBorrowU16Fn usePair ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_subBorrowU32 {d : Demand} {usePair : Bool}
    (h : d.needSubBorrow56 = true) :
    subBorrowU32Fn usePair ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_split32_24 {d : Demand} {usePair : Bool}
    (h : d.needMul56 = true) :
    split32_24Fn usePair ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_mul56 {d : Demand} {usePair : Bool}
    (h : d.needMul56 = true) :
    mul56Fn ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_divmod56 {d : Demand} {usePair : Bool}
    (h : d.needDivMod56 = true) :
    divmod56Fn ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_divmodU8 {d : Demand} {usePair : Bool}
    (h : d.needDivMod56 = true) :
    divmodU8Fn usePair ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_divmod256_56 {d : Demand} {usePair : Bool}
    (h : d.needDivMod56 = true) :
    divmod256_56Fn usePair ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_divmodSmall56 {d : Demand} {usePair : Bool}
    (h : d.needDivMod56 = true) :
    divmodSmall56Fn usePair ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_pow56Loop {d : Demand} {usePair : Bool}
    (h : d.needPow56 = true) :
    pow56LoopFn ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_pow56 {d : Demand} {usePair : Bool}
    (h : d.needPow56 = true) :
    pow56Fn ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_gcd56 {d : Demand} {usePair : Bool}
    (h : d.needGcd56 = true) :
    gcd56Fn ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_shl56 {d : Demand} {usePair : Bool}
    (h : d.needShl56 = true) :
    shl56Fn ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

private theorem mem_demandedHelpers_shr56 {d : Demand} {usePair : Bool}
    (h : d.needShr56 = true) :
    shr56Fn ∈ demandedHelpers d usePair := by
  unfold demandedHelpers; simp [h]

section HelperAccessors

variable {F : Type} [Field F] [DecidableEq F]
variable {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
  {lp : LoweredProgram} {plan : BigNatPlan} {world : World F} {boundFids : List FunId}

theorem BigProgramState.hasCheckU8 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (h : lp.demand.needCheckU56 = true ∨ lp.demand.needMul56 = true ∨ lp.demand.needDivMod56 = true) :
    WorldHasFn world (qualified "check_u8") ["x"]
      (qualifyExprF F (checkU8Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  ps.hasHelper lw (mem_demandedHelpers_checkU8 h)
    (hhead := by cases (lp.tier == .u32 || lp.tier == .u64) <;> decide)

theorem BigProgramState.hasCheckU56 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (h : lp.demand.needCheckU56 = true ∨ lp.demand.needMul56 = true ∨ lp.demand.needDivMod56 = true) :
    WorldHasFn world (qualified "check_u56") ["x"]
      (qualifyExprF F (checkU56Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  ps.hasHelper lw (mem_demandedHelpers_checkU56 h)
    (hhead := by cases (lp.tier == .u32 || lp.tier == .u64) <;> decide)

theorem BigProgramState.hasCheckU16 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needCheckU16 = true) :
    WorldHasFn world (qualified "check_u16") ["x"]
      (qualifyExprF F (checkU16Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  ps.hasHelper lw (mem_demandedHelpers_checkU16 h)
    (hhead := by cases (lp.tier == .u32 || lp.tier == .u64) <;> decide)

theorem BigProgramState.hasCheckU24 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (h : lp.demand.needCheckU24 = true ∨ lp.demand.needMul56 = true) :
    WorldHasFn world (qualified "check_u24") ["x"]
      (qualifyExprF F (checkU24Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  ps.hasHelper lw (mem_demandedHelpers_checkU24 h)
    (hhead := by cases (lp.tier == .u32 || lp.tier == .u64) <;> decide)

theorem BigProgramState.hasSubBorrow56 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needSubBorrow56 = true) :
    WorldHasFn world (qualified "sub_borrow_56") ["x", "y"]
      (qualifyExprF F (subBorrow56Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  ps.hasHelper lw (mem_demandedHelpers_subBorrow56 h)
    (hhead := by cases (lp.tier == .u32 || lp.tier == .u64) <;> decide)

theorem BigProgramState.hasSubBorrowU8 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needSubBorrow56 = true) :
    WorldHasFn world (qualified "sub_borrow_u8") ["x", "y"]
      (qualifyExprF F (subBorrowU8Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  ps.hasHelper lw (mem_demandedHelpers_subBorrowU8 h)
    (hhead := by cases (lp.tier == .u32 || lp.tier == .u64) <;> decide)

theorem BigProgramState.hasSubBorrowU16 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needSubBorrow56 = true) :
    WorldHasFn world (qualified "sub_borrow_u16") ["x", "y"]
      (qualifyExprF F (subBorrowU16Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  ps.hasHelper lw (mem_demandedHelpers_subBorrowU16 h)
    (hhead := by cases (lp.tier == .u32 || lp.tier == .u64) <;> decide)

theorem BigProgramState.hasSubBorrowU32 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needSubBorrow56 = true) :
    WorldHasFn world (qualified "sub_borrow_u32") ["x", "y"]
      (qualifyExprF F (subBorrowU32Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  ps.hasHelper lw (mem_demandedHelpers_subBorrowU32 h)
    (hhead := by cases (lp.tier == .u32 || lp.tier == .u64) <;> decide)

theorem BigProgramState.hasSplit32_24 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needMul56 = true) :
    WorldHasFn world (qualified "split_32_24") ["x"]
      (qualifyExprF F (split32_24Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  ps.hasHelper lw (mem_demandedHelpers_split32_24 h)
    (hhead := by cases (lp.tier == .u32 || lp.tier == .u64) <;> decide)

theorem BigProgramState.hasMul56 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needMul56 = true) :
    WorldHasFn world (qualified "mul_56") ["x", "y"] (qualifyExprF F mul56Fn.body) :=
  ps.hasHelper lw (mem_demandedHelpers_mul56 h)

theorem BigProgramState.hasDivMod56 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needDivMod56 = true) :
    WorldHasFn world (qualified "divmod_56") ["x", "y"] (qualifyExprF F divmod56Fn.body) :=
  ps.hasHelper lw (mem_demandedHelpers_divmod56 h)

theorem BigProgramState.hasDivModU8 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needDivMod56 = true) :
    WorldHasFn world (qualified "divmod_u8") ["x", "y"]
      (qualifyExprF F (divmodU8Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  ps.hasHelper lw (mem_demandedHelpers_divmodU8 h)
    (hhead := by cases (lp.tier == .u32 || lp.tier == .u64) <;> decide)

theorem BigProgramState.hasDivMod256_56 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needDivMod56 = true) :
    WorldHasFn world (qualified "divmod_256_56") ["x"]
      (qualifyExprF F (divmod256_56Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  ps.hasHelper lw (mem_demandedHelpers_divmod256_56 h)
    (hhead := by cases (lp.tier == .u32 || lp.tier == .u64) <;> decide)

theorem BigProgramState.hasDivModSmall56 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needDivMod56 = true) :
    WorldHasFn world (qualified "divmod_small_56") ["x", "y"]
      (qualifyExprF F (divmodSmall56Fn (lp.tier == .u32 || lp.tier == .u64)).body) :=
  ps.hasHelper lw (mem_demandedHelpers_divmodSmall56 h)
    (hhead := by cases (lp.tier == .u32 || lp.tier == .u64) <;> decide)

theorem BigProgramState.hasPow56Loop (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needPow56 = true) :
    WorldHasFn world (qualified "pow_56_loop") ["base", "exp", "acc"]
      (qualifyExprF F pow56LoopFn.body) :=
  ps.hasHelper lw (mem_demandedHelpers_pow56Loop h)

theorem BigProgramState.hasPow56 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needPow56 = true) :
    WorldHasFn world (qualified "pow_56") ["base", "exp"] (qualifyExprF F pow56Fn.body) :=
  ps.hasHelper lw (mem_demandedHelpers_pow56 h)

theorem BigProgramState.hasGcd56 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needGcd56 = true) :
    WorldHasFn world (qualified "gcd_56") ["a", "b"] (qualifyExprF F gcd56Fn.body) :=
  ps.hasHelper lw (mem_demandedHelpers_gcd56 h)

theorem BigProgramState.hasShl56 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needShl56 = true) :
    WorldHasFn world (qualified "shl_56") ["x", "k"] (qualifyExprF F shl56Fn.body) :=
  ps.hasHelper lw (mem_demandedHelpers_shl56 h)

theorem BigProgramState.hasShr56 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : lp.demand.needShr56 = true) :
    WorldHasFn world (qualified "shr_56") ["x", "k"] (qualifyExprF F shr56Fn.body) :=
  ps.hasHelper lw (mem_demandedHelpers_shr56 h)

theorem BigProgramState.hasKlimbsSingleToObj (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (h : ps.stFinal.needKlimbsToObj = true ∨ (lp.demand.needDataCoerce = true ∧ ps.stFinal.needBigNat = true)) :
    WorldHasFn world (qualified "klimbs_single_to_obj") ["lo", "p"]
      (qualifyExprF F klimbsSingleToObjFn.body) := by
  have hor : (ps.stFinal.needKlimbsToObj || (ps.stFinal.base.demand.needDataCoerce && ps.stFinal.needBigNat)) = true := by
    rw [← ps.hDemand]; rcases h with h1 | ⟨h1, h2⟩
    · simp [h1]
    · simp [h1, h2]
  exact ps.hasObjHelper lw (g := klimbsSingleToObjFn) (by unfold objUnboxHelpersOf; simp [hor])

theorem BigProgramState.hasKlimbsToObj (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (h : ps.stFinal.needKlimbsToObj = true ∨ (lp.demand.needDataCoerce = true ∧ ps.stFinal.needBigNat = true)) :
    WorldHasFn world (qualified "klimbs_to_obj") ["p"]
      (qualifyExprF F klimbsToObjFn.body) := by
  have hor : (ps.stFinal.needKlimbsToObj || (ps.stFinal.base.demand.needDataCoerce && ps.stFinal.needBigNat)) = true := by
    rw [← ps.hDemand]; rcases h with h1 | ⟨h1, h2⟩
    · simp [h1]
    · simp [h1, h2]
  exact ps.hasObjHelper lw (g := klimbsToObjFn) (by unfold objUnboxHelpersOf; simp [hor])

theorem BigProgramState.hasObjToKlimbs (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (h : ps.stFinal.needObjToKlimbs = true ∨ (lp.demand.needDataCoerce = true ∧ ps.stFinal.needBigNat = true)) :
    WorldHasFn world (qualified "obj_to_klimbs") ["x"]
      (qualifyExprF F objToKlimbsFn.body) := by
  have hor : (ps.stFinal.needObjToKlimbs || (ps.stFinal.base.demand.needDataCoerce && ps.stFinal.needBigNat)) = true := by
    rw [← ps.hDemand]; rcases h with h1 | ⟨h1, h2⟩
    · simp [h1]
    · simp [h1, h2]
  exact ps.hasObjHelper lw (g := objToKlimbsFn) (by unfold objUnboxHelpersOf; simp [hor])

theorem BigProgramState.hasObjToField (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (h : ps.stFinal.needObjToField = true ∨ (lp.demand.needDataCoerce = true ∧ ps.stFinal.needBigNat = true)) :
    WorldHasFn world (qualified "obj_to_field") ["x"]
      (qualifyExprF F objToFieldFn.body) := by
  have hor : (ps.stFinal.needObjToField || (ps.stFinal.base.demand.needDataCoerce && ps.stFinal.needBigNat)) = true := by
    rw [← ps.hDemand]; rcases h with h1 | ⟨h1, h2⟩
    · simp [h1]
    · simp [h1, h2]
  exact ps.hasObjHelper lw (g := objToFieldFn) (by unfold objUnboxHelpersOf; simp [hor])

theorem BigProgramState.hasObjNatBeq (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatBeq = true) :
    WorldHasFn world (qualified "obj_nat_beq") ["a", "b"] (qualifyExprF F objNatBeqFn.body) :=
  ps.hasObjHelper lw (g := objNatBeqFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjNatBle (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatBle = true) :
    WorldHasFn world (qualified "obj_nat_ble") ["a", "b"] (qualifyExprF F objNatBleFn.body) :=
  ps.hasObjHelper lw (g := objNatBleFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjNatBlt (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatBlt = true) :
    WorldHasFn world (qualified "obj_nat_blt") ["a", "b"] (qualifyExprF F objNatBltFn.body) :=
  ps.hasObjHelper lw (g := objNatBltFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjNatPred (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatPred = true) :
    WorldHasFn world (qualified "obj_nat_pred") ["a"] (qualifyExprF F objNatPredFn.body) :=
  ps.hasObjHelper lw (g := objNatPredFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjAddNN (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatAdd = true) :
    WorldHasFn world (qualified "obj_nat_add_nn") ["x", "y"] (qualifyExprF F objAddNNFn.body) :=
  ps.hasObjHelper lw (g := objAddNNFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjNatAdd (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatAdd = true) :
    WorldHasFn world (qualified "obj_nat_add") ["a", "b"] (qualifyExprF F objNatAddFn.body) :=
  ps.hasObjHelper lw (g := objNatAddFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjNatSub (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatSub = true) :
    WorldHasFn world (qualified "obj_nat_sub") ["a", "b"] (qualifyExprF F objNatSubFn.body) :=
  ps.hasObjHelper lw (g := objNatSubFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjMulU32 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatMul = true) :
    WorldHasFn world (qualified "obj_nat_mul_u32") ["xlo", "ylo"] (qualifyExprF F objMulU32Fn.body) :=
  ps.hasObjHelper lw (g := objMulU32Fn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjMulNN (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatMul = true) :
    WorldHasFn world (qualified "obj_nat_mul_nn") ["x", "y"] (qualifyExprF F objMulNNFn.body) :=
  ps.hasObjHelper lw (g := objMulNNFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjNatMul (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatMul = true) :
    WorldHasFn world (qualified "obj_nat_mul") ["a", "b"] (qualifyExprF F objNatMulFn.body) :=
  ps.hasObjHelper lw (g := objNatMulFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjDivNN (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatDiv = true) :
    WorldHasFn world (qualified "obj_nat_div_nn") ["x", "y"] (qualifyExprF F objDivNNFn.body) :=
  ps.hasObjHelper lw (g := objDivNNFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjNatDiv (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatDiv = true) :
    WorldHasFn world (qualified "obj_nat_div") ["a", "b"] (qualifyExprF F objNatDivFn.body) :=
  ps.hasObjHelper lw (g := objNatDivFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjModNN (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatMod = true) :
    WorldHasFn world (qualified "obj_nat_mod_nn") ["x", "y"] (qualifyExprF F objModNNFn.body) :=
  ps.hasObjHelper lw (g := objModNNFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjNatMod (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatMod = true) :
    WorldHasFn world (qualified "obj_nat_mod") ["a", "b"] (qualifyExprF F objNatModFn.body) :=
  ps.hasObjHelper lw (g := objNatModFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjNatGcd (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatGcd = true) :
    WorldHasFn world (qualified "obj_nat_gcd") ["a", "b"] (qualifyExprF F objNatGcdFn.body) :=
  ps.hasObjHelper lw (g := objNatGcdFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjNatLand (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatLand = true) :
    WorldHasFn world (qualified "obj_nat_land") ["a", "b"]
      (qualifyExprF F (objNatBitFn "obj_nat_land" "UInt64::and" "KernelPrim::klimbs_land").body) :=
  ps.hasObjHelper lw (g := objNatBitFn "obj_nat_land" "UInt64::and" "KernelPrim::klimbs_land")
    (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjNatLor (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatLor = true) :
    WorldHasFn world (qualified "obj_nat_lor") ["a", "b"]
      (qualifyExprF F (objNatBitFn "obj_nat_lor" "UInt64::or" "KernelPrim::klimbs_lor").body) :=
  ps.hasObjHelper lw (g := objNatBitFn "obj_nat_lor" "UInt64::or" "KernelPrim::klimbs_lor")
    (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjNatXor (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatXor = true) :
    WorldHasFn world (qualified "obj_nat_xor") ["a", "b"]
      (qualifyExprF F (objNatBitFn "obj_nat_xor" "UInt64::xor" "KernelPrim::klimbs_xor").body) :=
  ps.hasObjHelper lw (g := objNatBitFn "obj_nat_xor" "UInt64::xor" "KernelPrim::klimbs_xor")
    (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjNatShr (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjNatShr = true) :
    WorldHasFn world (qualified "obj_nat_shr") ["a", "b"] (qualifyExprF F objNatShrFn.body) :=
  ps.hasObjHelper lw (g := objNatShrFn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjLowU8 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjLowU8 = true) :
    WorldHasFn world (qualified "obj_low_u8") ["a"] (qualifyExprF F objLowU8Fn.body) :=
  ps.hasObjHelper lw (g := objLowU8Fn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasObjLowU16 (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan) (h : ps.stFinal.needObjLowU16 = true) :
    WorldHasFn world (qualified "obj_low_u16") ["a"] (qualifyExprF F objLowU16Fn.body) :=
  ps.hasObjHelper lw (g := objLowU16Fn) (by unfold objUnboxHelpersOf; simp [h])

theorem BigProgramState.hasBigDataToObj (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hdc : lp.demand.needDataCoerce = true) {d : Nat} {D : DataDecl CtorKey}
    (hD : cert.data? d = some D) (hv : (bigFast P cert).validDataArr.getD d false = true) :
    let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
    WorldHasFn world (qualified (dataToObjFnName d)) ["x"]
      (qualifyExprF F (bigDataToObjFn cx ps.stFinal.needBigNat d D).body) := by
  let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  have hmemZip : (D, d) ∈ cert.datas.zipIdx := by
    have hdLt : d < cert.datas.length := (List.getElem?_eq_some_iff.mp hD).1
    have hget := (List.getElem?_eq_some_iff.mp hD).2
    have hzip : (cert.datas.zipIdx)[d]? = some (D, d) := by
      simp [hdLt, hget]
    exact List.mem_of_getElem? hzip
  have hmemCoerce : bigDataToObjFn cx ps.stFinal.needBigNat d D ∈
      bigDemandedDataCoerceFns cx ps.stFinal.needBigNat ps.stFinal.base.demand := by
    unfold bigDemandedDataCoerceFns
    rw [← ps.hDemand, hdc]
    simp only [↓reduceIte, List.mem_flatten, List.mem_filterMap]
    refine ⟨[bigDataToObjFn cx ps.stFinal.needBigNat d D, bigObjToDataFn cx ps.stFinal.needBigNat d D],
      ⟨(D, d), hmemZip, ?_⟩, List.mem_cons_self⟩
    simp [cx, hv]
  have hIn : bigDataToObjFn cx ps.stFinal.needBigNat d D ∈ lp.program.functions := by
    rw [ps.hFuncs]
    exact List.mem_append_right _ (List.mem_append_right _ hmemCoerce)
  have hUnb : isUnboundFnName boundFids (bigDataToObjFn cx ps.stFinal.needBigNat d D).name :=
    isUnboundFnName_of_head?_ne_f (by simp [bigDataToObjFn, dataToObjFnName, String.toList_ofList])
  simpa [bigDataToObjFn] using lw.hasFn _ hIn hUnb

theorem BigProgramState.hasBigObjToData (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (ps : BigProgramState P cert sched lp plan)
    (hdc : lp.demand.needDataCoerce = true) {d : Nat} {D : DataDecl CtorKey}
    (hD : cert.data? d = some D) (hv : (bigFast P cert).validDataArr.getD d false = true) :
    let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
    WorldHasFn world (qualified (objToDataFnName d)) ["x"]
      (qualifyExprF F (bigObjToDataFn cx ps.stFinal.needBigNat d D).body) := by
  let cx : BigCx := { base := { P, cert, feat := scanFeatures P, sched }, bigPlan := plan, fast := bigFast P cert }
  have hmemZip : (D, d) ∈ cert.datas.zipIdx := by
    have hdLt : d < cert.datas.length := (List.getElem?_eq_some_iff.mp hD).1
    have hget := (List.getElem?_eq_some_iff.mp hD).2
    have hzip : (cert.datas.zipIdx)[d]? = some (D, d) := by
      simp [hdLt, hget]
    exact List.mem_of_getElem? hzip
  have hmemCoerce : bigObjToDataFn cx ps.stFinal.needBigNat d D ∈
      bigDemandedDataCoerceFns cx ps.stFinal.needBigNat ps.stFinal.base.demand := by
    unfold bigDemandedDataCoerceFns
    rw [← ps.hDemand, hdc]
    simp only [↓reduceIte, List.mem_flatten, List.mem_filterMap]
    refine ⟨[bigDataToObjFn cx ps.stFinal.needBigNat d D, bigObjToDataFn cx ps.stFinal.needBigNat d D],
      ⟨(D, d), hmemZip, ?_⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩
    simp [cx, hv]
  have hIn : bigObjToDataFn cx ps.stFinal.needBigNat d D ∈ lp.program.functions := by
    rw [ps.hFuncs]
    exact List.mem_append_right _ (List.mem_append_right _ hmemCoerce)
  have hUnb : isUnboundFnName boundFids (bigObjToDataFn cx ps.stFinal.needBigNat d D).name :=
    isUnboundFnName_of_head?_ne_f (by simp [bigObjToDataFn, objToDataFnName, String.toList_ofList])
  simpa [bigObjToDataFn] using lw.hasFn _ hIn hUnb

end HelperAccessors

/-! ### `bigCoreProgram`: Decidable Fragment Predicate & `FastRepEnv` Bridge -/

/-- BigNat-core representation predicate: `.bigNat` or any `TypedBackward.isNatCoreRep`
(`.irr`, `.nat _`, `.w8`, `.w16`, `.enum _`, `.data _`, `.obj`; excludes `.w32` and `.w64`). -/
def isBigCoreRep : BigRep → Bool
  | .bigNat => true
  | .base r => isNatCoreRep r

/-! ### Projections from `bigCoreProgram` and `fastRepEnvOk` -/

theorem bigCoreProgram_checked {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigCoreProgram P cert plan = true) : Checked P cert := by
  simp only [bigCoreProgram, Bool.and_eq_true] at h
  exact Fir.Proof.Shape.check_checked h.1.1.1.1.1.1.1

theorem bigCoreProgram_noNatBoundNarrowing {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigCoreProgram P cert plan = true) : TypedBackward.noNatBoundNarrowing P cert = true := by
  simp only [bigCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.2

theorem bigCoreProgram_paramsNodup {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigCoreProgram P cert plan = true) : paramsNodup P = true := by
  simp only [bigCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

theorem bigCoreProgram_natPinsDistinct {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigCoreProgram P cert plan = true) : natPinsDistinct P = true := by
  simp only [bigCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem bigCoreProgram_not_usesW32 {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigCoreProgram P cert plan = true) : (scanFeatures P).usesW32 = false := by
  simp only [bigCoreProgram, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.2

theorem bigCoreProgram_fastOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigCoreProgram P cert plan = true) :
    fastRepEnvOk P cert (scanFeatures P) (bigFast P cert) = true := by
  simp only [bigCoreProgram, Bool.and_eq_true] at h
  exact h.1.1.2

theorem bigCoreProgram_funInfo {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigCoreProgram P cert plan = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    let feat := scanFeatures P
    let fast := bigFast P cert
    (fd.params.map Prod.fst).Nodup ∧
    TypedBackward.codeParamsNodup fd.body = true ∧
    (∀ p ∈ fd.params.map Prod.fst,
      fast.repOf ((cert.fn f).var p) = repOf P cert feat ((cert.fn f).var p) ∧
      isNatCoreRep (repOf P cert feat ((cert.fn f).var p)) = true) ∧
    fast.repOf (cert.fn f).ret = repOf P cert feat (cert.fn f).ret ∧
    isNatCoreRep (repOf P cert feat (cert.fn f).ret) = true ∧
    codeBigOk P cert feat fast (cert.fn f) fd.body = true := by
  have hmem := funList_mem_of_fun? hfun hsz
  have hpnd := List.all_eq_true.mp (bigCoreProgram_paramsNodup h) (f, fd) hmem
  simp only [Bool.and_eq_true] at hpnd
  simp only [bigCoreProgram, Bool.and_eq_true] at h
  have hfok := List.all_eq_true.mp h.1.2 (f, fd) hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hfok
  refine ⟨(allDistinct_iff_nodup _).mp hpnd.1, hpnd.2, fun p hp => ?_, hfok.1.1.2, hfok.1.2, hfok.2⟩
  obtain ⟨⟨p', σ⟩, hm, hpEq⟩ := List.mem_map.mp hp
  dsimp only at hpEq; subst hpEq
  have h1 := List.all_eq_true.mp hfok.1.1.1 (p', σ) hm
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact h1

theorem bigCoreProgram_codeNarrowFree {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    (h : bigCoreProgram P cert plan = true) {f : FunId} {fd : Fun}
    (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    TypedBackward.codeNarrowFree P cert (cert.fn f) fd.body = true :=
  List.all_eq_true.mp (bigCoreProgram_noNatBoundNarrowing h) (f, fd) (funList_mem_of_fun? hfun hsz)

theorem fastRepEnvOk_dataCtorsNodup {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvOk P cert feat fast = true) :
    dataCtorsNodup cert = true := by
  simp only [fastRepEnvOk, Bool.and_eq_true] at h; exact h.2

theorem fastRepEnvOk_validData {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvOk P cert feat fast = true) (d : Nat) :
    fast.validDataArr.getD d false = validData P cert d := by
  simp only [fastRepEnvOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨_, hRange⟩, hVSize⟩, _⟩, _⟩, _⟩ := h
  by_cases hd : d < cert.datas.length
  · have hm : d ∈ List.range cert.datas.length := List.mem_range.mpr hd
    have h1 := List.all_eq_true.mp hRange d hm
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1
  · have hnone : cert.data? d = none := List.getElem?_eq_none (Nat.le_of_not_lt hd)
    have hvd : validData P cert d = false := by simp [validData, hnone]
    rw [hvd]
    have hge : ¬ d < fast.validDataArr.size := by omega
    simp [Array.getD, hge]

theorem fastRepEnvOk_datasArr_ctors {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvOk P cert feat fast = true)
    {d : Nat} {D₁ D₂ : DataDecl CtorKey}
    (h1 : fast.datasArr[d]? = some D₁) (h2 : cert.data? d = some D₂) :
    D₁.ctors = D₂.ctors := by
  simp only [fastRepEnvOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨_, hRange⟩, _⟩, _⟩, _⟩, _⟩ := h
  have hd : d < cert.datas.length := (List.getElem?_eq_some_iff.mp h2).1
  have hr := List.all_eq_true.mp hRange d (List.mem_range.mpr hd)
  simp only [Bool.and_eq_true, h1, h2, beq_iff_eq] at hr
  exact hr.2

theorem fastRepEnvOk_datasArr_some {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvOk P cert feat fast = true)
    {d : Nat} {D : DataDecl CtorKey} (hD : cert.data? d = some D) :
    ∃ D', fast.datasArr[d]? = some D' ∧ D'.ctors = D.ctors := by
  simp only [fastRepEnvOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hSize, hRange⟩, _⟩, _⟩, _⟩, _⟩ := h
  have hd : d < cert.datas.length := (List.getElem?_eq_some_iff.mp hD).1
  have hd' : d < fast.datasArr.size := by omega
  have hget : fast.datasArr[d]? = some fast.datasArr[d] := Array.getElem?_eq_getElem hd'
  have hr := List.all_eq_true.mp hRange d (List.mem_range.mpr hd)
  simp only [Bool.and_eq_true, hget, hD, beq_iff_eq] at hr
  exact ⟨fast.datasArr[d], hget, hr.2⟩

theorem fastRepEnvOk_datasArr_some_inv {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvOk P cert feat fast = true)
    {d : Nat} {D : DataDecl CtorKey} (hD : fast.datasArr[d]? = some D) :
    ∃ D₂, cert.data? d = some D₂ ∧ D.ctors = D₂.ctors := by
  simp only [fastRepEnvOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hSize, hRange⟩, _⟩, _⟩, _⟩, _⟩ := h
  have hd' : d < fast.datasArr.size := by
    by_contra hlt
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hD
    cases hD
  have hd : d < cert.datas.length := by omega
  have hget : cert.data? d = some cert.datas[d] := List.getElem?_eq_getElem hd
  have hr := List.all_eq_true.mp hRange d (List.mem_range.mpr hd)
  simp only [Bool.and_eq_true, hD, hget, beq_iff_eq] at hr
  exact ⟨cert.datas[d], hget, hr.2⟩

theorem fastRepEnvOk_dataField {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvOk P cert feat fast = true)
    {d : Nat} {D : DataDecl CtorKey} (hD : cert.data? d = some D)
    {k : CtorKey} {fl : List Shape} (hc : (k, fl) ∈ D.ctors) :
    fast.ctorEntry? P k = ctorEntry? P k ∧
    ∀ sh ∈ fl, fast.repOf sh = repOf P cert feat sh ∧ isNatCoreRep (repOf P cert feat sh) = true := by
  simp only [fastRepEnvOk, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.1.1.2 D (List.mem_of_getElem? hD)
  have h2 := List.all_eq_true.mp h1 (k, fl) hc
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  refine ⟨h2.1, fun sh hsh => ?_⟩
  have h3 := List.all_eq_true.mp h2.2 sh hsh
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  exact h3

theorem fastRepEnvOk_enumCtor {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvOk P cert feat fast = true)
    {ind : Src.CId} {ks : List CtorKey} (he : cert.enum? ind = some ks)
    {k : CtorKey} (hk : k ∈ ks) :
    fast.ctorEntry? P k = ctorEntry? P k := by
  simp only [fastRepEnvOk, Bool.and_eq_true] at h
  have hmem : (ind, ks) ∈ cert.enums := by
    unfold ShapeCert.enum? at he
    obtain ⟨⟨a, b⟩, hfind, hks⟩ := Option.map_eq_some_iff.mp he
    have ha : a = ind := beq_iff_eq.mp (by simpa using List.find?_some hfind)
    subst ha; subst hks
    exact List.mem_of_find?_eq_some hfind
  have h1 := List.all_eq_true.mp h.1.2 (ind, ks) hmem
  exact beq_iff_eq.mp (List.all_eq_true.mp h1 k hk)

theorem fastRepEnvOk_datasNatCoreReps {P : Program} {cert : ShapeCert} {feat : Features}
    {fast : FastRepEnv} (h : fastRepEnvOk P cert feat fast = true) :
    datasNatCoreReps P cert feat = true := by
  unfold datasNatCoreReps
  rw [List.all_eq_true]
  intro D hD
  rw [List.all_eq_true]
  intro cf hcf
  rw [List.all_eq_true]
  intro sh hsh
  simp only [fastRepEnvOk, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.1.1.2 D hD
  have h2 := List.all_eq_true.mp h1 cf hcf
  simp only [Bool.and_eq_true] at h2
  have h3 := List.all_eq_true.mp h2.2 sh hsh
  simp only [Bool.and_eq_true] at h3
  exact h3.2

/-! ### Empty-Plan `BTVR ↔ TVR` Bridge -/

theorem fastPtrMatch_isPtrData {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} (hpm : fastPtrMatch P cert feat plan fast = true)
    {d : Nat} {D : DataDecl CtorKey} (hD : cert.data? d = some D) :
    fast.isPtrData d = dataIsPtr P cert feat d := by
  simp only [fastPtrMatch, Bool.and_eq_true] at hpm
  have hd : d < cert.datas.length := (List.getElem?_eq_some_iff.mp hD).1
  exact beq_iff_eq.mp (List.all_eq_true.mp hpm.1.1 d (List.mem_range.mpr hd))

theorem fastPtrMatch_dataField {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} (hpm : fastPtrMatch P cert feat plan fast = true)
    {d ci fi : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape}
    (hD : cert.data? d = some D) (hc : D.ctors[ci]? = some (k, fl)) (hsh : fl[fi]? = some sh) :
    plan.isBigDataField d ci fi = false ∧
    fast.dataFieldNeedsPtr d (fast.repOf sh) = dataFieldNeedsPtr P cert feat d (repOf P cert feat sh) := by
  simp only [fastPtrMatch, Bool.and_eq_true] at hpm
  have hd : d < cert.datas.length := (List.getElem?_eq_some_iff.mp hD).1
  have hg := (List.getElem?_eq_some_iff.mp hD).2
  have hmemZip : (D, d) ∈ cert.datas.zipIdx := by
    have hzip : (cert.datas.zipIdx)[d]? = some (D, d) := by
      simp [hd, hg]
    exact List.mem_of_getElem? hzip
  have hci : ci < D.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  have hgc := (List.getElem?_eq_some_iff.mp hc).2
  have hmemC : ((k, fl), ci) ∈ D.ctors.zipIdx := by
    have hzip : (D.ctors.zipIdx)[ci]? = some ((k, fl), ci) := by
      simp [hci, hgc]
    exact List.mem_of_getElem? hzip
  have hfi : fi < fl.length := (List.getElem?_eq_some_iff.mp hsh).1
  have hgf := (List.getElem?_eq_some_iff.mp hsh).2
  have hmemF : (sh, fi) ∈ fl.zipIdx := by
    have hzip : (fl.zipIdx)[fi]? = some (sh, fi) := by
      simp [hfi, hgf]
    exact List.mem_of_getElem? hzip
  have h1 := List.all_eq_true.mp hpm.1.2 (D, d) hmemZip
  have h2 := List.all_eq_true.mp h1 ((k, fl), ci) hmemC
  have h3 := List.all_eq_true.mp h2 (sh, fi) hmemF
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h3
  exact h3

theorem fastPtrMatch_fun {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} (hpm : fastPtrMatch P cert feat plan fast = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size) :
    plan.isBigRet f = false ∧ ∀ p ∈ fd.params.map Prod.fst, plan.isBigVar f p = false := by
  simp only [fastPtrMatch, Bool.and_eq_true] at hpm
  have h1 := List.all_eq_true.mp hpm.2 (f, fd) (funList_mem_of_fun? hfun hsz)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  refine ⟨h1.1, fun p hp => ?_⟩
  obtain ⟨⟨p', σ⟩, hm, rfl⟩ := List.mem_map.mp hp
  have h2 := List.all_eq_true.mp h1.2 (p', σ) hm
  simp only [Bool.not_eq_true'] at h2
  exact h2

section EmptyPlanOfTVR

variable {F : Type} [Field F]

mutual

/-- Lift `TVR` to `BTVR` when `fastRepEnvOk` and `fastPtrMatch` hold. -/
theorem BTVR.ofTVR {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hfok : fastRepEnvOk P cert feat fast = true)
    (hpm : fastPtrMatch P cert feat plan fast = true) :
    ∀ {r : Rep} {v : Fir.Val} {w : SourceValue F},
      TVR P cert feat h r v w → BTVR P cert plan fast h (.base r) v w
  | _, _, _, .irr => .irr
  | _, _, _, .nat hs => .nat hs
  | _, _, _, .w8 hs => .w8 hs
  | _, _, _, .w16 hs => .w16 hs
  | _, _, _, .w32 hw => .w32 hw
  | _, _, _, .w64 hw => .w64 hw
  | _, _, _, .enumVal henum hmem hi hk ha => .enumVal henum hmem hi hk ha
  | _, _, _, .dataVal (d := d) (D := D) (c := c) (fl := fl) hnp hD hct hi hk ha hfl hfs => by
    obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
    have hnp' : fast.isPtrData d = false := (fastPtrMatch_isPtrData hpm hD).trans hnp
    exact .dataVal hnp' hD hci hi hk ha hfl
      (BTVRDataFields.ofTVR hfok hpm hD hci (fi := 0) (by simp) hfs)
  | _, _, _, .dataPtrVal (d := d) (D := D) (c := c) (fl := fl) hp hat hD hct hi hk ha hfl hfs => by
    obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
    have hp' : fast.isPtrData d = true := (fastPtrMatch_isPtrData hpm hD).trans hp
    exact .dataPtrVal hp' hat hD hci hi hk ha hfl
      (BTVRDataFields.ofTVR hfok hpm hD hci (fi := 0) (by simp) hfs)
  | _, _, _, .obj hvr => .obj (BVR.ofVR hvr)

theorem BTVRDataFields.ofTVR {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hfok : fastRepEnvOk P cert feat fast = true)
    (hpm : fastPtrMatch P cert feat plan fast = true)
    {d ci : Nat} {D : DataDecl CtorKey} {k : CtorKey} {flAll : List Shape}
    (hD : cert.data? d = some D) (hci : D.ctors[ci]? = some (k, flAll)) :
    ∀ {fl : List Shape} {fi : Nat}, flAll.drop fi = fl →
      {vs : List Fir.Val} → {ws : List (SourceValue F)} →
      TVRDataFields P cert feat h d fl vs ws →
      BTVRDataFields P cert plan fast h d ci fi fl vs ws
  | [], fi, _, _, _, .nil => .nil
  | sh :: sht, fi, hdrop, _, _, .consInline hnp hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by
      rw [← List.tail_drop, hdrop]; rfl
    have hct : (k, flAll) ∈ D.ctors := List.mem_of_getElem? hci
    have hshMem : sh ∈ flAll := List.mem_of_getElem? hfi
    have hrep := ((fastRepEnvOk_dataField hfok hD hct).2 sh hshMem).1
    obtain ⟨hnotBig, hneeds⟩ := fastPtrMatch_dataField hpm hD hci hfi
    have hbr : bigDataFieldRep plan fast d ci fi sh = .base (repOf P cert feat sh) := by
      unfold bigDataFieldRep; rw [hrep]
      cases repOf P cert feat sh <;> simp [hnotBig]
    have hnp' : bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci fi sh) = false := by
      rw [hbr]; change fast.dataFieldNeedsPtr d (repOf P cert feat sh) = false
      rw [← hrep, hneeds, hnp]
    exact .consInline hnp' (hbr ▸ BTVR.ofTVR hfok hpm hd)
      (BTVRDataFields.ofTVR hfok hpm hD hci hdrop' tl)
  | sh :: sht, fi, hdrop, _, _, .consPtr hp hat hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by
      rw [← List.tail_drop, hdrop]; rfl
    have hct : (k, flAll) ∈ D.ctors := List.mem_of_getElem? hci
    have hshMem : sh ∈ flAll := List.mem_of_getElem? hfi
    have hrep := ((fastRepEnvOk_dataField hfok hD hct).2 sh hshMem).1
    obtain ⟨hnotBig, hneeds⟩ := fastPtrMatch_dataField hpm hD hci hfi
    have hbr : bigDataFieldRep plan fast d ci fi sh = .base (repOf P cert feat sh) := by
      unfold bigDataFieldRep; rw [hrep]
      cases repOf P cert feat sh <;> simp [hnotBig]
    have hp' : bigDataFieldNeedsPtr fast d (bigDataFieldRep plan fast d ci fi sh) = true := by
      rw [hbr]; change fast.dataFieldNeedsPtr d (repOf P cert feat sh) = true
      rw [← hrep, hneeds, hp]
    exact .consPtr hp' hat (hbr ▸ BTVR.ofTVR hfok hpm hd)
      (BTVRDataFields.ofTVR hfok hpm hD hci hdrop' tl)

end

theorem BTVRs.ofTVRs {P : Program} {cert : ShapeCert} {feat : Features}
    {plan : BigNatPlan} {fast : FastRepEnv} {h : Heap F}
    (hfok : fastRepEnvOk P cert feat fast = true)
    (hpm : fastPtrMatch P cert feat plan fast = true) :
    ∀ {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      TVRs P cert feat h rs vs ws → BTVRs P cert plan fast h (rs.map BigRep.base) vs ws
  | _, _, _, .nil => .nil
  | _, _, _, .cons hd tl => .cons (BTVR.ofTVR hfok hpm hd) (BTVRs.ofTVRs hfok hpm tl)

end EmptyPlanOfTVR

/-- Relative call-depth Fir clock bound:
- `none`: unbounded (`True`),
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

section BigBoundHookDefs

variable {F : Type} [Field F] [DecidableEq F]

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

end BigBoundHookDefs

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

section NoObjBNToTVR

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

end NoObjBNToTVR

theorem paramsOk_eq_map_b {fsh : FunShapes} :
    ∀ {ps : List Var} {σs : List Shape},
      Fir.Shape.ParamsOk fsh ps σs → σs = ps.map fsh.var
  | _, _, .nil => rfl
  | _, _, .cons tl => congrArg (List.cons _) (paramsOk_eq_map_b tl)

theorem exportParam_le_of_exportParamsOk {P : Program} {cert : ShapeCert}
    (hexpOk : exportParamsOk P cert = true)
    {i : Nat} {f : FunId} {fd : Fun} (hexp : P.exports[i]? = some f) (hfun : P.fun? f = some fd) :
    ∀ p ∈ fd.params.map Prod.fst, (Shape.natLt natLimit).le ((cert.fn f).var p) = true := by
  have hfMem : f ∈ P.exports := List.mem_of_getElem? hexp
  have h1 := List.all_eq_true.mp hexpOk f hfMem
  simp only [hfun] at h1
  exact List.all_eq_true.mp h1

end WorldAndFragment


end IxCC.AiurBackend.BigNatWholeProof
