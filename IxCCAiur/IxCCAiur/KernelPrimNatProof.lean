import IxCCAiur.KernelPrimBaseWorld
import Batteries.Tactic.OpenPrivate

/-! # KernelPrim Multi-Limb Nat & Word-Bridge Chip Proofs (`IxCCAiur.KernelPrimNatProof`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.KernelPrimSpec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit vE litE letE seqE matchE callE addE subE assertion
   isPlainExpr isPlainList isPlainArms isPlainExpr_map)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible goldilocks_fieldCompatible isU64Val
   WorldHasFn U8MapSpec U8TablesMatch U64LibraryWorld U64Contracts
   u8MapSpec_of_source checkU64Functions
   evalFn_plain_inv evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv
   evalExpr_index_inv evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_tuple2_inv evalExpr_array8_inv evalExpr_let_wildcard_inv
   evalExpr_let_bind_inv evalExpr_let_tuple2_inv evalExpr_assertEq_inv evalExpr_hint_inv)
open IxCC.AiurBackend.World
  (checkNoFunction checkMap checkTable checkTables
   checkNoFunction_sound checkMap_sound checkTable_sound
   u8TablesMatch_of_check worldHasFn_of_check u64LibraryWorld_of_check)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_store_inv
   evalExprN_load_inv evalExprN_binary_inv)

open IxCC.AiurBackend.Blake3Spec
  (hasNoControl no_evalExit_of_noControl byteStreamEnum bv w4 wv u64v u64b
   u64b_toNat isU64Val_u64v byte_lt toNat_ofNat_lt bv_ofNat
   evalExpr_var_eq evalExpr_project_inv evalExpr_match_inv selectArm_nil_inv
   selectArm_cons_inv binop_add binop_sub binop_mul binop_div)
open IxCC.AiurBackend.WitnessIO
  (u8Ty u32Ty byteStreamTy ByteStreamRel)
open IxCC.AiurBackend.TypedRep (u64Ty)
open IxCC.AiurBackend.TypedWorld (isU32Word)

open private evalFn_to_evalFnN evalFnN_to_evalFn kpQual from IxCCAiur.KernelPrimCore
open private kpEvalFnN_inv u64_add_rep u64_sub_rep u64_mul_rep u64_is_zero_rep u64_eq_rep u64_and_rep u64_or_rep u64_xor_rep eval_u64_byte_lit eval_const_single_limb from IxCCAiur.KernelPrimBaseWorld

section ChipProofs

variable {F : Type} [Field F] [DecidableEq F] {world : World F}

/-! ### 4.2 Core Multi-Limb `Nat` Chips (`is_zero`, `normalize`, `succ`, `add`, `sub`, `le`, `dec`, `eq`, `beq`) -/

private theorem eval_klimbs_is_zero_N (w : KernelPrimWorld world) :
    ∀ (d : Nat) {n : Nat} {p r : SourceValue F} {h h' : Heap F},
      RepLimbs h n p →
      EvalFnN world d "KernelPrim::klimbs_is_zero" [p] h r h' →
      r = .field (if n = 0 then 1 else 0) ∧ h' = h := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro n p r h h' ⟨ls, hl, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hl body with
      ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, hvr, evCons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evNil
      exact ⟨by simp [limbsVal_nil], rfl⟩
    · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv evCons
      obtain ⟨_, vlb, _, _, evlb, calZ⟩ := evalExprN_call1_inv evScr
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb
      obtain ⟨hz, rfl⟩ := u64_is_zero_rep w hvl (evalFnN_to_evalFn calZ)
      rcases hcase with ⟨hv1, evRec⟩ | ⟨hv0, _, evZero⟩
      · have hl0 : l.toNat = 0 := by
          by_contra hne
          rw [ite_eq_right hne] at hz
          exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
        obtain ⟨d', vrest, _, hlt, evr, calRec⟩ := evalExprN_call1_inv evRec
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr
        obtain ⟨hrec, rfl⟩ := ih d' hlt ⟨rest, hvr, rfl⟩ calRec
        refine ⟨?_, rfl⟩
        rw [hrec, limbsVal_cons, hl0, Nat.zero_add]
        have hpos : 0 < U64.base := by unfold U64.base; omega
        by_cases hrest : limbsVal rest = 0
        · simp [hrest]
        · have hnz : U64.base * limbsVal rest ≠ 0 := Nat.mul_ne_zero (by omega) hrest
          simp [hrest, hnz]
      · have hlnz : l.toNat ≠ 0 := by
          intro h0
          rw [ite_eq_left h0] at hz
          exact zero_ne_one (Value.field.inj (hv0.symm.trans hz))
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
        have hnz : limbsVal (l :: rest) ≠ 0 := by rw [limbsVal_cons]; omega
        exact ⟨by simp [hnz], rfl⟩

theorem eval_klimbs_is_zero (w : KernelPrimWorld world)
    {n : Nat} {p r : SourceValue F} {h h' : Heap F}
    (hp : RepLimbs h n p) (ev : EvalFn world "KernelPrim::klimbs_is_zero" [p] h r h') :
    r = .field (if n = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_is_zero_N w d hp evN

private theorem eval_klimbs_normalize_N (w : KernelPrimWorld world) :
    ∀ (d : Nat) {n : Nat} {p r : SourceValue F} {h h' : Heap F},
      RepLimbs h n p →
      EvalFnN world d "KernelPrim::klimbs_normalize" [p] h r h' →
      Heap.Extends h h' ∧ RepLimbsC h' n r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro n p r h h' ⟨ls, hl, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hl body with
      ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, hvr, evCons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evNil
      exact ⟨Heap.Extends.snoc _ _, [], lrep_allocNil _, rfl, canonLimbs_nil⟩
    · obtain ⟨vnr, hm1, evRec, k1⟩ := evalExprN_let_bind_inv evCons
      obtain ⟨d', vr', _, hlt, evr', calRec⟩ := evalExprN_call1_inv evRec
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
      obtain ⟨ext1, lnr, hlnr, hvnr, hcnr⟩ := ih d' hlt ⟨rest, hvr, rfl⟩ calRec
      rcases evalExprN_match_list_nil_wild_var_inv (by simp) hlnr k1 with
        ⟨rfl, evNRNil⟩ | ⟨hne, evNRCons⟩
      · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv evNRNil
        obtain ⟨_, vlb, _, _, evlb, calZ⟩ := evalExprN_call1_inv evScr
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb
        obtain ⟨hz, rfl⟩ := u64_is_zero_rep w (repU64_heapMono₂ ext1 hvl) (evalFnN_to_evalFn calZ)
        rcases hcase with ⟨hv1, evOutNil⟩ | ⟨hv0, _, evOutOne⟩
        · have hl0 : l.toNat = 0 := by
            by_contra hne0
            rw [ite_eq_right hne0] at hz
            exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
          obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evOutNil
          refine ⟨ext1.trans (Heap.Extends.snoc _ _), [], lrep_allocNil _, ?_, canonLimbs_nil⟩
          rw [limbsVal_cons, hl0, ← hvnr]; rfl
        · have hlnz : l.toNat ≠ 0 := by
            intro h0
            rw [ite_eq_left h0] at hz
            exact zero_ne_one (Value.field.inj (hv0.symm.trans hz))
          obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 evOutOne
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
          obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evtl
          refine ⟨ext1.trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)),
            [l], lrep_allocCons hvl (lrep_allocNil _), ?_, ?_⟩
          · rw [limbsVal_cons, limbsVal_cons, ← hvnr]
          · exact canonLimbs_cons_of_pos canonLimbs_nil (by rw [limbsVal_cons]; omega)
      · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evNRCons
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
        have hpos := limbsVal_pos_of_ne_nil hcnr hne
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), l :: lnr, lrep_allocCons hvl hlnr, ?_, ?_⟩
        · rw [limbsVal_cons, limbsVal_cons, hvnr]
        · exact canonLimbs_cons_of_pos hcnr (by rw [limbsVal_cons]; unfold U64.base; omega)

theorem eval_klimbs_normalize (w : KernelPrimWorld world)
    {n : Nat} {p r : SourceValue F} {h h' : Heap F}
    (hp : RepLimbs h n p) (ev : EvalFn world "KernelPrim::klimbs_normalize" [p] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' n r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_normalize_N w d hp evN

private theorem eval_klimbs_succ_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {ls : List UInt64} {p r : SourceValue F} {h h' : Heap F},
      LRep h ls p →
      EvalFnN world d "KernelPrim::klimbs_succ" [p] h r h' →
      Heap.Extends h h' ∧ ∃ ls', LRep h' ls' r ∧ limbsVal ls' = limbsVal ls + 1 ∧
        (CanonLimbs ls → CanonLimbs ls') := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ls p r h h' hl evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hl body with
      ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, hvr, evCons⟩
    · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
        evalExprN_store_listCons_inv ty_subst_nil_arr8 evNil
      obtain ⟨_, v1, _, _, ev1, cal1⟩ := evalExprN_call1_inv evhd
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
      obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
      obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evtl
      refine ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _),
        [u64Mk 1 (by unfold U64.base; omega)], lrep_allocCons hw1 (lrep_allocNil _), ?_, fun _ => ?_⟩
      · simp [limbsVal_cons, limbsVal_nil, u64Mk_toNat]
      · exact canonLimbs_cons_of_pos canonLimbs_nil (by simp [limbsVal_cons, u64Mk_toNat])
    · obtain ⟨vsum, vcar, _, evAdd, k1⟩ := evalExprN_let_tuple2_inv evCons
      obtain ⟨_, vla, v1, _, _, _, evla, ev1, calAdd⟩ := evalExprN_call2_inv evAdd
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla
      obtain ⟨_, v1lit, _, _, ev1lit, cal1⟩ := evalExprN_call1_inv ev1
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1lit
      obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
      obtain ⟨ws, hws, htup, rfl⟩ := u64_add_rep w hvl hw1 (evalFnN_to_evalFn calAdd)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
      obtain ⟨rfl, rfl⟩ := htup
      obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
      obtain ⟨_, vc, _, _, evc, calTF⟩ := evalExprN_call1_inv evScr
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc
      obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF)
      have hltl : l.toNat < U64.base := u64_toNat_lt_base l
      have hw1val : (u64Mk 1 (by unfold U64.base; omega)).toNat = 1 := u64Mk_toNat
      have hdiv_le : (l.toNat + 1) / U64.base < 2 := by
        unfold U64.base at *; omega
      rcases hcase with ⟨hc0, evNoCarry⟩ | ⟨hcne, evCarry⟩
      · have hdiv0 : (l.toNat + 1) / U64.base = 0 :=
          fc.natCast_inj (by omega) (by omega) (by simpa [hw1val] using Value.field.inj hc0)
        obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evNoCarry
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
        refine ⟨Heap.Extends.snoc _ _, _ :: rest, lrep_allocCons hws hvr, ?_, fun hcn => ?_⟩
        · rw [limbsVal_cons, limbsVal_cons, u64Mk_toNat, hw1val]
          unfold U64.base at *; omega
        · exact canonLimbs_cons_of_pos (canonLimbs_tail hcn)
            (by rw [limbsVal_cons, u64Mk_toNat, hw1val]; unfold U64.base at *; omega)
      · have hdiv1 : (l.toNat + 1) / U64.base = 1 := by
          by_contra hne1
          have h0 : (l.toNat + 1) / U64.base = 0 := by
            generalize hq : (l.toNat + 1) / U64.base = q at hdiv_le hne1 ⊢
            omega
          exact hcne (by simp [hw1val, h0])
        obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evCarry
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
        obtain ⟨d', vr', _, hlt, evr', calRec⟩ := evalExprN_call1_inv evtl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
        obtain ⟨ext1, ls1, hls1, hv1, hc1⟩ := ih d' hlt hvr calRec
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), _ :: ls1, lrep_allocCons hws hls1, ?_, fun hcn => ?_⟩
        · rw [limbsVal_cons, limbsVal_cons, hv1, u64Mk_toNat, hw1val]
          unfold U64.base at *; omega
        · exact canonLimbs_cons_of_pos (hc1 (canonLimbs_tail hcn))
            (by rw [limbsVal_cons, hv1, u64Mk_toNat, hw1val]; unfold U64.base at *; omega)

theorem eval_klimbs_succ (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {n : Nat} {p r : SourceValue F} {h h' : Heap F}
    (hp : RepLimbs h n p) (ev : EvalFn world "KernelPrim::klimbs_succ" [p] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (n + 1) r := by
  obtain ⟨ls, hl, rfl⟩ := hp
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨ext, ls', hl', hv', _⟩ := eval_klimbs_succ_N fc w d hl evN
  exact ⟨ext, ls', hl', hv'⟩

theorem eval_klimbs_succ_canon (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {n : Nat} {p r : SourceValue F} {h h' : Heap F}
    (hp : RepLimbsC h n p) (ev : EvalFn world "KernelPrim::klimbs_succ" [p] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (n + 1) r := by
  obtain ⟨ls, hl, rfl, hc⟩ := hp
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨ext, ls', hl', hv', hc'⟩ := eval_klimbs_succ_N fc w d hl evN
  exact ⟨ext, ls', hl', hv', hc' hc⟩

private theorem eval_klimbs_add_carry_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb c : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      c ≤ 1 → RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_add_carry" [pa, pb, .field (c : F)] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (na + nb + c) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro na nb c pa pb r h h' hc ⟨la, hla, rfl⟩ ⟨lb, hlb, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evANil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evACons⟩
    · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv evANil
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
      rcases hcase with ⟨hc0, evB⟩ | ⟨hcne, evSucc⟩
      · have hc_eq : c = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj hc0)
        subst hc_eq
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evB
        exact ⟨Heap.Extends.refl _, lb, hlb, by simp [limbsVal_nil]⟩
      · have hc_eq : c = 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
          · exact absurd (by simp) hcne
          · rfl
        subst hc_eq
        obtain ⟨_, vb', _, _, evb', calS⟩ := evalExprN_call1_inv evSucc
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
        obtain ⟨ext, hr⟩ := eval_klimbs_succ fc w ⟨lb, hlb, rfl⟩ (evalFnN_to_evalFn calS)
        exact ⟨ext, by simpa [limbsVal_nil] using hr⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evACons with
        ⟨rfl, evBNil⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evBCons⟩
      · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv evBNil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
        rcases hcase with ⟨hc0, evA⟩ | ⟨hcne, evSucc⟩
        · have hc_eq : c = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj hc0)
          subst hc_eq
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evA
          exact ⟨Heap.Extends.refl _, x :: la0, hla, by simp [limbsVal_nil]⟩
        · have hc_eq : c = 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
            · exact absurd (by simp) hcne
            · rfl
          subst hc_eq
          obtain ⟨_, va', _, _, eva', calS⟩ := evalExprN_call1_inv evSucc
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
          obtain ⟨ext, hr⟩ := eval_klimbs_succ fc w ⟨x :: la0, hla, rfl⟩ (evalFnN_to_evalFn calS)
          exact ⟨ext, by simpa [limbsVal_nil] using hr⟩
      · obtain ⟨vs1, vc1, _, evAdd1, k1⟩ := evalExprN_let_tuple2_inv evBCons
        obtain ⟨_, vla', vlb', _, _, _, evla', evlb', calAdd1⟩ := evalExprN_call2_inv evAdd1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb'
        obtain ⟨ws1, hws1, ht1, rfl⟩ := u64_add_rep w hvla hvlb (evalFnN_to_evalFn calAdd1)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht1
        obtain ⟨rfl, rfl⟩ := ht1
        have hxlt : x.toNat < U64.base := x.toNat_lt
        have hylt : y.toNat < U64.base := y.toNat_lt
        obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
        rcases hcase with ⟨hc0, evC0⟩ | ⟨hcne, evC1⟩
        · have hc_eq : c = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj hc0)
          subst hc_eq
          obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 evC0
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
          obtain ⟨d', vra', vrb', vc1', _, _, _, hlt, evra', evrb', evc1', calRec⟩ :=
            evalExprN_call3_inv evtl
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
          obtain ⟨_, vc1v, _, _, evc1v, calTF⟩ := evalExprN_call1_inv evc1'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc1v
          obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF)
          have hbit : (x.toNat + y.toNat) / U64.base ≤ 1 := by unfold U64.base at *; omega
          obtain ⟨ext1, ls', hls', hvs'⟩ := ih d' hlt hbit ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
          refine ⟨ext1.trans (Heap.Extends.snoc _ _), _ :: ls', lrep_allocCons hws1 hls', ?_⟩
          rw [limbsVal_cons, limbsVal_cons, limbsVal_cons, hvs', u64Mk_toNat]
          unfold U64.base at *; omega
        · have hc_eq : c = 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
            · exact absurd (by simp) hcne
            · rfl
          subst hc_eq
          obtain ⟨vs2, vc2, _, evAdd2, k2⟩ := evalExprN_let_tuple2_inv evC1
          obtain ⟨_, vs1', v1, _, _, _, evs1', ev1, calAdd2⟩ := evalExprN_call2_inv evAdd2
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs1'
          obtain ⟨_, v1l, _, _, ev1l, cal1⟩ := evalExprN_call1_inv ev1
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1l
          obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
          obtain ⟨ws2, hws2, ht2, rfl⟩ := u64_add_rep w hws1 hw1 (evalFnN_to_evalFn calAdd2)
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht2
          obtain ⟨rfl, rfl⟩ := ht2
          obtain ⟨vtc, _, evTc, k3⟩ := evalExprN_let_bind_inv k2
          obtain ⟨vtf1, vtf2, _, evtf1, evtf2, opAdd⟩ := evalExprN_binary_inv evTc
          obtain ⟨_, vc1v, _, _, evc1v, calTF1⟩ := evalExprN_call1_inv evtf1
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc1v
          obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF1)
          obtain ⟨_, vc2v, _, _, evc2v, calTF2⟩ := evalExprN_call1_inv evtf2
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc2v
          obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF2)
          obtain rfl := binop_add opAdd
          obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 k3
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
          obtain ⟨d', vra', vrb', vtc', _, _, _, hlt, evra', evrb', evtc', calRec⟩ :=
            evalExprN_call3_inv evtl
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtc'
          have hcast : (((x.toNat + y.toNat) / U64.base : Nat) : F) +
              ((((u64Mk ((x.toNat + y.toNat) % U64.base) (Nat.mod_lt _ (by unfold U64.base; omega))).toNat +
                (u64Mk 1 (by unfold U64.base; omega)).toNat) / U64.base : Nat) : F) =
              (((x.toNat + y.toNat) / U64.base +
                ((x.toNat + y.toNat) % U64.base + 1) / U64.base : Nat) : F) := by
            simp only [u64Mk_toNat]; push_cast; rfl
          rw [hcast] at calRec
          have hbit : (x.toNat + y.toNat) / U64.base + ((x.toNat + y.toNat) % U64.base + 1) / U64.base ≤ 1 := by
            unfold U64.base at *; omega
          obtain ⟨ext1, ls', hls', hvs'⟩ := ih d' hlt hbit ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
          refine ⟨ext1.trans (Heap.Extends.snoc _ _), _ :: ls', lrep_allocCons hws2 hls', ?_⟩
          rw [limbsVal_cons, limbsVal_cons, limbsVal_cons, hvs', u64Mk_toNat,
            u64Mk_toNat, u64Mk_toNat]
          unfold U64.base at *; omega

theorem eval_klimbs_add (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_add" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (na + nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨d', va, vb, v0, _, _, h3, _, eva, evb, ev0, calAC⟩ := evalExprN_call3_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
  have hcal : EvalFnN world d' "KernelPrim::klimbs_add_carry" [pa, pb, .field ((0 : Nat) : F)] h3 r h' := by
    simpa [kpQual] using calAC
  obtain ⟨ext, hr⟩ := eval_klimbs_add_carry_N fc w d' (by omega) ha hb hcal
  exact ⟨ext, by simpa using hr⟩

private theorem eval_klimbs_sub_borrow_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb b : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      b ≤ 1 → RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_sub_borrow" [pa, pb, .field (b : F)] h r h' →
      Heap.Extends h h' ∧ ∃ (res : SourceValue F) (br : F), r = .tuple [res, .field br] ∧
        ((br = 0 ∧ nb + b ≤ na ∧ RepLimbs h' (na - (nb + b)) res) ∨
         (br = 1 ∧ na < nb + b)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro na nb b pa pb r h h' hb ⟨la, hla, rfl⟩ ⟨lb, hlb, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evANil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evACons⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evANil with
        ⟨rfl, evBNil⟩ | ⟨y, lb0, vlb, vrb, rfl, _, _, evBCons⟩
      · obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExprN_tuple2_inv evBNil
        obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 ev0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
        · exact ⟨Heap.Extends.snoc _ _, _, 0, by simp; rfl, .inl ⟨rfl, by simp [limbsVal_nil],
            [], lrep_allocNil _, by simp [limbsVal_nil]⟩⟩
        · exact ⟨Heap.Extends.snoc _ _, _, 1, by simp; rfl, .inr ⟨rfl, by simp [limbsVal_nil]⟩⟩
      · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv evBCons
        obtain ⟨_, vb', _, _, evb', calZ⟩ := evalExprN_call1_inv evScr
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
        obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w ⟨y :: lb0, hlb, rfl⟩ (evalFnN_to_evalFn calZ)
        rcases hcase with ⟨hv1, evB0⟩ | ⟨hvne, evBNz⟩
        · have hlb0 : limbsVal (y :: lb0) = 0 := by
            by_contra hne
            rw [ite_eq_right hne] at hz
            exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
          obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExprN_tuple2_inv evB0
          obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 ev0
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev1
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
          · exact ⟨Heap.Extends.snoc _ _, _, 0, by simp; rfl, .inl ⟨rfl, by simp [limbsVal_nil, hlb0],
              [], lrep_allocNil _, by simp [limbsVal_nil, hlb0]⟩⟩
          · exact ⟨Heap.Extends.snoc _ _, _, 1, by simp; rfl, .inr ⟨rfl, by simp [limbsVal_nil, hlb0]⟩⟩
        · have hlbnz : limbsVal (y :: lb0) ≠ 0 := by
            intro h0
            rw [ite_eq_left h0] at hz
            exact hvne hz
          obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExprN_tuple2_inv evBNz
          obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 ev0
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
          exact ⟨Heap.Extends.snoc _ _, _, 1, rfl, .inr ⟨rfl, by simp [limbsVal_nil]; omega⟩⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evACons with
        ⟨rfl, evBNil⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evBCons⟩
      · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv evBNil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
        rcases hcase with ⟨hb0, evBr0⟩ | ⟨hbne, evBr1⟩
        · have hbeq : b = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj hb0)
          subst hbeq
          obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExprN_tuple2_inv evBr0
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev0
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
          exact ⟨Heap.Extends.refl _, _, 0, rfl,
            .inl ⟨rfl, by simp [limbsVal_nil], x :: la0, hla, by simp [limbsVal_nil]⟩⟩
        · have hbeq : b = 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
            · exact absurd (by simp) hbne
            · rfl
          subst hbeq
          obtain ⟨vdiff, vbr, _, evSub1, k1⟩ := evalExprN_let_tuple2_inv evBr1
          obtain ⟨_, vla', v1, _, _, _, evla', ev1, calSub1⟩ := evalExprN_call2_inv evSub1
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
          obtain ⟨_, v1l, _, _, ev1l, cal1⟩ := evalExprN_call1_inv ev1
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1l
          obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
          obtain ⟨wd, hwd, hts, rfl⟩ := u64_sub_rep w hvla hw1 (evalFnN_to_evalFn calSub1)
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hts
          obtain ⟨rfl, rfl⟩ := hts
          obtain ⟨vrr, vbr2, hm1, evRec, k2⟩ := evalExprN_let_tuple2_inv k1
          obtain ⟨d', vra', vnil, vbr', _, _, _, hlt, evra', evnil, evbr', calRec⟩ :=
            evalExprN_call3_inv evRec
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evnil
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbr'
          have hw1val : (u64Mk 1 (by unfold U64.base; omega)).toNat = 1 := u64Mk_toNat
          set br1 : Nat := if x.toNat < 1 then 1 else 0
          have hbr1_cast : (if x.toNat < (u64Mk 1 (by unfold U64.base; omega)).toNat then (1 : F) else 0) = (br1 : F) := by
            simp only [br1, hw1val]; split_ifs <;> simp
          rw [hbr1_cast] at calRec
          obtain ⟨ext1, res', brf, hpair, hsubc⟩ := ih d' hlt (by simp [br1]; split_ifs <;> omega)
            ⟨la0, lrep_mono (Heap.Extends.snoc _ _) hvra, rfl⟩ ⟨[], lrep_allocNil _, rfl⟩ calRec
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          obtain ⟨vcons, vbr2', _, evConsOut, evBr2', rfl⟩ := evalExprN_tuple2_inv k2
          obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 evConsOut
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evBr2'
          have hxlt : x.toNat < U64.base := u64_toNat_lt_base x
          rcases hsubc with ⟨rfl, hle, lsr, hlsr, hvsr⟩ | ⟨rfl, hlt'⟩
          · refine ⟨((Heap.Extends.snoc _ _).trans ext1).trans (Heap.Extends.snoc _ _),
              _, 0, rfl, .inl ⟨rfl, ?_, _ :: lsr, lrep_allocCons hwd hlsr, ?_⟩⟩
            · simp only [limbsVal_cons, limbsVal_nil, br1] at hle ⊢
              by_cases hx0 : x.toNat < 1 <;> simp only [hx0, ↓reduceIte] at hle ⊢ <;> unfold U64.base at * <;> omega
            · rw [limbsVal_cons, limbsVal_cons, hvsr, limbsVal_nil, u64Mk_toNat, hw1val]
              rw [limbsVal_nil] at hle
              simp only [br1] at hle ⊢
              by_cases hx0 : x.toNat < 1 <;> simp only [hx0, ↓reduceIte] at hle ⊢ <;> unfold U64.base at * <;> omega
          · refine ⟨((Heap.Extends.snoc _ _).trans ext1).trans (Heap.Extends.snoc _ _), _, 1, rfl, .inr ⟨rfl, ?_⟩⟩
            simp only [limbsVal_cons, limbsVal_nil, br1] at hlt' ⊢
            by_cases hx0 : x.toNat < 1 <;> simp only [hx0, ↓reduceIte] at hlt' ⊢ <;> unfold U64.base at * <;> omega
      · obtain ⟨vd1, vbr1, _, evSub1, k1⟩ := evalExprN_let_tuple2_inv evBCons
        obtain ⟨_, vla', vlb', _, _, _, evla', evlb', calSub1⟩ := evalExprN_call2_inv evSub1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb'
        obtain ⟨wd1, hwd1, hts1, rfl⟩ := u64_sub_rep w hvla hvlb (evalFnN_to_evalFn calSub1)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hts1
        obtain ⟨rfl, rfl⟩ := hts1
        have hxlt : x.toNat < U64.base := x.toNat_lt
        have hylt : y.toNat < U64.base := y.toNat_lt
        set br1 : Nat := if x.toNat < y.toNat then 1 else 0
        have hbr1_cast : (if x.toNat < y.toNat then (1 : F) else 0) = (br1 : F) := by
          simp only [br1]; split_ifs <;> simp
        obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
        rcases hcase with ⟨hb0, evB0⟩ | ⟨hbne, evB1⟩
        · have hbeq : b = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj hb0)
          subst hbeq
          obtain ⟨vrr, vbf, _, evRec, k2⟩ := evalExprN_let_tuple2_inv evB0
          obtain ⟨d', vra', vrb', vbr1', _, _, _, hlt, evra', evrb', evbr1', calRec⟩ :=
            evalExprN_call3_inv evRec
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbr1'
          rw [hbr1_cast] at calRec
          obtain ⟨ext1, res', brf, hpair, hsubc⟩ := ih d' hlt (by simp [br1]; split_ifs <;> omega)
            ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          obtain ⟨vcons, vbf', _, evConsOut, evBf', rfl⟩ := evalExprN_tuple2_inv k2
          obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 evConsOut
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evBf'
          rcases hsubc with ⟨rfl, hle, lsr, hlsr, hvsr⟩ | ⟨rfl, hlt'⟩
          · refine ⟨ext1.trans (Heap.Extends.snoc _ _), _, 0, rfl,
              .inl ⟨rfl, ?_, _ :: lsr, lrep_allocCons hwd1 hlsr, ?_⟩⟩
            · rw [limbsVal_cons, limbsVal_cons]; simp only [br1] at hle; split_ifs at hle <;> unfold U64.base at * <;> omega
            · rw [limbsVal_cons, limbsVal_cons, limbsVal_cons, hvsr, u64Mk_toNat]
              simp only [br1] at hle ⊢; split_ifs at hle ⊢ <;> unfold U64.base at * <;> omega
          · refine ⟨ext1.trans (Heap.Extends.snoc _ _), _, 1, rfl, .inr ⟨rfl, ?_⟩⟩
            rw [limbsVal_cons, limbsVal_cons]; simp only [br1] at hlt'; split_ifs at hlt' <;> unfold U64.base at * <;> omega
        · have hbeq : b = 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
            · exact absurd (by simp) hbne
            · rfl
          subst hbeq
          obtain ⟨vd2, vbr2, _, evSub2, k2⟩ := evalExprN_let_tuple2_inv evB1
          obtain ⟨_, vd1', v1, _, _, _, evd1', ev1, calSub2⟩ := evalExprN_call2_inv evSub2
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evd1'
          obtain ⟨_, v1l, _, _, ev1l, cal1⟩ := evalExprN_call1_inv ev1
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1l
          obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
          obtain ⟨wd2, hwd2, hts2, rfl⟩ := u64_sub_rep w hwd1 hw1 (evalFnN_to_evalFn calSub2)
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hts2
          obtain ⟨rfl, rfl⟩ := hts2
          obtain ⟨vtot, _, evTot, k3⟩ := evalExprN_let_bind_inv k2
          obtain ⟨vb1v, vb2v, _, evb1v, evb2v, opAdd⟩ := evalExprN_binary_inv evTot
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1v
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb2v
          obtain rfl := binop_add opAdd
          obtain ⟨vrr, vbf, _, evRec, k4⟩ := evalExprN_let_tuple2_inv k3
          obtain ⟨d', vra', vrb', vtot', _, _, _, hlt, evra', evrb', evtot', calRec⟩ :=
            evalExprN_call3_inv evRec
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtot'
          have hw1val : (u64Mk 1 (by unfold U64.base; omega)).toNat = 1 := u64Mk_toNat
          set br2 : Nat := if (x.toNat + U64.base - y.toNat) % U64.base < 1 then 1 else 0
          have hbr2_cast : (if (u64Mk ((x.toNat + U64.base - y.toNat) % U64.base)
              (Nat.mod_lt _ (by unfold U64.base; omega))).toNat <
              (u64Mk 1 (by unfold U64.base; omega)).toNat then (1 : F) else 0) = (br2 : F) := by
            simp only [br2, u64Mk_toNat, hw1val]; split_ifs <;> simp
          rw [hbr1_cast, hbr2_cast, ← Nat.cast_add] at calRec
          have hbits : br1 + br2 ≤ 1 := by
            simp only [br1, br2]; split_ifs <;> unfold U64.base at * <;> omega
          obtain ⟨ext1, res', brf, hpair, hsubc⟩ := ih d' hlt hbits
            ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          obtain ⟨vcons, vbf', _, evConsOut, evBf', rfl⟩ := evalExprN_tuple2_inv k4
          obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 evConsOut
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evBf'
          rcases hsubc with ⟨rfl, hle, lsr, hlsr, hvsr⟩ | ⟨rfl, hlt'⟩
          · refine ⟨ext1.trans (Heap.Extends.snoc _ _), _, 0, rfl,
              .inl ⟨rfl, ?_, _ :: lsr, lrep_allocCons hwd2 hlsr, ?_⟩⟩
            · rw [limbsVal_cons, limbsVal_cons]; simp only [br1, br2] at hle; split_ifs at hle <;> unfold U64.base at * <;> omega
            · rw [limbsVal_cons, limbsVal_cons, limbsVal_cons, hvsr, u64Mk_toNat,
                u64Mk_toNat, hw1val]
              simp only [br1, br2] at hle ⊢; split_ifs at hle ⊢ <;> unfold U64.base at * <;> omega
          · refine ⟨ext1.trans (Heap.Extends.snoc _ _), _, 1, rfl, .inr ⟨rfl, ?_⟩⟩
            rw [limbsVal_cons, limbsVal_cons]; simp only [br1, br2] at hlt'; split_ifs at hlt' <;> unfold U64.base at * <;> omega

theorem eval_klimbs_sub (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_sub" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (na - nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vres, vbr, hm1, evSB, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨d', va, vb, v0, _, _, h3, _, eva, evb, ev0, calSB⟩ := evalExprN_call3_inv evSB
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
  have hcal : EvalFnN world d' "KernelPrim::klimbs_sub_borrow" [pa, pb, .field ((0 : Nat) : F)] h3 (.tuple [vres, vbr]) hm1 := by
    simpa [kpQual] using calSB
  obtain ⟨ext1, res', br, hpair, hsubc⟩ := eval_klimbs_sub_borrow_N fc w d' (by omega) ha hb hcal
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
  rcases hcase with ⟨hbr1, evNil⟩ | ⟨hbr0, _, evNorm⟩
  · have hlt : na < nb := by
      rcases hsubc with ⟨h0, _, _⟩ | ⟨_, hlt⟩
      · exact absurd ((Value.field.inj hbr1).symm.trans h0) one_ne_zero
      · omega
    obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evNil
    exact ⟨ext1.trans (Heap.Extends.snoc _ _), [], lrep_allocNil _, by simp [limbsVal_nil]; omega, canonLimbs_nil⟩
  · have ⟨hle, hres⟩ : nb ≤ na ∧ RepLimbs hm1 (na - nb) vres := by
      rcases hsubc with ⟨_, hle, hr⟩ | ⟨h1, _⟩
      · exact ⟨by omega, by simpa using hr⟩
      · exact absurd ((Value.field.inj hbr0).symm.trans h1) zero_ne_one
    obtain ⟨_, vres', _, _, evr', calN⟩ := evalExprN_call1_inv evNorm
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
    obtain ⟨ext2, hr'⟩ := eval_klimbs_normalize w hres (evalFnN_to_evalFn calN)
    exact ⟨ext1.trans ext2, hr'⟩

theorem eval_klimbs_dec (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na : Nat} {pa r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa)
    (ev : EvalFn world "KernelPrim::klimbs_dec" [pa] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (na - 1) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vone, hm1, evOne, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨ext0, honeC⟩ := eval_const_single_limb fc w (b := 1) (by omega) (by omega) evOne
  obtain ⟨_, va', vo', _, _, _, eva', evo', calSub⟩ := evalExprN_call2_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo'
  obtain ⟨ext2, hr⟩ := eval_klimbs_sub fc w (repLimbs_mono ext0 ha) honeC.toRepLimbs (evalFnN_to_evalFn calSub)
  exact ⟨ext0.trans ext2, hr⟩

theorem eval_klimbs_le (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_le" [pa, pb] h r h') :
    Heap.Extends h h' ∧ r = .field (if na ≤ nb then 1 else 0) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vres, vbr, hm1, evSB, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨d', va, vb, v0, _, _, h3, _, eva, evb, ev0, calSB⟩ := evalExprN_call3_inv evSB
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
  have hcal : EvalFnN world d' "KernelPrim::klimbs_sub_borrow" [pa, pb, .field ((0 : Nat) : F)] h3 (.tuple [vres, vbr]) hm1 := by
    simpa [kpQual] using calSB
  obtain ⟨ext1, res', br, hpair, hsubc⟩ := eval_klimbs_sub_borrow_N fc w d' (by omega) ha hb hcal
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evScr
  rcases hcase with ⟨hbr1, evLit1⟩ | ⟨hbrne, evZ⟩
  · have hlt : na < nb := by
      rcases hsubc with ⟨h0, _, _⟩ | ⟨_, hlt⟩
      · exact absurd ((Value.field.inj hbr1).symm.trans h0) one_ne_zero
      · omega
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evLit1
    exact ⟨ext1, by simp [show na ≤ nb by omega]⟩
  · have ⟨hle, hres⟩ : nb ≤ na ∧ RepLimbs hm1 (na - nb) vres := by
      rcases hsubc with ⟨_, hle, hr⟩ | ⟨h1, _⟩
      · exact ⟨by omega, by simpa using hr⟩
      · exact absurd (by rw [h1]) hbrne
    obtain ⟨_, vres', _, _, evr', calZ⟩ := evalExprN_call1_inv evZ
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
    obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w hres (evalFnN_to_evalFn calZ)
    refine ⟨ext1, ?_⟩
    rw [hz]
    by_cases hle' : na ≤ nb
    · have : na - nb = 0 := by omega
      simp [hle', this]
    · have : na - nb ≠ 0 := by omega
      simp [hle', this]

theorem eval_klimbs_lt (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_lt" [pa, pb] h r h') :
    Heap.Extends h h' ∧ r = .field (if na < nb then 1 else 0) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨v1, vle, _, ev1, evLe, opSub⟩ := evalExprN_binary_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
  obtain ⟨_, vb', va', _, _, _, evb', eva', calLe⟩ := evalExprN_call2_inv evLe
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨ext, hle⟩ := eval_klimbs_le fc w hb ha (evalFnN_to_evalFn calLe)
  subst hle
  obtain rfl := binop_sub opSub
  refine ⟨ext, ?_⟩
  by_cases hlt : na < nb
  · have hnotle : ¬ nb ≤ na := by omega
    simp [hlt, hnotle]
  · have hle' : nb ≤ na := by omega
    simp [hlt, hle']

private theorem eval_klimbs_eq_canon_N (w : KernelPrimWorld world) :
    ∀ (d : Nat) {la lb : List UInt64} {pa pb r : SourceValue F} {h h' : Heap F},
      LRep h la pa → LRep h lb pb →
      EvalFnN world d "KernelPrim::klimbs_eq_canon" [pa, pb] h r h' →
      r = .field (if la = lb then 1 else 0) ∧ h' = h := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro la lb pa pb r h h' hla hlb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evANil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evACons⟩
    · rcases evalExprN_match_list_nil_wild_var_inv (by simp) hlb evANil with
        ⟨rfl, ev1⟩ | ⟨hne, ev0⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
        exact ⟨by simp, rfl⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
        exact ⟨by simp [hne.symm], rfl⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evACons with
        ⟨rfl, ev0⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evBCons⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
        exact ⟨by simp, rfl⟩
      · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv evBCons
        obtain ⟨_, vla', vlb', _, _, _, evla', evlb', calEq⟩ := evalExprN_call2_inv evScr
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb'
        obtain ⟨heq, rfl⟩ := u64_eq_rep w hvla hvlb (evalFnN_to_evalFn calEq)
        rcases hcase with ⟨hv1, evRec⟩ | ⟨hv0, _, evZero⟩
        · have hxy : x = y := by
            by_contra hne
            rw [ite_eq_right hne] at heq
            exact one_ne_zero (Value.field.inj (hv1.symm.trans heq))
          subst hxy
          obtain ⟨d', vra', vrb', _, _, hlt, evra', evrb', calRec⟩ := evalExprN_call2_inv evRec
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
          obtain ⟨hrec, rfl⟩ := ih d' hlt hvra hvrb calRec
          exact ⟨by simp [hrec], rfl⟩
        · have hxy : x ≠ y := by
            intro heq'
            rw [ite_eq_left heq'] at heq
            exact zero_ne_one (Value.field.inj (hv0.symm.trans heq))
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
          exact ⟨by simp [hxy], rfl⟩

theorem eval_klimbs_eq_canon (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbsC h na pa) (hb : RepLimbsC h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_eq_canon" [pa, pb] h r h') :
    r = .field (if na = nb then 1 else 0) ∧ h' = h := by
  obtain ⟨la, hla, rfl, hca⟩ := ha
  obtain ⟨lb, hlb, rfl, hcb⟩ := hb
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨hr, rfl⟩ := eval_klimbs_eq_canon_N w d hla hlb evN
  refine ⟨?_, rfl⟩
  rw [hr]
  by_cases h : la = lb
  · subst h; simp
  · have hne : limbsVal la ≠ limbsVal lb := fun hv => h (canonLimbs_inj hca hcb hv)
    simp [h, hne]

theorem eval_klimbs_beq (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_beq" [pa, pb] h r h') :
    Heap.Extends h h' ∧ r = .field (if na = nb then 1 else 0) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, vna, vnb, _, _, _, evna, evnb, calEq⟩ := evalExprN_call2_inv body
  obtain ⟨_, va', _, _, eva', calNa⟩ := evalExprN_call1_inv evna
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨ext1, hca⟩ := eval_klimbs_normalize w ha (evalFnN_to_evalFn calNa)
  obtain ⟨_, vb', _, _, evb', calNb⟩ := evalExprN_call1_inv evnb
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨ext2, hcb⟩ := eval_klimbs_normalize w (repLimbs_mono ext1 hb) (evalFnN_to_evalFn calNb)
  obtain ⟨hr, rfl⟩ := eval_klimbs_eq_canon w (repLimbsC_mono ext2 hca) hcb (evalFnN_to_evalFn calEq)
  exact ⟨ext1.trans ext2, hr⟩

/-! ### 4.3 Multiplication, Division, GCD, Powers, Bitwise & Shifts -/

private theorem eval_klimbs_mul_single_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {a c : UInt64} {nb : Nat} {va pb vc r : SourceValue F} {h h' : Heap F},
      RepU64 h a va → RepLimbs h nb pb → RepU64 h c vc →
      EvalFnN world d "KernelPrim::klimbs_mul_single" [va, pb, vc] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (a.toNat * nb + c.toNat) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro a c nb va pb vc r h h' hva ⟨lb, hlb, rfl⟩ hvc evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hlb body with
      ⟨rfl, evNil⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evCons⟩
    · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv evNil
      obtain ⟨_, vc', _, _, evc', calZ⟩ := evalExprN_call1_inv evScr
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc'
      obtain ⟨hz, rfl⟩ := u64_is_zero_rep w hvc (evalFnN_to_evalFn calZ)
      rcases hcase with ⟨hv1, evOutNil⟩ | ⟨hv0, _, evOutCons⟩
      · have hc0 : c.toNat = 0 := by
          by_contra hne
          rw [ite_eq_right hne] at hz
          exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
        obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evOutNil
        exact ⟨Heap.Extends.snoc _ _, [], lrep_allocNil _, by simp [limbsVal_nil, hc0]⟩
      · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evOutCons
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
        obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evtl
        exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _), [c],
          lrep_allocCons hvc (lrep_allocNil _), by simp [limbsVal_cons, limbsVal_nil]⟩
    · obtain ⟨vlo, vhi, _, evMul, k1⟩ := evalExprN_let_tuple2_inv evCons
      obtain ⟨_, va', vb', _, _, _, eva', evb', calMul⟩ := evalExprN_call2_inv evMul
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
      obtain ⟨wlo, whi, hwlo, hwhi, htm, rfl⟩ := u64_mul_rep w hva hvlb (evalFnN_to_evalFn calMul)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htm
      obtain ⟨rfl, rfl⟩ := htm
      obtain ⟨vsum, vcout, _, evAdd, k2⟩ := evalExprN_let_tuple2_inv k1
      obtain ⟨_, vlo', vc', _, _, _, evlo', evc', calAdd⟩ := evalExprN_call2_inv evAdd
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlo'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc'
      obtain ⟨wsum, hwsum, hta, rfl⟩ := u64_add_rep w hwlo hvc (evalFnN_to_evalFn calAdd)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hta
      obtain ⟨rfl, rfl⟩ := hta
      obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k2
      obtain ⟨_, vco, _, _, evco, calTF⟩ := evalExprN_call1_inv evScr
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evco
      obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF)
      have halt : a.toNat < U64.base := u64_toNat_lt_base a
      have hylt : y.toNat < U64.base := u64_toNat_lt_base y
      have hclt : c.toNat < U64.base := u64_toNat_lt_base c
      have hhi_lt : (a.toNat * y.toNat) / U64.base + 1 < U64.base := by
        have hb : 2 ≤ U64.base := by unfold U64.base; omega
        have hmul_le : a.toNat * y.toNat ≤ (U64.base - 1) * (U64.base - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hmul_lt : (U64.base - 1) * (U64.base - 1) < (U64.base - 1) * U64.base :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have h1 : a.toNat * y.toNat < (U64.base - 1) * U64.base := lt_of_le_of_lt hmul_le hmul_lt
        have h2 : (a.toNat * y.toNat) / U64.base < U64.base - 1 :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
        omega
      have hcout_le : ((a.toNat * y.toNat) % U64.base + c.toNat) / U64.base < 2 := by
        have := Nat.mod_lt (a.toNat * y.toNat) (show 0 < U64.base by unfold U64.base; omega)
        unfold U64.base at *; omega
      rcases hcase with ⟨hc0, evNoC⟩ | ⟨hcne, evYesC⟩
      · have hco0 : ((a.toNat * y.toNat) % U64.base + c.toNat) / U64.base = 0 :=
          fc.natCast_inj (by omega) (by omega) (by simpa [u64Mk_toNat] using Value.field.inj hc0)
        obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evNoC
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
        obtain ⟨d', va'', vr'', vhi', _, _, _, hlt, eva'', evr'', evhi', calRec⟩ :=
          evalExprN_call3_inv evtl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva''
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr''
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhi'
        obtain ⟨ext1, lsr, hlsr, hvsr⟩ := ih d' hlt hva ⟨lb0, hvrb, rfl⟩ hwhi calRec
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), _ :: lsr, lrep_allocCons hwsum hlsr, ?_⟩
        rw [limbsVal_cons, limbsVal_cons, hvsr, u64Mk_toNat, u64Mk_toNat,
          u64Mk_toNat]
        have hdm := Nat.div_add_mod (a.toNat * y.toNat) U64.base
        have hdm2 := Nat.div_add_mod ((a.toNat * y.toNat) % U64.base + c.toNat) U64.base
        rw [hco0, Nat.mul_zero, Nat.zero_add] at hdm2
        nlinarith
      · have hco1 : ((a.toNat * y.toNat) % U64.base + c.toNat) / U64.base = 1 := by
          by_contra hne1
          have h0 : ((a.toNat * y.toNat) % U64.base + c.toNat) / U64.base = 0 := by
            generalize hq : ((a.toNat * y.toNat) % U64.base + c.toNat) / U64.base = q at hcout_le hne1 ⊢
            omega
          exact hcne (by simp [u64Mk_toNat, h0])
        obtain ⟨vhi1, _, _, evAddHi, k3⟩ := evalExprN_let_tuple2_wild_right_inv evYesC
        obtain ⟨_, vhi', v1, _, _, _, evhi', ev1, calAddHi⟩ := evalExprN_call2_inv evAddHi
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhi'
        obtain ⟨_, v1l, _, _, ev1l, cal1⟩ := evalExprN_call1_inv ev1
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1l
        obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
        obtain ⟨whi1, hwhi1, hth, rfl⟩ := u64_add_rep w hwhi hw1 (evalFnN_to_evalFn calAddHi)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hth
        obtain ⟨rfl, rfl⟩ := hth
        obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 k3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
        obtain ⟨d', va'', vr'', vhi1', _, _, _, hlt, eva'', evr'', evhi1', calRec⟩ :=
          evalExprN_call3_inv evtl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva''
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr''
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhi1'
        obtain ⟨ext1, lsr, hlsr, hvsr⟩ := ih d' hlt hva ⟨lb0, hvrb, rfl⟩ hwhi1 calRec
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), _ :: lsr, lrep_allocCons hwsum hlsr, ?_⟩
        rw [limbsVal_cons, limbsVal_cons, hvsr, u64Mk_toNat, u64Mk_toNat,
          u64Mk_toNat, u64Mk_toNat, u64Mk_toNat,
          Nat.mod_eq_of_lt hhi_lt]
        have hdm := Nat.div_add_mod (a.toNat * y.toNat) U64.base
        have hdm2 := Nat.div_add_mod ((a.toNat * y.toNat) % U64.base + c.toNat) U64.base
        rw [hco1, Nat.mul_one] at hdm2
        nlinarith

private theorem eval_klimbs_mul_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_mul" [pa, pb] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (na * nb) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro na nb pa pb r h h' ha ⟨lb, hlb, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hlb body with
      ⟨rfl, evBNil⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evBCons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evBNil
      exact ⟨Heap.Extends.refl _, [], hlb, by simp [limbsVal_nil]⟩
    · obtain ⟨vscrB, _, evScrB, hcaseB⟩ := evalExprN_match_lit_lit_inv evBCons
      obtain ⟨_, vlb', _, _, evlb', calZB⟩ := evalExprN_call1_inv evScrB
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb'
      obtain ⟨hzB, rfl⟩ := u64_is_zero_rep w hvlb (evalFnN_to_evalFn calZB)
      rcases hcaseB with ⟨hvB1, evB0⟩ | ⟨_, _, evBNz⟩
      · have hy0 : y.toNat = 0 := by
          by_contra hne
          rw [ite_eq_right hne] at hzB
          exact one_ne_zero (Value.field.inj (hvB1.symm.trans hzB))
        obtain ⟨vhi, _, evRec, k1⟩ := evalExprN_let_bind_inv evB0
        obtain ⟨d', va', vrb', _, _, hlt, eva', evrb', calRec⟩ := evalExprN_call2_inv evRec
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
        obtain ⟨ext1, lhi, hlhi, hvhi⟩ := ih d' hlt ha ⟨lb0, hvrb, rfl⟩ calRec
        rcases evalExprN_match_list_nil_wild_var_inv (by simp) hlhi k1 with
          ⟨rfl, evHiNil⟩ | ⟨_, evHiCons⟩
        · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evHiNil
          refine ⟨ext1, [], hlhi, ?_⟩
          rw [limbsVal_nil] at hvhi ⊢
          rw [limbsVal_cons, hy0, Nat.zero_add, Nat.mul_left_comm, ← hvhi, Nat.mul_zero]
        · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
            evalExprN_store_listCons_inv ty_subst_nil_arr8 evHiCons
          obtain ⟨_, v0l, _, _, ev0l, cal0⟩ := evalExprN_call1_inv evhd
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0l
          obtain ⟨hw0, rfl⟩ := eval_u64_byte_lit fc w (b := 0) (by omega) (evalFnN_to_evalFn cal0)
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
          refine ⟨ext1.trans (Heap.Extends.snoc _ _), _ :: lhi, lrep_allocCons hw0 hlhi, ?_⟩
          rw [limbsVal_cons, limbsVal_cons, u64Mk_toNat, hy0, hvhi]; ring
      · obtain ⟨la, hla, rfl⟩ := ha
        have hb : RepLimbs _ (limbsVal (y :: lb0)) pb := ⟨y :: lb0, hlb, rfl⟩
        rcases evalExprN_match_list_var_inv (by simp) hla evBNz with
          ⟨rfl, evNil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evCons⟩
        · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evNil
          exact ⟨Heap.Extends.refl _, [], hla, by simp [limbsVal_nil]⟩
        · obtain ⟨vhi, hm1, evRec, k1⟩ := evalExprN_let_bind_inv evCons
          obtain ⟨d', vra', vb', _, _, hlt, evra', evb', calRec⟩ := evalExprN_call2_inv evRec
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
          obtain ⟨ext1, lhi, hlhi, hvhi⟩ := ih d' hlt ⟨la0, hvra, rfl⟩ hb calRec
          obtain ⟨vscr, hm1', evScr, hcase⟩ := evalExprN_match_lit_lit_inv k1
          obtain ⟨_, vla', _, _, evla', calZ⟩ := evalExprN_call1_inv evScr
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
          obtain ⟨hz, rfl⟩ := u64_is_zero_rep w (repU64_heapMono₂ ext1 hvla) (evalFnN_to_evalFn calZ)
          rcases hcase with ⟨hv1, evA0⟩ | ⟨_, _, evANz⟩
          · have hx0 : x.toNat = 0 := by
              by_contra hne
              rw [ite_eq_right hne] at hz
              exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
            rcases evalExprN_match_list_nil_wild_var_inv (by simp) hlhi evA0 with
              ⟨rfl, evHiNil⟩ | ⟨_, evHiCons⟩
            · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evHiNil
              refine ⟨ext1, [], hlhi, ?_⟩
              rw [limbsVal_nil] at hvhi ⊢
              rw [limbsVal_cons, hx0, Nat.zero_add, Nat.mul_assoc, ← hvhi, Nat.mul_zero]
            · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
                evalExprN_store_listCons_inv ty_subst_nil_arr8 evHiCons
              obtain ⟨_, v0l, _, _, ev0l, cal0⟩ := evalExprN_call1_inv evhd
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0l
              obtain ⟨hw0, rfl⟩ := eval_u64_byte_lit fc w (b := 0) (by omega) (evalFnN_to_evalFn cal0)
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
              refine ⟨ext1.trans (Heap.Extends.snoc _ _), _ :: lhi, lrep_allocCons hw0 hlhi, ?_⟩
              rw [limbsVal_cons, limbsVal_cons, u64Mk_toNat, hx0, hvhi]; ring
          · obtain ⟨vprod, hm2, evProd, k2⟩ := evalExprN_let_bind_inv evANz
            obtain ⟨ext2, hprod⟩ : Heap.Extends hm1' hm2 ∧ RepLimbs hm2 (x.toNat * limbsVal (y :: lb0)) vprod := by
              obtain ⟨veq, _, evEqScr, hEqCase⟩ := evalExprN_match_lit_lit_inv evProd
              obtain ⟨_, vla'', v1arg, _, _, _, evla'', ev1arg, calEq⟩ := evalExprN_call2_inv evEqScr
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla''
              obtain ⟨_, v1l, _, _, ev1l, cal1⟩ := evalExprN_call1_inv ev1arg
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1l
              obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
              obtain ⟨heq1, rfl⟩ := u64_eq_rep w (repU64_heapMono₂ ext1 hvla) hw1 (evalFnN_to_evalFn calEq)
              rcases hEqCase with ⟨hv1', evIs1⟩ | ⟨_, _, evNot1⟩
              · have hx1 : x = u64Mk 1 (by unfold U64.base; omega) := by
                  by_contra hne
                  rw [ite_eq_right hne] at heq1
                  exact one_ne_zero (Value.field.inj (hv1'.symm.trans heq1))
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evIs1
                refine ⟨Heap.Extends.refl _, ?_⟩
                rw [hx1, u64Mk_toNat, Nat.one_mul]
                exact repLimbs_mono ext1 hb
              · obtain ⟨d2, vla''', vb'', vz, _, _, _, _, evla''', evb'', evz, calMS⟩ :=
                  evalExprN_call3_inv evNot1
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'''
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb''
                obtain ⟨_, v0l, _, _, ev0l, cal0⟩ := evalExprN_call1_inv evz
                obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0l
                obtain ⟨hw0, rfl⟩ := eval_u64_byte_lit fc w (b := 0) (by omega) (evalFnN_to_evalFn cal0)
                obtain ⟨ext2, hprod0⟩ := eval_klimbs_mul_single_N fc w d2
                  (repU64_heapMono₂ ext1 hvla) (repLimbs_mono ext1 hb) hw0 calMS
                rw [u64Mk_toNat, Nat.add_zero] at hprod0
                exact ⟨ext2, hprod0⟩
            rcases evalExprN_match_list_nil_wild_var_inv (by simp) (lrep_mono ext2 hlhi) k2 with
              ⟨rfl, evHiNil⟩ | ⟨_, evHiCons⟩
            · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evHiNil
              rw [limbsVal_nil] at hvhi
              have heq : x.toNat * limbsVal (y :: lb0) = limbsVal (x :: la0) * limbsVal (y :: lb0) := by
                rw [limbsVal_cons x la0, Nat.add_mul, Nat.mul_assoc, ← hvhi, Nat.mul_zero, Nat.add_zero]
              exact ⟨ext1.trans ext2, heq ▸ hprod⟩
            · obtain ⟨vsh, hm3, evSh, k3⟩ := evalExprN_let_bind_inv evHiCons
              obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
                evalExprN_store_listCons_inv ty_subst_nil_arr8 evSh
              obtain ⟨_, v0l, _, _, ev0l, cal0'⟩ := evalExprN_call1_inv evhd
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0l
              obtain ⟨hw0', rfl⟩ := eval_u64_byte_lit fc w (b := 0) (by omega) (evalFnN_to_evalFn cal0')
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
              obtain ⟨_, vp', vsh', _, _, _, evp', evsh', calAdd⟩ := evalExprN_call2_inv k3
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsh'
              have hsh : RepLimbs _ (U64.base * (limbsVal la0 * limbsVal (y :: lb0))) _ :=
                ⟨_ :: lhi, lrep_allocCons hw0' (lrep_mono ext2 hlhi),
                  by rw [limbsVal_cons, u64Mk_toNat, hvhi, Nat.zero_add]⟩
              obtain ⟨ext3, hadd⟩ := eval_klimbs_add fc w
                (repLimbs_mono (Heap.Extends.snoc _ _) hprod) hsh
                (evalFnN_to_evalFn calAdd)
              have heq : x.toNat * limbsVal (y :: lb0) + U64.base * (limbsVal la0 * limbsVal (y :: lb0)) =
                  limbsVal (x :: la0) * limbsVal (y :: lb0) := by
                rw [limbsVal_cons x la0]; ring
              exact ⟨((ext1.trans ext2).trans (Heap.Extends.snoc _ _)).trans ext3, heq ▸ hadd⟩

theorem eval_klimbs_mul (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_mul" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (na * nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_mul_N fc w d ha hb evN

private theorem eval_divide_grow_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      0 < nb → RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::divide_grow" [pa, pb] h r h' →
      Heap.Extends h h' ∧ ∃ vq vr, r = .tuple [vq, vr] ∧
        RepLimbs h' (na / nb) vq ∧ RepLimbs h' (na % nb) vr := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro na nb pa pb r h h' hpos ha hb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    obtain ⟨vscr, hm1, evScr, hcase⟩ := evalExprN_match_lit_wild_inv body
    obtain ⟨_, vb', va', _, _, _, evb', eva', calLe⟩ := evalExprN_call2_inv evScr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
    obtain ⟨ext1, hle⟩ := eval_klimbs_le fc w hb ha (evalFnN_to_evalFn calLe)
    rcases hcase with ⟨hv0, evBase⟩ | ⟨hvne, evStep⟩
    · have hlt : na < nb := by
        by_contra hge
        rw [ite_eq_left (by omega)] at hle
        exact zero_ne_one (Value.field.inj (hv0.symm.trans hle))
      obtain ⟨vq, vr, _, evq, evr, rfl⟩ := evalExprN_tuple2_inv evBase
      obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evq
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr
      exact ⟨ext1.trans (Heap.Extends.snoc _ _), _, _, rfl,
        ⟨[], lrep_allocNil _, by simp [limbsVal_nil, Nat.div_eq_of_lt hlt]⟩,
        by rw [Nat.mod_eq_of_lt hlt]; exact repLimbs_mono (ext1.trans (Heap.Extends.snoc _ _)) ha⟩
    · have hge : nb ≤ na := by
        by_contra hlt
        rw [ite_eq_right (by omega)] at hle
        exact hvne hle
      obtain ⟨vq, vr, hm2, evRec, k1⟩ := evalExprN_let_tuple2_inv evStep
      obtain ⟨d', va'', vb2, _, _, hltD, eva'', evb2, calRec⟩ := evalExprN_call2_inv evRec
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva''
      obtain ⟨_, vb1', vb2', _, _, _, evb1', evb2', calAddB⟩ := evalExprN_call2_inv evb2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb2'
      obtain ⟨ext2, h2b⟩ := eval_klimbs_add fc w (repLimbs_mono ext1 hb) (repLimbs_mono ext1 hb)
        (evalFnN_to_evalFn calAddB)
      obtain ⟨ext3, vq', vr', hpair, hq, hr⟩ := ih d' hltD (by omega)
        (repLimbs_mono (ext1.trans ext2) ha) h2b calRec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      obtain ⟨vq2, hm3, evQ2, k2⟩ := evalExprN_let_bind_inv k1
      obtain ⟨_, vq1', vq2', _, _, _, evq1', evq2', calAddQ⟩ := evalExprN_call2_inv evQ2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq2'
      obtain ⟨ext4, hq2⟩ := eval_klimbs_add fc w hq hq (evalFnN_to_evalFn calAddQ)
      obtain ⟨vscr2, hm4, evScr2, hcase2⟩ := evalExprN_match_lit_wild_inv k2
      obtain ⟨_, vb''', vr''', _, _, _, evb''', evr''', calLe2⟩ := evalExprN_call2_inv evScr2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'''
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'''
      have ext14 := ((ext1.trans ext2).trans ext3).trans ext4
      obtain ⟨ext5, hle2⟩ := eval_klimbs_le fc w (repLimbs_mono ext14 hb) (repLimbs_mono ext4 hr)
        (evalFnN_to_evalFn calLe2)
      have hdm := div_mod_double (n := na) hpos
      rcases hcase2 with ⟨hv0', evSmall⟩ | ⟨hvne', evBig⟩
      · have hrlt : na % (nb + nb) < nb := by
          by_contra hge'
          rw [ite_eq_left (by omega)] at hle2
          exact zero_ne_one (Value.field.inj (hv0'.symm.trans hle2))
        obtain ⟨hdiv, hmod⟩ := hdm.1 hrlt
        obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExprN_tuple2_inv evSmall
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo2
        exact ⟨ext14.trans ext5, _, _, rfl,
          hdiv ▸ repLimbs_mono ext5 hq2, hmod ▸ repLimbs_mono (ext4.trans ext5) hr⟩
      · have hrge : nb ≤ na % (nb + nb) := by
          by_contra hlt'
          rw [ite_eq_right (by omega)] at hle2
          exact hvne' hle2
        obtain ⟨hdiv, hmod⟩ := hdm.2 hrge
        obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExprN_tuple2_inv evBig
        obtain ⟨_, vq2'', _, _, evq2'', calSucc⟩ := evalExprN_call1_inv evo1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq2''
        obtain ⟨ext6, hqsucc⟩ := eval_klimbs_succ fc w (repLimbs_mono ext5 hq2)
          (evalFnN_to_evalFn calSucc)
        obtain ⟨_, vr4, vb4, _, _, _, evr4, evb4, calSub⟩ := evalExprN_call2_inv evo2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr4
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb4
        obtain ⟨ext7, hrsub⟩ := eval_klimbs_sub fc w (repLimbs_mono ((ext4.trans ext5).trans ext6) hr)
          (repLimbs_mono ((ext14.trans ext5).trans ext6) hb) (evalFnN_to_evalFn calSub)
        exact ⟨((ext14.trans ext5).trans ext6).trans ext7, _, _, rfl,
          hdiv ▸ repLimbs_mono ext7 hqsucc, hmod ▸ hrsub.toRepLimbs⟩

theorem eval_ordinary_div_mod (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::ordinary_div_mod" [pa, pb] h r h') :
    Heap.Extends h h' ∧ ∃ vq vr, r = .tuple [vq, vr] ∧
      RepLimbs h' (na / nb) vq ∧ RepLimbs h' (na % nb) vr := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨van, _, evAn, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, va', _, _, eva', calNa⟩ := evalExprN_call1_inv evAn
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨ext1, han⟩ := eval_klimbs_normalize w ha (evalFnN_to_evalFn calNa)
  obtain ⟨vbn, _, evBn, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨_, vb', _, _, evb', calNb⟩ := evalExprN_call1_inv evBn
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨ext2, hbn⟩ := eval_klimbs_normalize w (repLimbs_mono ext1 hb) (evalFnN_to_evalFn calNb)
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k2
  obtain ⟨_, vbn', _, _, evbn', calZ⟩ := evalExprN_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbn'
  obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w hbn.toRepLimbs (evalFnN_to_evalFn calZ)
  rcases hcase with ⟨hv1, evZ⟩ | ⟨hvne, evNz⟩
  · have hb0 : nb = 0 := by
      by_contra hne; rw [ite_eq_right hne] at hz; exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
    subst hb0
    obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExprN_tuple2_inv evZ
    obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 ev0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev1
    exact ⟨(ext1.trans ext2).trans (Heap.Extends.snoc _ _), _, _, rfl,
      ⟨[], lrep_allocNil _, by simp [limbsVal_nil]⟩,
      by simp [Nat.mod_zero]; exact repLimbs_mono (ext2.trans (Heap.Extends.snoc _ _)) han.toRepLimbs⟩
  · have hpos : 0 < nb := by
      by_contra h0; have : nb = 0 := by omega
      rw [ite_eq_left this] at hz; exact hvne hz
    obtain ⟨d', van', vbn'', _, _, _, evan', evbn'', calDG⟩ := evalExprN_call2_inv evNz
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evan'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbn''
    obtain ⟨ext3, vq, vr, rfl, hq, hr⟩ := eval_divide_grow_N fc w d' hpos
      (repLimbs_mono ext2 han.toRepLimbs) hbn.toRepLimbs calDG
    exact ⟨(ext1.trans ext2).trans ext3, vq, vr, rfl, hq, hr⟩

theorem eval_klimbs_div_mod (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_div_mod" [pa, pb] h r h') :
    Heap.Extends h h' ∧ ∃ vq vr, r = .tuple [vq, vr] ∧
      RepLimbsC h' (na / nb) vq ∧ RepLimbsC h' (na % nb) vr := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vqh, vrh, _, evODM, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨_, va', vb', _, _, _, eva', evb', calODM⟩ := evalExprN_call2_inv evODM
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨ext1, vq0, vr0, hpair, hq0, hr0⟩ := eval_ordinary_div_mod fc w ha hb (evalFnN_to_evalFn calODM)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  obtain ⟨vq, _, evNq, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨_, vq0', _, _, evq0', calNq⟩ := evalExprN_call1_inv evNq
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq0'
  obtain ⟨ext2, hqc⟩ := eval_klimbs_normalize w hq0 (evalFnN_to_evalFn calNq)
  obtain ⟨vr, _, evNr, k3⟩ := evalExprN_let_bind_inv k2
  obtain ⟨_, vr0', _, _, evr0', calNr⟩ := evalExprN_call1_inv evNr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0'
  obtain ⟨ext3, hrc⟩ := eval_klimbs_normalize w (repLimbs_mono ext2 hr0) (evalFnN_to_evalFn calNr)
  have extTot : Heap.Extends _ h' := evN.heap_extends
  have extAfterR : Heap.Extends _ h' := k3.heap_extends
  obtain ⟨_, _, _, k4⟩ := evalExprN_let_bind_inv k3
  obtain ⟨_, _, _, k5⟩ := evalExprN_let_bind_inv k4
  obtain ⟨_, _, _, k6⟩ := evalExprN_let_bind_inv k5
  obtain ⟨_, _, _, k7⟩ := evalExprN_let_wildcard_inv k6
  obtain ⟨_, _, _, hcase⟩ := evalExprN_match_lit_lit_inv k7
  rcases hcase with ⟨_, evZ⟩ | ⟨_, _, evNz⟩
  · obtain ⟨_, _, _, evOut⟩ := evalExprN_let_wildcard_inv evZ
    obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExprN_tuple2_inv evOut
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo2
    exact ⟨extTot, _, _, rfl,
      repLimbsC_mono (ext3.trans extAfterR) hqc,
      repLimbsC_mono extAfterR hrc⟩
  · obtain ⟨_, _, _, evOut⟩ := evalExprN_let_wildcard_inv evNz
    obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExprN_tuple2_inv evOut
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo2
    exact ⟨extTot, _, _, rfl,
      repLimbsC_mono (ext3.trans extAfterR) hqc,
      repLimbsC_mono extAfterR hrc⟩

theorem eval_klimbs_div (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_div" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (na / nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vq, _, _, evDM, k1⟩ := evalExprN_let_tuple2_wild_right_inv body
  obtain ⟨_, va', vb', _, _, _, eva', evb', calDM⟩ := evalExprN_call2_inv evDM
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨ext, vq', _, hpair, hq, _⟩ := eval_klimbs_div_mod fc w ha hb (evalFnN_to_evalFn calDM)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
  obtain ⟨rfl, _⟩ := hpair
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) k1
  exact ⟨ext, hq⟩

theorem eval_klimbs_mod (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_mod" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (na % nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, vr, _, evDM, k1⟩ := evalExprN_let_tuple2_wild_left_inv body
  obtain ⟨_, va', vb', _, _, _, eva', evb', calDM⟩ := evalExprN_call2_inv evDM
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨ext, _, vr', hpair, _, hr⟩ := eval_klimbs_div_mod fc w ha hb (evalFnN_to_evalFn calDM)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
  obtain ⟨_, rfl⟩ := hpair
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) k1
  exact ⟨ext, hr⟩

private theorem eval_klimbs_gcd_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_gcd" [pa, pb] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (Nat.gcd na nb) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro na nb pa pb r h h' ha hb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv body
    obtain ⟨_, vb', _, _, evb', calZ⟩ := evalExprN_call1_inv evScr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
    obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w hb (evalFnN_to_evalFn calZ)
    rcases hcase with ⟨hv1, evA⟩ | ⟨_, _, evRec⟩
    · have hb0 : nb = 0 := by
        by_contra hne; rw [ite_eq_right hne] at hz; exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
      subst hb0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evA
      exact ⟨Heap.Extends.refl _, by simpa [Nat.gcd_zero_right] using ha⟩
    · obtain ⟨d', vb'', vm, _, _, hlt, evb'', evm, calRec⟩ := evalExprN_call2_inv evRec
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb''
      obtain ⟨_, va''', vb''', _, _, _, eva''', evb''', calMod⟩ := evalExprN_call2_inv evm
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'''
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'''
      obtain ⟨ext1, hmod⟩ := eval_klimbs_mod fc w ha hb (evalFnN_to_evalFn calMod)
      obtain ⟨ext2, hgcd⟩ := ih d' hlt (repLimbs_mono ext1 hb) hmod.toRepLimbs calRec
      exact ⟨ext1.trans ext2, by rwa [gcd_step] at hgcd⟩

theorem eval_klimbs_gcd (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_gcd" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (Nat.gcd na nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_gcd_N fc w d ha hb evN

private theorem eval_klimbs_pow_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_pow" [pa, pb] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (na ^ nb) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro na nb pa pb r h h' ha hb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv body
    obtain ⟨_, ve', _, _, eve', calZ⟩ := evalExprN_call1_inv evScr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eve'
    obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w hb (evalFnN_to_evalFn calZ)
    rcases hcase with ⟨hv1, evOne⟩ | ⟨hv0, _, evStep⟩
    · have hb0 : nb = 0 := by
        by_contra hne; rw [ite_eq_right hne] at hz; exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
      subst hb0
      obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
        evalExprN_store_listCons_inv ty_subst_nil_arr8 evOne
      obtain ⟨_, v1l, _, _, ev1l, cal1⟩ := evalExprN_call1_inv evhd
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1l
      obtain ⟨hw1, rfl⟩ := eval_u64_byte_lit fc w (b := 1) (by omega) (evalFnN_to_evalFn cal1)
      obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evtl
      exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _),
        [u64Mk 1 (by unfold U64.base; omega)], lrep_allocCons hw1 (lrep_allocNil _),
        by simp [limbsVal_cons, limbsVal_nil, u64Mk_toNat]⟩
    · have hbnz : nb ≠ 0 := by
        intro h0; rw [ite_eq_left h0] at hz; exact zero_ne_one (Value.field.inj (hv0.symm.trans hz))
      obtain ⟨vtwo, hm0, evTwo, k1⟩ := evalExprN_let_bind_inv evStep
      obtain ⟨ext0, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
      have htwo := htwoC.toRepLimbs
      obtain ⟨vhalf, vr, hm1, evDM, k2⟩ := evalExprN_let_tuple2_inv k1
      obtain ⟨_, ve'', vt'', _, _, _, eve'', evt'', calDM⟩ := evalExprN_call2_inv evDM
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eve''
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt''
      obtain ⟨ext1, vq', vr', hpair, hhalf, hrem⟩ := eval_klimbs_div_mod fc w
        (repLimbs_mono ext0 hb) htwo (evalFnN_to_evalFn calDM)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      obtain ⟨vscrH, _, evScrH, hcaseH⟩ := evalExprN_match_lit_lit_inv k2
      obtain ⟨_, vh0', _, _, evh0', calZH⟩ := evalExprN_call1_inv evScrH
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evh0'
      obtain ⟨hzh, rfl⟩ := eval_klimbs_is_zero w hhalf.toRepLimbs (evalFnN_to_evalFn calZH)
      rcases hcaseH with ⟨hvH1, evBase⟩ | ⟨_, _, k2'⟩
      · have hhalf0 : nb / 2 = 0 := by
          by_contra hne; rw [ite_eq_right hne] at hzh; exact one_ne_zero (Value.field.inj (hvH1.symm.trans hzh))
        have hb1 : nb = 1 := by omega
        subst hb1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evBase
        exact ⟨ext0.trans ext1, by simpa [Nat.pow_one] using repLimbs_mono (ext0.trans ext1) ha⟩
      · obtain ⟨vsq, hm2, evSq, k3⟩ := evalExprN_let_bind_inv k2'
        obtain ⟨d', vb2, vhn, _, _, hlt, evb2, evhn, calPow⟩ := evalExprN_call2_inv evSq
        obtain ⟨_, vmul, _, _, evmul, calNb2⟩ := evalExprN_call1_inv evb2
        obtain ⟨_, va1, va2, _, _, _, eva1, eva2, calMul⟩ := evalExprN_call2_inv evmul
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva2
        obtain ⟨ext2, hmul⟩ := eval_klimbs_mul fc w (repLimbs_mono (ext0.trans ext1) ha)
          (repLimbs_mono (ext0.trans ext1) ha) (evalFnN_to_evalFn calMul)
        obtain ⟨ext3, hsqn⟩ := eval_klimbs_normalize w hmul (evalFnN_to_evalFn calNb2)
        obtain ⟨_, vh', _, _, evh', calNh⟩ := evalExprN_call1_inv evhn
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evh'
        obtain ⟨ext4, hhn⟩ := eval_klimbs_normalize w
          (repLimbs_mono (ext2.trans ext3) hhalf.toRepLimbs) (evalFnN_to_evalFn calNh)
        obtain ⟨ext5, hpow⟩ := ih d' hlt (repLimbs_mono ext4 hsqn.toRepLimbs) hhn.toRepLimbs calPow
        have extMid : Heap.Extends _ hm2 := ((ext2.trans ext3).trans ext4).trans ext5
        obtain ⟨vscr2, _, evScr2, hcase2⟩ := evalExprN_match_lit_lit_inv k3
        obtain ⟨_, vr'', _, _, evr'', calZr⟩ := evalExprN_call1_inv evScr2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr''
        obtain ⟨hzr, rfl⟩ := eval_klimbs_is_zero w (repLimbs_mono extMid hrem.toRepLimbs)
          (evalFnN_to_evalFn calZr)
        rcases hcase2 with ⟨hv1', evEven⟩ | ⟨hv0', _, evOdd⟩
        · have hmod0 : nb % 2 = 0 := by
            by_contra hne; rw [ite_eq_right hne] at hzr; exact one_ne_zero (Value.field.inj (hv1'.symm.trans hzr))
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evEven
          exact ⟨(ext0.trans ext1).trans extMid, by rwa [pow_even hmod0] at hpow⟩
        · have hmod1 : nb % 2 = 1 := by
            have hne : nb % 2 ≠ 0 := by
              intro h0; rw [ite_eq_left h0] at hzr; exact zero_ne_one (Value.field.inj (hv0'.symm.trans hzr))
            omega
          obtain ⟨_, va3, vsq', _, _, _, eva3, evsq', calMul2⟩ := evalExprN_call2_inv evOdd
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva3
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsq'
          obtain ⟨ext6, hres⟩ := eval_klimbs_mul fc w
            (repLimbs_mono ((ext0.trans ext1).trans extMid) ha) hpow (evalFnN_to_evalFn calMul2)
          exact ⟨((ext0.trans ext1).trans extMid).trans ext6, by rwa [pow_odd hmod1] at hres⟩

theorem eval_klimbs_pow (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_pow" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (na ^ nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_pow_N fc w d ha hb evN

private theorem eval_klimbs_land_N (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_land" [pa, pb] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (Nat.land na nb) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro na nb pa pb r h h' ⟨la, hla, rfl⟩ ⟨lb, hlb, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evANil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evACons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evANil
      exact ⟨Heap.Extends.snoc _ _, [], lrep_allocNil _, by simp [limbsVal_nil]⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evACons with
        ⟨rfl, evBNil⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evBCons⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evBNil
        exact ⟨Heap.Extends.snoc _ _, [], lrep_allocNil _, by simp [limbsVal_nil]⟩
      · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evBCons
        obtain ⟨_, vla', vlb', _, _, _, evla', evlb', calAnd⟩ := evalExprN_call2_inv evhd
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb'
        obtain ⟨hwand, rfl⟩ := u64_and_rep w hvla hvlb (evalFnN_to_evalFn calAnd)
        obtain ⟨d', vra', vrb', _, _, hlt, evra', evrb', calRec⟩ := evalExprN_call2_inv evtl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
        obtain ⟨ext1, lsr, hlsr, hvsr⟩ := ih d' hlt ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), (x &&& y) :: lsr, lrep_allocCons hwand hlsr, ?_⟩
        rw [limbsVal_cons, hvsr, limbs_land_cons]

theorem eval_klimbs_land (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_land" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (Nat.land na nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_land_N w d ha hb evN

private theorem eval_klimbs_lor_N (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_lor" [pa, pb] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (Nat.lor na nb) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro na nb pa pb r h h' ⟨la, hla, rfl⟩ ⟨lb, hlb, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evANil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evACons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evANil
      exact ⟨Heap.Extends.refl _, lb, hlb, by simp [limbsVal_nil]⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evACons with
        ⟨rfl, evBNil⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evBCons⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evBNil
        exact ⟨Heap.Extends.refl _, x :: la0, hla, by simp [limbsVal_nil]⟩
      · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evBCons
        obtain ⟨_, vla', vlb', _, _, _, evla', evlb', calOr⟩ := evalExprN_call2_inv evhd
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb'
        obtain ⟨hwor, rfl⟩ := u64_or_rep w hvla hvlb (evalFnN_to_evalFn calOr)
        obtain ⟨d', vra', vrb', _, _, hlt, evra', evrb', calRec⟩ := evalExprN_call2_inv evtl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
        obtain ⟨ext1, lsr, hlsr, hvsr⟩ := ih d' hlt ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), (x ||| y) :: lsr, lrep_allocCons hwor hlsr, ?_⟩
        rw [limbsVal_cons, hvsr, limbs_lor_cons]

theorem eval_klimbs_lor (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_lor" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (Nat.lor na nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_lor_N w d ha hb evN

private theorem eval_klimbs_xor_N (w : KernelPrimWorld world) :
    ∀ (d : Nat) {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F},
      RepLimbs h na pa → RepLimbs h nb pb →
      EvalFnN world d "KernelPrim::klimbs_xor" [pa, pb] h r h' →
      Heap.Extends h h' ∧ RepLimbs h' (Nat.xor na nb) r := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro na nb pa pb r h h' ⟨la, hla, rfl⟩ ⟨lb, hlb, rfl⟩ evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hla body with
      ⟨rfl, evANil⟩ | ⟨x, la0, vla, vra, rfl, hvla, hvra, evACons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evANil
      exact ⟨Heap.Extends.refl _, lb, hlb, by simp [limbsVal_nil]⟩
    · rcases evalExprN_match_list_var_inv (by simp) hlb evACons with
        ⟨rfl, evBNil⟩ | ⟨y, lb0, vlb, vrb, rfl, hvlb, hvrb, evBCons⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evBNil
        exact ⟨Heap.Extends.refl _, x :: la0, hla, by simp [limbsVal_nil]⟩
      · obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_arr8 evBCons
        obtain ⟨_, vla', vlb', _, _, _, evla', evlb', calXor⟩ := evalExprN_call2_inv evhd
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evla'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evlb'
        obtain ⟨hwxor, rfl⟩ := u64_xor_rep w hvla hvlb (evalFnN_to_evalFn calXor)
        obtain ⟨d', vra', vrb', _, _, hlt, evra', evrb', calRec⟩ := evalExprN_call2_inv evtl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
        obtain ⟨ext1, lsr, hlsr, hvsr⟩ := ih d' hlt ⟨la0, hvra, rfl⟩ ⟨lb0, hvrb, rfl⟩ calRec
        refine ⟨ext1.trans (Heap.Extends.snoc _ _), (x ^^^ y) :: lsr, lrep_allocCons hwxor hlsr, ?_⟩
        rw [limbsVal_cons, hvsr, limbs_xor_cons]

theorem eval_klimbs_xor (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_xor" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (Nat.xor na nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_klimbs_xor_N w d ha hb evN

theorem eval_klimbs_shl (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_shl" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbs h' (Nat.shiftLeft na nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vtwo, _, evTwo, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨ext0, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
  have htwo := htwoC.toRepLimbs
  obtain ⟨_, vp, va', _, _, _, evp, eva', calMul⟩ := evalExprN_call2_inv k1
  obtain ⟨_, vt', vn', _, _, _, evt', evn', calPow⟩ := evalExprN_call2_inv evp
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evn'
  obtain ⟨ext1, hpow⟩ := eval_klimbs_pow fc w htwo (repLimbs_mono ext0 hb) (evalFnN_to_evalFn calPow)
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨ext2, hmul⟩ := eval_klimbs_mul fc w hpow (repLimbs_mono (ext0.trans ext1) ha)
    (evalFnN_to_evalFn calMul)
  exact ⟨(ext0.trans ext1).trans ext2, by change RepLimbs h' (na <<< nb) r; rw [Nat.shiftLeft_eq, Nat.mul_comm]; exact hmul⟩

theorem eval_klimbs_shr (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {na nb : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h na pa) (hb : RepLimbs h nb pb)
    (ev : EvalFn world "KernelPrim::klimbs_shr" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (Nat.shiftRight na nb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vtwo, _, evTwo, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨ext0, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
  have htwo := htwoC.toRepLimbs
  obtain ⟨_, va', vp, _, _, _, eva', evp, calDiv⟩ := evalExprN_call2_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨_, vt', vn', _, _, _, evt', evn', calPow⟩ := evalExprN_call2_inv evp
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evn'
  obtain ⟨ext1, hpow⟩ := eval_klimbs_pow fc w htwo (repLimbs_mono ext0 hb) (evalFnN_to_evalFn calPow)
  obtain ⟨ext2, hdiv⟩ := eval_klimbs_div fc w (repLimbs_mono (ext0.trans ext1) ha) hpow
    (evalFnN_to_evalFn calDiv)
  exact ⟨(ext0.trans ext1).trans ext2, by change RepLimbsC h' (na >>> nb) r; rw [Nat.shiftRight_eq_div_pow]; exact hdiv⟩

/-! ### 4.4 `TypedRep` Scalar / Word Bridge Chips (`of_u64`, `to_u64`, `of_field`, `to_field`) -/

theorem eval_klimbs_of_u64 (w : KernelPrimWorld world)
    {n : Nat} {vw r : SourceValue F} {h h' : Heap F}
    (hw : isU64Val n vw)
    (ev : EvalFn world "KernelPrim::klimbs_of_u64" [vw] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' n r := by
  obtain ⟨u, rfl, hu⟩ := isU64Val_to_repU64 h hw
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_lit_inv body
  obtain ⟨_, vw', _, _, evw', calZ⟩ := evalExprN_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw'
  obtain ⟨hz, rfl⟩ := u64_is_zero_rep w hu (evalFnN_to_evalFn calZ)
  rcases hcase with ⟨hv1, evNil⟩ | ⟨hv0, _, evCons⟩
  · have hu0 : u.toNat = 0 := by
      by_contra hne; rw [ite_eq_right hne] at hz; exact one_ne_zero (Value.field.inj (hv1.symm.trans hz))
    obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evNil
    exact ⟨Heap.Extends.snoc _ _, [], lrep_allocNil _, by simp [limbsVal_nil, hu0], canonLimbs_nil⟩
  · have hunz : u.toNat ≠ 0 := by
      intro h0; rw [ite_eq_left h0] at hz; exact zero_ne_one (Value.field.inj (hv0.symm.trans hz))
    obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
      evalExprN_store_listCons_inv ty_subst_nil_arr8 evCons
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evhd
    obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evtl
    exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _),
      [u], lrep_allocCons hu (lrep_allocNil _), by simp [limbsVal_cons, limbsVal_nil],
      canonLimbs_cons_of_pos canonLimbs_nil (by rw [limbsVal_cons]; omega)⟩

theorem eval_klimbs_to_u64 (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_to_u64" [px] h r h') :
    Heap.Extends h h' ∧ n < U64.base ∧ isU64Val n r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vn, _, evNrm, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vx', _, _, evx', calNrm⟩ := evalExprN_call1_inv evNrm
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx'
  obtain ⟨ext1, ls, hls, hvls, _⟩ := eval_klimbs_normalize w hx (evalFnN_to_evalFn calNrm)
  rcases evalExprN_match_list_var_inv (by simp) hls k1 with
    ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, hvr, evCons⟩
  · obtain ⟨_, v0l, _, _, ev0l, cal0⟩ := evalExprN_call1_inv evNil
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0l
    obtain ⟨hw0, rfl⟩ := eval_u64_byte_lit fc w (b := 0) (by omega) (evalFnN_to_evalFn cal0)
    rw [← hvls, limbsVal_nil]
    refine ⟨ext1, by unfold U64.base; omega, ?_⟩
    have := (repU64_iff_isU64Val _ _ _).mp hw0
    simpa [u64Mk_toNat] using this
  · obtain ⟨rfl, evSingle⟩ := evalExprN_match_list_nil_only_var_inv (by simp) hvr evCons
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evSingle
    have hn : n = l.toNat := by rw [← hvls, limbsVal_cons, limbsVal_nil]; omega
    rw [hn]
    exact ⟨ext1, u64_toNat_lt_base l, (repU64_iff_isU64Val _ _ _).mp hvl⟩

theorem eval_klimbs_of_field (w : KernelPrimWorld world)
    {vx r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "KernelPrim::klimbs_of_field" [vx] h r h') :
    Heap.Extends h h' ∧ ∃ n : Nat, n < natLimit ∧ vx = .field (n : F) ∧ RepLimbsC h' n r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, vw, _, _, evw, calOfU64⟩ := evalExprN_call1_inv body
  obtain ⟨_, vx', _, _, evx', calFF⟩ := evalExprN_call1_inv evw
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx'
  obtain ⟨n, hn, rfl, hwu, rfl⟩ := w.base.u64.from_field _ _ _ _ (evalFnN_to_evalFn calFF)
  obtain ⟨ext, hrc⟩ := eval_klimbs_of_u64 w hwu (evalFnN_to_evalFn calOfU64)
  exact ⟨ext, n, hn, rfl, hrc⟩

theorem eval_klimbs_to_field (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_to_field" [px] h r h') :
    Heap.Extends h h' ∧ n < natLimit ∧ r = .field (n : F) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, vw, _, _, evw, calTF⟩ := evalExprN_call1_inv body
  obtain ⟨_, vx', _, _, evx', calToU64⟩ := evalExprN_call1_inv evw
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx'
  obtain ⟨ext, _, hwu⟩ := eval_klimbs_to_u64 fc w hx (evalFnN_to_evalFn calToU64)
  obtain ⟨hn, rfl, rfl⟩ := w.base.u64.to_field n _ _ _ _ hwu (evalFnN_to_evalFn calTF)
  exact ⟨ext, hn, rfl⟩

theorem eval_klimbs_of_u32 (w : KernelPrimWorld world)
    {n : Nat} {vw r : SourceValue F} {h h' : Heap F}
    (hw : isU32Word n vw)
    (ev : EvalFn world "KernelPrim::klimbs_of_u32" [vw] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' n r := by
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hw
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vb, _, evB, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vw', _, _, evw', calToB⟩ := evalExprN_call1_inv evB
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw'
  obtain ⟨rfl, rfl⟩ := w.base.u32_to_bytes _ _ _ _ _
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ (evalFnN_to_evalFn calToB)
  obtain ⟨vz, _, evZ, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨_, v0, _, _, ev0, calZ⟩ := evalExprN_call1_inv evZ
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
  obtain ⟨rfl, rfl, _⟩ := w.base.u8_from_field _ _ _ _ (evalFnN_to_evalFn calZ)
  obtain ⟨_, va, _, _, eva, calOfU64⟩ := evalExprN_call1_inv k2
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, _, _, _, _, _, _, _,
    e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := evalExprN_array8_inv eva
  obtain ⟨vb0, evb0, pr0⟩ := evalExprN_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0
  change Except.ok (.field (b0 : F)) = Except.ok u0 at pr0
  obtain rfl := Except.ok.inj pr0
  obtain ⟨vb1, evb1, pr1⟩ := evalExprN_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1
  change Except.ok (.field (b1 : F)) = Except.ok u1 at pr1
  obtain rfl := Except.ok.inj pr1
  obtain ⟨vb2, evb2, pr2⟩ := evalExprN_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb2
  change Except.ok (.field (b2 : F)) = Except.ok u2 at pr2
  obtain rfl := Except.ok.inj pr2
  obtain ⟨vb3, evb3, pr3⟩ := evalExprN_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb3
  change Except.ok (.field (b3 : F)) = Except.ok u3 at pr3
  obtain rfl := Except.ok.inj pr3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e4
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e5
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e6
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e7
  have hwu64 : isU64Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
               .field 0, .field 0, .field 0, .field 0]) := by
    refine ⟨b0, b1, b2, b3, 0, 0, 0, 0, hb0, hb1, hb2, hb3,
      by omega, by omega, by omega, by omega, by unfold U64.pack U32.pack; omega, by simp⟩
  exact eval_klimbs_of_u64 w hwu64 (evalFnN_to_evalFn calOfU64)

theorem eval_klimbs_to_u32 (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_to_u32" [px] h r h') :
    Heap.Extends h h' ∧ n < U32.base ∧ isU32Word n r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vw, _, evW, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vx', _, _, evx', calToU64⟩ := evalExprN_call1_inv evW
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx'
  obtain ⟨ext, _, hwu⟩ := eval_klimbs_to_u64 fc w hx (evalFnN_to_evalFn calToU64)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl, rfl⟩ := hwu
  obtain ⟨_, _, evA4, k2⟩ := evalExprN_let_wildcard_inv k1
  obtain ⟨vl4, vr4, _, evl4, evr4, heq4, _⟩ := evalExprN_assertEq_inv evA4
  obtain ⟨_, vi4, _, _, evi4, cal4⟩ := evalExprN_call1_inv evl4
  obtain ⟨vw4, evw4, pr4⟩ := evalExprN_index_inv evi4
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw4
  change Except.ok (.field (b4 : F)) = Except.ok vi4 at pr4
  obtain rfl := Except.ok.inj pr4
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal4)
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evr4
  have hb4z : b4 = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj heq4)
  obtain ⟨_, _, evA5, k3⟩ := evalExprN_let_wildcard_inv k2
  obtain ⟨vl5, vr5, _, evl5, evr5, heq5, _⟩ := evalExprN_assertEq_inv evA5
  obtain ⟨_, vi5, _, _, evi5, cal5⟩ := evalExprN_call1_inv evl5
  obtain ⟨vw5, evw5, pr5⟩ := evalExprN_index_inv evi5
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw5
  change Except.ok (.field (b5 : F)) = Except.ok vi5 at pr5
  obtain rfl := Except.ok.inj pr5
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal5)
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evr5
  have hb5z : b5 = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj heq5)
  obtain ⟨_, _, evA6, k4⟩ := evalExprN_let_wildcard_inv k3
  obtain ⟨vl6, vr6, _, evl6, evr6, heq6, _⟩ := evalExprN_assertEq_inv evA6
  obtain ⟨_, vi6, _, _, evi6, cal6⟩ := evalExprN_call1_inv evl6
  obtain ⟨vw6, evw6, pr6⟩ := evalExprN_index_inv evi6
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw6
  change Except.ok (.field (b6 : F)) = Except.ok vi6 at pr6
  obtain rfl := Except.ok.inj pr6
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal6)
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evr6
  have hb6z : b6 = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj heq6)
  obtain ⟨_, _, evA7, k5⟩ := evalExprN_let_wildcard_inv k4
  obtain ⟨vl7, vr7, _, evl7, evr7, heq7, _⟩ := evalExprN_assertEq_inv evA7
  obtain ⟨_, vi7, _, _, evi7, cal7⟩ := evalExprN_call1_inv evl7
  obtain ⟨vw7, evw7, pr7⟩ := evalExprN_index_inv evi7
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw7
  change Except.ok (.field (b7 : F)) = Except.ok vi7 at pr7
  obtain rfl := Except.ok.inj pr7
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal7)
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evr7
  have hb7z : b7 = 0 := fc.natCast_inj (by omega) (by omega) (by simpa using Value.field.inj heq7)
  obtain ⟨_, va, _, _, eva, calFB⟩ := evalExprN_call1_inv k5
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv eva
  obtain ⟨vw0, evw0, pr0⟩ := evalExprN_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw0
  change Except.ok (.field (b0 : F)) = Except.ok u0 at pr0
  obtain rfl := Except.ok.inj pr0
  obtain ⟨vw1, evw1, pr1⟩ := evalExprN_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw1
  change Except.ok (.field (b1 : F)) = Except.ok u1 at pr1
  obtain rfl := Except.ok.inj pr1
  obtain ⟨vw2, evw2, pr2⟩ := evalExprN_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw2
  change Except.ok (.field (b2 : F)) = Except.ok u2 at pr2
  obtain rfl := Except.ok.inj pr2
  obtain ⟨vw3, evw3, pr3⟩ := evalExprN_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw3
  change Except.ok (.field (b3 : F)) = Except.ok u3 at pr3
  obtain rfl := Except.ok.inj pr3
  obtain ⟨rfl, rfl⟩ := w.base.u32_from_bytes _ _ _ _ (evalFnN_to_evalFn calFB)
  have hpack : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 = U32.pack b0 b1 b2 b3 := by
    subst hb4z hb5z hb6z hb7z; unfold U64.pack U32.pack; omega
  rw [hpack]
  exact ⟨ext, U32.pack_lt hb0 hb1 hb2 hb3,
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩⟩

theorem eval_klimbs_low_u64 (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_low_u64" [px] h r h') :
    h' = h ∧ isU64Val (n % U64.base) r := by
  obtain ⟨ls, hls, rfl⟩ := hx
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  rcases evalExprN_match_list_var_inv (by simp) hls body with
    ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, _, evCons⟩
  · obtain ⟨_, v0l, _, _, ev0l, cal0⟩ := evalExprN_call1_inv evNil
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0l
    obtain ⟨hw0, rfl⟩ := eval_u64_byte_lit fc w (b := 0) (by omega) (evalFnN_to_evalFn cal0)
    refine ⟨rfl, ?_⟩
    have h0 := (repU64_iff_isU64Val _ _ _).mp hw0
    simpa [limbsVal_nil, u64Mk_toNat] using h0
  · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evCons
    have hmod : limbsVal (l :: rest) % U64.base = l.toNat := by
      rw [limbsVal_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (u64_toNat_lt_base l)]
    rw [hmod]
    exact ⟨rfl, (repU64_iff_isU64Val _ _ _).mp hvl⟩

theorem eval_klimbs_low_u32 (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_low_u32" [px] h r h') :
    h' = h ∧ isU32Word (n % U32.base) r := by
  obtain ⟨ls, hls, rfl⟩ := hx
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  rcases evalExprN_match_list_var_inv (by simp) hls body with
    ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, _, evCons⟩
  · obtain ⟨vz, _, evZ, k1⟩ := evalExprN_let_bind_inv evNil
    obtain ⟨_, v0, _, _, ev0, calZ⟩ := evalExprN_call1_inv evZ
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
    obtain ⟨rfl, rfl, _⟩ := w.base.u8_from_field _ _ _ _ (evalFnN_to_evalFn calZ)
    obtain ⟨_, va, _, _, eva, calFB⟩ := evalExprN_call1_inv k1
    obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv eva
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) e3
    obtain ⟨rfl, rfl⟩ := w.base.u32_from_bytes _ _ _ _ (evalFnN_to_evalFn calFB)
    refine ⟨rfl, 0, 0, 0, 0, by omega, by omega, by omega, by omega, ?_, by simp⟩
    simp [limbsVal_nil, U32.pack]
  · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hpack, rfl⟩ :=
      (repU64_iff_isU64Val _ _ _).mp hvl
    obtain ⟨_, va, _, _, eva, calFB⟩ := evalExprN_call1_inv evCons
    obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv eva
    obtain ⟨vw0, evw0, pr0⟩ := evalExprN_index_inv e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw0
    change Except.ok (.field (b0 : F)) = Except.ok u0 at pr0
    obtain rfl := Except.ok.inj pr0
    obtain ⟨vw1, evw1, pr1⟩ := evalExprN_index_inv e1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw1
    change Except.ok (.field (b1 : F)) = Except.ok u1 at pr1
    obtain rfl := Except.ok.inj pr1
    obtain ⟨vw2, evw2, pr2⟩ := evalExprN_index_inv e2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw2
    change Except.ok (.field (b2 : F)) = Except.ok u2 at pr2
    obtain rfl := Except.ok.inj pr2
    obtain ⟨vw3, evw3, pr3⟩ := evalExprN_index_inv e3
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw3
    change Except.ok (.field (b3 : F)) = Except.ok u3 at pr3
    obtain rfl := Except.ok.inj pr3
    obtain ⟨rfl, rfl⟩ := w.base.u32_from_bytes _ _ _ _ (evalFnN_to_evalFn calFB)
    have hmod : limbsVal (l :: rest) % U32.base = U32.pack b0 b1 b2 b3 := by
      rw [limbsVal_cons, hpack]
      unfold U64.base U32.base U64.pack U32.pack
      omega
    rw [hmod]
    exact ⟨rfl, b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩

theorem eval_klimbs_low_u16 (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_low_u16" [px] h r h') :
    h' = h ∧ r = .field ((n % 65536 : Nat) : F) := by
  obtain ⟨ls, hls, rfl⟩ := hx
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  rcases evalExprN_match_list_var_inv (by simp) hls body with
    ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, _, evCons⟩
  · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evNil
    simp [limbsVal_nil]
  · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, _, _, _, _, _, _, hpack, rfl⟩ :=
      (repU64_iff_isU64Val _ _ _).mp hvl
    obtain ⟨v0, v1, _, ev0, ev1, opAdd⟩ := evalExprN_binary_inv evCons
    obtain ⟨_, vi0, _, _, evi0, cal0⟩ := evalExprN_call1_inv ev0
    obtain ⟨vw0, evw0, pr0⟩ := evalExprN_index_inv evi0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw0
    change Except.ok (.field (b0 : F)) = Except.ok vi0 at pr0
    obtain rfl := Except.ok.inj pr0
    obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal0)
    obtain ⟨vc, vb1, _, evc, evb1, opMul⟩ := evalExprN_binary_inv ev1
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evc
    obtain ⟨_, vi1, _, _, evi1, cal1⟩ := evalExprN_call1_inv evb1
    obtain ⟨vw1, evw1, pr1⟩ := evalExprN_index_inv evi1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw1
    change Except.ok (.field (b1 : F)) = Except.ok vi1 at pr1
    obtain rfl := Except.ok.inj pr1
    obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal1)
    obtain rfl := binop_mul opMul
    obtain rfl := binop_add opAdd
    have hmod : limbsVal (l :: rest) % 65536 = b0 + 256 * b1 := by
      rw [limbsVal_cons, hpack]
      unfold U64.base U64.pack
      omega
    rw [hmod]
    refine ⟨rfl, ?_⟩
    push_cast; rfl

theorem eval_klimbs_low_u8 (w : KernelPrimWorld world)
    {n : Nat} {px r : SourceValue F} {h h' : Heap F}
    (hx : RepLimbs h n px)
    (ev : EvalFn world "KernelPrim::klimbs_low_u8" [px] h r h') :
    h' = h ∧ r = .field ((n % 256 : Nat) : F) := by
  obtain ⟨ls, hls, rfl⟩ := hx
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  rcases evalExprN_match_list_var_inv (by simp) hls body with
    ⟨rfl, evNil⟩ | ⟨l, rest, vl, vr, rfl, hvl, _, evCons⟩
  · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evNil
    simp [limbsVal_nil]
  · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, _, _, _, _, _, _, _, hpack, rfl⟩ :=
      (repU64_iff_isU64Val _ _ _).mp hvl
    obtain ⟨_, vi0, _, _, evi0, cal0⟩ := evalExprN_call1_inv evCons
    obtain ⟨vw0, evw0, pr0⟩ := evalExprN_index_inv evi0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw0
    change Except.ok (.field (b0 : F)) = Except.ok vi0 at pr0
    obtain rfl := Except.ok.inj pr0
    obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn cal0)
    have hmod : limbsVal (l :: rest) % 256 = b0 := by
      rw [limbsVal_cons, hpack]
      unfold U64.base U64.pack
      omega
    rw [hmod]
    exact ⟨rfl, rfl⟩


end ChipProofs

end IxCC.AiurBackend.KernelPrimSpec
