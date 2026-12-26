import IxCCAiur.KernelPrimNatProof
import IxCCAiur.KernelPrimStringProof
import Batteries.Tactic.OpenPrivate

/-! # KernelPrim Int/BitVec Contracts, Bundled `KernelPrimContracts.ofCheck` & PrimOps Bridge (`IxCCAiur.KernelPrimSpec`) -/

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

open private evalFn_to_evalFnN evalFnN_to_evalFn checkFnBody from IxCCAiur.KernelPrimCore
open private kpEvalFnN_inv eval_const_single_limb from IxCCAiur.KernelPrimBaseWorld

section ChipProofs

variable {F : Type} [Field F] [DecidableEq F] {world : World F}

/-! ### 4.5 Signed `Int` Multi-Limb Chip Contracts -/

theorem eval_int_norm (w : KernelPrimWorld world)
    {s : F} {n : Nat} {pm r : SourceValue F} {h h' : Heap F}
    (hs : s = 0 ∨ s = 1) (hm : RepLimbs h n pm)
    (ev : EvalFn world "KernelPrim::int_norm" [.field s, pm] h r h') :
    Heap.Extends h h' ∧ RepInt h' (intOfSignMag s n) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vmag, _, evMag, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vm', _, _, evm', calN⟩ := evalExprN_call1_inv evMag
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm'
  obtain ⟨ext1, hmc⟩ := eval_klimbs_normalize w hm (evalFnN_to_evalFn calN)
  obtain ⟨vneg, _, evNeg, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨vs', v1mz, _, evs', ev1mz, opMul⟩ := evalExprN_binary_inv evNeg
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs'
  obtain ⟨v1, vz, _, ev1, evz, opSub⟩ := evalExprN_binary_inv ev1mz
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
  obtain ⟨_, vmag', _, _, evmag', calZ⟩ := evalExprN_call1_inv evz
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmag'
  obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w hmc.toRepLimbs (evalFnN_to_evalFn calZ)
  subst hz
  obtain rfl := binop_sub opSub
  obtain rfl := binop_mul opMul
  obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExprN_tuple2_inv k2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo2
  refine ⟨ext1, s * (1 - if n = 0 then (1 : F) else 0), vmag, n, ?_, rfl, hmc, ?_,
    intOfSignMag_norm_sign s n hs⟩
  · by_cases hn : n = 0
    · simp [hn]
    · simp [hn, hs]
  · intro hn; simp [hn]

theorem eval_int_neg_raw (w : KernelPrimWorld world)
    {z : Int} {va r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h z va)
    (ev : EvalFn world "KernelPrim::int_neg" [va] h r h') :
    Heap.Extends h h' ∧ RepInt h' (-z) r := by
  obtain ⟨s, p, n, hs, rfl, hmc, rfl⟩ := ha
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vs, vm, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva
  obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨_, vns, vm', _, _, _, evns, evm', calN⟩ := evalExprN_call2_inv k1
  obtain ⟨v1, vs', _, ev1, evs', opSub⟩ := evalExprN_binary_inv evns
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs'
  obtain rfl := binop_sub opSub
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm'
  obtain ⟨ext, hr⟩ := eval_int_norm w (bit_sub_one hs) hmc (evalFnN_to_evalFn calN)
  have hneg : intOfSignMag (1 - s) n = -(intOfSignMag s n) := by
    rcases hs with rfl | rfl <;> simp [intOfSignMag_zero, intOfSignMag_one]
  exact ⟨ext, hneg ▸ hr⟩

theorem eval_int_neg (w : KernelPrimWorld world)
    {z : Int} {va r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h z va)
    (ev : EvalFn world "KernelPrim::int_neg" [va] h r h') :
    Heap.Extends h h' ∧ RepInt h' (-z) r :=
  eval_int_neg_raw w ha.toRaw ev

theorem eval_int_nat_abs_raw (w : KernelPrimWorld world)
    {z : Int} {va r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h z va)
    (ev : EvalFn world "KernelPrim::int_nat_abs" [va] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' z.natAbs r := by
  obtain ⟨s, p, n, hs, rfl, hmc, rfl⟩ := ha
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, vm, _, eva, k1⟩ := evalExprN_let_tuple2_wild_left_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva
  obtain ⟨_, rfl⟩ := hva
  obtain ⟨_, vm', _, _, evm', calN⟩ := evalExprN_call1_inv k1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm'
  obtain ⟨ext, hr⟩ := eval_klimbs_normalize w hmc (evalFnN_to_evalFn calN)
  exact ⟨ext, by rwa [intOfSignMag_natAbs s n hs]⟩

theorem eval_int_nat_abs (w : KernelPrimWorld world)
    {z : Int} {va r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h z va)
    (ev : EvalFn world "KernelPrim::int_nat_abs" [va] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' z.natAbs r :=
  eval_int_nat_abs_raw w ha.toRaw ev

theorem eval_int_add_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hb : RepIntRaw h zb vb)
    (ev : EvalFn world "KernelPrim::int_add" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za + zb) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨sb, pb, nb, hsb, rfl, hmb, rfl⟩ := hb
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨vsb, vmb, _, evb, k2⟩ := evalExprN_let_tuple2_inv k1
  obtain ⟨hvb, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvb; obtain ⟨rfl, rfl⟩ := hvb
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k2
  obtain ⟨vs1, vs2, _, evs1, evs2, opSub⟩ := evalExprN_binary_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs2
  obtain rfl := binop_sub opSub
  rcases hcase with ⟨hdiff0, evSame⟩ | ⟨hdiffNe, evDiff⟩
  · have hseq : sa = sb := sub_eq_zero.mp (Value.field.inj hdiff0)
    subst hseq
    obtain ⟨_, vsa', vsum, _, _, _, evsa', evsum, calN⟩ := evalExprN_call2_inv evSame
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨_, vma', vmb', _, _, _, evma', evmb', calAdd⟩ := evalExprN_call2_inv evsum
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb'
    obtain ⟨ext1, hadd⟩ := eval_klimbs_add fc w hma hmb (evalFnN_to_evalFn calAdd)
    obtain ⟨ext2, hr⟩ := eval_int_norm w hsa hadd (evalFnN_to_evalFn calN)
    exact ⟨ext1.trans ext2, (intOfSignMag_add_same sa na nb hsa) ▸ hr⟩
  · have hsne : sa ≠ sb := fun h => hdiffNe (by simp [h])
    obtain ⟨vle, _, evLe, hcase2⟩ := evalExprN_match_lit_wild_inv evDiff
    obtain ⟨_, vma', vmb', _, _, _, evma', evmb', calLe⟩ := evalExprN_call2_inv evLe
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb'
    obtain ⟨ext1, hle⟩ := eval_klimbs_le fc w hma hmb (evalFnN_to_evalFn calLe)
    rcases hcase2 with ⟨hv1, evLe1⟩ | ⟨hvne, evGt⟩
    · have hnab : na ≤ nb := by
        by_contra hlt; rw [ite_eq_right hlt] at hle; exact one_ne_zero (Value.field.inj (hv1.symm.trans hle))
      obtain ⟨_, vsb', vsub, _, _, _, evsb', evsub, calN⟩ := evalExprN_call2_inv evLe1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsb'
      obtain ⟨_, vmb'', vma'', _, _, _, evmb'', evma'', calSub⟩ := evalExprN_call2_inv evsub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb''
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma''
      obtain ⟨ext2, hsub⟩ := eval_klimbs_sub fc w (repLimbs_mono ext1 hmb)
        (repLimbs_mono ext1 hma) (evalFnN_to_evalFn calSub)
      obtain ⟨ext3, hr⟩ := eval_int_norm w hsb hsub.toRepLimbs (evalFnN_to_evalFn calN)
      exact ⟨(ext1.trans ext2).trans ext3, (intOfSignMag_add_diff_le hsa hsb hsne hnab) ▸ hr⟩
    · have hgt : ¬ na ≤ nb := by
        intro hle'; rw [ite_eq_left hle'] at hle; exact hvne hle
      obtain ⟨_, vsa', vsub, _, _, _, evsa', evsub, calN⟩ := evalExprN_call2_inv evGt
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
      obtain ⟨_, vma'', vmb'', _, _, _, evma'', evmb'', calSub⟩ := evalExprN_call2_inv evsub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma''
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb''
      obtain ⟨ext2, hsub⟩ := eval_klimbs_sub fc w (repLimbs_mono ext1 hma)
        (repLimbs_mono ext1 hmb) (evalFnN_to_evalFn calSub)
      obtain ⟨ext3, hr⟩ := eval_int_norm w hsa hsub.toRepLimbs (evalFnN_to_evalFn calN)
      exact ⟨(ext1.trans ext2).trans ext3, (intOfSignMag_add_diff_gt hsa hsb hsne hgt) ▸ hr⟩

theorem eval_int_add (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hb : RepInt h zb vb)
    (ev : EvalFn world "KernelPrim::int_add" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za + zb) r :=
  eval_int_add_raw fc w ha.toRaw hb.toRaw ev

theorem eval_int_sub_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hb : RepIntRaw h zb vb)
    (ev : EvalFn world "KernelPrim::int_sub" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za - zb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, va', vnb, _, _, _, eva', evnb, calAdd⟩ := evalExprN_call2_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva'
  obtain ⟨_, vb', _, _, evb', calNeg⟩ := evalExprN_call1_inv evnb
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨ext1, hneg⟩ := eval_int_neg_raw w hb (evalFnN_to_evalFn calNeg)
  obtain ⟨ext2, hr⟩ := eval_int_add_raw fc w (repIntRaw_mono ext1 ha) hneg.toRaw (evalFnN_to_evalFn calAdd)
  exact ⟨ext1.trans ext2, by rwa [Int.sub_eq_add_neg]⟩

theorem eval_int_sub (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hb : RepInt h zb vb)
    (ev : EvalFn world "KernelPrim::int_sub" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za - zb) r :=
  eval_int_sub_raw fc w ha.toRaw hb.toRaw ev

theorem eval_int_mul_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hb : RepIntRaw h zb vb)
    (ev : EvalFn world "KernelPrim::int_mul" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za * zb) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨sb, pb, nb, hsb, rfl, hmb, rfl⟩ := hb
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨vsb, vmb, _, evb, k2⟩ := evalExprN_let_tuple2_inv k1
  obtain ⟨hvb, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvb; obtain ⟨rfl, rfl⟩ := hvb
  obtain ⟨vsx, _, evSx, k3⟩ := evalExprN_let_bind_inv k2
  obtain ⟨vadd, v2ab, _, evAdd, ev2ab, opSub⟩ := evalExprN_binary_inv evSx
  obtain ⟨vs1, vs2, _, evs1, evs2, opAdd⟩ := evalExprN_binary_inv evAdd
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs2
  obtain rfl := binop_add opAdd
  obtain ⟨v2a, vs3, _, ev2a, evs3, opM2⟩ := evalExprN_binary_inv ev2ab
  obtain ⟨v2, vs4, _, ev2, evs4, opM1⟩ := evalExprN_binary_inv ev2a
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs4
  obtain rfl := binop_mul opM1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs3
  obtain rfl := binop_mul opM2
  obtain rfl := binop_sub opSub
  obtain ⟨vs1', _, evS1, k4⟩ := evalExprN_let_bind_inv k3
  obtain ⟨vsx', v1za, _, evsx', ev1za, opM3⟩ := evalExprN_binary_inv evS1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsx'
  obtain ⟨v1a, vza, _, ev1a, evza, opSub1⟩ := evalExprN_binary_inv ev1za
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1a
  obtain ⟨_, vma', _, _, evma', calZa⟩ := evalExprN_call1_inv evza
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
  obtain ⟨hza, rfl⟩ := eval_klimbs_is_zero w hma (evalFnN_to_evalFn calZa)
  subst hza; obtain rfl := binop_sub opSub1; obtain rfl := binop_mul opM3
  obtain ⟨vs2', _, evS2, k5⟩ := evalExprN_let_bind_inv k4
  obtain ⟨vs1'', v1zb, _, evs1'', ev1zb, opM4⟩ := evalExprN_binary_inv evS2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs1''
  obtain ⟨v1b, vzb, _, ev1b, evzb, opSub2⟩ := evalExprN_binary_inv ev1zb
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1b
  obtain ⟨_, vmb', _, _, evmb', calZb⟩ := evalExprN_call1_inv evzb
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb'
  obtain ⟨hzb, rfl⟩ := eval_klimbs_is_zero w hmb (evalFnN_to_evalFn calZb)
  subst hzb; obtain rfl := binop_sub opSub2; obtain rfl := binop_mul opM4
  obtain ⟨_, vs2'', vmul, _, _, _, evs2'', evmul, calN⟩ := evalExprN_call2_inv k5
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs2''
  obtain ⟨_, vma'', vmb'', _, _, _, evma'', evmb'', calMul⟩ := evalExprN_call2_inv evmul
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma''
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb''
  obtain ⟨ext1, hmul⟩ := eval_klimbs_mul fc w hma hmb (evalFnN_to_evalFn calMul)
  have hbit : (((sa + sb - (2 : F) * sa * sb) * (1 - if na = 0 then (1 : F) else 0)) *
      (1 - if nb = 0 then (1 : F) else 0) = 0) ∨
      (((sa + sb - (2 : F) * sa * sb) * (1 - if na = 0 then (1 : F) else 0)) *
      (1 - if nb = 0 then (1 : F) else 0) = 1) :=
    bit_mul_bit (bit_mul_bit (bit_xor_bit hsa hsb)
      (by by_cases h : na = 0 <;> simp [h])) (by by_cases h : nb = 0 <;> simp [h])
  obtain ⟨ext2, hr⟩ := eval_int_norm w (by simpa using hbit) hmul (evalFnN_to_evalFn calN)
  exact ⟨ext1.trans ext2, by simpa [intOfSignMag_mul sa sb na nb hsa hsb] using hr⟩

theorem eval_int_mul (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hb : RepInt h zb vb)
    (ev : EvalFn world "KernelPrim::int_mul" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za * zb) r :=
  eval_int_mul_raw fc w ha.toRaw hb.toRaw ev

theorem eval_int_emod_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hb : RepIntRaw h zb vb)
    (ev : EvalFn world "KernelPrim::int_emod" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.emod zb) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨sb, pb, nb, hsb, rfl, hmb, rfl⟩ := hb
  rw [intOfSignMag_emod_sign_indep sa sb na nb hsb]
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨_, vmb, _, evb, k2⟩ := evalExprN_let_tuple2_wild_left_inv k1
  obtain ⟨hvb, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvb; obtain ⟨_, rfl⟩ := hvb
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k2
  obtain ⟨_, vmb', _, _, evmb', calZb⟩ := evalExprN_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb'
  obtain ⟨hzb, rfl⟩ := eval_klimbs_is_zero w hmb (evalFnN_to_evalFn calZb)
  rcases hcase with ⟨hv1, evB0⟩ | ⟨hvne, evBNz⟩
  · have hb0 : nb = 0 := by
      by_contra hne; rw [ite_eq_right hne] at hzb; exact one_ne_zero (Value.field.inj (hv1.symm.trans hzb))
    subst hb0
    obtain ⟨_, vsa', vma', _, _, _, evsa', evma', calN⟩ := evalExprN_call2_inv evB0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
    obtain ⟨ext, hr⟩ := eval_int_norm w hsa hma (evalFnN_to_evalFn calN)
    have hmod0 : (intOfSignMag sa na).emod (intOfSignMag sb 0) = intOfSignMag sa na := by
      rw [intOfSignMag_zero_mag]; exact Int.emod_zero _
    exact ⟨ext, hmod0.symm ▸ hr⟩
  · have hbnz : nb ≠ 0 := by intro h0; rw [ite_eq_left h0] at hzb; exact hvne hzb
    obtain ⟨vr0, _, evR0, k3⟩ := evalExprN_let_bind_inv evBNz
    obtain ⟨_, vma', vmb'', _, _, _, evma', evmb'', calMod⟩ := evalExprN_call2_inv evR0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb''
    obtain ⟨ext1, hr0⟩ := eval_klimbs_mod fc w hma hmb (evalFnN_to_evalFn calMod)
    obtain ⟨vscr2, _, evScr2, hcase2⟩ := evalExprN_match_lit_wild_inv k3
    obtain ⟨vsa', v1zr, _, evsa', ev1zr, opMul⟩ := evalExprN_binary_inv evScr2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨v1, vzr, _, ev1, evzr, opSub⟩ := evalExprN_binary_inv ev1zr
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
    obtain ⟨_, vr0', _, _, evr0', calZr⟩ := evalExprN_call1_inv evzr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0'
    obtain ⟨hzr, rfl⟩ := eval_klimbs_is_zero w hr0.toRepLimbs (evalFnN_to_evalFn calZr)
    subst hzr; obtain rfl := binop_sub opSub; obtain rfl := binop_mul opMul
    rcases hcase2 with ⟨hnegNz, evSub⟩ | ⟨hother, evKeep⟩
    · have hcond : sa = 1 ∧ na % nb ≠ 0 := by
        have h1 := Value.field.inj hnegNz
        rcases hsa with rfl | rfl
        · simp at h1
        · by_cases hr : na % nb = 0
          · simp [hr] at h1
          · exact ⟨rfl, hr⟩
      obtain ⟨rfl, hrnz⟩ := hcond
      obtain ⟨_, v0, vsub, _, _, _, ev0, evsub, calN⟩ := evalExprN_call2_inv evSub
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
      obtain ⟨_, vmb3, vr0'', _, _, _, evmb3, evr0'', calSub⟩ := evalExprN_call2_inv evsub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb3
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0''
      obtain ⟨ext2, hsub⟩ := eval_klimbs_sub fc w (repLimbs_mono ext1 hmb) hr0.toRepLimbs
        (evalFnN_to_evalFn calSub)
      obtain ⟨ext3, hr⟩ := eval_int_norm w (.inl rfl) hsub.toRepLimbs (evalFnN_to_evalFn calN)
      rw [intOfSignMag_emod_pos_neg_nz hbnz hrnz, ← intOfSignMag_zero (F := F)]
      exact ⟨(ext1.trans ext2).trans ext3, hr⟩
    · have hcond : sa = 0 ∨ na % nb = 0 := by
        rcases hsa with rfl | rfl
        · exact .inl rfl
        · by_cases hr : na % nb = 0
          · exact .inr hr
          · exact absurd (by simp [hr]) hother
      obtain ⟨_, v0, vr0'', _, _, _, ev0, evr0'', calN⟩ := evalExprN_call2_inv evKeep
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0''
      obtain ⟨ext2, hr⟩ := eval_int_norm w (.inl rfl) hr0.toRepLimbs (evalFnN_to_evalFn calN)
      rw [intOfSignMag_emod_pos_other hsa hbnz hcond, ← intOfSignMag_zero (F := F)]
      exact ⟨ext1.trans ext2, hr⟩

theorem eval_int_emod (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hb : RepInt h zb vb)
    (ev : EvalFn world "KernelPrim::int_emod" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.emod zb) r :=
  eval_int_emod_raw fc w ha.toRaw hb.toRaw ev

theorem eval_int_ediv_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hb : RepIntRaw h zb vb)
    (ev : EvalFn world "KernelPrim::int_ediv" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.ediv zb) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨sb, pb, nb, hsb, rfl, hmb, rfl⟩ := hb
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨vsb, vmb, _, evb, k2⟩ := evalExprN_let_tuple2_inv k1
  obtain ⟨hvb, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvb; obtain ⟨rfl, rfl⟩ := hvb
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k2
  obtain ⟨_, vmb', _, _, evmb', calZb⟩ := evalExprN_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb'
  obtain ⟨hzb, rfl⟩ := eval_klimbs_is_zero w hmb (evalFnN_to_evalFn calZb)
  rcases hcase with ⟨hv1, evB0⟩ | ⟨hvne, evBNz⟩
  · have hb0 : nb = 0 := by
      by_contra hne; rw [ite_eq_right hne] at hzb; exact one_ne_zero (Value.field.inj (hv1.symm.trans hzb))
    subst hb0
    obtain ⟨_, v0, vnil, _, _, _, ev0, evnil, calN⟩ := evalExprN_call2_inv evB0
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
    obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evnil
    obtain ⟨ext, hr⟩ := eval_int_norm w (.inl rfl) ⟨[], lrep_allocNil _, rfl⟩ (evalFnN_to_evalFn calN)
    have hdiv0 : (intOfSignMag sa na).ediv (intOfSignMag sb 0) = intOfSignMag (0 : F) (limbsVal []) := by
      rw [intOfSignMag_zero_mag, limbsVal_nil, intOfSignMag_zero_mag]; exact Int.ediv_zero _
    exact ⟨(Heap.Extends.snoc _ _).trans ext, hdiv0.symm ▸ hr⟩
  · have hbnz : nb ≠ 0 := by intro h0; rw [ite_eq_left h0] at hzb; exact hvne hzb
    obtain ⟨vq0, _, evQ0, k3⟩ := evalExprN_let_bind_inv evBNz
    obtain ⟨_, vma1, vmb1, _, _, _, evma1, evmb1, calDiv⟩ := evalExprN_call2_inv evQ0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb1
    obtain ⟨ext1, hq0⟩ := eval_klimbs_div fc w hma hmb (evalFnN_to_evalFn calDiv)
    obtain ⟨vr0, _, evR0, k4⟩ := evalExprN_let_bind_inv k3
    obtain ⟨_, vma2, vmb2, _, _, _, evma2, evmb2, calMod⟩ := evalExprN_call2_inv evR0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evmb2
    obtain ⟨ext2, hr0⟩ := eval_klimbs_mod fc w (repLimbs_mono ext1 hma)
      (repLimbs_mono ext1 hmb) (evalFnN_to_evalFn calMod)
    obtain ⟨vq, hmQ, evQ, k5⟩ := evalExprN_let_bind_inv k4
    obtain ⟨vscr2, hmS, evScr2, hcase2⟩ := evalExprN_match_lit_wild_inv evQ
    obtain ⟨vsa', v1zr, _, evsa', ev1zr, opMul⟩ := evalExprN_binary_inv evScr2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨v1, vzr, _, ev1, evzr, opSub⟩ := evalExprN_binary_inv ev1zr
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
    obtain ⟨_, vr0', _, _, evr0', calZr⟩ := evalExprN_call1_inv evzr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0'
    obtain ⟨hzr, rfl⟩ := eval_klimbs_is_zero w hr0.toRepLimbs (evalFnN_to_evalFn calZr)
    rw [hzr] at opSub; obtain rfl := binop_sub opSub; obtain rfl := binop_mul opMul
    set qNat : Nat := if sa = 1 ∧ na % nb ≠ 0 then na / nb + 1 else na / nb
    have ⟨ext3, hqRep⟩ : Heap.Extends hmS hmQ ∧ RepLimbs hmQ qNat vq := by
      rcases hcase2 with ⟨hnegNz, evSucc⟩ | ⟨hother, evKeep⟩
      · have hcond : sa = 1 ∧ na % nb ≠ 0 := by
          have h1 := Value.field.inj hnegNz
          rcases hsa with rfl | rfl
          · simp at h1
          · by_cases hr : na % nb = 0 <;> simp [hr] at h1 ⊢
        obtain ⟨_, vq0', _, _, evq0', calS⟩ := evalExprN_call1_inv evSucc
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq0'
        obtain ⟨extS, hqs⟩ := eval_klimbs_succ fc w (repLimbs_mono ext2 hq0.toRepLimbs)
          (evalFnN_to_evalFn calS)
        exact ⟨extS, by simpa [qNat, hcond] using hqs⟩
      · have hnot : ¬ (sa = 1 ∧ na % nb ≠ 0) := by
          rintro ⟨rfl, hrnz⟩; exact hother (by simp [hrnz])
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evKeep
        exact ⟨Heap.Extends.refl _, by simpa [qNat, hnot] using repLimbs_mono ext2 hq0.toRepLimbs⟩
    obtain ⟨vsx, _, evSx, k6⟩ := evalExprN_let_bind_inv k5
    obtain ⟨vadd, v2ab, _, evAdd, ev2ab, opSubX⟩ := evalExprN_binary_inv evSx
    obtain ⟨vs1, vs2, _, evs1, evs2, opAddX⟩ := evalExprN_binary_inv evAdd
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs2
    obtain rfl := binop_add opAddX
    obtain ⟨v2a, vs3, _, ev2a, evs3, opM2⟩ := evalExprN_binary_inv ev2ab
    obtain ⟨v2, vs4, _, ev2, evs4, opM1⟩ := evalExprN_binary_inv ev2a
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs4
    obtain rfl := binop_mul opM1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evs3
    obtain rfl := binop_mul opM2
    obtain rfl := binop_sub opSubX
    obtain ⟨_, vqs, vq', _, _, _, evqs, evq', calN⟩ := evalExprN_call2_inv k6
    obtain ⟨vsx', v1zq, _, evsx', ev1zq, opMq⟩ := evalExprN_binary_inv evqs
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsx'
    obtain ⟨v1q, vzq, _, ev1q, evzq, opSubq⟩ := evalExprN_binary_inv ev1zq
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1q
    obtain ⟨_, vq'', _, _, evq'', calZq⟩ := evalExprN_call1_inv evzq
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq''
    obtain ⟨hzq, rfl⟩ := eval_klimbs_is_zero w hqRep (evalFnN_to_evalFn calZq)
    subst hzq; obtain rfl := binop_sub opSubq; obtain rfl := binop_mul opMq
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq'
    have hbit : ((sa + sb - (2 : F) * sa * sb) * (1 - if qNat = 0 then (1 : F) else 0) = 0) ∨
        ((sa + sb - (2 : F) * sa * sb) * (1 - if qNat = 0 then (1 : F) else 0) = 1) :=
      bit_mul_bit (bit_xor_bit hsa hsb) (by by_cases h : qNat = 0 <;> simp [h])
    obtain ⟨ext4, hr⟩ := eval_int_norm w (by simpa using hbit) hqRep (evalFnN_to_evalFn calN)
    have hed := intOfSignMag_ediv_pos (na := na) hsa hsb hbnz
    exact ⟨((ext1.trans ext2).trans ext3).trans ext4, by simpa [qNat, hed] using hr⟩

theorem eval_int_ediv (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za zb : Int} {va vb r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hb : RepInt h zb vb)
    (ev : EvalFn world "KernelPrim::int_ediv" [va, vb] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.ediv zb) r :=
  eval_int_ediv_raw fc w ha.toRaw hb.toRaw ev

theorem eval_int_bmod_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za : Int} {nm : Nat} {va pm r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hm : RepLimbs h nm pm)
    (ev : EvalFn world "KernelPrim::int_bmod" [va, pm] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.bmod nm) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
  obtain ⟨_, vm', _, _, evm', calZm⟩ := evalExprN_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm'
  obtain ⟨hzm, rfl⟩ := eval_klimbs_is_zero w hm (evalFnN_to_evalFn calZm)
  rcases hcase with ⟨hv1, evM0⟩ | ⟨hvne, evMNz⟩
  · have hm0 : nm = 0 := by
      by_contra hne; rw [ite_eq_right hne] at hzm; exact one_ne_zero (Value.field.inj (hv1.symm.trans hzm))
    subst hm0
    obtain ⟨_, vsa', vma', _, _, _, evsa', evma', calN⟩ := evalExprN_call2_inv evM0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
    obtain ⟨ext, hr⟩ := eval_int_norm w hsa hma (evalFnN_to_evalFn calN)
    exact ⟨ext, by simpa [Int.bmod] using hr⟩
  · have hmnz : nm ≠ 0 := by intro h0; rw [ite_eq_left h0] at hzm; exact hvne hzm
    obtain ⟨vr0, _, evR0, k2⟩ := evalExprN_let_bind_inv evMNz
    obtain ⟨_, vma1, vm1, _, _, _, evma1, evm1, calMod⟩ := evalExprN_call2_inv evR0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm1
    obtain ⟨ext1, hr0⟩ := eval_klimbs_mod fc w hma hm (evalFnN_to_evalFn calMod)
    obtain ⟨vr, hmR, evR, k3⟩ := evalExprN_let_bind_inv k2
    obtain ⟨vscr2, hmS, evScr2, hcase2⟩ := evalExprN_match_lit_wild_inv evR
    obtain ⟨vsa', v1zr, _, evsa', ev1zr, opMul⟩ := evalExprN_binary_inv evScr2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨v1, vzr, _, ev1, evzr, opSub⟩ := evalExprN_binary_inv ev1zr
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
    obtain ⟨_, vr0', _, _, evr0', calZr⟩ := evalExprN_call1_inv evzr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0'
    obtain ⟨hzr, rfl⟩ := eval_klimbs_is_zero w hr0.toRepLimbs (evalFnN_to_evalFn calZr)
    rw [hzr] at opSub; obtain rfl := binop_sub opSub; obtain rfl := binop_mul opMul
    set rNat : Nat := if sa = 1 ∧ na % nm ≠ 0 then nm - na % nm else na % nm
    have ⟨ext2, hrRep⟩ : Heap.Extends hmS hmR ∧ RepLimbs hmR rNat vr := by
      rcases hcase2 with ⟨hnegNz, evSub⟩ | ⟨hother, evKeep⟩
      · have hcond : sa = 1 ∧ na % nm ≠ 0 := by
          have h1 := Value.field.inj hnegNz
          rcases hsa with rfl | rfl
          · simp at h1
          · by_cases hr : na % nm = 0 <;> simp [hr] at h1 ⊢
        obtain ⟨_, vm2, vr0'', _, _, _, evm2, evr0'', calSub⟩ := evalExprN_call2_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0''
        obtain ⟨extS, hsub⟩ := eval_klimbs_sub fc w (repLimbs_mono ext1 hm) hr0.toRepLimbs
          (evalFnN_to_evalFn calSub)
        exact ⟨extS, by simpa [rNat, hcond] using hsub.toRepLimbs⟩
      · have hnot : ¬ (sa = 1 ∧ na % nm ≠ 0) := by
          rintro ⟨rfl, hrnz⟩; exact hother (by simp [hrnz])
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evKeep
        exact ⟨Heap.Extends.refl _, by simpa [rNat, hnot] using hr0.toRepLimbs⟩
    obtain ⟨vtwo, _, evTwo, k4⟩ := evalExprN_let_bind_inv k3
    obtain ⟨extTwo, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
    have htwo := htwoC.toRepLimbs
    obtain ⟨vhalf, hmH, evHalf, k5⟩ := evalExprN_let_bind_inv k4
    obtain ⟨_, vms, vt', _, _, _, evms, evt', calDiv⟩ := evalExprN_call2_inv evHalf
    obtain ⟨_, vm3, _, _, evm3, calSucc⟩ := evalExprN_call1_inv evms
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm3
    obtain ⟨ext3, hms⟩ := eval_klimbs_succ fc w (repLimbs_mono ((ext1.trans ext2).trans extTwo) hm)
      (evalFnN_to_evalFn calSucc)
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
    obtain ⟨ext4, hhalf⟩ := eval_klimbs_div fc w hms (repLimbs_mono ext3 htwo) (evalFnN_to_evalFn calDiv)
    obtain ⟨vscr3, _, evScr3, hcase3⟩ := evalExprN_match_lit_wild_inv k5
    obtain ⟨_, vh', vr', _, _, _, evh', evr', calLe⟩ := evalExprN_call2_inv evScr3
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evh'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
    have extH : Heap.Extends hmR hmH := (extTwo.trans ext3).trans ext4
    obtain ⟨ext5, hle⟩ := eval_klimbs_le fc w hhalf.toRepLimbs (repLimbs_mono extH hrRep)
      (evalFnN_to_evalFn calLe)
    have hbm := intOfSignMag_bmod_pos (na := na) hsa hmnz
    rcases hcase3 with ⟨hv1', evHigh⟩ | ⟨hvne', evLow⟩
    · have hge : (nm + 1) / 2 ≤ rNat := by
        by_contra hlt; rw [ite_eq_right hlt] at hle; exact one_ne_zero (Value.field.inj (hv1'.symm.trans hle))
      obtain ⟨_, v1', vsub, _, _, _, ev1', evsub, calN⟩ := evalExprN_call2_inv evHigh
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1'
      obtain ⟨_, vm4, vr'', _, _, _, evm4, evr'', calSub⟩ := evalExprN_call2_inv evsub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm4
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr''
      obtain ⟨ext6, hsub⟩ := eval_klimbs_sub fc w
        (repLimbs_mono (((ext1.trans ext2).trans extH).trans ext5) hm)
        (repLimbs_mono (extH.trans ext5) hrRep) (evalFnN_to_evalFn calSub)
      obtain ⟨ext7, hr⟩ := eval_int_norm w (.inr rfl) hsub.toRepLimbs (evalFnN_to_evalFn calN)
      exact ⟨((((ext1.trans ext2).trans extH).trans ext5).trans ext6).trans ext7,
        by simpa [rNat, hbm, hge] using hr⟩
    · have hlt : ¬ (nm + 1) / 2 ≤ rNat := by
        intro hge; rw [ite_eq_left hge] at hle; exact hvne' hle
      obtain ⟨_, v0', vr'', _, _, _, ev0', evr'', calN⟩ := evalExprN_call2_inv evLow
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr''
      obtain ⟨ext6, hr⟩ := eval_int_norm w (.inl rfl) (repLimbs_mono (extH.trans ext5) hrRep)
        (evalFnN_to_evalFn calN)
      exact ⟨(((ext1.trans ext2).trans extH).trans ext5).trans ext6,
        by simpa [rNat, hbm, hlt] using hr⟩

theorem eval_int_bmod (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za : Int} {nm : Nat} {va pm r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hm : RepLimbs h nm pm)
    (ev : EvalFn world "KernelPrim::int_bmod" [va, pm] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.bmod nm) r :=
  eval_int_bmod_raw fc w ha.toRaw hm ev

theorem eval_int_bdiv_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za : Int} {nm : Nat} {va pm r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (hm : RepLimbs h nm pm)
    (ev : EvalFn world "KernelPrim::int_bdiv" [va, pm] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.bdiv nm) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv k1
  obtain ⟨_, vm', _, _, evm', calZm⟩ := evalExprN_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm'
  obtain ⟨hzm, rfl⟩ := eval_klimbs_is_zero w hm (evalFnN_to_evalFn calZm)
  rcases hcase with ⟨hv1, evM0⟩ | ⟨hvne, evMNz⟩
  · have hm0 : nm = 0 := by
      by_contra hne; rw [ite_eq_right hne] at hzm; exact one_ne_zero (Value.field.inj (hv1.symm.trans hzm))
    subst hm0
    obtain ⟨_, v0, vnil, _, _, _, ev0, evnil, calN⟩ := evalExprN_call2_inv evM0
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
    obtain ⟨rfl, rfl⟩ := evalExprN_store_listNil_inv ty_subst_nil_arr8 evnil
    obtain ⟨ext, hr⟩ := eval_int_norm w (.inl rfl) ⟨[], lrep_allocNil _, rfl⟩ (evalFnN_to_evalFn calN)
    exact ⟨(Heap.Extends.snoc _ _).trans ext,
      by simpa [limbsVal_nil, intOfSignMag_zero_mag, Int.bdiv] using hr⟩
  · have hmnz : nm ≠ 0 := by intro h0; rw [ite_eq_left h0] at hzm; exact hvne hzm
    obtain ⟨vr0, _, evR0, k2⟩ := evalExprN_let_bind_inv evMNz
    obtain ⟨_, vma1, vm1, _, _, _, evma1, evm1, calMod⟩ := evalExprN_call2_inv evR0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm1
    obtain ⟨ext1, hr0⟩ := eval_klimbs_mod fc w hma hm (evalFnN_to_evalFn calMod)
    obtain ⟨vr, hmR, evR, k3⟩ := evalExprN_let_bind_inv k2
    obtain ⟨vscr2, hmS, evScr2, hcase2⟩ := evalExprN_match_lit_wild_inv evR
    obtain ⟨vsa', v1zr, _, evsa', ev1zr, opMul⟩ := evalExprN_binary_inv evScr2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
    obtain ⟨v1, vzr, _, ev1, evzr, opSub⟩ := evalExprN_binary_inv ev1zr
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
    obtain ⟨_, vr0', _, _, evr0', calZr⟩ := evalExprN_call1_inv evzr
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0'
    obtain ⟨hzr, rfl⟩ := eval_klimbs_is_zero w hr0.toRepLimbs (evalFnN_to_evalFn calZr)
    rw [hzr] at opSub; obtain rfl := binop_sub opSub; obtain rfl := binop_mul opMul
    set rNat : Nat := if sa = 1 ∧ na % nm ≠ 0 then nm - na % nm else na % nm
    have ⟨ext2, hrRep⟩ : Heap.Extends hmS hmR ∧ RepLimbs hmR rNat vr := by
      rcases hcase2 with ⟨hnegNz, evSub⟩ | ⟨hother, evKeep⟩
      · have hcond : sa = 1 ∧ na % nm ≠ 0 := by
          have h1 := Value.field.inj hnegNz
          rcases hsa with rfl | rfl
          · simp at h1
          · by_cases hr : na % nm = 0 <;> simp [hr] at h1 ⊢
        obtain ⟨_, vm2, vr0'', _, _, _, evm2, evr0'', calSub⟩ := evalExprN_call2_inv evSub
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0''
        obtain ⟨extS, hsub⟩ := eval_klimbs_sub fc w (repLimbs_mono ext1 hm) hr0.toRepLimbs
          (evalFnN_to_evalFn calSub)
        exact ⟨extS, by simpa [rNat, hcond] using hsub.toRepLimbs⟩
      · have hnot : ¬ (sa = 1 ∧ na % nm ≠ 0) := by
          rintro ⟨rfl, hrnz⟩; exact hother (by simp [hrnz])
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evKeep
        exact ⟨Heap.Extends.refl _, by simpa [rNat, hnot] using hr0.toRepLimbs⟩
    obtain ⟨vq0, _, evQ0, k4⟩ := evalExprN_let_bind_inv k3
    obtain ⟨_, vma2, vm2, _, _, _, evma2, evm2, calDiv0⟩ := evalExprN_call2_inv evQ0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm2
    obtain ⟨ext3, hq0⟩ := eval_klimbs_div fc w (repLimbs_mono (ext1.trans ext2) hma)
      (repLimbs_mono (ext1.trans ext2) hm) (evalFnN_to_evalFn calDiv0)
    obtain ⟨vqmag, hmQ, evQm, k5⟩ := evalExprN_let_bind_inv k4
    obtain ⟨vscr3, hmS2, evScr3, hcase3⟩ := evalExprN_match_lit_wild_inv evQm
    obtain ⟨vsa2, v1zr2, _, evsa2, ev1zr2, opMul2⟩ := evalExprN_binary_inv evScr3
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa2
    obtain ⟨v1_2, vzr2, _, ev1_2, evzr2, opSub2⟩ := evalExprN_binary_inv ev1zr2
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1_2
    obtain ⟨_, vr0_2, _, _, evr0_2, calZr2⟩ := evalExprN_call1_inv evzr2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr0_2
    obtain ⟨hzr2, rfl⟩ := eval_klimbs_is_zero w (repLimbs_mono (ext2.trans ext3) hr0.toRepLimbs)
      (evalFnN_to_evalFn calZr2)
    rw [hzr2] at opSub2; obtain rfl := binop_sub opSub2; obtain rfl := binop_mul opMul2
    set qNat : Nat := if sa = 1 ∧ na % nm ≠ 0 then na / nm + 1 else na / nm
    have ⟨ext4, hqmagC⟩ : Heap.Extends hmS2 hmQ ∧ RepLimbsC hmQ qNat vqmag := by
      rcases hcase3 with ⟨hnegNz, evSucc⟩ | ⟨hother, evKeep⟩
      · have hcond : sa = 1 ∧ na % nm ≠ 0 := by
          have h1 := Value.field.inj hnegNz
          rcases hsa with rfl | rfl
          · simp at h1
          · by_cases hr : na % nm = 0 <;> simp [hr] at h1 ⊢
        obtain ⟨_, vq0', _, _, evq0', calS⟩ := evalExprN_call1_inv evSucc
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq0'
        obtain ⟨extS, hqs⟩ := eval_klimbs_succ_canon fc w hq0 (evalFnN_to_evalFn calS)
        exact ⟨extS, by simpa [qNat, hcond] using hqs⟩
      · have hnot : ¬ (sa = 1 ∧ na % nm ≠ 0) := by
          rintro ⟨rfl, hrnz⟩; exact hother (by simp [hrnz])
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evKeep
        exact ⟨Heap.Extends.refl _, by simpa [qNat, hnot] using hq0⟩
    obtain ⟨vqsign, _, evQs, k6⟩ := evalExprN_let_bind_inv k5
    obtain ⟨vsa3, v1zq, _, evsa3, ev1zq, opMul3⟩ := evalExprN_binary_inv evQs
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa3
    obtain ⟨v1_3, vzq, _, ev1_3, evzq, opSub3⟩ := evalExprN_binary_inv ev1zq
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1_3
    obtain ⟨_, vqm', _, _, evqm', calZq⟩ := evalExprN_call1_inv evzq
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqm'
    obtain ⟨hzq, rfl⟩ := eval_klimbs_is_zero w hqmagC.toRepLimbs (evalFnN_to_evalFn calZq)
    subst hzq; obtain rfl := binop_sub opSub3; obtain rfl := binop_mul opMul3
    set qsign : F := sa * (1 - if qNat = 0 then (1 : F) else 0)
    have hqsignBit : qsign = 0 ∨ qsign = 1 :=
      bit_mul_bit hsa (by by_cases h : qNat = 0 <;> simp [h])
    obtain ⟨vtwo, _, evTwo, k7⟩ := evalExprN_let_bind_inv k6
    obtain ⟨extTwo, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
    have htwo := htwoC.toRepLimbs
    obtain ⟨vhalf, hmH, evHalf, k8⟩ := evalExprN_let_bind_inv k7
    obtain ⟨_, vms, vt', _, _, _, evms, evt', calDivH⟩ := evalExprN_call2_inv evHalf
    obtain ⟨_, vm3, _, _, evm3, calSucc⟩ := evalExprN_call1_inv evms
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm3
    have extToQ := ((ext1.trans ext2).trans ext3).trans ext4
    obtain ⟨ext5, hms⟩ := eval_klimbs_succ fc w (repLimbs_mono (extToQ.trans extTwo) hm)
      (evalFnN_to_evalFn calSucc)
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
    obtain ⟨ext6, hhalf⟩ := eval_klimbs_div fc w hms (repLimbs_mono ext5 htwo)
      (evalFnN_to_evalFn calDivH)
    have extQToH := (extTwo.trans ext5).trans ext6
    obtain ⟨vscr4, _, evScr4, hcase4⟩ := evalExprN_match_lit_wild_inv k8
    obtain ⟨_, vh', vr', _, _, _, evh', evr', calLe⟩ := evalExprN_call2_inv evScr4
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evh'
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
    obtain ⟨ext7, hle⟩ := eval_klimbs_le fc w hhalf.toRepLimbs
      (repLimbs_mono ((ext3.trans ext4).trans extQToH) hrRep) (evalFnN_to_evalFn calLe)
    have hbd := intOfSignMag_bdiv_pos (na := na) hsa hmnz
    rcases hcase4 with ⟨hv0', evLow⟩ | ⟨hvne', evHigh⟩
    · have hlt : ¬ (nm + 1) / 2 ≤ rNat := by
        intro hge; rw [ite_eq_left hge] at hle; exact zero_ne_one (Value.field.inj (hv0'.symm.trans hle))
      obtain ⟨_, vqs', vqm'', _, _, _, evqs', evqm'', calN⟩ := evalExprN_call2_inv evLow
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqs'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqm''
      obtain ⟨ext8, hr⟩ := eval_int_norm w hqsignBit
        (repLimbs_mono (extQToH.trans ext7) hqmagC.toRepLimbs) (evalFnN_to_evalFn calN)
      exact ⟨((extToQ.trans extQToH).trans ext7).trans ext8, by simpa [rNat, qNat, qsign, hbd, hlt] using hr⟩
    · have hge : (nm + 1) / 2 ≤ rNat := by
        by_contra hlt; rw [ite_eq_right hlt] at hle; exact hvne' hle
      obtain ⟨vone, _, evOne, k9⟩ := evalExprN_let_bind_inv evHigh
      obtain ⟨extOne, honeC⟩ := eval_const_single_limb fc w (b := 1) (by omega) (by omega) evOne
      obtain ⟨_, vqpair, v1pair, _, _, _, evqp, ev1p, calAdd⟩ := evalExprN_call2_inv k9
      obtain ⟨vqs', vqm'', _, evqs', evqm'', rfl⟩ := evalExprN_tuple2_inv evqp
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqs'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evqm''
      obtain ⟨v0', vo', _, ev0', evo', rfl⟩ := evalExprN_tuple2_inv ev1p
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evo'
      have hqInt : RepInt _ (intOfSignMag qsign qNat) (.tuple [.field qsign, vqmag]) :=
        ⟨qsign, vqmag, qNat, hqsignBit, rfl, repLimbsC_mono ((extQToH.trans ext7).trans extOne) hqmagC,
          fun h0 => by simp [qsign, h0], rfl⟩
      have h1Int : RepInt _ (1 : Int) (.tuple [.field 0, vone]) :=
        ⟨0, vone, 1, .inl rfl, rfl, honeC, fun h => by omega, intOfSignMag_zero 1⟩
      obtain ⟨ext8, hr⟩ := eval_int_add fc w hqInt h1Int (evalFnN_to_evalFn calAdd)
      exact ⟨(((extToQ.trans extQToH).trans ext7).trans extOne).trans ext8,
        by simpa [rNat, qNat, qsign, hbd, hge] using hr⟩

theorem eval_int_bdiv (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za : Int} {nm : Nat} {va pm r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (hm : RepLimbs h nm pm)
    (ev : EvalFn world "KernelPrim::int_bdiv" [va, pm] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za.bdiv nm) r :=
  eval_int_bdiv_raw fc w ha.toRaw hm ev

theorem eval_int_pow_raw (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za : Int} {ne : Nat} {va pe r : SourceValue F} {h h' : Heap F}
    (ha : RepIntRaw h za va) (he : RepLimbs h ne pe)
    (ev : EvalFn world "KernelPrim::int_pow" [va, pe] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za ^ ne) r := by
  obtain ⟨sa, pa, na, hsa, rfl, hma, rfl⟩ := ha
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vsa, vma, _, eva, k1⟩ := evalExprN_let_tuple2_inv body
  obtain ⟨hva, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva; obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨vtwo, _, evTwo, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨ext0, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
  have htwo := htwoC.toRepLimbs
  obtain ⟨vodd, _, evOdd, k3⟩ := evalExprN_let_bind_inv k2
  obtain ⟨v1, vz, _, ev1, evz, opSub⟩ := evalExprN_binary_inv evOdd
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
  obtain ⟨_, vmod, _, _, evmod, calZ⟩ := evalExprN_call1_inv evz
  obtain ⟨_, ve', vt', _, _, _, eve', evt', calMod⟩ := evalExprN_call2_inv evmod
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eve'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
  obtain ⟨ext1, hmod⟩ := eval_klimbs_mod fc w (repLimbs_mono ext0 he) htwo (evalFnN_to_evalFn calMod)
  obtain ⟨hz, rfl⟩ := eval_klimbs_is_zero w hmod.toRepLimbs (evalFnN_to_evalFn calZ)
  subst hz; obtain rfl := binop_sub opSub
  obtain ⟨_, vsign, vpow, _, _, _, evsign, evpow, calN⟩ := evalExprN_call2_inv k3
  obtain ⟨vsa', vodd', _, evsa', evodd', opMul⟩ := evalExprN_binary_inv evsign
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evsa'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evodd'
  obtain rfl := binop_mul opMul
  obtain ⟨_, vma', ve'', _, _, _, evma', eve'', calPow⟩ := evalExprN_call2_inv evpow
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evma'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eve''
  obtain ⟨ext2, hpow⟩ := eval_klimbs_pow fc w (repLimbs_mono (ext0.trans ext1) hma)
    (repLimbs_mono (ext0.trans ext1) he) (evalFnN_to_evalFn calPow)
  have hbit : sa * (1 - if ne % 2 = 0 then (1 : F) else 0) = 0 ∨
      sa * (1 - if ne % 2 = 0 then (1 : F) else 0) = 1 :=
    bit_mul_bit hsa (by by_cases h : ne % 2 = 0 <;> simp [h])
  obtain ⟨ext3, hr⟩ := eval_int_norm w hbit hpow (evalFnN_to_evalFn calN)
  exact ⟨((ext0.trans ext1).trans ext2).trans ext3,
    by simpa [intOfSignMag_pow sa na ne hsa] using hr⟩

theorem eval_int_pow (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {za : Int} {ne : Nat} {va pe r : SourceValue F} {h h' : Heap F}
    (ha : RepInt h za va) (he : RepLimbs h ne pe)
    (ev : EvalFn world "KernelPrim::int_pow" [va, pe] h r h') :
    Heap.Extends h h' ∧ RepInt h' (za ^ ne) r :=
  eval_int_pow_raw fc w ha.toRaw he ev

/-! ### 4.6 Arbitrary-Width `BitVec` Chip Contracts -/

theorem eval_bitvec_to_nat (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {nw nn : Nat} {pw pn r : SourceValue F} {h h' : Heap F}
    (hw : RepLimbs h nw pw) (hn : RepLimbs h nn pn)
    (ev : EvalFn world "KernelPrim::bitvec_to_nat" [pw, pn] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (nn % 2 ^ nw) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vtwo, _, evTwo, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨ext0, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
  have htwo := htwoC.toRepLimbs
  obtain ⟨vmod, _, evMod, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨_, vt', vw', _, _, _, evt', evw', calPow⟩ := evalExprN_call2_inv evMod
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw'
  obtain ⟨ext1, hpow⟩ := eval_klimbs_pow fc w htwo (repLimbs_mono ext0 hw) (evalFnN_to_evalFn calPow)
  obtain ⟨_, vn', vm', _, _, _, evn', evm', calMod⟩ := evalExprN_call2_inv k2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evn'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm'
  obtain ⟨ext2, hr⟩ := eval_klimbs_mod fc w (repLimbs_mono (ext0.trans ext1) hn) hpow
    (evalFnN_to_evalFn calMod)
  exact ⟨(ext0.trans ext1).trans ext2, hr⟩

theorem eval_bitvec_ult (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {nw nl nr : Nat} {pw pl pr r : SourceValue F} {h h' : Heap F}
    (hw : RepLimbs h nw pw) (hl : RepLimbs h nl pl) (hr_in : RepLimbs h nr pr)
    (ev : EvalFn world "KernelPrim::bitvec_ult" [pw, pl, pr] h r h') :
    Heap.Extends h h' ∧ r = .field (if nl % 2 ^ nw < nr % 2 ^ nw then 1 else 0) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vtwo, _, evTwo, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨ext0, htwoC⟩ := eval_const_single_limb fc w (b := 2) (by omega) (by omega) evTwo
  have htwo := htwoC.toRepLimbs
  obtain ⟨vmod, _, evMod, k2⟩ := evalExprN_let_bind_inv k1
  obtain ⟨_, vt', vw', _, _, _, evt', evw', calPow⟩ := evalExprN_call2_inv evMod
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evt'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evw'
  obtain ⟨ext1, hpow⟩ := eval_klimbs_pow fc w htwo (repLimbs_mono ext0 hw) (evalFnN_to_evalFn calPow)
  obtain ⟨vln, _, evLn, k3⟩ := evalExprN_let_bind_inv k2
  obtain ⟨_, vl', vm1, _, _, _, evl', evm1, calModL⟩ := evalExprN_call2_inv evLn
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evl'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm1
  obtain ⟨ext2, hln⟩ := eval_klimbs_mod fc w (repLimbs_mono (ext0.trans ext1) hl) hpow
    (evalFnN_to_evalFn calModL)
  obtain ⟨vrn, _, evRn, k4⟩ := evalExprN_let_bind_inv k3
  obtain ⟨_, vr', vm2, _, _, _, evr', evm2, calModR⟩ := evalExprN_call2_inv evRn
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evm2
  obtain ⟨ext3, hrn⟩ := eval_klimbs_mod fc w
    (repLimbs_mono ((ext0.trans ext1).trans ext2) hr_in) (repLimbs_mono ext2 hpow)
    (evalFnN_to_evalFn calModR)
  obtain ⟨v1, vle, _, ev1, evle, opSub⟩ := evalExprN_binary_inv k4
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
  obtain ⟨_, vrn', vln', _, _, _, evrn', evln', calLe⟩ := evalExprN_call2_inv evle
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrn'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evln'
  obtain ⟨ext4, hle⟩ := eval_klimbs_le fc w hrn.toRepLimbs (repLimbs_mono ext3 hln.toRepLimbs)
    (evalFnN_to_evalFn calLe)
  subst hle; obtain rfl := binop_sub opSub
  refine ⟨(((ext0.trans ext1).trans ext2).trans ext3).trans ext4, ?_⟩
  by_cases hlt : nl % 2 ^ nw < nr % 2 ^ nw
  · have : ¬ (nr % 2 ^ nw ≤ nl % 2 ^ nw) := by omega
    simp [hlt, this]
  · have : nr % 2 ^ nw ≤ nl % 2 ^ nw := by omega
    simp [hlt, this]


end ChipProofs

section BundledContracts

variable {F : Type} [Field F] [DecidableEq F]

theorem KernelPrimContracts.ofWorld (fc : FieldCompatible F) {world : World F}
    (w : KernelPrimWorld world) : KernelPrimContracts world where
  u64 := w.base.u64
  u8_to_field := w.base.u8_to_field
  u8_from_field := w.base.u8_from_field
  u64_from_fields := w.base.u64_from_fields
  u32_from_bytes := w.base.u32_from_bytes
  u64_byte := fun _ _ _ _ hb ev => by
    obtain ⟨hr, rfl⟩ := eval_u64_byte fc w hb ev
    have h0 := (repU64_iff_isU64Val _ _ _).mp hr
    exact ⟨rfl, by simpa [u64Mk_toNat] using h0⟩
  klimbs_nil := fun _ _ _ ev => eval_klimbs_nil w ev
  klimbs_cons := fun _ _ _ _ _ _ _ hw hp ev => eval_klimbs_cons w hw hp ev
  klimbs_step := fun _ _ _ _ _ hp ev => eval_klimbs_step fc w hp ev
  klimbs_of_u64 := fun _ _ _ _ _ hw ev => eval_klimbs_of_u64 w hw ev
  klimbs_to_u64 := fun _ _ _ _ _ hx ev => eval_klimbs_to_u64 fc w hx ev
  klimbs_of_field := fun _ _ _ _ ev => eval_klimbs_of_field w ev
  klimbs_to_field := fun _ _ _ _ _ hx ev => eval_klimbs_to_field fc w hx ev
  klimbs_of_u32 := fun _ _ _ _ _ hw ev => eval_klimbs_of_u32 w hw ev
  klimbs_to_u32 := fun _ _ _ _ _ hx ev => eval_klimbs_to_u32 fc w hx ev
  klimbs_low_u64 := fun _ _ _ _ _ hx ev => eval_klimbs_low_u64 fc w hx ev
  klimbs_low_u32 := fun _ _ _ _ _ hx ev => eval_klimbs_low_u32 w hx ev
  klimbs_low_u16 := fun _ _ _ _ _ hx ev => eval_klimbs_low_u16 w hx ev
  klimbs_low_u8 := fun _ _ _ _ _ hx ev => eval_klimbs_low_u8 w hx ev
  nat_is_zero := fun _ _ _ _ _ hp ev => eval_klimbs_is_zero w hp ev
  nat_normalize := fun _ _ _ _ _ hp ev => eval_klimbs_normalize w hp ev
  nat_succ := fun _ _ _ _ _ hp ev => eval_klimbs_succ fc w hp ev
  nat_pred := fun _ _ _ _ _ hp ev => eval_klimbs_dec fc w hp ev
  nat_add := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_add fc w ha hb ev
  nat_sub := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_sub fc w ha hb ev
  nat_mul := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_mul fc w ha hb ev
  nat_div_mod := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_div_mod fc w ha hb ev
  nat_div := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_div fc w ha hb ev
  nat_mod := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_mod fc w ha hb ev
  nat_gcd := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_gcd fc w ha hb ev
  nat_pow := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_pow fc w ha hb ev
  nat_beq := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_beq w ha hb ev
  nat_ble := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_le fc w ha hb ev
  nat_blt := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_lt fc w ha hb ev
  nat_land := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_land w ha hb ev
  nat_lor := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_lor w ha hb ev
  nat_xor := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_xor w ha hb ev
  nat_shl := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_shl fc w ha hb ev
  nat_shr := fun _ _ _ _ _ _ _ ha hb ev => eval_klimbs_shr fc w ha hb ev
  int_neg := fun _ _ _ _ _ ha ev => eval_int_neg w ha ev
  int_nat_abs := fun _ _ _ _ _ ha ev => eval_int_nat_abs w ha ev
  int_add := fun _ _ _ _ _ _ _ ha hb ev => eval_int_add fc w ha hb ev
  int_sub := fun _ _ _ _ _ _ _ ha hb ev => eval_int_sub fc w ha hb ev
  int_mul := fun _ _ _ _ _ _ _ ha hb ev => eval_int_mul fc w ha hb ev
  int_emod := fun _ _ _ _ _ _ _ ha hb ev => eval_int_emod fc w ha hb ev
  int_ediv := fun _ _ _ _ _ _ _ ha hb ev => eval_int_ediv fc w ha hb ev
  int_bmod := fun _ _ _ _ _ _ _ ha hm ev => eval_int_bmod fc w ha hm ev
  int_bdiv := fun _ _ _ _ _ _ _ ha hm ev => eval_int_bdiv fc w ha hm ev
  int_pow := fun _ _ _ _ _ _ _ ha he ev => eval_int_pow fc w ha he ev
  bitvec_to_nat := fun _ _ _ _ _ _ _ hw hn ev => eval_bitvec_to_nat fc w hw hn ev
  bitvec_ult := fun _ _ _ _ _ _ _ _ _ hw hl hr ev => eval_bitvec_ult fc w hw hl hr ev
  str_eq := fun _ _ _ _ _ _ _ ha hb ev => eval_bytestream_eq fc w ha hb ev
  str_append := fun _ _ _ _ _ _ _ ha hb ev => eval_bytestream_concat w ha hb ev
  str_byte_size := fun _ _ _ _ _ ha ev => eval_bytestream_len w ha ev
  str_utf8_valid := fun _ _ _ _ _ hbs ev => eval_utf8_validate fc w hbs ev
  str_utf8_encode := fun _ _ _ _ _ _ htail ev => eval_utf8_encode_prepend fc w htail ev
  str_last_char := fun _ _ _ _ _ hbs ev => eval_utf8_last_codepoint fc w hbs ev

/-- **Top-level computable check → operational `KernelPrimContracts`** over ANY prime field
`[Field F] [DecidableEq F]` satisfying `FieldCompatible F`. -/
theorem KernelPrimContracts.ofCheck (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkKernelPrimWorld s = true) : KernelPrimContracts s.world :=
  KernelPrimContracts.ofWorld fc (kernelPrimWorld_of_check fc h)

theorem fieldCompatible_bn254 : FieldCompatible Aiur.Library.Field.BN254.F :=
  FieldCompatible.of_charP Aiur.Library.Field.BN254.F Aiur.Library.Field.BN254.modulus (by decide)

theorem fieldCompatible_bls12381 : FieldCompatible Aiur.Library.Field.BLS12381.F :=
  FieldCompatible.of_charP Aiur.Library.Field.BLS12381.F Aiur.Library.Field.BLS12381.modulus (by decide)

/-- Concrete Goldilocks (`2^64 - 2^32 + 1`) instantiation of `KernelPrimContracts.ofCheck`. -/
theorem KernelPrimContracts.ofCheckGoldilocks {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    (h : checkKernelPrimWorld s = true) : KernelPrimContracts s.world :=
  KernelPrimContracts.ofCheck goldilocks_fieldCompatible h

/-- Concrete BN254 `Fr` instantiation of `KernelPrimContracts.ofCheck`. -/
theorem KernelPrimContracts.ofCheckBN254 {s : Generic.Source Aiur.Library.Field.BN254.F}
    (h : checkKernelPrimWorld s = true) : KernelPrimContracts s.world :=
  KernelPrimContracts.ofCheck fieldCompatible_bn254 h

/-- Concrete BLS12-381 `Fr` instantiation of `KernelPrimContracts.ofCheck`. -/
theorem KernelPrimContracts.ofCheckBLS12381 {s : Generic.Source Aiur.Library.Field.BLS12381.F}
    (h : checkKernelPrimWorld s = true) : KernelPrimContracts s.world :=
  KernelPrimContracts.ofCheck fieldCompatible_bls12381 h


/-! ### Section 5.5: Direct Bridge from `KernelPrimContracts` to `IxCK` `PrimOps` (All 17 `ixvm.prim.*` Bindings, `C3-6`) -/

/-- Heap representation of a Lean `Ix.Kernel.SignedNat` via its canonical `Int` denotation
`RepInt h a.toInt v`.

Domain / negative-zero note (`C3b-7`): `RepInt` enforces canonical zero (`n = 0 → s = 0`) on the
circuit representation `(s, p)`, so `RepSignedNat` relates `v` to `a.toInt` rather than the raw
unnormalized pair `(a.neg, a.mag)`. In particular, `⟨true, 0⟩` and `⟨false, 0⟩` share the same
`toInt = 0` and satisfy `repSignedNat_norm_iff`; every `Ix.Kernel.primInt*` operation depends only
on `a.toInt` and outputs a normalized `SignedNat` (`SignedNat.norm`). -/
def RepSignedNat (h : Heap F) (a : Ix.Kernel.SignedNat) (v : SourceValue F) : Prop :=
  RepInt h a.toInt v

theorem repSignedNat_norm_iff {h : Heap F} {a : Ix.Kernel.SignedNat} {v : SourceValue F} :
    RepSignedNat h (Ix.Kernel.SignedNat.norm a.neg a.mag) v ↔ RepSignedNat h a v := by
  simp only [RepSignedNat, Ix.Kernel.SignedNat.toInt_norm]

theorem repSignedNat_mono {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {a : Ix.Kernel.SignedNat} {v : SourceValue F} (r : RepSignedNat h₁ a v) :
    RepSignedNat h₂ a v :=
  repInt_mono ext r

theorem repSignedNat_of_parts {h : Heap F} {a : Ix.Kernel.SignedNat} {p : SourceValue F}
    (hnorm : a.mag = 0 → a.neg = false) (hmag : RepLimbsC h a.mag p) :
    RepSignedNat h a (.tuple [.field (if a.neg then 1 else 0), p]) := by
  refine ⟨if a.neg then 1 else 0, p, a.mag, ?_, rfl, hmag, ?_, ?_⟩
  · cases a.neg <;> simp
  · intro h0; simp [hnorm h0]
  · unfold intOfSignMag Ix.Kernel.SignedNat.toInt
    cases ha : a.neg
    · by_cases h0 : a.mag = 0 <;> simp [h0]
    · by_cases h0 : a.mag = 0 <;> simp [h0, one_ne_zero]

theorem repSignedNat_to_norm {h : Heap F} {a : Ix.Kernel.SignedNat} {v : SourceValue F}
    (hr : RepSignedNat h a v) :
    ∃ (a' : Ix.Kernel.SignedNat) (p : SourceValue F),
      (a'.mag = 0 → a'.neg = false) ∧
      a'.toInt = a.toInt ∧
      v = .tuple [.field (if a'.neg then 1 else 0), p] ∧
      RepLimbsC h a'.mag p := by
  obtain ⟨s, p, n, hs, rfl, hrc, hz, heq⟩ := hr
  refine ⟨⟨decide (s ≠ 0), n⟩, p, ?_, ?_, ?_, hrc⟩
  · intro h0; simp [hz h0]
  · unfold Ix.Kernel.SignedNat.toInt
    unfold intOfSignMag at heq
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte] at heq ⊢; exact heq
    · simp only [h0, ↓reduceIte] at heq ⊢
      rcases hs with rfl | rfl
      · simp at heq ⊢; exact heq
      · simp [one_ne_zero] at heq ⊢; exact heq
  · rcases hs with rfl | rfl
    · simp
    · simp [one_ne_zero]

omit [Field F] [DecidableEq F] in
theorem signedNat_eq_of_toInt_eq {a b : Ix.Kernel.SignedNat}
    (ha : a.mag = 0 → a.neg = false) (hb : b.mag = 0 → b.neg = false)
    (heq : a.toInt = b.toInt) : a = b := by
  cases a with | mk na ma =>
  cases b with | mk nb mb =>
  simp only at ha hb
  unfold Ix.Kernel.SignedNat.toInt at heq
  simp only at heq
  by_cases hma : ma = 0
  · subst hma
    have hna : na = false := ha rfl
    subst hna
    simp only [↓reduceIte] at heq
    by_cases hmb : mb = 0
    · subst hmb; have hnb := hb rfl; subst hnb; rfl
    · simp only [hmb, ↓reduceIte] at heq
      cases nb <;> simp at heq <;> omega
  · by_cases hmb : mb = 0
    · subst hmb
      have hnb := hb rfl; subst hnb
      simp only [hma, ↓reduceIte] at heq
      cases na <;> simp at heq <;> omega
    · simp only [hma, hmb, ↓reduceIte] at heq
      cases na <;> cases nb <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at heq
      · have : ma = mb := by omega
        subst this; rfl
      · omega
      · omega
      · have : ma = mb := by omega
        subst this; rfl

omit [Field F] [DecidableEq F] in
private theorem utf8LastCodepoint_eq_getLastD :
    ∀ (cs : List Char), utf8LastCodepoint cs = (cs.getLastD 'A').toNat
  | [] => rfl
  | [_] => rfl
  | _ :: d :: ds => utf8LastCodepoint_eq_getLastD (d :: ds)

/-- **Direct chip-to-`IxCK` operational contracts for all 17 `ixvm.prim.*` bindings (`C3-6`)**,
joining `KernelPrimContracts` (`KernelPrimSpec.lean`) directly to the pure first-order kernel
primitives `Ix.Kernel.primInt*`, `primBitVec*`, `primBytes*`, `primUtf8*`
(`IxCK/Kernel/Verify/PrimOps.lean`). -/
structure KernelPrimIxCKContracts (world : World F) : Prop where
  -- 10 `Int` bindings (`ixvm.prim.int_*`)
  primIntNeg : ∀ a va h r h', RepSignedNat h a va →
    EvalFn world "KernelPrim::int_neg" [va] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntNeg a) r
  primIntNatAbs : ∀ a va h r h', RepSignedNat h a va →
    EvalFn world "KernelPrim::int_nat_abs" [va] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (Ix.Kernel.primIntNatAbs a) r
  primIntAdd : ∀ a b va vb h r h', RepSignedNat h a va → RepSignedNat h b vb →
    EvalFn world "KernelPrim::int_add" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntAdd a b) r
  primIntSub : ∀ a b va vb h r h', RepSignedNat h a va → RepSignedNat h b vb →
    EvalFn world "KernelPrim::int_sub" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntSub a b) r
  primIntMul : ∀ a b va vb h r h', RepSignedNat h a va → RepSignedNat h b vb →
    EvalFn world "KernelPrim::int_mul" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntMul a b) r
  primIntEdiv : ∀ a b va vb h r h', RepSignedNat h a va → RepSignedNat h b vb →
    EvalFn world "KernelPrim::int_ediv" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntEdiv a b) r
  primIntEmod : ∀ a b va vb h r h', RepSignedNat h a va → RepSignedNat h b vb →
    EvalFn world "KernelPrim::int_emod" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntEmod a b) r
  primIntBdiv : ∀ a m va pm h r h', RepSignedNat h a va → RepLimbs h m pm →
    EvalFn world "KernelPrim::int_bdiv" [va, pm] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntBdiv a m) r
  primIntBmod : ∀ a m va pm h r h', RepSignedNat h a va → RepLimbs h m pm →
    EvalFn world "KernelPrim::int_bmod" [va, pm] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntBmod a m) r
  primIntPow : ∀ a e va pe h r h', RepSignedNat h a va → RepLimbs h e pe →
    EvalFn world "KernelPrim::int_pow" [va, pe] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntPow a e) r
  -- 2 `BitVec` bindings (`ixvm.prim.bitvec_*`)
  primBitVecToNat : ∀ w n pw pn h r h', RepLimbs h w pw → RepLimbs h n pn →
    EvalFn world "KernelPrim::bitvec_to_nat" [pw, pn] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (Ix.Kernel.primBitVecToNat w n) r
  primBitVecUlt : ∀ w l r_ pw pl pr h res h',
    RepLimbs h w pw → RepLimbs h l pl → RepLimbs h r_ pr →
    EvalFn world "KernelPrim::bitvec_ult" [pw, pl, pr] h res h' →
    Heap.Extends h h' ∧ res = .field (if Ix.Kernel.primBitVecUlt w l r_ then 1 else 0)
  -- 5 `String` / UTF-8 byte-list bindings (`ixvm.prim.str_*`)
  primBytesEq : ∀ sa sb pa pb h r h', ByteStreamRel h sa pa → ByteStreamRel h sb pb →
    EvalFn world "KernelPrim::bytestream_eq" [pa, pb] h r h' →
    r = .field (if Ix.Kernel.primBytesEq sa sb then 1 else 0) ∧ h' = h
  primBytesAppend : ∀ sa sb pa pb h r h', ByteStreamRel h sa pa → ByteStreamRel h sb pb →
    EvalFn world "KernelPrim::bytestream_concat" [pa, pb] h r h' →
    Heap.Extends h h' ∧ ByteStreamRel h' (Ix.Kernel.primBytesAppend sa sb) r
  primBytesLen : ∀ sa pa h r h', ByteStreamRel h sa pa →
    EvalFn world "KernelPrim::bytestream_len" [pa] h r h' →
    r = .field ((Ix.Kernel.primBytesLen sa : Nat) : F) ∧ h' = h
  primUtf8LastChar : ∀ bs p h r h', ByteStreamRel h bs p →
    EvalFn world "KernelPrim::utf8_last_codepoint" [p] h r h' →
    h' = h ∧ ValidUtf8Bytes bs ∧ r = .field ((Ix.Kernel.primUtf8LastChar bs : Nat) : F)
  primUtf8EncodePrepend : ∀ (ch : Char) bs ptail h r h', ByteStreamRel h bs ptail →
    EvalFn world "KernelPrim::utf8_encode_prepend" [.field (ch.toNat : F), ptail] h r h' →
    Heap.Extends h h' ∧ ByteStreamRel h' (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs) r

/-- Construct `KernelPrimIxCKContracts` (all 17 `ixvm.prim.*` bindings) directly from
`KernelPrimContracts` using the proved `IxCK/Kernel/Verify/PrimOps.lean` equations. -/
theorem KernelPrimIxCKContracts.ofContracts {world : World F}
    (c : KernelPrimContracts world) : KernelPrimIxCKContracts world where
  primIntNeg := fun a va h r h' ha ev => by
    obtain ⟨ext, hr⟩ := c.int_neg a.toInt va h r h' ha ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntNeg_toInt]; exact hr⟩
  primIntNatAbs := fun a va h r h' ha ev => by
    rw [Ix.Kernel.primIntNatAbs_eq]
    exact c.int_nat_abs a.toInt va h r h' ha ev
  primIntAdd := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := c.int_add a.toInt b.toInt va vb h r h' ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntAdd_toInt]; exact hr⟩
  primIntSub := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := c.int_sub a.toInt b.toInt va vb h r h' ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntSub_toInt]; exact hr⟩
  primIntMul := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := c.int_mul a.toInt b.toInt va vb h r h' ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntMul_toInt]; exact hr⟩
  primIntEdiv := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := c.int_ediv a.toInt b.toInt va vb h r h' ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntEdiv_toInt]; exact hr⟩
  primIntEmod := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := c.int_emod a.toInt b.toInt va vb h r h' ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntEmod_toInt]; exact hr⟩
  primIntBdiv := fun a m va pm h r h' ha hm ev => by
    obtain ⟨ext, hr⟩ := c.int_bdiv a.toInt m va pm h r h' ha hm ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntBdiv_toInt]; exact hr⟩
  primIntBmod := fun a m va pm h r h' ha hm ev => by
    obtain ⟨ext, hr⟩ := c.int_bmod a.toInt m va pm h r h' ha hm ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntBmod_toInt]; exact hr⟩
  primIntPow := fun a e va pe h r h' ha he ev => by
    obtain ⟨ext, hr⟩ := c.int_pow a.toInt e va pe h r h' ha he ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntPow_toInt]; exact hr⟩
  primBitVecToNat := fun w n pw pn h r h' hw hn ev => by
    rw [Ix.Kernel.primBitVecToNat_eq]
    exact c.bitvec_to_nat w n pw pn h r h' hw hn ev
  primBitVecUlt := fun w l r_ pw pl pr h res h' hw hl hr ev => by
    obtain ⟨ext, rfl⟩ := c.bitvec_ult w l r_ pw pl pr h res h' hw hl hr ev
    refine ⟨ext, ?_⟩
    rw [Ix.Kernel.primBitVecUlt_eq]
    by_cases hlt : l % 2 ^ w < r_ % 2 ^ w <;> simp [hlt]
  primBytesEq := fun sa sb pa pb h r h' ha hb ev => by
    obtain ⟨rfl, rfl⟩ := c.str_eq sa sb pa pb h r h' ha hb ev
    refine ⟨?_, rfl⟩
    unfold Ix.Kernel.primBytesEq
    rw [Ix.Kernel.uint8ListEq_eq]
    by_cases heq : sa = sb <;> simp [heq]
  primBytesAppend := fun sa sb pa pb h r h' ha hb ev => by
    rw [Ix.Kernel.primBytesAppend_eq]
    exact c.str_append sa sb pa pb h r h' ha hb ev
  primBytesLen := fun sa pa h r h' ha ev => by
    rw [Ix.Kernel.primBytesLen_list]
    exact c.str_byte_size sa pa h r h' ha ev
  primUtf8LastChar := fun bs p h r h' hbs ev => by
    obtain ⟨rfl, cs, hcs, rfl⟩ := c.str_last_char bs p h r h' hbs ev
    refine ⟨rfl, ⟨cs, hcs⟩, ?_⟩
    have hlast : utf8LastCodepoint cs = Ix.Kernel.primUtf8LastChar bs := by
      have hs := Ix.Kernel.primUtf8LastChar_eq (String.ofList cs)
      have hba : (String.ofList cs).toByteArray.data.toList = bs := by
        rw [Ix.Kernel.string_toByteArray_data_toList, String.toList_ofList, hcs]
      rw [hba, String.toList_ofList] at hs
      rw [hs]
      exact utf8LastCodepoint_eq_getLastD cs
    rw [hlast]
  primUtf8EncodePrepend := fun ch bs ptail h r h' htail ev => by
    rw [Ix.Kernel.primUtf8EncodePrepend_char]
    exact c.str_utf8_encode ch bs ptail h r h' htail ev

/-- Top-level decidable world check (`checkKernelPrimWorld`) → `KernelPrimIxCKContracts`
for all 17 `ixvm.prim.*` bindings over any `FieldCompatible F` field. -/
theorem KernelPrimIxCKContracts.ofCheck (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkKernelPrimWorld s = true) : KernelPrimIxCKContracts s.world :=
  KernelPrimIxCKContracts.ofContracts (KernelPrimContracts.ofCheck fc h)

/-- Concrete Goldilocks (`2^64 - 2^32 + 1`) instantiation of `KernelPrimIxCKContracts.ofCheck`. -/
theorem KernelPrimIxCKContracts.ofCheckGoldilocks {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    (h : checkKernelPrimWorld s = true) : KernelPrimIxCKContracts s.world :=
  KernelPrimIxCKContracts.ofCheck goldilocks_fieldCompatible h

/-- **Depth-indexed chip-to-`IxCK` contracts (`KernelPrimIxCKContractsN`, `C3b-2`/`H7`)**:
extends `KernelPrimIxCKContracts` with `EvalFnN`-depth input-size bounds for all 4 recursive
`ixvm.prim.str_*` chips (`bytestream_eq`, `bytestream_concat`, `bytestream_len`,
`utf8_last_codepoint`). All 10 `int_*`, 2 `bitvec_*`, and `str_utf8_encode` chips correspond
to O(1) non-recursive `Fir` primitive bodies. -/
structure KernelPrimIxCKContractsN (world : World F) : Prop extends KernelPrimIxCKContracts world where
  primBytesEq_N : ∀ d sa sb pa pb h r h', ByteStreamRel h sa pa → ByteStreamRel h sb pb →
    EvalFnN world d "KernelPrim::bytestream_eq" [pa, pb] h r h' →
    r = .field (if Ix.Kernel.primBytesEq sa sb then 1 else 0) ∧ h' = h ∧
      bytesCommonPrefixLen sa sb ≤ d
  primBytesAppend_N : ∀ d sa sb pa pb h r h', ByteStreamRel h sa pa → ByteStreamRel h sb pb →
    EvalFnN world d "KernelPrim::bytestream_concat" [pa, pb] h r h' →
    Heap.Extends h h' ∧ ByteStreamRel h' (Ix.Kernel.primBytesAppend sa sb) r ∧ sa.length ≤ d
  primBytesLen_N : ∀ d sa pa h r h', ByteStreamRel h sa pa →
    EvalFnN world d "KernelPrim::bytestream_len" [pa] h r h' →
    r = .field ((Ix.Kernel.primBytesLen sa : Nat) : F) ∧ h' = h ∧ sa.length ≤ d
  primUtf8LastChar_N : ∀ d bs p h r h', ByteStreamRel h bs p →
    EvalFnN world d "KernelPrim::utf8_last_codepoint" [p] h r h' →
    h' = h ∧ (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧
        cs.length ≤ d ∧ bs.length ≤ 4 * d) ∧
      r = .field ((Ix.Kernel.primUtf8LastChar bs : Nat) : F)

/-- Construct `KernelPrimIxCKContractsN` directly from `KernelPrimWorld`. -/
theorem KernelPrimIxCKContractsN.ofWorld (fc : FieldCompatible F) {world : World F}
    (w : KernelPrimWorld world) : KernelPrimIxCKContractsN world where
  toKernelPrimIxCKContracts := KernelPrimIxCKContracts.ofContracts (KernelPrimContracts.ofWorld fc w)
  primBytesEq_N := fun d sa sb pa pb h r h' ha hb evN => by
    obtain ⟨rfl, rfl, hpref⟩ := eval_bytestream_eq_N_bound fc w d ha hb evN
    refine ⟨?_, rfl, hpref⟩
    unfold Ix.Kernel.primBytesEq
    rw [Ix.Kernel.uint8ListEq_eq]
    by_cases heq : sa = sb <;> simp [heq]
  primBytesAppend_N := fun d sa sb pa pb h r h' ha hb evN => by
    rw [Ix.Kernel.primBytesAppend_eq]
    exact eval_bytestream_concat_N_bound w d ha hb evN
  primBytesLen_N := fun d sa pa h r h' ha evN => by
    rw [Ix.Kernel.primBytesLen_list]
    exact eval_bytestream_len_N_bound w d ha evN
  primUtf8LastChar_N := fun d bs p h r h' hbs evN => by
    obtain ⟨rfl, cs, hcs, hcsLen, hbsLen, rfl⟩ := eval_utf8_last_codepoint_N_bound fc w hbs evN
    refine ⟨rfl, ⟨cs, hcs, hcsLen, hbsLen⟩, ?_⟩
    have hlast : utf8LastCodepoint cs = Ix.Kernel.primUtf8LastChar bs := by
      have hs := Ix.Kernel.primUtf8LastChar_eq (String.ofList cs)
      have hba : (String.ofList cs).toByteArray.data.toList = bs := by
        rw [Ix.Kernel.string_toByteArray_data_toList, String.toList_ofList, hcs]
      rw [hba, String.toList_ofList] at hs
      rw [hs]
      exact utf8LastCodepoint_eq_getLastD cs
    rw [hlast]

/-- Top-level decidable world check (`checkKernelPrimWorld`) → depth-indexed
`KernelPrimIxCKContractsN` over any `FieldCompatible F` field. -/
theorem KernelPrimIxCKContractsN.ofCheck (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkKernelPrimWorld s = true) : KernelPrimIxCKContractsN s.world :=
  KernelPrimIxCKContractsN.ofWorld fc (kernelPrimWorld_of_check fc h)

/-- Concrete Goldilocks (`2^64 - 2^32 + 1`) instantiation of `KernelPrimIxCKContractsN.ofCheck`. -/
theorem KernelPrimIxCKContractsN.ofCheckGoldilocks {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    (h : checkKernelPrimWorld s = true) : KernelPrimIxCKContractsN s.world :=
  KernelPrimIxCKContractsN.ofCheck goldilocks_fieldCompatible h

/-- Relaxed heap representation of `Ix.Kernel.SignedNat` (`RepIntRaw h a.toInt v`), accepting
arbitrary non-canonical limb representations and unnormalized negative zero `(true, 0)` from
`BTVR` on a 2-field lowered `SignedNat` struct. -/
def RepSignedNatRaw (h : Heap F) (a : Ix.Kernel.SignedNat) (v : SourceValue F) : Prop :=
  RepIntRaw h a.toInt v

theorem repSignedNatRaw_of_parts {h : Heap F} {a : Ix.Kernel.SignedNat} {p : SourceValue F}
    (hmag : RepLimbs h a.mag p) :
    RepSignedNatRaw h a (.tuple [.field (if a.neg then 1 else 0), p]) := by
  refine ⟨if a.neg then 1 else 0, p, a.mag, ?_, rfl, hmag, ?_⟩
  · cases a.neg <;> simp
  · unfold intOfSignMag Ix.Kernel.SignedNat.toInt
    cases a.neg
    · by_cases h0 : a.mag = 0 <;> simp [h0]
    · by_cases h0 : a.mag = 0 <;> simp [h0, one_ne_zero]

/-- **Relaxed-input `IxCK` operational contracts (`KernelPrimIxCKContractsRaw`, `S7-3`/`C3d-1`/`C3d-6`):**
extends `KernelPrimIxCKContractsN` with `RepSignedNatRaw`-input contracts for all 10
`KernelPrim::int_*` chips (matching `BTVR` on lowered 2-field `SignedNat` structs with zero
unproved input-normalization preconditions) and depth-bounded `bytestream_len` + `klimbs_of_field`
soundness (`C3d-5`). -/
structure KernelPrimIxCKContractsRaw (world : World F) : Prop
    extends KernelPrimIxCKContractsN world where
  primIntNeg_raw : ∀ a va h r h', RepSignedNatRaw h a va →
    EvalFn world "KernelPrim::int_neg" [va] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntNeg a) r
  primIntNatAbs_raw : ∀ a va h r h', RepSignedNatRaw h a va →
    EvalFn world "KernelPrim::int_nat_abs" [va] h r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (Ix.Kernel.primIntNatAbs a) r
  primIntAdd_raw : ∀ a b va vb h r h', RepSignedNatRaw h a va → RepSignedNatRaw h b vb →
    EvalFn world "KernelPrim::int_add" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntAdd a b) r
  primIntSub_raw : ∀ a b va vb h r h', RepSignedNatRaw h a va → RepSignedNatRaw h b vb →
    EvalFn world "KernelPrim::int_sub" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntSub a b) r
  primIntMul_raw : ∀ a b va vb h r h', RepSignedNatRaw h a va → RepSignedNatRaw h b vb →
    EvalFn world "KernelPrim::int_mul" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntMul a b) r
  primIntEdiv_raw : ∀ a b va vb h r h', RepSignedNatRaw h a va → RepSignedNatRaw h b vb →
    EvalFn world "KernelPrim::int_ediv" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntEdiv a b) r
  primIntEmod_raw : ∀ a b va vb h r h', RepSignedNatRaw h a va → RepSignedNatRaw h b vb →
    EvalFn world "KernelPrim::int_emod" [va, vb] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntEmod a b) r
  primIntBdiv_raw : ∀ a m va pm h r h', RepSignedNatRaw h a va → RepLimbs h m pm →
    EvalFn world "KernelPrim::int_bdiv" [va, pm] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntBdiv a m) r
  primIntBmod_raw : ∀ a m va pm h r h', RepSignedNatRaw h a va → RepLimbs h m pm →
    EvalFn world "KernelPrim::int_bmod" [va, pm] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntBmod a m) r
  primIntPow_raw : ∀ a e va pe h r h', RepSignedNatRaw h a va → RepLimbs h e pe →
    EvalFn world "KernelPrim::int_pow" [va, pe] h r h' →
    Heap.Extends h h' ∧ RepSignedNat h' (Ix.Kernel.primIntPow a e) r
  primBytesLen_klimbs_N : ∀ d sa pa h vLen h1 r h',
    d < natLimit → ByteStreamRel h sa pa →
    EvalFnN world d "KernelPrim::bytestream_len" [pa] h vLen h1 →
    EvalFn world "KernelPrim::klimbs_of_field" [vLen] h1 r h' →
    Heap.Extends h h' ∧ RepLimbsC h' (Ix.Kernel.primBytesLen sa) r ∧ sa.length ≤ d

theorem KernelPrimIxCKContractsRaw.ofWorld (fc : FieldCompatible F) {world : World F}
    (w : KernelPrimWorld world) : KernelPrimIxCKContractsRaw world where
  toKernelPrimIxCKContractsN := KernelPrimIxCKContractsN.ofWorld fc w
  primIntNeg_raw := fun a va h r h' ha ev => by
    obtain ⟨ext, hr⟩ := eval_int_neg_raw w ha ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntNeg_toInt]; exact hr⟩
  primIntNatAbs_raw := fun a va h r h' ha ev => by
    rw [Ix.Kernel.primIntNatAbs_eq]
    exact eval_int_nat_abs_raw w ha ev
  primIntAdd_raw := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := eval_int_add_raw fc w ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntAdd_toInt]; exact hr⟩
  primIntSub_raw := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := eval_int_sub_raw fc w ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntSub_toInt]; exact hr⟩
  primIntMul_raw := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := eval_int_mul_raw fc w ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntMul_toInt]; exact hr⟩
  primIntEdiv_raw := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := eval_int_ediv_raw fc w ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntEdiv_toInt]; exact hr⟩
  primIntEmod_raw := fun a b va vb h r h' ha hb ev => by
    obtain ⟨ext, hr⟩ := eval_int_emod_raw fc w ha hb ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntEmod_toInt]; exact hr⟩
  primIntBdiv_raw := fun a m va pm h r h' ha hm ev => by
    obtain ⟨ext, hr⟩ := eval_int_bdiv_raw fc w ha hm ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntBdiv_toInt]; exact hr⟩
  primIntBmod_raw := fun a m va pm h r h' ha hm ev => by
    obtain ⟨ext, hr⟩ := eval_int_bmod_raw fc w ha hm ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntBmod_toInt]; exact hr⟩
  primIntPow_raw := fun a e va pe h r h' ha he ev => by
    obtain ⟨ext, hr⟩ := eval_int_pow_raw fc w ha he ev
    exact ⟨ext, by rw [RepSignedNat, Ix.Kernel.primIntPow_toInt]; exact hr⟩
  primBytesLen_klimbs_N := fun d sa pa h vLen h1 r h' hdLt hsa evLen evKof => by
    obtain ⟨rfl, rfl, hlen⟩ := eval_bytestream_len_N_bound w d hsa evLen
    have hlt : sa.length < natLimit := lt_of_le_of_lt hlen hdLt
    obtain ⟨ext, hrc⟩ :=
      (KernelPrimContracts.ofWorld fc w).klimbs_of_field_nat fc hlt evKof
    rw [Ix.Kernel.primBytesLen_list]
    exact ⟨ext, hrc, hlen⟩

theorem KernelPrimIxCKContractsRaw.ofCheck (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkKernelPrimWorld s = true) : KernelPrimIxCKContractsRaw s.world :=
  KernelPrimIxCKContractsRaw.ofWorld fc (kernelPrimWorld_of_check fc h)

end BundledContracts

/-! ## Section 6: Elaboration Smoke Check & Kernel-Checked Axiom Fences -/

/-- Smoke-test helper assembling `UInt8` (templates) + `UInt32` + `UInt64` + `Lists` + `Bytes`
+ `KernelPrim` + a field-typed entry shim and verifying `Aiur.Modules.prepare` succeeds and matches
both `checkKernelPrimBaseFns` and all 62 functions in `checkKernelPrimFunctions`. -/
def smokeCheckKernelPrimElab : String :=
  let smokeEntryMod : Aiur.Modules.Program Nat :=
    { modules := [{
        name := "KernelPrimSmoke"
        body := .definitions { program := {
          functions := [{
            name := "roundtrip"
            params := [("x", .field)]
            result := .field
            isInline := false
            body := callE "KernelPrim::klimbs_to_field" [callE "KernelPrim::klimbs_of_field" [vE "x"]]
          }]
        }}
      }] }
  let prog : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F :=
    (((((Aiur.Library.U8.templates.append Aiur.Library.U32.declarations).append
        Aiur.Library.U64.declarations).append
        Aiur.Library.List.declarations).append
        Aiur.Library.Bytes.declarations).append kernelPrimModule).append smokeEntryMod |>.toField _
  match Aiur.Modules.prepare prog ["KernelPrimSmoke::roundtrip"] with
  | .error e => s!"prepare_error: {e}"
  | .ok prep =>
    let s := prep.environment.source
    if !checkU64Functions s then "fail: checkU64Functions"
    else if !checkFnBody s "UInt64::from_fields" ["raw"] u64FromFieldsBody then "fail: UInt64::from_fields"
    else if !checkFnBody s "UInt64::add" ["a", "b"] u64AddBody then "fail: UInt64::add"
    else if !checkFnBody s "UInt64::eq" ["a", "b"] u64EqBody then "fail: UInt64::eq"
    else if !checkFnBody s "UInt32::from_bytes" ["bytes"] TypedWorld.u32FromBytesBody then "fail: UInt32::from_bytes"
    else if !checkFnBody s "UInt32::to_bytes" ["word"] TypedWorld.u32ToBytesBody then "fail: UInt32::to_bytes"
    else if !checkFnBody s "UInt32::compact" ["word"] TypedWorld.u32CompactBody then "fail: UInt32::compact"
    else if !checkFnBody s "UInt32::from_fields" ["raw"] TypedWorld.u32FromFieldsBody then "fail: UInt32::from_fields"
    else if !checkFnBody s "UInt32::from_field" ["value"] TypedWorld.u32FromFieldBody then "fail: UInt32::from_field"
    else if !checkFnBody s "UInt32::less_than_fields" ["a", "b"] u32LessThanFieldsBody then "fail: UInt32::less_than_fields"
    else
      match (expectedKernelPrimFns (F := Aiur.Library.U32.Goldilocks.F)).find? fun entry =>
          !(decide (entry.1.toList.head? ≠ some '$') && checkFnBody s entry.1 entry.2.1 entry.2.2) with
      | some bad => s!"fail: kp fn {bad.1}"
      | none =>
        if checkKernelPrimBaseFns s && checkKernelPrimFunctions s then "ok"
        else "fail: aggregate check"


/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimContracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimContracts.ofCheck

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimContracts.ofCheckGoldilocks

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimContracts.ofCheckBN254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimContracts.ofCheckBN254

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimContracts.ofCheckBLS12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimContracts.ofCheckBLS12381

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.evalExprN_natToKlimbsExpr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExprN_natToKlimbsExpr_sound

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimIxCKContracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimIxCKContracts.ofCheck

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimIxCKContracts.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimIxCKContracts.ofCheckGoldilocks

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimIxCKContractsN.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimIxCKContractsN.ofCheck

/-- info: 'IxCC.AiurBackend.KernelPrimSpec.KernelPrimIxCKContractsN.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelPrimIxCKContractsN.ofCheckGoldilocks

end IxCC.AiurBackend.KernelPrimSpec
