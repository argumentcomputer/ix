import IxCCAiur.KernelPrimBaseWorld
import Batteries.Tactic.OpenPrivate

/-! # KernelPrim String / UTF-8 Chip Proofs (`IxCCAiur.KernelPrimStringProof`) -/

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

open private evalFn_to_evalFnN evalFnN_to_evalFn from IxCCAiur.KernelPrimCore
open private kpEvalFnN_inv from IxCCAiur.KernelPrimBaseWorld

section ChipProofs

variable {F : Type} [Field F] [DecidableEq F] {world : World F}

/-! ### 4.7 `String` / `Bytes::Stream` & UTF-8 Chip Contracts -/

/-- Depth-indexed soundness of `KernelPrim::bytestream_eq`, additionally certifying that the
matching prefix length `bytesCommonPrefixLen sa sb` is bounded by the `EvalFnN` depth `d`. -/
theorem eval_bytestream_eq_N_bound (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {sa sb : List UInt8} {pa pb r : SourceValue F} {h h' : Heap F},
      ByteStreamRel h sa pa → ByteStreamRel h sb pb →
      EvalFnN world d "KernelPrim::bytestream_eq" [pa, pb] h r h' →
      r = .field (if sa = sb then 1 else 0) ∧ h' = h ∧ bytesCommonPrefixLen sa sb ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro sa sb pa pb r h h' hsa hsb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hsa body with
      ⟨rfl, evANil⟩ | ⟨ba, ra, vba, vra, rfl, hvba, hvra, evACons⟩
    · rcases evalExprN_match_list_nil_wild_var_inv (by simp) hsb evANil with
        ⟨rfl, ev1⟩ | ⟨hne, ev0⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
        exact ⟨by simp, rfl, Nat.zero_le _⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
        exact ⟨by simp [hne.symm], rfl, Nat.zero_le _⟩
    · rcases evalExprN_match_list_var_inv (by simp) hsb evACons with
        ⟨rfl, ev0⟩ | ⟨bb, rb, vbb, vrb, rfl, hvbb, hvrb, evBCons⟩
      · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
        exact ⟨by simp, rfl, Nat.zero_le _⟩
      · obtain ⟨vscr, _, evScr, hcase⟩ := evalExprN_match_lit_wild_inv evBCons
        obtain ⟨vl, vr, _, evl, evr, opSub⟩ := evalExprN_binary_inv evScr
        obtain ⟨_, vba', _, _, evba', calA⟩ := evalExprN_call1_inv evl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evba'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calA)
        obtain ⟨_, vbb', _, _, evbb', calB⟩ := evalExprN_call1_inv evr
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbb'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calB)
        have hvba' : vl = .field (ba.toNat : F) := hvba
        have hvbb' : vr = .field (bb.toNat : F) := hvbb
        subst hvba' hvbb'
        obtain rfl := binop_sub opSub
        rcases hcase with ⟨h0, evRec⟩ | ⟨hne, evZero⟩
        · have heqB : ba = bb := UInt8.toNat_inj.mp <| fc.natCast_inj
            (by have := ba.toNat_lt; omega) (by have := bb.toNat_lt; omega)
            (sub_eq_zero.mp (Value.field.inj h0))
          subst heqB
          obtain ⟨d', vra', vrb', _, _, hlt, evra', evrb', calRec⟩ := evalExprN_call2_inv evRec
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evra'
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrb'
          obtain ⟨hr, rfl, hpref⟩ := ih d' hlt hvra hvrb calRec
          exact ⟨by simp [hr], rfl, by simp [bytesCommonPrefixLen]; omega⟩
        · have hneB : ba ≠ bb := fun h => hne (by subst h; simp)
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
          exact ⟨by simp [hneB], rfl, by simp [bytesCommonPrefixLen, hneB]⟩

theorem eval_bytestream_eq (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {sa sb : List UInt8} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : ByteStreamRel h sa pa) (hb : ByteStreamRel h sb pb)
    (ev : EvalFn world "KernelPrim::bytestream_eq" [pa, pb] h r h') :
    r = .field (if sa = sb then 1 else 0) ∧ h' = h := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  have ⟨hr, hh, _⟩ := eval_bytestream_eq_N_bound fc w d ha hb evN
  exact ⟨hr, hh⟩

/-- Depth-indexed soundness of `KernelPrim::bytestream_concat`, additionally certifying
`sa.length ≤ d`. -/
theorem eval_bytestream_concat_N_bound (w : KernelPrimWorld world) :
    ∀ (d : Nat) {sa sb : List UInt8} {pa pb r : SourceValue F} {h h' : Heap F},
      ByteStreamRel h sa pa → ByteStreamRel h sb pb →
      EvalFnN world d "KernelPrim::bytestream_concat" [pa, pb] h r h' →
      Heap.Extends h h' ∧ ByteStreamRel h' (sa ++ sb) r ∧ sa.length ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro sa sb pa pb r h h' hsa hsb evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hsa body with
      ⟨rfl, evNil⟩ | ⟨hd, tl, vhd, vtl, rfl, hvhd, hvtl, evCons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evNil
      exact ⟨Heap.Extends.refl _, hsb, Nat.zero_le _⟩
    · obtain ⟨v1, v2, _, _, ev1, ev2, rfl, rfl⟩ :=
        evalExprN_store_listCons_inv ty_subst_nil_field evCons
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev1
      obtain ⟨d', vtl', vb', _, _, hlt, evtl', evb', calRec⟩ := evalExprN_call2_inv ev2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
      obtain ⟨ext1, hrec, hlen⟩ := ih d' hlt hvtl hsb calRec
      have hvhd' : vhd = bv hd := hvhd
      subst hvhd'
      exact ⟨ext1.trans (Heap.Extends.snoc _ _), WitnessIO.ByteStreamRel.allocCons hrec,
        by simp only [List.length_cons]; omega⟩

theorem eval_bytestream_concat (w : KernelPrimWorld world)
    {sa sb : List UInt8} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : ByteStreamRel h sa pa) (hb : ByteStreamRel h sb pb)
    (ev : EvalFn world "KernelPrim::bytestream_concat" [pa, pb] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' (sa ++ sb) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  have ⟨hext, hrel, _⟩ := eval_bytestream_concat_N_bound w d ha hb evN
  exact ⟨hext, hrel⟩

/-- Depth-indexed soundness of `KernelPrim::bytestream_len`, additionally certifying
`sa.length ≤ d`. -/
theorem eval_bytestream_len_N_bound (w : KernelPrimWorld world) :
    ∀ (d : Nat) {sa : List UInt8} {pa r : SourceValue F} {h h' : Heap F},
      ByteStreamRel h sa pa →
      EvalFnN world d "KernelPrim::bytestream_len" [pa] h r h' →
      r = .field (sa.length : F) ∧ h' = h ∧ sa.length ≤ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro sa pa r h h' hsa evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hsa body with
      ⟨rfl, evNil⟩ | ⟨_, tl, _, vtl, rfl, _, hvtl, evCons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evNil
      exact ⟨by simp, rfl, Nat.zero_le _⟩
    · obtain ⟨vl, v1, _, evl, ev1, opAdd⟩ := evalExprN_binary_inv evCons
      obtain ⟨d', vtl', _, hlt, evtl', calRec⟩ := evalExprN_call1_inv evl
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl'
      obtain ⟨rfl, rfl, hlen⟩ := ih d' hlt hvtl calRec
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
      obtain rfl := binop_add opAdd
      exact ⟨by simp [Nat.cast_add], rfl, by simp only [List.length_cons]; omega⟩

theorem eval_bytestream_len (w : KernelPrimWorld world)
    {sa : List UInt8} {pa r : SourceValue F} {h h' : Heap F}
    (ha : ByteStreamRel h sa pa)
    (ev : EvalFn world "KernelPrim::bytestream_len" [pa] h r h') :
    r = .field (sa.length : F) ∧ h' = h := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  have ⟨hr, hh, _⟩ := eval_bytestream_len_N_bound w d ha evN
  exact ⟨hr, hh⟩

private theorem u32_ltf_nat (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {a b : Nat} (ha : a < U32.base) (hb : b < U32.base) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::less_than_fields" [.field (a : F), .field (b : F)] h r h') :
    r = .field (if a < b then 1 else 0) ∧ h' = h := by
  obtain ⟨a', b', ha', hb', heqa, heqb, hr, rfl⟩ := w.base.u32_less_than_fields _ _ _ _ _ ev
  have ha_eq : a = a' := fc.natCast_inj (lt_trans ha (by unfold U32.base; omega))
    (lt_trans ha' (by unfold U32.base; omega)) (Value.field.inj heqa)
  have hb_eq : b = b' := fc.natCast_inj (lt_trans hb (by unfold U32.base; omega))
    (lt_trans hb' (by unfold U32.base; omega)) (Value.field.inj heqb)
  subst ha_eq hb_eq
  exact ⟨hr, rfl⟩

theorem eval_utf8_cont (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {b : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "KernelPrim::utf8_cont" [bv b] h r h') :
    128 ≤ b.toNat ∧ b.toNat < 192 ∧ r = .field ((b.toNat - 128 : Nat) : F) ∧ h' = h := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vbf, _, evBf, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vb', _, _, evb', calTF⟩ := evalExprN_call1_inv evBf
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb'
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF)
  obtain ⟨_, evLt1, k2⟩ := evalExprN_match_lit_only_inv k1
  obtain ⟨_, vbf1, v128, _, _, _, evbf1, ev128, calLt1⟩ := evalExprN_call2_inv evLt1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbf1
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128
  obtain ⟨h1, rfl⟩ := u32_ltf_nat fc w (lt_trans b.toNat_lt (by unfold U32.base; omega))
    (by unfold U32.base; omega) (evalFnN_to_evalFn calLt1)
  have hge128 : 128 ≤ b.toNat := by
    by_contra hlt; rw [ite_eq_left (by omega)] at h1; exact zero_ne_one (Value.field.inj h1)
  obtain ⟨_, evLt2, k3⟩ := evalExprN_match_lit_only_inv k2
  obtain ⟨_, vbf2, v192, _, _, _, evbf2, ev192, calLt2⟩ := evalExprN_call2_inv evLt2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbf2
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev192
  obtain ⟨h2, rfl⟩ := u32_ltf_nat fc w (lt_trans b.toNat_lt (by unfold U32.base; omega))
    (by unfold U32.base; omega) (evalFnN_to_evalFn calLt2)
  have hlt192 : b.toNat < 192 := by
    by_contra hge; rw [ite_eq_right (by omega)] at h2; exact one_ne_zero (Value.field.inj h2)
  obtain ⟨vl, vr, _, evl, evr, opSub⟩ := evalExprN_binary_inv k3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evl
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evr
  obtain rfl := binop_sub opSub
  exact ⟨hge128, hlt192, by rw [Nat.cast_sub hge128], rfl⟩

theorem eval_utf8_decode_one (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {b0 : UInt8} {bs : List UInt8} {prest r : SourceValue F} {h h' : Heap F}
    (hrest : ByteStreamRel h bs prest)
    (ev : EvalFn world "KernelPrim::utf8_decode_one" [bv b0, prest] h r h') :
    h' = h ∧ ∃ (ch : Char) (rem : List UInt8) (prem : SourceValue F),
      r = .tuple [.field (ch.toNat : F), prem] ∧
      ByteStreamRel h rem prem ∧
      b0 :: bs = String.utf8EncodeChar ch ++ rem := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨vbf0, _, evBf0, k1⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, vb0', _, _, evb0', calTF⟩ := evalExprN_call1_inv evBf0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
  obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF)
  have hb0_u32 : b0.toNat < U32.base := lt_trans b0.toNat_lt (by unfold U32.base; omega)
  obtain ⟨vscr1, _, evLt128, hcase1⟩ := evalExprN_match_lit_wild_inv k1
  obtain ⟨_, v1, v128, _, _, _, ev1, ev128, cal128⟩ := evalExprN_call2_inv evLt128
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev1
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128
  obtain ⟨h128, rfl⟩ := u32_ltf_nat fc w hb0_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal128)
  rcases hcase1 with ⟨hv1, evAsc⟩ | ⟨hvne1, k2⟩
  · have hlt128 : b0.toNat < 128 := by
      by_contra hge; rw [ite_eq_right (by omega)] at h128; exact one_ne_zero (Value.field.inj (hv1.symm.trans h128))
    obtain ⟨vc, vr, _, evc, evr, rfl⟩ := evalExprN_tuple2_inv evAsc
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evc
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr
    obtain ⟨ch, hch, henc⟩ := encode_one hlt128
    exact ⟨rfl, ch, bs, prest, by rw [hch], hrest, by simp [henc]⟩
  · obtain ⟨_, evLt194, k3⟩ := evalExprN_match_lit_only_inv k2
    obtain ⟨_, v2, v194, _, _, _, ev2, ev194, cal194⟩ := evalExprN_call2_inv evLt194
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev2
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev194
    obtain ⟨h194, rfl⟩ := u32_ltf_nat fc w hb0_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal194)
    have hge194 : 194 ≤ b0.toNat := by
      by_contra hlt; rw [ite_eq_left (by omega)] at h194; exact zero_ne_one (Value.field.inj h194)
    obtain ⟨vscr2, _, evLt224, hcase2⟩ := evalExprN_match_lit_wild_inv k3
    obtain ⟨_, v3, v224, _, _, _, ev3, ev224, cal224⟩ := evalExprN_call2_inv evLt224
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev3
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev224
    obtain ⟨h224, rfl⟩ := u32_ltf_nat fc w hb0_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal224)
    rcases hcase2 with ⟨hv2, evTwo⟩ | ⟨hvne2, k4⟩
    · have hlt224 : b0.toNat < 224 := by
        by_contra hge; rw [ite_eq_right (by omega)] at h224; exact one_ne_zero (Value.field.inj (hv2.symm.trans h224))
      obtain ⟨b1, r1, vb1, vr1, rfl, hvb1, hvr1, ev2b⟩ :=
        evalExprN_match_list_cons_only_var_inv (by simp) hrest evTwo
      have hvb1' : vb1 = bv b1 := hvb1; subst hvb1'
      obtain ⟨vcp, _, evCp, evOut⟩ := evalExprN_let_bind_inv ev2b
      obtain ⟨vhi, vlo, _, evHi, evLo, opAdd⟩ := evalExprN_binary_inv evCp
      obtain ⟨vsub, v64, _, evSub, ev64, opMul⟩ := evalExprN_binary_inv evHi
      obtain ⟨vbf', v192, _, evbf', ev192, opSub⟩ := evalExprN_binary_inv evSub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbf'
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev192
      obtain rfl := binop_sub opSub
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64
      obtain rfl := binop_mul opMul
      obtain ⟨_, vb1', _, _, evb1', calC1⟩ := evalExprN_call1_inv evLo
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
      obtain ⟨hb1lo, hb1hi, rfl, rfl⟩ := eval_utf8_cont fc w (evalFnN_to_evalFn calC1)
      obtain rfl := binop_add opAdd
      obtain ⟨vc, vr, _, evc, evr, rfl⟩ := evalExprN_tuple2_inv evOut
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evc
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evr
      obtain ⟨ch, hch, henc⟩ := encode_two hge194 hlt224 hb1lo hb1hi
      refine ⟨rfl, ch, r1, vr1, ?_, hvr1, by simp [henc]⟩
      rw [hch]; congr 2
      rw [← Nat.cast_sub (show 192 ≤ b0.toNat by omega), ← Nat.cast_mul, ← Nat.cast_add]
    · have hge224 : 224 ≤ b0.toNat := by
        by_contra hlt; rw [ite_eq_left (by omega)] at h224; exact hvne2 h224
      obtain ⟨vscr3, _, evLt240, hcase3⟩ := evalExprN_match_lit_wild_inv k4
      obtain ⟨_, v4, v240, _, _, _, ev4, ev240, cal240⟩ := evalExprN_call2_inv evLt240
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) ev4
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev240
      obtain ⟨h240, rfl⟩ := u32_ltf_nat fc w hb0_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal240)
      rcases hcase3 with ⟨hv3, evThree⟩ | ⟨hvne3, evFour⟩
      · have hlt240 : b0.toNat < 240 := by
          by_contra hge; rw [ite_eq_right (by omega)] at h240; exact one_ne_zero (Value.field.inj (hv3.symm.trans h240))
        obtain ⟨b1, r1, vb1, vr1, rfl, hvb1, hvr1, ev3a⟩ :=
          evalExprN_match_list_cons_only_var_inv (by simp) hrest evThree
        obtain ⟨b2, r2, vb2, vr2, rfl, hvb2, hvr2, ev3b⟩ :=
          evalExprN_match_list_cons_only_var_inv (by simp) hvr1 ev3a
        have hvb1' : vb1 = bv b1 := hvb1; have hvb2' : vb2 = bv b2 := hvb2; subst hvb1' hvb2'
        obtain ⟨vcp, _, evCp, k3c⟩ := evalExprN_let_bind_inv ev3b
        obtain ⟨v12, vc2, _, ev12, evc2, opA2⟩ := evalExprN_binary_inv evCp
        obtain ⟨vt0, vt1, _, evt0, evt1, opA1⟩ := evalExprN_binary_inv ev12
        obtain ⟨vs0, v4096, _, evs0, ev4096, opM0⟩ := evalExprN_binary_inv evt0
        obtain ⟨vbf', v224', _, evbf', ev224', opS0⟩ := evalExprN_binary_inv evs0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbf'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev224'
        obtain rfl := binop_sub opS0
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev4096
        obtain rfl := binop_mul opM0
        obtain ⟨vc1, v64, _, evc1, ev64, opM1⟩ := evalExprN_binary_inv evt1
        obtain ⟨_, vb1', _, _, evb1', calC1⟩ := evalExprN_call1_inv evc1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
        obtain ⟨hb1lo, hb1hi, rfl, rfl⟩ := eval_utf8_cont fc w (evalFnN_to_evalFn calC1)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64
        obtain rfl := binop_mul opM1
        obtain rfl := binop_add opA1
        obtain ⟨_, vb2', _, _, evb2', calC2⟩ := evalExprN_call1_inv evc2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb2'
        obtain ⟨hb2lo, hb2hi, rfl, rfl⟩ := eval_utf8_cont fc w (evalFnN_to_evalFn calC2)
        obtain rfl := binop_add opA2
        set cp3 : Nat := (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128)
        have hcp3_cast : (((b0.toNat : F) - ((224 : Nat) : F)) * ((4096 : Nat) : F) +
            ((b1.toNat - 128 : Nat) : F) * ((64 : Nat) : F)) +
            ((b2.toNat - 128 : Nat) : F) = (cp3 : F) := by
          rw [← Nat.cast_sub hge224, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
        have hcp3_u32 : cp3 < U32.base := by unfold U32.base; omega
        rw [hcp3_cast] at k3c
        obtain ⟨_, evLt2048, k3d⟩ := evalExprN_match_lit_only_inv k3c
        obtain ⟨_, vcp1, v2048, _, _, _, evcp1, ev2048, cal2048⟩ := evalExprN_call2_inv evLt2048
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evcp1
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2048
        obtain ⟨h2048, rfl⟩ := u32_ltf_nat fc w hcp3_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal2048)
        have hge2048 : 2048 ≤ cp3 := by
          by_contra hlt; rw [ite_eq_left (by omega)] at h2048; exact zero_ne_one (Value.field.inj h2048)
        obtain ⟨vscrS, hmS, evLt55, hcaseS⟩ := evalExprN_match_lit_lit_inv k3d
        obtain ⟨_, vcp2, v55, _, _, _, evcp2, ev55, cal55⟩ := evalExprN_call2_inv evLt55
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evcp2
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev55
        obtain ⟨h55, rfl⟩ := u32_ltf_nat fc w hcp3_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal55)
        have hsur : (cp3 < 55296 ∨ 57344 ≤ cp3) ∧ r = .tuple [.field (cp3 : F), vr2] ∧ h' = hmS := by
          rcases hcaseS with ⟨hvS1, evOut1⟩ | ⟨hvS0, _, evS2⟩
          · have hlt55 : cp3 < 55296 := by
              by_contra hge; rw [ite_eq_right (by omega)] at h55; exact one_ne_zero (Value.field.inj (hvS1.symm.trans h55))
            obtain ⟨vc, vr, _, evc, evr, rfl⟩ := evalExprN_tuple2_inv evOut1
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evc
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evr
            exact ⟨.inl hlt55, rfl, rfl⟩
          · obtain ⟨_, evLt57, evOut2⟩ := evalExprN_match_lit_only_inv evS2
            obtain ⟨_, vcp3, v57, _, _, _, evcp3, ev57, cal57⟩ := evalExprN_call2_inv evLt57
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evcp3
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev57
            obtain ⟨h57, rfl⟩ := u32_ltf_nat fc w hcp3_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal57)
            have hge57 : 57344 ≤ cp3 := by
              by_contra hlt; rw [ite_eq_left (by omega)] at h57; exact zero_ne_one (Value.field.inj h57)
            obtain ⟨vc, vr, _, evc, evr, rfl⟩ := evalExprN_tuple2_inv evOut2
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evc
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evr
            exact ⟨.inr hge57, rfl, rfl⟩
        obtain ⟨hsurC, rfl, rfl⟩ := hsur
        obtain ⟨ch, hch, henc⟩ := encode_three hge224 hlt240 hb1lo hb1hi hb2lo hb2hi hge2048 hsurC
        exact ⟨rfl, ch, r2, vr2, by rw [hch], hvr2, by simp [henc]⟩
      · have hge240 : 240 ≤ b0.toNat := by
          by_contra hlt; rw [ite_eq_left (by omega)] at h240; exact hvne3 h240
        obtain ⟨b1, r1, vb1, vr1, rfl, hvb1, hvr1, ev4a⟩ :=
          evalExprN_match_list_cons_only_var_inv (by simp) hrest evFour
        obtain ⟨b2, r2, vb2, vr2, rfl, hvb2, hvr2, ev4b⟩ :=
          evalExprN_match_list_cons_only_var_inv (by simp) hvr1 ev4a
        obtain ⟨b3, r3, vb3, vr3, rfl, hvb3, hvr3, ev4c⟩ :=
          evalExprN_match_list_cons_only_var_inv (by simp) hvr2 ev4b
        have hvb1' : vb1 = bv b1 := hvb1; have hvb2' : vb2 = bv b2 := hvb2; have hvb3' : vb3 = bv b3 := hvb3
        subst hvb1' hvb2' hvb3'
        obtain ⟨vcp, _, evCp, k4d⟩ := evalExprN_let_bind_inv ev4c
        obtain ⟨v012, vc3, _, ev012, evc3, opA3⟩ := evalExprN_binary_inv evCp
        obtain ⟨v01, vt2, _, ev01, evt2, opA2⟩ := evalExprN_binary_inv ev012
        obtain ⟨vt0, vt1, _, evt0, evt1, opA1⟩ := evalExprN_binary_inv ev01
        obtain ⟨vs0, v262, _, evs0, ev262, opM0⟩ := evalExprN_binary_inv evt0
        obtain ⟨vbf', v240', _, evbf', ev240', opS0⟩ := evalExprN_binary_inv evs0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evbf'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev240'
        obtain rfl := binop_sub opS0
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev262
        obtain rfl := binop_mul opM0
        obtain ⟨vc1, v4096, _, evc1, ev4096, opM1⟩ := evalExprN_binary_inv evt1
        obtain ⟨_, vb1', _, _, evb1', calC1⟩ := evalExprN_call1_inv evc1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb1'
        obtain ⟨hb1lo, hb1hi, rfl, rfl⟩ := eval_utf8_cont fc w (evalFnN_to_evalFn calC1)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev4096
        obtain rfl := binop_mul opM1
        obtain rfl := binop_add opA1
        obtain ⟨vc2, v64, _, evc2, ev64, opM2⟩ := evalExprN_binary_inv evt2
        obtain ⟨_, vb2', _, _, evb2', calC2⟩ := evalExprN_call1_inv evc2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb2'
        obtain ⟨hb2lo, hb2hi, rfl, rfl⟩ := eval_utf8_cont fc w (evalFnN_to_evalFn calC2)
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64
        obtain rfl := binop_mul opM2
        obtain rfl := binop_add opA2
        obtain ⟨_, vb3', _, _, evb3', calC3⟩ := evalExprN_call1_inv evc3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb3'
        obtain ⟨hb3lo, hb3hi, rfl, rfl⟩ := eval_utf8_cont fc w (evalFnN_to_evalFn calC3)
        obtain rfl := binop_add opA3
        set cp4 : Nat := (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 +
            (b2.toNat - 128) * 64 + (b3.toNat - 128)
        have hcp4_cast : ((((b0.toNat : F) - ((240 : Nat) : F)) * ((262144 : Nat) : F) +
            ((b1.toNat - 128 : Nat) : F) * ((4096 : Nat) : F)) +
            ((b2.toNat - 128 : Nat) : F) * ((64 : Nat) : F)) +
            ((b3.toNat - 128 : Nat) : F) = (cp4 : F) := by
          rw [← Nat.cast_sub hge240, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
            ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
        have hcp4_u32 : cp4 < U32.base := by have := b0.toNat_lt; unfold U32.base; omega
        rw [hcp4_cast] at k4d
        obtain ⟨_, evLt65, k4e⟩ := evalExprN_match_lit_only_inv k4d
        obtain ⟨_, vcp1, v65, _, _, _, evcp1, ev65, cal65⟩ := evalExprN_call2_inv evLt65
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evcp1
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
        obtain ⟨h65, rfl⟩ := u32_ltf_nat fc w hcp4_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal65)
        have hge65 : 65536 ≤ cp4 := by
          by_contra hlt; rw [ite_eq_left (by omega)] at h65; exact zero_ne_one (Value.field.inj h65)
        obtain ⟨_, evLtMax, evOut4⟩ := evalExprN_match_lit_only_inv k4e
        obtain ⟨_, vcp2, vmax, _, _, _, evcp2, evmax, calMax⟩ := evalExprN_call2_inv evLtMax
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evcp2
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evmax
        obtain ⟨hmax, rfl⟩ := u32_ltf_nat fc w hcp4_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn calMax)
        have hltMax : cp4 < 1114112 := by
          by_contra hge; rw [ite_eq_right (by omega)] at hmax; exact one_ne_zero (Value.field.inj hmax)
        obtain ⟨vc, vr, _, evc, evr, rfl⟩ := evalExprN_tuple2_inv evOut4
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evc
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evr
        obtain ⟨ch, hch, henc⟩ := encode_four hge240 hb1lo hb1hi hb2lo hb2hi hb3lo hb3hi hge65 hltMax
        exact ⟨rfl, ch, r3, vr3, by rw [hch], hvr3, by simp [henc]⟩

private theorem eval_utf8_validate_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {bs : List UInt8} {p r : SourceValue F} {h h' : Heap F},
      ByteStreamRel h bs p →
      EvalFnN world d "KernelPrim::utf8_validate" [p] h r h' →
      r = .tuple [] ∧ h' = h ∧ ValidUtf8Bytes bs := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro bs p r h h' hbs evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hbs body with
      ⟨rfl, evNil⟩ | ⟨b0, rest, vb0, vrest, rfl, hvb0, hvrest, evCons⟩
    · cases evNil with
      | tuple hargs => cases hargs; exact ⟨rfl, rfl, [], rfl⟩
    · have hvb0' : vb0 = bv b0 := hvb0; subst hvb0'
      obtain ⟨_, vrem, _, evDec, k1⟩ := evalExprN_let_tuple2_wild_left_inv evCons
      obtain ⟨_, vb0', vr', _, _, _, evb0', evr', calDec⟩ := evalExprN_call2_inv evDec
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
      obtain ⟨rfl, ch, rem, prem, hpair, hrem, henc⟩ :=
        eval_utf8_decode_one fc w hvrest (evalFnN_to_evalFn calDec)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
      obtain ⟨_, rfl⟩ := hpair
      obtain ⟨d', vrem', _, hlt, evrem', calRec⟩ := evalExprN_call1_inv k1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrem'
      obtain ⟨rfl, rfl, cs, hcs⟩ := ih d' hlt hrem calRec
      exact ⟨rfl, rfl, ch :: cs, by simp [List.flatMap_cons, hcs, henc]⟩

theorem eval_utf8_validate (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {bs : List UInt8} {p r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs p)
    (ev : EvalFn world "KernelPrim::utf8_validate" [p] h r h') :
    r = .tuple [] ∧ h' = h ∧ ValidUtf8Bytes bs := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  exact eval_utf8_validate_N fc w d hbs evN

private theorem u32_from_field_to_bytes_exact (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
    {n : Nat} (hn : n < U32.base) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr world [] locals
      (.call "UInt32::to_bytes" (some []) [.call "UInt32::from_field" (some []) [e]]) h r h')
    (hdet : ∀ v h1, EvalExpr world [] locals e h v h1 → v = .field (n : F) ∧ h1 = h) :
    r = .tuple [.field ((n % 256 : Nat) : F), .field (((n / 256) % 256 : Nat) : F),
                .field (((n / 65536) % 256 : Nat) : F), .field (((n / 16777216) % 256 : Nat) : F)] ∧
      h' = h := by
  obtain ⟨vw, _, evFF, calTB⟩ := evalExpr_call1_inv ev
  obtain ⟨ve, _, eve, calFF⟩ := evalExpr_call1_inv evFF
  obtain ⟨rfl, rfl⟩ := hdet _ _ eve
  obtain ⟨m, hm, heqm, hwm, rfl⟩ := w.base.u32_from_field _ _ _ _ calFF
  have hnm : n = m := fc.natCast_inj (lt_trans hn (by unfold U32.base; omega))
    (lt_trans hm (by unfold U32.base; omega)) (Value.field.inj heqm)
  subst hnm
  obtain ⟨rfl, rfl⟩ := w.base.u32_to_bytes n vw _ _ _ hwm calTB
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, hpack, rfl⟩ := hwm
  refine ⟨?_, rfl⟩
  rw [hpack]; unfold U32.pack
  have hb0 : (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) % 256 = b0 := by omega
  have hb1 : (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) / 256 % 256 = b1 := by omega
  have hb2 : (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) / 65536 % 256 = b2 := by omega
  have hb3 : (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) / 16777216 % 256 = b3 := by omega
  rw [hb0, hb1, hb2, hb3]

private theorem eval_u8_from_field_nat (w : KernelPrimWorld world)
    {n : Nat} (hn : n < 256) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::from_field" [.field (n : F)] h r h') :
    r = bv (UInt8.ofNat n) ∧ h' = h := by
  obtain ⟨rfl, rfl, _, _, _⟩ := w.base.u8_from_field _ _ _ _ ev
  exact ⟨(bv_ofNat hn).symm, rfl⟩

theorem eval_utf8_encode_prepend (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {ch : Char} {bs : List UInt8} {ptail r : SourceValue F} {h h' : Heap F}
    (htail : ByteStreamRel h bs ptail)
    (ev : EvalFn world "KernelPrim::utf8_encode_prepend" [.field (ch.toNat : F), ptail] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' (String.utf8EncodeChar ch ++ bs) r := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  have hcp_lt : ch.toNat < 1114112 := char_toNat_lt ch
  have hcp_u32 : ch.toNat < U32.base := by unfold U32.base; omega
  obtain ⟨vscr1, _, evLt128, hcase1⟩ := evalExprN_match_lit_wild_inv body
  obtain ⟨_, vcp1, v128, _, _, _, evcp1, ev128, cal128⟩ := evalExprN_call2_inv evLt128
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp1
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128
  obtain ⟨h128, rfl⟩ := u32_ltf_nat fc w hcp_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal128)
  rcases hcase1 with ⟨hv1, ev1b⟩ | ⟨hvne1, k2⟩
  · have hlt128 : ch.toNat < 128 := by
      by_contra hge; rw [ite_eq_right (by omega)] at h128; exact one_ne_zero (Value.field.inj (hv1.symm.trans h128))
    obtain ⟨vhd, vtl, _, _, evhd, evtl, rfl, rfl⟩ :=
      evalExprN_store_listCons_inv ty_subst_nil_field ev1b
    obtain ⟨_, vcp', _, _, evcp', calFF⟩ := evalExprN_call1_inv evhd
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp'
    obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calFF)
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evtl
    rw [utf8EncodeChar_eq, ite_eq_left (by omega)]
    exact ⟨Heap.Extends.snoc _ _, WitnessIO.ByteStreamRel.allocCons htail⟩
  · have hge128 : 128 ≤ ch.toNat := by
      by_contra hlt; rw [ite_eq_left (by omega)] at h128; exact hvne1 h128
    obtain ⟨vscr2, _, evLt2048, hcase2⟩ := evalExprN_match_lit_wild_inv k2
    obtain ⟨_, vcp2, v2048, _, _, _, evcp2, ev2048, cal2048⟩ := evalExprN_call2_inv evLt2048
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp2
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev2048
    obtain ⟨h2048, rfl⟩ := u32_ltf_nat fc w hcp_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal2048)
    -- Helper to invert `UInt32::to_bytes(UInt32::from_field(v * 4))` cleanly
    have hmul4 : ∀ {locals : Environment F Nat} {vname : String} {x : Nat}
        {h1 h2 : Heap F} {rv : SourceValue F},
        x * 4 < U32.base →
        locals.find? (·.1 == vname) = some (vname, .field (x : F)) →
        EvalExprN world d [] locals
          (.call "UInt32::to_bytes" (some [])
            [.call "UInt32::from_field" (some []) [.binary .mul (.var vname) (.literal ((4 : Nat) : F))]])
          h1 rv h2 →
        rv = .tuple [.field (((x * 4) % 256 : Nat) : F), .field (((x * 4 / 256) % 256 : Nat) : F),
                     .field (((x * 4 / 65536) % 256 : Nat) : F), .field (((x * 4 / 16777216) % 256 : Nat) : F)] ∧
          h2 = h1 := by
      intro locals vname x h1 h2 rv hlt hlk e
      have e0 := e.toEvalExpr
      exact u32_from_field_to_bytes_exact fc w hlt e0 fun v h' ev' => by
        obtain ⟨vx, v4, _, evx, ev4, opM⟩ := evalExpr_binary_inv ev'
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlk evx
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev4
        obtain rfl := binop_mul opM
        exact ⟨by rw [← Nat.cast_mul], rfl⟩
    rcases hcase2 with ⟨hv2, ev2b⟩ | ⟨hvne2, k3⟩
    · have hlt2048 : ch.toNat < 2048 := by
        by_contra hge; rw [ite_eq_right (by omega)] at h2048; exact one_ne_zero (Value.field.inj (hv2.symm.trans h2048))
      obtain ⟨_, vx1, _, _, _, evM4, k2a⟩ := evalExprN_let_array4_wild1_inv ev2b
      obtain ⟨ht4, rfl⟩ := hmul4 (x := ch.toNat) (by unfold U32.base; omega) (by simp) evM4
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4
      obtain ⟨_, rfl, _, _⟩ := ht4
      obtain ⟨vq1, _, evQ1, k2b⟩ := evalExprN_let_bind_inv k2a
      obtain ⟨_, vx1', _, _, evx1', calTF⟩ := evalExprN_call1_inv evQ1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx1'
      obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF)
      have hq1 : ch.toNat * 4 / 256 % 256 = ch.toNat / 64 := by omega
      rw [hq1] at k2b
      obtain ⟨vg0, _, evG0, k2c⟩ := evalExprN_let_bind_inv k2b
      obtain ⟨vcp', v64q, _, evcp', ev64q, opSub⟩ := evalExprN_binary_inv evG0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp'
      obtain ⟨v64, vq1', _, ev64, evq1', opMul⟩ := evalExprN_binary_inv ev64q
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1'
      obtain rfl := binop_mul opMul; obtain rfl := binop_sub opSub
      have hg0 : (ch.toNat : F) - ((64 : Nat) : F) * ((ch.toNat / 64 : Nat) : F) = ((ch.toNat % 64 : Nat) : F) := by
        rw [← Nat.cast_mul, ← Nat.cast_sub (Nat.mul_div_le _ 64)]; congr 1; omega
      rw [hg0] at k2c
      obtain ⟨vl1, _, evL1, k2d⟩ := evalExprN_let_bind_inv k2c
      obtain ⟨_, va1, _, _, eva1, calL1⟩ := evalExprN_call1_inv evL1
      obtain ⟨vq1'', v192, _, evq1'', ev192, opA1⟩ := evalExprN_binary_inv eva1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1''
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev192
      obtain rfl := binop_add opA1
      rw [show ((ch.toNat / 64 : Nat) : F) + ((192 : Nat) : F) = ((ch.toNat / 64 % 32 + 192 : Nat) : F) by
        rw [← Nat.cast_add]; congr 1; omega] at calL1
      obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calL1)
      obtain ⟨vt1, _, evT1, k2e⟩ := evalExprN_let_bind_inv k2d
      obtain ⟨_, va2, _, _, eva2, calT1⟩ := evalExprN_call1_inv evT1
      obtain ⟨vg0', v128', _, evg0', ev128', opA2⟩ := evalExprN_binary_inv eva2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evg0'
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128'
      obtain rfl := binop_add opA2
      rw [show ((ch.toNat % 64 : Nat) : F) + ((128 : Nat) : F) = ((ch.toNat % 64 + 128 : Nat) : F) by
        rw [← Nat.cast_add]] at calT1
      obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calT1)
      obtain ⟨vhd1, vtl1, _, _, evhd1, evtl1, rfl, rfl⟩ :=
        evalExprN_store_listCons_inv ty_subst_nil_field k2e
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd1
      obtain ⟨vhd2, vtl2, _, _, evhd2, evtl2, rfl, rfl⟩ :=
        evalExprN_store_listCons_inv ty_subst_nil_field evtl1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evtl2
      rw [utf8EncodeChar_eq, ite_eq_right (by omega), ite_eq_left (by omega)]
      exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _),
        WitnessIO.ByteStreamRel.allocCons (WitnessIO.ByteStreamRel.allocCons htail)⟩
    · have hge2048 : 2048 ≤ ch.toNat := by
        by_contra hlt; rw [ite_eq_left (by omega)] at h2048; exact hvne2 h2048
      obtain ⟨vscr3, _, evLt65, hcase3⟩ := evalExprN_match_lit_wild_inv k3
      obtain ⟨_, vcp3, v65, _, _, _, evcp3, ev65, cal65⟩ := evalExprN_call2_inv evLt65
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp3
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
      obtain ⟨h65, rfl⟩ := u32_ltf_nat fc w hcp_u32 (by unfold U32.base; omega) (evalFnN_to_evalFn cal65)
      rcases hcase3 with ⟨hv3, ev3b⟩ | ⟨hvne3, ev4b⟩
      · have hlt65 : ch.toNat < 65536 := by
          by_contra hge; rw [ite_eq_right (by omega)] at h65; exact one_ne_zero (Value.field.inj (hv3.symm.trans h65))
        obtain ⟨_, vx1, vx2, _, _, evM4, k3a⟩ := evalExprN_let_array4_wild12_inv ev3b
        obtain ⟨ht4, rfl⟩ := hmul4 (x := ch.toNat) (by unfold U32.base; omega) (by simp) evM4
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4
        obtain ⟨_, rfl, rfl, _⟩ := ht4
        obtain ⟨vq1, _, evQ1, k3b⟩ := evalExprN_let_bind_inv k3a
        obtain ⟨va1, vm1, _, eva1, evm1, opAq1⟩ := evalExprN_binary_inv evQ1
        obtain ⟨_, vx1', _, _, evx1', calTF1⟩ := evalExprN_call1_inv eva1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx1'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF1)
        obtain ⟨v256, vx2c, _, ev256, evx2c, opMq1⟩ := evalExprN_binary_inv evm1
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨_, vx2', _, _, evx2', calTF2⟩ := evalExprN_call1_inv evx2c
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx2'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF2)
        obtain rfl := binop_mul opMq1; obtain rfl := binop_add opAq1
        have hq1 : ((ch.toNat * 4 / 256 % 256 : Nat) : F) +
            ((256 : Nat) : F) * ((ch.toNat * 4 / 65536 % 256 : Nat) : F) =
            ((ch.toNat / 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_add]; congr 1; omega
        rw [hq1] at k3b
        obtain ⟨vg0, _, evG0, k3c⟩ := evalExprN_let_bind_inv k3b
        obtain ⟨vcp', v64q, _, evcp', ev64q, opSub0⟩ := evalExprN_binary_inv evG0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp'
        obtain ⟨v64, vq1', _, ev64, evq1', opMul0⟩ := evalExprN_binary_inv ev64q
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1'
        obtain rfl := binop_mul opMul0; obtain rfl := binop_sub opSub0
        have hg0 : (ch.toNat : F) - ((64 : Nat) : F) * ((ch.toNat / 64 : Nat) : F) = ((ch.toNat % 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_sub (Nat.mul_div_le _ 64)]; congr 1; omega
        rw [hg0] at k3c
        obtain ⟨_, vy1, _, _, _, evM4b, k3d⟩ := evalExprN_let_array4_wild1_inv k3c
        obtain ⟨ht4b, rfl⟩ := hmul4 (x := ch.toNat / 64) (by unfold U32.base; omega) (by simp) evM4b
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4b
        obtain ⟨_, rfl, _, _⟩ := ht4b
        obtain ⟨vq2, _, evQ2, k3e⟩ := evalExprN_let_bind_inv k3d
        obtain ⟨_, vy1', _, _, evy1', calTF3⟩ := evalExprN_call1_inv evQ2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evy1'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF3)
        have hq2 : (ch.toNat / 64) * 4 / 256 % 256 = ch.toNat / 4096 := by omega
        rw [hq2] at k3e
        obtain ⟨vg1, _, evG1, k3f⟩ := evalExprN_let_bind_inv k3e
        obtain ⟨vq1'', v64q2, _, evq1'', ev64q2, opSub1⟩ := evalExprN_binary_inv evG1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1''
        obtain ⟨v64', vq2', _, ev64', evq2', opMul1⟩ := evalExprN_binary_inv ev64q2
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq2'
        obtain rfl := binop_mul opMul1; obtain rfl := binop_sub opSub1
        have hg1 : ((ch.toNat / 64 : Nat) : F) - ((64 : Nat) : F) * ((ch.toNat / 4096 : Nat) : F) =
            ((ch.toNat / 64 % 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_sub (show 64 * (ch.toNat / 4096) ≤ ch.toNat / 64 by omega)]
          congr 1; omega
        rw [hg1] at k3f
        obtain ⟨vl2, _, evL2, k3g⟩ := evalExprN_let_bind_inv k3f
        obtain ⟨_, val2, _, _, eval2, calL2⟩ := evalExprN_call1_inv evL2
        obtain ⟨vq2'', v224, _, evq2'', ev224, opAl2⟩ := evalExprN_binary_inv eval2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq2''
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev224
        obtain rfl := binop_add opAl2
        rw [show ((ch.toNat / 4096 : Nat) : F) + ((224 : Nat) : F) = ((ch.toNat / 4096 % 16 + 224 : Nat) : F) by
          rw [← Nat.cast_add]; congr 1; omega] at calL2
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calL2)
        obtain ⟨vt1, _, evT1, k3h⟩ := evalExprN_let_bind_inv k3g
        obtain ⟨_, vat1, _, _, evat1, calT1⟩ := evalExprN_call1_inv evT1
        obtain ⟨vg1', v128', _, evg1', ev128', opAt1⟩ := evalExprN_binary_inv evat1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evg1'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128'
        obtain rfl := binop_add opAt1
        rw [show ((ch.toNat / 64 % 64 : Nat) : F) + ((128 : Nat) : F) = ((ch.toNat / 64 % 64 + 128 : Nat) : F) by
          rw [← Nat.cast_add]] at calT1
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calT1)
        obtain ⟨vt2, _, evT2, k3i⟩ := evalExprN_let_bind_inv k3h
        obtain ⟨_, vat2, _, _, evat2, calT2⟩ := evalExprN_call1_inv evT2
        obtain ⟨vg0', v128'', _, evg0', ev128'', opAt2⟩ := evalExprN_binary_inv evat2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evg0'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128''
        obtain rfl := binop_add opAt2
        rw [show ((ch.toNat % 64 : Nat) : F) + ((128 : Nat) : F) = ((ch.toNat % 64 + 128 : Nat) : F) by
          rw [← Nat.cast_add]] at calT2
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calT2)
        obtain ⟨vhd1, vtl1, _, _, evhd1, evtl1, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field k3i
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd1
        obtain ⟨vhd2, vtl2, _, _, evhd2, evtl2, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field evtl1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd2
        obtain ⟨vhd3, vtl3, _, _, evhd3, evtl3, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field evtl2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evtl3
        rw [utf8EncodeChar_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        exact ⟨((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _),
          WitnessIO.ByteStreamRel.allocCons (WitnessIO.ByteStreamRel.allocCons (WitnessIO.ByteStreamRel.allocCons htail))⟩
      · have hge65 : 65536 ≤ ch.toNat := by
          by_contra hlt; rw [ite_eq_left (by omega)] at h65; exact hvne3 h65
        obtain ⟨_, vx1, vx2, _, _, evM4, k4a⟩ := evalExprN_let_array4_wild12_inv ev4b
        obtain ⟨ht4, rfl⟩ := hmul4 (x := ch.toNat) (by unfold U32.base; omega) (by simp) evM4
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4
        obtain ⟨_, rfl, rfl, _⟩ := ht4
        obtain ⟨vq1, _, evQ1, k4b⟩ := evalExprN_let_bind_inv k4a
        obtain ⟨va1, vm1, _, eva1, evm1, opAq1⟩ := evalExprN_binary_inv evQ1
        obtain ⟨_, vx1', _, _, evx1', calTF1⟩ := evalExprN_call1_inv eva1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx1'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF1)
        obtain ⟨v256, vx2c, _, ev256, evx2c, opMq1⟩ := evalExprN_binary_inv evm1
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256
        obtain ⟨_, vx2', _, _, evx2', calTF2⟩ := evalExprN_call1_inv evx2c
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evx2'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF2)
        obtain rfl := binop_mul opMq1; obtain rfl := binop_add opAq1
        have hq1 : ((ch.toNat * 4 / 256 % 256 : Nat) : F) +
            ((256 : Nat) : F) * ((ch.toNat * 4 / 65536 % 256 : Nat) : F) =
            ((ch.toNat / 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_add]; congr 1; omega
        rw [hq1] at k4b
        obtain ⟨vg0, _, evG0, k4c⟩ := evalExprN_let_bind_inv k4b
        obtain ⟨vcp', v64q, _, evcp', ev64q, opSub0⟩ := evalExprN_binary_inv evG0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp'
        obtain ⟨v64, vq1', _, ev64, evq1', opMul0⟩ := evalExprN_binary_inv ev64q
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1'
        obtain rfl := binop_mul opMul0; obtain rfl := binop_sub opSub0
        have hg0 : (ch.toNat : F) - ((64 : Nat) : F) * ((ch.toNat / 64 : Nat) : F) = ((ch.toNat % 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_sub (Nat.mul_div_le _ 64)]; congr 1; omega
        rw [hg0] at k4c
        obtain ⟨_, vy1, vy2, _, _, evM4b, k4d⟩ := evalExprN_let_array4_wild12_inv k4c
        obtain ⟨ht4b, rfl⟩ := hmul4 (x := ch.toNat / 64) (by unfold U32.base; omega) (by simp) evM4b
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4b
        obtain ⟨_, rfl, rfl, _⟩ := ht4b
        obtain ⟨vq2, _, evQ2, k4e⟩ := evalExprN_let_bind_inv k4d
        obtain ⟨vay1, vmy2, _, evay1, evmy2, opAq2⟩ := evalExprN_binary_inv evQ2
        obtain ⟨_, vy1', _, _, evy1', calTF3⟩ := evalExprN_call1_inv evay1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evy1'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF3)
        obtain ⟨v256b, vy2c, _, ev256b, evy2c, opMq2⟩ := evalExprN_binary_inv evmy2
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev256b
        obtain ⟨_, vy2', _, _, evy2', calTF4⟩ := evalExprN_call1_inv evy2c
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evy2'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF4)
        obtain rfl := binop_mul opMq2; obtain rfl := binop_add opAq2
        have hq2 : (((ch.toNat / 64) * 4 / 256 % 256 : Nat) : F) +
            ((256 : Nat) : F) * (((ch.toNat / 64) * 4 / 65536 % 256 : Nat) : F) = ((ch.toNat / 4096 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_add]; congr 1; omega
        rw [hq2] at k4e
        obtain ⟨vg1, _, evG1, k4f⟩ := evalExprN_let_bind_inv k4e
        obtain ⟨vq1'', v64q2, _, evq1'', ev64q2, opSub1⟩ := evalExprN_binary_inv evG1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq1''
        obtain ⟨v64', vq2', _, ev64', evq2', opMul1⟩ := evalExprN_binary_inv ev64q2
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq2'
        obtain rfl := binop_mul opMul1; obtain rfl := binop_sub opSub1
        have hg1 : ((ch.toNat / 64 : Nat) : F) - ((64 : Nat) : F) * ((ch.toNat / 4096 : Nat) : F) =
            ((ch.toNat / 64 % 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_sub (show 64 * (ch.toNat / 4096) ≤ ch.toNat / 64 by omega)]
          congr 1; omega
        rw [hg1] at k4f
        obtain ⟨_, vz1, _, _, _, evM4c, k4g⟩ := evalExprN_let_array4_wild1_inv k4f
        obtain ⟨ht4c, rfl⟩ := hmul4 (x := ch.toNat / 4096) (by unfold U32.base; omega) (by simp) evM4c
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht4c
        obtain ⟨_, rfl, _, _⟩ := ht4c
        obtain ⟨vq3, _, evQ3, k4h⟩ := evalExprN_let_bind_inv k4g
        obtain ⟨_, vz1', _, _, evz1', calTF5⟩ := evalExprN_call1_inv evQ3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evz1'
        obtain ⟨rfl, rfl⟩ := w.base.u8_to_field _ _ _ _ (evalFnN_to_evalFn calTF5)
        have hq3 : (ch.toNat / 4096) * 4 / 256 % 256 = ch.toNat / 262144 := by omega
        rw [hq3] at k4h
        obtain ⟨vg2, _, evG2, k4i⟩ := evalExprN_let_bind_inv k4h
        obtain ⟨vq2'', v64q3, _, evq2'', ev64q3, opSub2⟩ := evalExprN_binary_inv evG2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq2''
        obtain ⟨v64'', vq3', _, ev64'', evq3', opMul2⟩ := evalExprN_binary_inv ev64q3
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev64''
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq3'
        obtain rfl := binop_mul opMul2; obtain rfl := binop_sub opSub2
        have hg2 : ((ch.toNat / 4096 : Nat) : F) - ((64 : Nat) : F) * ((ch.toNat / 262144 : Nat) : F) =
            ((ch.toNat / 4096 % 64 : Nat) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_sub (show 64 * (ch.toNat / 262144) ≤ ch.toNat / 4096 by omega)]
          congr 1; omega
        rw [hg2] at k4i
        obtain ⟨vl3, _, evL3, k4j⟩ := evalExprN_let_bind_inv k4i
        obtain ⟨_, val3, _, _, eval3, calL3⟩ := evalExprN_call1_inv evL3
        obtain ⟨vq3'', v240, _, evq3'', ev240, opAl3⟩ := evalExprN_binary_inv eval3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evq3''
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev240
        obtain rfl := binop_add opAl3
        rw [show ((ch.toNat / 262144 : Nat) : F) + ((240 : Nat) : F) = ((ch.toNat / 262144 % 8 + 240 : Nat) : F) by
          rw [← Nat.cast_add]; congr 1; omega] at calL3
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calL3)
        obtain ⟨vt1, _, evT1, k4k⟩ := evalExprN_let_bind_inv k4j
        obtain ⟨_, vat1, _, _, evat1, calT1⟩ := evalExprN_call1_inv evT1
        obtain ⟨vg2', v128a, _, evg2', ev128a, opAt1⟩ := evalExprN_binary_inv evat1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evg2'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128a
        obtain rfl := binop_add opAt1
        rw [show ((ch.toNat / 4096 % 64 : Nat) : F) + ((128 : Nat) : F) = ((ch.toNat / 4096 % 64 + 128 : Nat) : F) by
          rw [← Nat.cast_add]] at calT1
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calT1)
        obtain ⟨vt2, _, evT2, k4l⟩ := evalExprN_let_bind_inv k4k
        obtain ⟨_, vat2, _, _, evat2, calT2⟩ := evalExprN_call1_inv evT2
        obtain ⟨vg1', v128b, _, evg1', ev128b, opAt2⟩ := evalExprN_binary_inv evat2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evg1'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128b
        obtain rfl := binop_add opAt2
        rw [show ((ch.toNat / 64 % 64 : Nat) : F) + ((128 : Nat) : F) = ((ch.toNat / 64 % 64 + 128 : Nat) : F) by
          rw [← Nat.cast_add]] at calT2
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calT2)
        obtain ⟨vt3, _, evT3, k4m⟩ := evalExprN_let_bind_inv k4l
        obtain ⟨_, vat3, _, _, evat3, calT3⟩ := evalExprN_call1_inv evT3
        obtain ⟨vg0', v128c, _, evg0', ev128c, opAt3⟩ := evalExprN_binary_inv evat3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evg0'
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev128c
        obtain rfl := binop_add opAt3
        rw [show ((ch.toNat % 64 : Nat) : F) + ((128 : Nat) : F) = ((ch.toNat % 64 + 128 : Nat) : F) by
          rw [← Nat.cast_add]] at calT3
        obtain ⟨rfl, rfl⟩ := eval_u8_from_field_nat w (by omega) (evalFnN_to_evalFn calT3)
        obtain ⟨vhd1, vtl1, _, _, evhd1, evtl1, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field k4m
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd1
        obtain ⟨vhd2, vtl2, _, _, evhd2, evtl2, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field evtl1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd2
        obtain ⟨vhd3, vtl3, _, _, evhd3, evtl3, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field evtl2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd3
        obtain ⟨vhd4, vtl4, _, _, evhd4, evtl4, rfl, rfl⟩ :=
          evalExprN_store_listCons_inv ty_subst_nil_field evtl3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evhd4
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq rfl evtl4
        rw [utf8EncodeChar_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact ⟨(((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans
            (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _),
          WitnessIO.ByteStreamRel.allocCons (WitnessIO.ByteStreamRel.allocCons
            (WitnessIO.ByteStreamRel.allocCons (WitnessIO.ByteStreamRel.allocCons htail)))⟩

private theorem eval_utf8_last_go_N (fc : FieldCompatible F) (w : KernelPrimWorld world) :
    ∀ (d : Nat) {bs : List UInt8} {p prev r : SourceValue F} {h h' : Heap F},
      ByteStreamRel h bs p →
      EvalFnN world d "KernelPrim::utf8_last_go" [p, prev] h r h' →
      h' = h ∧ ∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d ∧
        r = match cs.getLast? with | some c => .field (c.toNat : F) | none => prev := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro bs p prev r h h' hbs evN
    obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
    rcases evalExprN_match_list_var_inv (by simp) hbs body with
      ⟨rfl, evNil⟩ | ⟨b0, rest, vb0, vrest, rfl, hvb0, hvrest, evCons⟩
    · obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evNil
      exact ⟨rfl, [], rfl, Nat.zero_le _, rfl⟩
    · have hvb0' : vb0 = bv b0 := hvb0; subst hvb0'
      obtain ⟨vcp, vrem, _, evDec, k1⟩ := evalExprN_let_tuple2_inv evCons
      obtain ⟨_, vb0', vr', _, _, _, evb0', evr', calDec⟩ := evalExprN_call2_inv evDec
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb0'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evr'
      obtain ⟨rfl, ch, rem, prem, hpair, hrem, henc⟩ :=
        eval_utf8_decode_one fc w hvrest (evalFnN_to_evalFn calDec)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      obtain ⟨d', vrem', vcp', _, _, hlt, evrem', evcp', calRec⟩ := evalExprN_call2_inv k1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evrem'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evcp'
      obtain ⟨rfl, cs, hcs, hlen, hr⟩ := ih d' hlt hrem calRec
      refine ⟨rfl, ch :: cs, by simp [List.flatMap_cons, hcs, henc],
        by simp only [List.length_cons]; omega, ?_⟩
      cases cs with
      | nil => simpa using hr
      | cons c2 cs2 => rw [List.getLast?_cons_cons]; exact hr

/-- Depth-indexed soundness of `KernelPrim::utf8_last_codepoint`, additionally certifying
`cs.length ≤ d` and `bs.length ≤ 4 * d`. -/
theorem eval_utf8_last_codepoint_N_bound (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {d : Nat} {bs : List UInt8} {p r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs p)
    (evN : EvalFnN world d "KernelPrim::utf8_last_codepoint" [p] h r h') :
    h' = h ∧ ∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧
      cs.length ≤ d ∧ bs.length ≤ 4 * d ∧ r = .field (utf8LastCodepoint cs : F) := by
  obtain ⟨_, body⟩ := kpEvalFnN_inv w evN (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨d', vp', v65, _, _, hlt, evp', ev65, calGo⟩ := evalExprN_call2_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evp'
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev65
  obtain ⟨rfl, cs, hcs, hlen, hr⟩ := eval_utf8_last_go_N fc w d' hbs calGo
  have hbsLen : bs.length ≤ 4 * d := by
    rw [← hcs]
    have h4 := flatMap_utf8EncodeChar_length_le cs
    omega
  refine ⟨rfl, cs, hcs, by omega, hbsLen, ?_⟩
  cases hlast : cs.getLast? with
  | none => simp only [hlast] at hr; simp [utf8LastCodepoint, hlast, hr]
  | some c => simp only [hlast] at hr; simp [utf8LastCodepoint, hlast, hr]

theorem eval_utf8_last_codepoint (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {bs : List UInt8} {p r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs p)
    (ev : EvalFn world "KernelPrim::utf8_last_codepoint" [p] h r h') :
    h' = h ∧ ∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧
      r = .field (utf8LastCodepoint cs : F) := by
  obtain ⟨d, evN⟩ := evalFn_to_evalFnN ev
  obtain ⟨hh, cs, hcs, _, _, hr⟩ := eval_utf8_last_codepoint_N_bound fc w hbs evN
  exact ⟨hh, cs, hcs, hr⟩

end ChipProofs


end IxCC.AiurBackend.KernelPrimSpec
