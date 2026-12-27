import IxCCAiur.Blake3SpecCore
import Mathlib.Tactic.IntervalCases
import Batteries.Tactic.OpenPrivate

/-! # Operational `EvalFn` Contracts for `UInt32::add`, `UInt64`, Stream Blocks & Address Helpers (`IxCCAiur.Blake3SpecBlocks`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Blake3Spec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Gadgets IxCC.AiurBackend.World IxCC.AiurBackend.TypedGadgets
open Internal
open private gByte u8f u32WordFieldsExpr wrappingSuccArm wrappingSuccMatch u64WrappingSuccBody fbCalls nilPat consPat conswPat tbFull tbFrom bbFrom digestBytesGo addrFromFieldsGo from IxCCAiur.Blake3Core

section PrimitivesAndBlocks

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (hc : U32.Compatible F) (lib : Blake3LibraryWorld world)

include hc lib in
theorem eval_u32_add {a b : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::add" [wv a, wv b] h r h') :
    r = wv (a + b) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_add rfl ev
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  obtain ⟨_, _, _, evKa, evKb, _⟩ := evalExpr_tuple2_inv evKey
  obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKa
  obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKb
  obtain ⟨vres, _, evRes, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨vraw', _, evRaw', calFF⟩ := evalExpr_call1_inv evRes
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evRaw'
  obtain ⟨c0, c1, c2, c3, rfl, rfl⟩ := eval_u32_from_fields lib calFF
  obtain ⟨vcarry, _, evCarry, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨vnum, vden, _, evNum, evDen, opDiv⟩ := evalExpr_binary_inv evCarry
  obtain ⟨vsum, vcres, _, evSum, evCres, opSub⟩ := evalExpr_binary_inv evNum
  obtain ⟨vca, vcb, _, evCa, evCb, opAdd⟩ := evalExpr_binary_inv evSum
  obtain ⟨va', _, eva', calCa⟩ := evalExpr_call1_inv evCa
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCa
  obtain ⟨vb', _, evb', calCb⟩ := evalExpr_call1_inv evCb
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCb
  obtain rfl := binop_add opAdd
  obtain ⟨vr', _, evr', calCr⟩ := evalExpr_call1_inv evCres
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact lib calCr
  obtain rfl := binop_sub opSub
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evDen
  have hbase : (4294967296 : F) ≠ 0 := by
    simpa [U32.base] using U32.base_ne_zero hc
  obtain rfl := binop_div hbase opDiv
  obtain ⟨_, _, evAss, k4⟩ := evalExpr_let_wildcard_inv k3
  obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
  obtain ⟨vc1, vc2, _, evc1, evc2, opMul⟩ := evalExpr_binary_inv evl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
  obtain ⟨vc3, v1, _, evc3, ev1, opSub1⟩ := evalExpr_binary_inv evc2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
  obtain rfl := binop_sub opSub1
  obtain rfl := binop_mul opMul
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) k4
  refine ⟨?_, rfl⟩
  have hchk := Value.field.inj heq
  have key := (U32.add_words_check_iff hc (word_lt a) (word_lt b)
    (word_lt (Aiur.Library.Blake3.wordOfBytes c0 c1 c2 c3))).1
    (by simpa [U32.base] using hchk)
  apply w4_eq_wv
  rw [key, UInt32.toNat_add]
  rfl

include hc lib in
theorem eval_u32_add3 {a b c : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::add3" [wv a, wv b, wv c] h r h') :
    r = wv (a + b + c) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_add3 rfl ev
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  cases evKey with
  | tuple hargs =>
    cases hargs with | cons evKa t1 =>
    cases t1 with | cons evKb t2 =>
    cases t2 with | cons evKc t3 =>
    cases t3
    obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKa
    obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKb
    obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKc
    obtain ⟨vres, _, evRes, k2⟩ := evalExpr_let_bind_inv k1
    obtain ⟨vraw', _, evRaw', calFF⟩ := evalExpr_call1_inv evRes
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evRaw'
    obtain ⟨c0, c1, c2, c3, rfl, rfl⟩ := eval_u32_from_fields lib calFF
    obtain ⟨vcarry, _, evCarry, k3⟩ := evalExpr_let_bind_inv k2
    obtain ⟨vnum, vden, _, evNum, evDen, opDiv⟩ := evalExpr_binary_inv evCarry
    obtain ⟨vsum3, vcres, _, evSum3, evCres, opSub⟩ := evalExpr_binary_inv evNum
    obtain ⟨vsum2, vcc, _, evSum2, evCc, opAdd2⟩ := evalExpr_binary_inv evSum3
    obtain ⟨vca, vcb, _, evCa, evCb, opAdd1⟩ := evalExpr_binary_inv evSum2
    obtain ⟨va', _, eva', calCa⟩ := evalExpr_call1_inv evCa
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
    obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCa
    obtain ⟨vb', _, evb', calCb⟩ := evalExpr_call1_inv evCb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
    obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCb
    obtain rfl := binop_add opAdd1
    obtain ⟨vc', _, evc', calCc⟩ := evalExpr_call1_inv evCc
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc'
    obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCc
    obtain rfl := binop_add opAdd2
    obtain ⟨vr', _, evr', calCr⟩ := evalExpr_call1_inv evCres
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr'
    obtain ⟨rfl, rfl⟩ := eval_u32_compact lib calCr
    obtain rfl := binop_sub opSub
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evDen
    have hbase : (4294967296 : F) ≠ 0 := by
      simpa [U32.base] using U32.base_ne_zero hc
    obtain rfl := binop_div hbase opDiv
    obtain ⟨_, _, evAss, k4⟩ := evalExpr_let_wildcard_inv k3
    obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
    obtain ⟨vp1, vp2, _, evp1, evp2, opMul2⟩ := evalExpr_binary_inv evl
    obtain ⟨vc1, vc2, _, evc1, evc2, opMul1⟩ := evalExpr_binary_inv evp1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
    obtain ⟨vc3, v1, _, evc3, ev1, opSub1⟩ := evalExpr_binary_inv evc2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc3
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
    obtain rfl := binop_sub opSub1
    obtain rfl := binop_mul opMul1
    obtain ⟨vc4, v2, _, evc4, ev2, opSub2⟩ := evalExpr_binary_inv evp2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc4
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev2
    obtain rfl := binop_sub opSub2
    obtain rfl := binop_mul opMul2
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) k4
    refine ⟨?_, rfl⟩
    have hchk := Value.field.inj heq
    have key := (U32.add3_words_check_iff hc (word_lt a) (word_lt b) (word_lt c)
      (word_lt (Aiur.Library.Blake3.wordOfBytes c0 c1 c2 c3))).1
      (by simpa [U32.base] using hchk)
    apply w4_eq_wv
    rw [key, UInt32.toNat_add, UInt32.toNat_add]
    simp only [U32.base]
    omega


include lib in
theorem eval_u32_rotr8 {a : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::rotr8" [wv a] h r h') :
    r = wv (Blake3.Pure.rotateRight a 8) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_rotr8 rfl ev
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv body
  obtain ⟨vt0, evt0, pr0⟩ := evalExpr_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt0
  obtain rfl := Except.ok.inj ((proj_w4_1 _ _ _ _).symm.trans pr0)
  obtain ⟨vt1, evt1, pr1⟩ := evalExpr_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt1
  obtain rfl := Except.ok.inj ((proj_w4_2 _ _ _ _).symm.trans pr1)
  obtain ⟨vt2, evt2, pr2⟩ := evalExpr_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt2
  obtain rfl := Except.ok.inj ((proj_w4_3 _ _ _ _).symm.trans pr2)
  obtain ⟨vt3, evt3, pr3⟩ := evalExpr_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt3
  obtain rfl := Except.ok.inj ((proj_w4_0 _ _ _ _).symm.trans pr3)
  refine ⟨?_, rfl⟩
  conv_rhs => rw [← wv_bytes a]
  rw [Aiur.Library.Blake3.rotr8_spec, wv_wordOfBytes]
  rfl

include lib in
theorem eval_u32_rotr16 {a : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::rotr16" [wv a] h r h') :
    r = wv (Blake3.Pure.rotateRight a 16) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_rotr16 rfl ev
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv body
  obtain ⟨vt0, evt0, pr0⟩ := evalExpr_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt0
  obtain rfl := Except.ok.inj ((proj_w4_2 _ _ _ _).symm.trans pr0)
  obtain ⟨vt1, evt1, pr1⟩ := evalExpr_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt1
  obtain rfl := Except.ok.inj ((proj_w4_3 _ _ _ _).symm.trans pr1)
  obtain ⟨vt2, evt2, pr2⟩ := evalExpr_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt2
  obtain rfl := Except.ok.inj ((proj_w4_0 _ _ _ _).symm.trans pr2)
  obtain ⟨vt3, evt3, pr3⟩ := evalExpr_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt3
  obtain rfl := Except.ok.inj ((proj_w4_1 _ _ _ _).symm.trans pr3)
  refine ⟨?_, rfl⟩
  conv_rhs => rw [← wv_bytes a]
  rw [Aiur.Library.Blake3.rotr16_spec, wv_wordOfBytes]
  rfl

include hc lib in
theorem eval_u32_xor_rotr12 {a b : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::xor_rotr12" [wv a, wv b] h r h') :
    r = wv (Blake3.Pure.rotateRight (a ^^^ b) 12) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_xor_rotr12 rfl ev
  have hsp : ∀ {locals : Environment F Nat} (i : Nat) (ai bi : UInt8) (h1 h2 : Heap F)
      (rv : SourceValue F),
      locals.find? (·.1 == "a") = some ("a", wv a) →
      locals.find? (·.1 == "b") = some ("b", wv b) →
      projectValue (wv a : SourceValue F) i = .ok (bv ai) →
      projectValue (wv b : SourceValue F) i = .ok (bv bi) →
      EvalExpr world [] locals
        (.call "UInt8::xor_split4" (some []) [.index (.var "a") i, .index (.var "b") i]) h1 rv h2 →
      rv = .tuple [.field (((ai ^^^ bi).toNat / 16 : Nat) : F),
                   .field ((((ai ^^^ bi).toNat % 16) * 16 : Nat) : F)] ∧ h2 = h1 := by
    intro locals i ai bi h1 h2 rv hla hlb hpa hpb e
    obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv e
    obtain ⟨vta, evta, pra⟩ := evalExpr_index_inv eva
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hla evta
    obtain rfl := Except.ok.inj (hpa.symm.trans pra)
    obtain ⟨vtb, evtb, prb⟩ := evalExpr_index_inv evb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlb evtb
    obtain rfl := Except.ok.inj (hpb.symm.trans prb)
    exact eval_u8_xor_split4 hc lib cal
  obtain ⟨vp0, _, evp0, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨rfl, rfl⟩ := hsp 0 _ _ _ _ _ (by simp) (by simp) (proj_w4_0 _ _ _ _) (proj_w4_0 _ _ _ _) evp0
  obtain ⟨vp1, _, evp1, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨rfl, rfl⟩ := hsp 1 _ _ _ _ _ (by simp) (by simp) (proj_w4_1 _ _ _ _) (proj_w4_1 _ _ _ _) evp1
  obtain ⟨vp2, _, evp2, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨rfl, rfl⟩ := hsp 2 _ _ _ _ _ (by simp) (by simp) (proj_w4_2 _ _ _ _) (proj_w4_2 _ _ _ _) evp2
  obtain ⟨vp3, _, evp3, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨rfl, rfl⟩ := hsp 3 _ _ _ _ _ (by simp) (by simp) (proj_w4_3 _ _ _ _) (proj_w4_3 _ _ _ _) evp3
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv k4
  have hj : ∀ {locals : Environment F Nat} {n1 n2 : String} {x0 x1 y0 y1 : F}
      {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == n1) = some (n1, .tuple [.field x0, .field x1]) →
      locals.find? (·.1 == n2) = some (n2, .tuple [.field y0, .field y1]) →
      EvalExpr world [] locals (.call "UInt8::join4" (some []) [.var n1, .var n2]) h1 rv h2 →
      rv = .field (x0 + y1) ∧ h2 = h1 := by
    intro locals n1 n2 x0 x1 y0 y1 h1 h2 rv hl1 hl2 e
    obtain ⟨v1, v2, _, _, ev1, ev2, cal⟩ := evalExpr_call2_inv e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl1 ev1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl2 ev2
    exact eval_u8_join4 lib cal
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e0
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e1
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e2
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e3
  refine ⟨?_, rfl⟩
  have hspec := Aiur.Library.Blake3.xor_rotr12_spec (Blake3.Pure.wordBytes a)[0]
    (Blake3.Pure.wordBytes a)[1] (Blake3.Pure.wordBytes a)[2] (Blake3.Pure.wordBytes a)[3]
    (Blake3.Pure.wordBytes b)[0] (Blake3.Pure.wordBytes b)[1] (Blake3.Pure.wordBytes b)[2]
    (Blake3.Pure.wordBytes b)[3]
  simp only [wv_bytes] at hspec
  rw [hspec, wv_wordOfBytes]
  simp only [w4, bv]
  congr 1
  simp only [List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [toNat_ofNat_lt (U32.joined_nibbles_lt (byte_lt _) (byte_lt _))]
    simp only [UInt8.toNat_xor]
    push_cast; ring

include hc lib in
theorem eval_u32_xor_rotr7 {a b : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::xor_rotr7" [wv a, wv b] h r h') :
    r = wv (Blake3.Pure.rotateRight (a ^^^ b) 7) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_xor_rotr7 rfl ev
  have hsp : ∀ {locals : Environment F Nat} (i : Nat) (ai bi : UInt8) (h1 h2 : Heap F)
      (rv : SourceValue F),
      locals.find? (·.1 == "a") = some ("a", wv a) →
      locals.find? (·.1 == "b") = some ("b", wv b) →
      projectValue (wv a : SourceValue F) i = .ok (bv ai) →
      projectValue (wv b : SourceValue F) i = .ok (bv bi) →
      EvalExpr world [] locals
        (.call "UInt8::xor_split7" (some []) [.index (.var "a") i, .index (.var "b") i]) h1 rv h2 →
      rv = .tuple [.field (((ai ^^^ bi).toNat / 128 : Nat) : F),
                   .field ((((ai ^^^ bi).toNat % 128) * 2 : Nat) : F)] ∧ h2 = h1 := by
    intro locals i ai bi h1 h2 rv hla hlb hpa hpb e
    obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv e
    obtain ⟨vta, evta, pra⟩ := evalExpr_index_inv eva
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hla evta
    obtain rfl := Except.ok.inj (hpa.symm.trans pra)
    obtain ⟨vtb, evtb, prb⟩ := evalExpr_index_inv evb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlb evtb
    obtain rfl := Except.ok.inj (hpb.symm.trans prb)
    exact eval_u8_xor_split7 hc lib cal
  obtain ⟨vp0, _, evp0, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨rfl, rfl⟩ := hsp 0 _ _ _ _ _ (by simp) (by simp) (proj_w4_0 _ _ _ _) (proj_w4_0 _ _ _ _) evp0
  obtain ⟨vp1, _, evp1, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨rfl, rfl⟩ := hsp 1 _ _ _ _ _ (by simp) (by simp) (proj_w4_1 _ _ _ _) (proj_w4_1 _ _ _ _) evp1
  obtain ⟨vp2, _, evp2, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨rfl, rfl⟩ := hsp 2 _ _ _ _ _ (by simp) (by simp) (proj_w4_2 _ _ _ _) (proj_w4_2 _ _ _ _) evp2
  obtain ⟨vp3, _, evp3, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨rfl, rfl⟩ := hsp 3 _ _ _ _ _ (by simp) (by simp) (proj_w4_3 _ _ _ _) (proj_w4_3 _ _ _ _) evp3
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv k4
  have hj : ∀ {locals : Environment F Nat} {n1 n2 : String} {x0 x1 y0 y1 : F}
      {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == n1) = some (n1, .tuple [.field x0, .field x1]) →
      locals.find? (·.1 == n2) = some (n2, .tuple [.field y0, .field y1]) →
      EvalExpr world [] locals (.call "UInt8::join7" (some []) [.var n1, .var n2]) h1 rv h2 →
      rv = .field (x0 + y1) ∧ h2 = h1 := by
    intro locals n1 n2 x0 x1 y0 y1 h1 h2 rv hl1 hl2 e
    obtain ⟨v1, v2, _, _, ev1, ev2, cal⟩ := evalExpr_call2_inv e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl1 ev1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl2 ev2
    exact eval_u8_join7 lib cal
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e0
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e1
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e2
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e3
  refine ⟨?_, rfl⟩
  have hspec := Aiur.Library.Blake3.xor_rotr7_spec (Blake3.Pure.wordBytes a)[0]
    (Blake3.Pure.wordBytes a)[1] (Blake3.Pure.wordBytes a)[2] (Blake3.Pure.wordBytes a)[3]
    (Blake3.Pure.wordBytes b)[0] (Blake3.Pure.wordBytes b)[1] (Blake3.Pure.wordBytes b)[2]
    (Blake3.Pure.wordBytes b)[3]
  simp only [wv_bytes] at hspec
  rw [hspec, wv_wordOfBytes]
  simp only [w4, bv]
  congr 1
  simp only [List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [toNat_ofNat_lt (U32.joined_seven_bits_lt (byte_lt _) (byte_lt _))]
    simp only [UInt8.toNat_xor]
    push_cast; ring


/-! ### `Fields` and `UInt64` Contracts -/

include lib in
theorem eval_fields_is_zero_field {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Fields::is_zero" [.field x] h r h') :
    r = .field (if x = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.fields_is_zero rfl ev
  obtain ⟨v, hm, evx, hbr⟩ := evalExpr_match_lit_wild_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evx
  rcases hbr with ⟨heq, hb1⟩ | ⟨hne, hb2⟩
  · have hx : x = 0 := Value.field.inj heq
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hb1
    exact ⟨by simp [hx], rfl⟩
  · have hx : x ≠ 0 := fun e => hne (by rw [e])
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hb2
    exact ⟨by simp [hx], rfl⟩

include hc lib in
theorem eval_fields_is_zero {n : Nat} (hn : n < 1024) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Fields::is_zero" [.field (n : F)] h r h') :
    r = .field (if n = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨rfl, rfl⟩ := eval_fields_is_zero_field lib ev
  have hiff : ((n : F) = 0) ↔ n = 0 :=
    ⟨fun h => u32Compat_small_inj hc hn (by omega) (by simpa using h), fun h => by simp [h]⟩
  exact ⟨by simp [hiff], rfl⟩

/-- Matching a byte against `UInt8::BYTE_0` succeeds iff the byte is `0`. -/
theorem match_byte0_bv (hc : U32.Compatible F) (lib : Blake3LibraryWorld world)
    (h : Heap F) (b : UInt8) :
    world.matchPattern [] h (.global "UInt8::BYTE_0" (some .field)) (bv b) =
      .ok (if b = 0 then some [] else none) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp lib.constDepth_pos)
  have hcb : world.constant "UInt8::BYTE_0" .field = .ok (.literal 0) := by
    have h0 := lib.const_bytes 0 (by decide)
    have hnm : s!"UInt8::BYTE_{(0 : Nat)}" = "UInt8::BYTE_0" := rfl
    rw [hnm, Nat.cast_zero] at h0
    exact h0
  unfold World.matchPattern
  rw [hd, matchPatternWith]
  simp only [Generic.Ty.subst, hcb, bind, Except.bind]
  rw [matchPatternWith]
  simp only [Aiur.Pattern.bindings, bv, pure, Except.pure, Except.ok.injEq]
  by_cases hb : b = 0
  · subst hb; simp
  · have hne : ¬ ((0 : F) = (b.toNat : F)) := by
      intro heq
      apply hb
      exact UInt8.ext (u32Compat_byte_inj hc (byte_lt b) (by decide) (by simpa using heq.symm))
    simp [hb, hne]

omit [DecidableEq F] in
private theorem matchListWith_byte0 {α : Type*}
    {f : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hf : ∀ a (b : UInt8), f a (bv b) = .ok (if b = 0 then some [] else none)) :
    ∀ (xs : List α) (bs : List UInt8), xs.length = bs.length →
      matchListWith f xs (bs.map bv) = .ok (if bs.all (· == 0) then some [] else none)
  | [], [], _ => rfl
  | x :: xs, b :: bs, hlen => by
    simp only [List.map_cons, matchListWith, hf, bind, Except.bind, pure, Except.pure, List.all_cons]
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte, beq_self_eq_true, Bool.true_and,
        matchListWith_byte0 hf xs bs (Nat.succ.inj hlen)]
      split_ifs <;> rfl
    · have hbf : (b == 0) = false := beq_false_of_ne hb
      simp [hb, hbf]

/-- Matching `u64v c` against `[UInt8::BYTE_0; 8]` succeeds iff `c = 0`. -/
theorem match_zeros8_u64v (hc : U32.Compatible F) (lib : Blake3LibraryWorld world)
    (h : Heap F) (c : UInt64) :
    world.matchPattern [] h
        (.array (List.replicate 8 (.global "UInt8::BYTE_0" (some .field)))) (u64v c) =
      .ok (if c = 0 then some [] else none) := by
  let bs : List UInt8 := (List.range 8).map (u64b c)
  have hu64 : (u64v c : SourceValue F) = .tuple (bs.map bv) := by
    rw [u64v_eq]; rfl
  have hc0_iff : c = 0 ↔ bs.all (· == 0) = true := by
    simp only [bs, List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, beq_iff_eq]
    constructor
    · rintro rfl j _; simp [u64b]
    · intro hall
      have hp := u64_pack c
      rw [hall 0 (by omega), hall 1 (by omega), hall 2 (by omega), hall 3 (by omega),
          hall 4 (by omega), hall 5 (by omega), hall 6 (by omega), hall 7 (by omega)] at hp
      exact UInt64.toNat_inj.mp (by rw [← hp]; rfl)
  rw [hu64]
  change matchPatternWith world.constant world.constDepth [] h
    (.array (List.replicate 8 (.global "UInt8::BYTE_0" (some .field)))) (.tuple (bs.map bv)) = _
  rw [matchPatternWith]
  have hbslen : bs.length = 8 := by simp [bs]
  simp only [List.length_replicate, List.length_map, hbslen, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rw [matchListWith_byte0 (fun p b => by
    have hp : p.val = .global "UInt8::BYTE_0" (some .field) := List.eq_of_mem_replicate p.property
    rw [hp]; exact match_byte0_bv hc lib h b) _ _ (by simp [hbslen])]
  by_cases h0 : c = 0
  · simp [h0, hc0_iff.mp h0]
  · have hne : ¬ (bs.all (· == 0) = true) := fun h' => h0 (hc0_iff.mpr h')
    simp [h0, hne]

include hc lib in
theorem eval_u64_is_zero {c : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt64::is_zero" [u64v c] h r h') :
    r = .field (if c = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u64_is_zero rfl ev
  obtain ⟨v, hm, bs, armBody, evx, hsel, hbr⟩ := evalExpr_match_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evx
  rcases selectArm_cons_inv hsel with ⟨hmt, rfl⟩ | ⟨hnm, hsel2⟩
  · rw [match_zeros8_u64v hc lib] at hmt
    by_cases hc0 : c = 0
    · subst hc0
      simp only [↓reduceIte, Except.ok.injEq, Option.some.injEq] at hmt
      subst hmt
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hbr
      exact ⟨by simp, rfl⟩
    · simp [hc0] at hmt
  · rw [match_zeros8_u64v hc lib] at hnm
    have hc0 : c ≠ 0 := by intro e; subst e; simp at hnm
    rcases selectArm_cons_inv hsel2 with ⟨hmt2, rfl⟩ | ⟨_, hsel3⟩
    · simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
        Option.some.injEq] at hmt2
      subst hmt2
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hbr
      exact ⟨by simp [hc0], rfl⟩
    · exact False.elim (selectArm_nil_inv hsel3)

omit [DecidableEq F] in
private theorem u64v_succ (c : UInt64) {r0 r1 r2 r3 r4 r5 r6 r7 : Nat}
    (hr : U64.wrappingSuccBytes (u64b c 0).toNat (u64b c 1).toNat (u64b c 2).toNat
      (u64b c 3).toNat (u64b c 4).toNat (u64b c 5).toNat (u64b c 6).toNat (u64b c 7).toNat =
      (r0, r1, r2, r3, r4, r5, r6, r7)) :
    (u64v (c + 1) : SourceValue F) = .tuple
      [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F),
       .field (r4 : F), .field (r5 : F), .field (r6 : F), .field (r7 : F)] := by
  have sound := U64.wrapping_succ_sound (byte_lt (u64b c 0)) (byte_lt (u64b c 1))
    (byte_lt (u64b c 2)) (byte_lt (u64b c 3)) (byte_lt (u64b c 4)) (byte_lt (u64b c 5))
    (byte_lt (u64b c 6)) (byte_lt (u64b c 7))
  rw [hr] at sound
  simp only at sound
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hp⟩ := sound
  rw [u64_pack] at hp
  have hs : (c + 1).toNat = U64.pack r0 r1 r2 r3 r4 r5 r6 r7 := by
    rw [hp]; simp [UInt64.toNat_add, U64.base]
  have hd : ∀ (k : Nat), (u64b (c + 1) k).toNat =
      (U64.pack r0 r1 r2 r3 r4 r5 r6 r7) / 256 ^ k % 256 := fun k => by rw [u64b_toNat, hs]
  have d0 : (u64b (c + 1) 0).toNat = r0 := by rw [hd 0]; unfold U64.pack; omega
  have d1 : (u64b (c + 1) 1).toNat = r1 := by rw [hd 1]; unfold U64.pack; omega
  have d2 : (u64b (c + 1) 2).toNat = r2 := by rw [hd 2]; unfold U64.pack; omega
  have d3 : (u64b (c + 1) 3).toNat = r3 := by rw [hd 3]; unfold U64.pack; omega
  have d4 : (u64b (c + 1) 4).toNat = r4 := by rw [hd 4]; unfold U64.pack; omega
  have d5 : (u64b (c + 1) 5).toNat = r5 := by rw [hd 5]; unfold U64.pack; omega
  have d6 : (u64b (c + 1) 6).toNat = r6 := by rw [hd 6]; unfold U64.pack; omega
  have d7 : (u64b (c + 1) 7).toNat = r7 := by rw [hd 7]; unfold U64.pack; omega
  rw [u64v_eq]
  simp only [bv, d0, d1, d2, d3, d4, d5, d6, d7]

omit [DecidableEq F] in
private theorem hasNoControl_wrappingSuccArm (i : Nat) :
    hasNoControl (wrappingSuccArm (F := F) i) = true := by
  simp only [wrappingSuccArm, hasNoControl, hasNoControlList_iff, List.mem_map]
  rintro _ ⟨j, _, rfl⟩
  split_ifs <;> rfl

omit [DecidableEq F] in
private theorem hasNoControl_wrappingSuccMatch :
    ∀ k, hasNoControl (wrappingSuccMatch (F := F) k) = true
  | 0 => rfl
  | k + 1 => by
    simp only [wrappingSuccMatch, u8f, hasNoControl, hasNoControlList, hasNoControlArms,
      Bool.and_eq_true, Bool.and_true, true_and]
    exact ⟨hasNoControl_wrappingSuccMatch k, hasNoControl_wrappingSuccArm _⟩

private theorem evalExpr_wrappingSuccArm_inv (lib : Blake3LibraryWorld world)
    {locals : Environment F Nat} (c : UInt64)
    (hloc : ∀ j < 8, locals.find? (·.1 == s!"b{j}") = some (s!"b{j}", bv (u64b c j)))
    (i : Nat) (hi : i < 8) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (wrappingSuccArm i) h r h') :
    r = .tuple ((List.range 8).map fun j =>
      if j < i then (.field (0 : F) : SourceValue F)
      else if j = i then .field (((u64b c i).toNat + 1 : Nat) : F)
      else bv (u64b c j)) ∧ h' = h := by
  unfold wrappingSuccArm at ev
  refine evalExpr_array_map_inv (List.range 8) ?_ ev
  intro j hj h1 rv h2 ej
  have hjlt : j < 8 := List.mem_range.mp hj
  by_cases hlt : j < i
  · simp only [hlt, ↓reduceIte] at ej ⊢
    simpa using evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) ej
  · by_cases heq : j = i
    · subst heq
      simp only [hlt, ↓reduceIte, beq_self_eq_true] at ej
      simp only [hlt, ↓reduceIte]
      obtain ⟨va, _, eva, calFF⟩ := evalExpr_call1_inv ej
      obtain ⟨vl, vr, _, evl, evr, opAdd⟩ := evalExpr_binary_inv eva
      obtain ⟨vb, _, evb, calTF⟩ := evalExpr_call1_inv evl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hloc j hjlt) evb
      obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib calTF
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr
      obtain rfl := binop_add opAdd
      have hcast : ((u64b c j).toNat : F) + 1 = (((u64b c j).toNat + 1 : Nat) : F) := by push_cast; ring
      rw [hcast] at calFF
      exact eval_u8_from_field_lit lib calFF
    · have hbeq : (j == i) = false := beq_false_of_ne heq
      simp only [hlt, hbeq, ↓reduceIte, Bool.false_eq_true] at ej
      simp only [hlt, heq, ↓reduceIte]
      exact evalExpr_var_eq (hloc j hjlt) ej

private theorem evalExpr_wrappingSuccStep_inv (hc : U32.Compatible F)
    (lib : Blake3LibraryWorld world) {locals : Environment F Nat} (c : UInt64)
    (hloc : ∀ j < 8, locals.find? (·.1 == s!"b{j}") = some (s!"b{j}", bv (u64b c j)))
    {k : Nat} (hk : k < 8) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (wrappingSuccMatch (k + 1)) h r h') :
    let idx := 8 - (k + 1)
    ((u64b c idx).toNat = 255 ∧ EvalExpr world [] locals (wrappingSuccMatch k) h r h') ∨
    ((u64b c idx).toNat ≠ 255 ∧
      r = .tuple ((List.range 8).map fun j =>
        if j < idx then (.field (0 : F) : SourceValue F)
        else if j = idx then .field (((u64b c idx).toNat + 1 : Nat) : F)
        else bv (u64b c j)) ∧ h' = h) := by
  simp only [wrappingSuccMatch] at ev
  obtain ⟨v, hm, evScr, hbr⟩ := evalExpr_match_lit_wild_inv ev
  obtain ⟨vb, _, evb, calTF⟩ := evalExpr_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hloc (8 - (k + 1)) (by omega)) evb
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib calTF
  rcases hbr with ⟨heq, hb1⟩ | ⟨hne, hb2⟩
  · have h255 : (u64b c (8 - (k + 1))).toNat = 255 :=
      u32Compat_byte_inj hc (byte_lt _) (by omega) (by simpa using Value.field.inj heq)
    exact .inl ⟨h255, hb1⟩
  · have hne255 : (u64b c (8 - (k + 1))).toNat ≠ 255 := by
      intro e; apply hne; rw [bv, e]; simp
    obtain ⟨rfl, rfl⟩ := evalExpr_wrappingSuccArm_inv lib c hloc (8 - (k + 1)) (by omega) hb2
    exact .inr ⟨hne255, rfl, rfl⟩

include hc lib in
theorem eval_u64_wrapping_succ {c : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt64::wrapping_succ" [u64v c] h r h') :
    r = u64v (c + 1) ∧ h' = h := by
  have hnc : hasNoControl (u64WrappingSuccBody (F := F)) = true := by
    simp [u64WrappingSuccBody, hasNoControl, hasNoControl_wrappingSuccMatch]
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u64_wrapping_succ hnc ev
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, evb, k0⟩ := evalExpr_let_array8_inv body
  obtain ⟨hveq, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  rw [u64v_eq] at hveq
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hveq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hveq
  have hloc : ∀ j < 8,
      ([("b0", bv (u64b c 0)), ("b1", bv (u64b c 1)), ("b2", bv (u64b c 2)),
        ("b3", bv (u64b c 3)), ("b4", bv (u64b c 4)), ("b5", bv (u64b c 5)),
        ("b6", bv (u64b c 6)), ("b7", bv (u64b c 7)),
        ("bytes", u64v c)] : Environment F Nat).find? (·.1 == s!"b{j}") =
      some (s!"b{j}", bv (u64b c j)) := by
    intro j hj; interval_cases j <;> rfl
  rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 7) (by omega) k0 with ⟨e0, k1⟩ | ⟨ne0, rfl, rfl⟩
  · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 6) (by omega) k1 with ⟨e1, k2⟩ | ⟨ne1, rfl, rfl⟩
    · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 5) (by omega) k2 with ⟨e2, k3⟩ | ⟨ne2, rfl, rfl⟩
      · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 4) (by omega) k3 with ⟨e3, k4⟩ | ⟨ne3, rfl, rfl⟩
        · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 3) (by omega) k4 with ⟨e4, k5⟩ | ⟨ne4, rfl, rfl⟩
          · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 2) (by omega) k5 with ⟨e5, k6⟩ | ⟨ne5, rfl, rfl⟩
            · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 1) (by omega) k6 with ⟨e6, k7⟩ | ⟨ne6, rfl, rfl⟩
              · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 0) (by omega) k7 with ⟨e7, k8⟩ | ⟨ne7, rfl, rfl⟩
                · obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
                    g0, g1, g2, g3, g4, g5, g6, g7, rfl⟩ := evalExpr_array8_inv k8
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g0
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g1
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g2
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g3
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g4
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g5
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g6
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g7
                  refine ⟨?_, rfl⟩
                  rw [u64v_succ c (r0 := 0) (r1 := 0) (r2 := 0) (r3 := 0) (r4 := 0) (r5 := 0)
                    (r6 := 0) (r7 := 0) (by simp [U64.wrappingSuccBytes, e0, e1, e2, e3, e4, e5, e6, e7])]
                · refine ⟨?_, rfl⟩
                  rw [u64v_succ c (r0 := 0) (r1 := 0) (r2 := 0) (r3 := 0) (r4 := 0) (r5 := 0)
                    (r6 := 0) (r7 := (u64b c 7).toNat + 1)
                    (by simp [U64.wrappingSuccBytes, e0, e1, e2, e3, e4, e5, e6, ne7])]
                  simp [List.range_succ, bv]
              · refine ⟨?_, rfl⟩
                rw [u64v_succ c (r0 := 0) (r1 := 0) (r2 := 0) (r3 := 0) (r4 := 0) (r5 := 0)
                  (r6 := (u64b c 6).toNat + 1) (r7 := (u64b c 7).toNat)
                  (by simp [U64.wrappingSuccBytes, e0, e1, e2, e3, e4, e5, ne6])]
                simp [List.range_succ, bv]
            · refine ⟨?_, rfl⟩
              rw [u64v_succ c (r0 := 0) (r1 := 0) (r2 := 0) (r3 := 0) (r4 := 0)
                (r5 := (u64b c 5).toNat + 1) (r6 := (u64b c 6).toNat) (r7 := (u64b c 7).toNat)
                (by simp [U64.wrappingSuccBytes, e0, e1, e2, e3, e4, ne5])]
              simp [List.range_succ, bv]
          · refine ⟨?_, rfl⟩
            rw [u64v_succ c (r0 := 0) (r1 := 0) (r2 := 0) (r3 := 0)
              (r4 := (u64b c 4).toNat + 1) (r5 := (u64b c 5).toNat)
              (r6 := (u64b c 6).toNat) (r7 := (u64b c 7).toNat)
              (by simp [U64.wrappingSuccBytes, e0, e1, e2, e3, ne4])]
            simp [List.range_succ, bv]
        · refine ⟨?_, rfl⟩
          rw [u64v_succ c (r0 := 0) (r1 := 0) (r2 := 0)
            (r3 := (u64b c 3).toNat + 1) (r4 := (u64b c 4).toNat)
            (r5 := (u64b c 5).toNat) (r6 := (u64b c 6).toNat) (r7 := (u64b c 7).toNat)
            (by simp [U64.wrappingSuccBytes, e0, e1, e2, ne3])]
          simp [List.range_succ, bv]
      · refine ⟨?_, rfl⟩
        rw [u64v_succ c (r0 := 0) (r1 := 0)
          (r2 := (u64b c 2).toNat + 1) (r3 := (u64b c 3).toNat) (r4 := (u64b c 4).toNat)
          (r5 := (u64b c 5).toNat) (r6 := (u64b c 6).toNat) (r7 := (u64b c 7).toNat)
          (by simp [U64.wrappingSuccBytes, e0, e1, ne2])]
        simp [List.range_succ, bv]
    · refine ⟨?_, rfl⟩
      rw [u64v_succ c (r0 := 0)
        (r1 := (u64b c 1).toNat + 1) (r2 := (u64b c 2).toNat) (r3 := (u64b c 3).toNat)
        (r4 := (u64b c 4).toNat) (r5 := (u64b c 5).toNat) (r6 := (u64b c 6).toNat)
        (r7 := (u64b c 7).toNat) (by simp [U64.wrappingSuccBytes, e0, ne1])]
      simp [List.range_succ, bv]
  · refine ⟨?_, rfl⟩
    rw [u64v_succ c (r0 := (u64b c 0).toNat + 1) (r1 := (u64b c 1).toNat)
      (r2 := (u64b c 2).toNat) (r3 := (u64b c 3).toNat) (r4 := (u64b c 4).toNat)
      (r5 := (u64b c 5).toNat) (r6 := (u64b c 6).toNat) (r7 := (u64b c 7).toNat)
      (by simp [U64.wrappingSuccBytes, ne0])]
    simp [List.range_succ, bv]


/-! ### `Blake3::take_block` and `Blake3::bytes_to_block` -/

private theorem bNames_length : bNames.length = 64 := rfl

private theorem bNames_nodup : bNames.Nodup := by decide

private theorem l_notMem : "l" ∉ bNames := by decide

private theorem bNamesRev_eq : bNamesRev = bNames.reverse := rfl

private theorem bNames_eq_rev : bNamesRev.reverse = bNames := by
  rw [bNamesRev_eq, List.reverse_reverse]

private theorem mem_bNames_of_rev {pre bs : List String} {b : String}
    (h : pre.reverse ++ b :: bs = bNamesRev) : b ∈ bNames := by
  rw [← bNames_eq_rev, ← h]
  simp

private abbrev Bound (locals : Environment F Nat) (names : List String) (xs : List UInt8) : Prop :=
  List.Forall₂ (fun n x => locals.find? (·.1 == n) = some (n, bv x)) names xs

omit [DecidableEq F] in
private theorem bound_skip {locals : Environment F Nat} {names : List String} {xs : List UInt8}
    (pre : Environment F Nat) (hpre : ∀ n ∈ names, ∀ e ∈ pre, e.1 ≠ n)
    (hb : Bound locals names xs) : Bound (pre ++ locals) names xs := by
  induction hb with
  | nil => exact .nil
  | @cons n x ns xs' hx _ ih =>
    refine .cons ?_ (ih (fun n' hn' e he => hpre n' (List.mem_cons_of_mem _ hn') e he))
    rw [List.find?_append]
    have hnone : pre.find? (·.1 == n) = none :=
      List.find?_eq_none.mpr (fun e he => by simpa using hpre n List.mem_cons_self e he)
    rw [hnone]
    simpa using hx

private def words4 : List UInt8 → List (SourceValue F)
  | a :: b :: c :: d :: rest => w4 a b c d :: words4 rest
  | _ => []

omit [DecidableEq F] in
private theorem words4_length : ∀ (xs : List UInt8), (words4 (F := F) xs).length = xs.length / 4
  | a :: b :: c :: d :: rest => by simp [words4, words4_length rest]; omega
  | [] => by simp [words4]
  | [_] => by simp [words4]
  | [_, _] => by simp [words4]
  | [_, _, _] => by simp [words4]

omit [DecidableEq F] in
private theorem words4_length_getElem : ∀ (xs : List UInt8) (k : Nat) (h : k * 4 + 3 < xs.length),
    ∃ hk : k < (words4 (F := F) xs).length,
      (words4 (F := F) xs)[k] = w4 xs[k * 4] xs[k * 4 + 1] xs[k * 4 + 2] xs[k * 4 + 3]
  | a :: b :: c :: d :: rest, 0, _ => ⟨by simp [words4], rfl⟩
  | a :: b :: c :: d :: rest, k + 1, h => by
    obtain ⟨hk, e⟩ := words4_length_getElem rest k (by simp at h; omega)
    refine ⟨by simp [words4]; omega, ?_⟩
    simp only [words4]
    rw [List.getElem_cons_succ, e]
    have h0 : (a :: b :: c :: d :: rest)[(k + 1) * 4]'(by omega) = rest[k * 4]'(by simp at h; omega) := by
      simp [show (k + 1) * 4 = k * 4 + 4 by omega]
    have h1 : (a :: b :: c :: d :: rest)[(k + 1) * 4 + 1]'(by omega) = rest[k * 4 + 1]'(by simp at h; omega) := by
      simp [show (k + 1) * 4 + 1 = k * 4 + 5 by omega]
    have h2 : (a :: b :: c :: d :: rest)[(k + 1) * 4 + 2]'(by omega) = rest[k * 4 + 2]'(by simp at h; omega) := by
      simp [show (k + 1) * 4 + 2 = k * 4 + 6 by omega]
    have h3 : (a :: b :: c :: d :: rest)[(k + 1) * 4 + 3]'(by omega) = rest[k * 4 + 3]'(by simp at h; omega) := by
      simp [show (k + 1) * 4 + 3 = k * 4 + 7 by omega]
    rw [h0, h1, h2, h3]
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | [_, _], _, h => by simp at h
  | [_, _, _], _, h => by simp at h

private theorem bytesWord_four (xs : List UInt8) (k : Nat) (hk : k * 4 + 3 < xs.length) :
    Blake3.Pure.bytesWord (Vector.ofFn fun b : Fin 4 => xs.toArray[k * 4 + b.val]?.getD 0) =
      Aiur.Library.Blake3.wordOfBytes xs[k * 4] xs[k * 4 + 1] xs[k * 4 + 2] xs[k * 4 + 3] := by
  rw [← Aiur.Library.Blake3.bytesWord_eq_wordOfBytes]
  congr 1
  ext b hb
  simp only [Vector.getElem_ofFn]
  interval_cases b
  · simp [List.getElem?_eq_getElem (show k * 4 < xs.length by omega)]
  · simp [List.getElem?_eq_getElem (show k * 4 + 1 < xs.length by omega)]
  · simp [List.getElem?_eq_getElem (show k * 4 + 2 < xs.length by omega)]
  · simp [List.getElem?_eq_getElem (show k * 4 + 3 < xs.length by omega)]

omit [DecidableEq F] in
private theorem words4_eq (xs : List UInt8) (hx : xs.length = 64) :
    (.tuple (words4 xs) : SourceValue F) = vecV (Blake3.Pure.blockWords xs) := by
  rw [vecV]
  congr 1
  apply List.ext_getElem (by simp [words4_length, hx])
  intro k h1 h2
  have hk : k * 4 + 3 < xs.length := by rw [words4_length, hx] at h1; omega
  obtain ⟨_, e⟩ := words4_length_getElem (F := F) xs k hk
  rw [e, List.getElem_ofFn]
  simp only [Blake3.Pure.blockWords, Vector.getElem_ofFn, Fin.getElem_fin]
  rw [bytesWord_four xs k hk, wv_wordOfBytes]

omit [Field F] [DecidableEq F] in
private theorem hasNoControl_fbCalls : ∀ ns, hasNoControlList (fbCalls (F := F) ns) = true
  | [] | [_] | [_, _] | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: rest => by
    simp only [fbCalls, hasNoControlList, hasNoControl, Bool.and_true, Bool.true_and]
    exact hasNoControl_fbCalls rest

omit [Field F] [DecidableEq F] in
private theorem hasNoControl_tbFrom : ∀ bs scr, hasNoControl (tbFrom (F := F) bs scr) = true
  | [], _ => by
    simp only [tbFrom, tbFull, hasNoControl, hasNoControlList, Bool.and_true]
    exact hasNoControl_fbCalls bNames
  | _ :: bs, _ => by
    simp only [tbFrom, hasNoControl, hasNoControlList, hasNoControlArms, Bool.and_true, Bool.true_and]
    exact hasNoControl_tbFrom bs "l"

omit [Field F] [DecidableEq F] in
private theorem hasNoControl_bbFrom : ∀ bs scr, hasNoControl (bbFrom (F := F) bs scr) = true
  | [], _ => by
    simp only [bbFrom, hasNoControl]
    exact hasNoControl_fbCalls bNames
  | _ :: [], _ => by
    simp only [bbFrom, hasNoControl, Bool.true_and]
    exact hasNoControl_fbCalls bNames
  | _ :: c :: bs, _ => by
    simp only [bbFrom, hasNoControl, Bool.true_and]
    exact hasNoControl_bbFrom (c :: bs) "l"

private theorem fbCall_inv (lib : Blake3LibraryWorld world) {locals : Environment F Nat}
    {a b c d : String} {x0 x1 x2 x3 : UInt8}
    (h0 : locals.find? (·.1 == a) = some (a, bv x0))
    (h1 : locals.find? (·.1 == b) = some (b, bv x1))
    (h2 : locals.find? (·.1 == c) = some (c, bv x2))
    (h3 : locals.find? (·.1 == d) = some (d, bv x3))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.call "UInt32::from_bytes" (some []) [.array [.var a, .var b, .var c, .var d]]) h r h') :
    r = w4 x0 x1 x2 x3 ∧ h' = h := by
  obtain ⟨va, _, eva, cal⟩ := evalExpr_call1_inv ev
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h0 e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h1 e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h2 e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h3 e3
  exact eval_u32_from_bytes lib cal

private theorem fbCalls_inv (lib : Blake3LibraryWorld world) :
    ∀ (names : List String) (xs : List UInt8) {locals : Environment F Nat},
      Bound locals names xs → ∀ {h h' : Heap F} {vs : List (SourceValue F)},
        EvalArgs world [] locals (fbCalls names) h vs h' →
        vs = words4 xs ∧ h' = h
  | [], _, _, hb, _, _, _, ev => by
    cases hb; cases ev; exact ⟨rfl, rfl⟩
  | [_], _, _, hb, _, _, _, ev => by
    cases ev; rcases hb with _ | ⟨_, hb⟩; rcases hb with ⟨⟩; exact ⟨rfl, rfl⟩
  | [_, _], _, _, hb, _, _, _, ev => by
    cases ev; rcases hb with _ | ⟨_, hb⟩; rcases hb with _ | ⟨_, hb⟩; rcases hb with ⟨⟩
    exact ⟨rfl, rfl⟩
  | [_, _, _], _, _, hb, _, _, _, ev => by
    cases ev; rcases hb with _ | ⟨_, hb⟩; rcases hb with _ | ⟨_, hb⟩
    rcases hb with _ | ⟨_, hb⟩; rcases hb with ⟨⟩; exact ⟨rfl, rfl⟩
  | _ :: _ :: _ :: _ :: rest, _, _, hb, _, _, _, ev => by
    rcases hb with _ | ⟨h0, hb⟩
    rcases hb with _ | ⟨h1, hb⟩
    rcases hb with _ | ⟨h2, hb⟩
    rcases hb with _ | ⟨h3, hb⟩
    cases ev with
    | cons dv av =>
      obtain ⟨rfl, rfl⟩ := fbCall_inv lib h0 h1 h2 h3 dv
      obtain ⟨rfl, rfl⟩ := fbCalls_inv lib rest _ hb av
      exact ⟨rfl, rfl⟩

private theorem tbLevel_inv {locals : Environment F Nat} {scr b : String} {bs : List String}
    {ptr : SourceValue F} {bytes : List UInt8} {h h' : Heap F} {r : SourceValue F}
    (hscr : locals.find? (·.1 == scr) = some (scr, ptr))
    (hrep : Stream h bytes ptr)
    (ev : EvalExpr world [] locals (tbFrom (b :: bs) scr) h r h') :
    (bytes = [] ∧ r = .construct "Blake3::BlockRead" "Short" [] ∧ h' = h) ∨
    (∃ x xs tail, bytes = x :: xs ∧ Stream h xs tail ∧
      EvalExpr world [] ([(b, bv x), ("l", tail)] ++ locals) (tbFrom bs "l") h r h') := by
  simp only [tbFrom] at ev
  obtain ⟨v, _, bnd, body, dx, sel, db⟩ := evalExpr_match_inv ev
  obtain ⟨p, dp, ld⟩ := evalExpr_load_inv dx
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscr dp
  rcases stream_inv hrep ld with ⟨rfl, rfl⟩ | ⟨x, xs, tail, rfl, rfl, htail⟩
  · rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, _⟩
    · rw [nilPat, match_construct0_same _ _ node_ctor] at mt
      cases mt
      obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv db
      exact .inl ⟨rfl, rfl, rfl⟩
    · rw [nilPat, match_construct0_same _ _ node_ctor] at nm
      cases nm
  · rcases selectArm_cons_inv sel with ⟨mt, _⟩ | ⟨_, sel2⟩
    · rw [nilPat, match_construct_ne_ctor _ _ (by decide)] at mt
      cases mt
    · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨_, sel3⟩
      · rw [consPat, match_construct2_bind _ _ node_ctor] at mt2
        cases mt2
        exact .inr ⟨x, xs, tail, rfl, htail, db⟩
      · exact False.elim (selectArm_nil_inv sel3)

private theorem tbFull_inv (lib : Blake3LibraryWorld world) {locals : Environment F Nat}
    {xs : List UInt8} (hb : Bound locals bNames xs)
    {ptr : SourceValue F} (hl : locals.find? (·.1 == "l") = some ("l", ptr))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals tbFull h r h') :
    r = .construct "Blake3::BlockRead" "Full" [.tuple (words4 xs), ptr] ∧ h' = h := by
  obtain ⟨v1, v2, _, d1, d2, rfl⟩ := evalExpr_construct2_inv ev
  cases d1 with
  | array aw =>
    obtain ⟨rfl, rfl⟩ := fbCalls_inv lib bNames xs hb aw
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl d2
    exact ⟨rfl, rfl⟩

private theorem tbFrom_inv (lib : Blake3LibraryWorld world) :
    ∀ (bs pre : List String) (ys : List UInt8) {locals : Environment F Nat}
      {scr : String} {ptr : SourceValue F} {bytes : List UInt8} {h h' : Heap F} {r : SourceValue F},
      pre.reverse ++ bs = bNames → (bs = [] → scr = "l") → Bound locals pre ys →
      locals.find? (·.1 == scr) = some (scr, ptr) → Stream h bytes ptr →
      EvalExpr world [] locals (tbFrom bs scr) h r h' →
      h' = h ∧ ((bytes.length < bs.length ∧ r = .construct "Blake3::BlockRead" "Short" []) ∨
        (bs.length ≤ bytes.length ∧ ∃ tail,
          r = .construct "Blake3::BlockRead" "Full"
            [.tuple (words4 (ys.reverse ++ bytes.take bs.length)), tail] ∧
          Stream h (bytes.drop bs.length) tail))
  | [], pre, ys, locals, scr, ptr, bytes, h, h', r, hpre, hscr, hb, hl, hs, ev => by
    obtain rfl := hscr rfl
    simp only [List.append_nil] at hpre
    have hb' : Bound locals bNames ys.reverse := by
      rw [← hpre]; exact List.forall₂_reverse_iff.mpr hb
    simp only [tbFrom] at ev
    obtain ⟨rfl, rfl⟩ := tbFull_inv lib hb' hl ev
    exact ⟨rfl, .inr ⟨by simp, ptr, by simp, by simpa using hs⟩⟩
  | b :: bs, pre, ys, locals, scr, ptr, bytes, h, h', r, hpre, _, hb, hl, hs, ev => by
    rcases tbLevel_inv hl hs ev with ⟨rfl, rfl, rfl⟩ | ⟨x, xs, tail, rfl, htail, db⟩
    · exact ⟨rfl, .inl ⟨by simp, rfl⟩⟩
    · have hnd : (pre.reverse ++ b :: bs).Nodup := by rw [hpre]; exact bNames_nodup
      have hbpre : b ∉ pre := fun hm =>
        (List.nodup_append.mp hnd).2.2 b (List.mem_reverse.mpr hm) b List.mem_cons_self rfl
      have hbmem : b ∈ bNames := by rw [← hpre]; simp
      have hbl : b ≠ "l" := fun e => l_notMem (e ▸ hbmem)
      have hlpre : "l" ∉ pre := fun hm => by
        apply l_notMem; rw [← hpre]; exact List.mem_append_left _ (List.mem_reverse.mpr hm)
      have hb2 : Bound ([(b, bv x), ("l", tail)] ++ locals) (b :: pre) (x :: ys) := by
        refine .cons (by simp) (bound_skip _ ?_ hb)
        intro n hn e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · intro e'; simp only at e'; exact hbpre (e' ▸ hn)
        · intro e'; simp only at e'; exact hlpre (e' ▸ hn)
      obtain ⟨rfl, hres⟩ := tbFrom_inv lib bs (b :: pre) (x :: ys) (by simpa using hpre)
        (fun _ => rfl) hb2 (by simp [hbl]) htail db
      refine ⟨rfl, ?_⟩
      rcases hres with ⟨hlt, rfl⟩ | ⟨hle, tl, rfl, htl⟩
      · exact .inl ⟨by simp; omega, rfl⟩
      · exact .inr ⟨by simp; omega, tl, by simp, by simpa using htl⟩

include lib in
/-- **`Blake3::take_block`**: reads the first 64 bytes as `blockWords` and returns the remaining
stream, or `Short` when fewer than 64 bytes remain. -/
theorem eval_take_block {inp r : SourceValue F} {bytes : List UInt8} {h h' : Heap F}
    (hs : Stream h bytes inp) (ev : EvalFn world "Blake3::take_block" [inp] h r h') :
    h' = h ∧ ((bytes.length < 64 ∧ r = .construct "Blake3::BlockRead" "Short" []) ∨
      (64 ≤ bytes.length ∧ ∃ tail,
        r = .construct "Blake3::BlockRead" "Full"
          [vecV (Blake3.Pure.blockWords (bytes.take 64)), tail] ∧
        Stream h (bytes.drop 64) tail)) := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_take_block (hasNoControl_tbFrom bNames "input") ev
  obtain ⟨rfl, hres⟩ := tbFrom_inv lib bNames [] [] (by rfl) (by simp [bNames]) .nil (by simp) hs body
  refine ⟨rfl, ?_⟩
  rw [bNames_length] at hres
  rcases hres with ⟨hlt, rfl⟩ | ⟨hle, tl, rfl, htl⟩
  · exact .inl ⟨hlt, rfl⟩
  · refine .inr ⟨hle, tl, ?_, htl⟩
    rw [List.reverse_nil, List.nil_append, words4_eq (bytes.take 64) (by simp; omega)]

private theorem bbFrom_inv (lib : Blake3LibraryWorld world) :
    ∀ (bs pre : List String) (ys : List UInt8) {locals : Environment F Nat}
      {scr : String} {ptr : SourceValue F} {bytes : List UInt8} {h h' : Heap F} {r : SourceValue F},
      bs ≠ [] → pre.reverse ++ bs = bNamesRev → Bound locals pre ys →
      locals.find? (·.1 == scr) = some (scr, ptr) → Stream h bytes ptr →
      EvalExpr world [] locals (bbFrom bs scr) h r h' →
      h' = h ∧ bs.length ≤ bytes.length ∧
        r = .tuple (words4 ((bytes.take bs.length).reverse ++ ys))
  | [], _, _, _, _, _, _, _, _, _, hne, _, _, _, _, _ => absurd rfl hne
  | [b], pre, ys, locals, scr, ptr, bytes, h, h', r, _, hpre, hb, hl, hs, ev => by
    simp only [bbFrom] at ev
    obtain ⟨v, _, bnd, dx, mt, db⟩ := evalExpr_let_inv ev
    obtain ⟨p, dp, ld⟩ := evalExpr_load_inv dx
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl dp
    rcases stream_inv hs ld with ⟨rfl, rfl⟩ | ⟨x, xs, tail, rfl, rfl, _⟩
    · rw [conswPat, match_construct_ne_ctor _ _ (by decide)] at mt
      cases mt
    · rw [conswPat, match_construct2_bind_wild _ _ node_ctor] at mt
      cases mt
      have hpre' : b :: pre = bNames := by rw [← bNames_eq_rev, ← hpre]; simp
      have hbpre : b ∉ pre := (List.nodup_cons.mp (by rw [hpre']; exact bNames_nodup)).1
      have hb2 : Bound ([(b, bv x)] ++ locals) bNames (x :: ys) := by
        rw [← hpre']
        refine .cons (by simp) (bound_skip _ ?_ hb)
        intro n hn e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        intro e'; simp only at e'; exact hbpre (e' ▸ hn)
      cases db with
      | array aw =>
        obtain ⟨rfl, rfl⟩ := fbCalls_inv lib bNames (x :: ys) hb2 aw
        exact ⟨rfl, by simp, by simp⟩
  | b :: c :: bs, pre, ys, locals, scr, ptr, bytes, h, h', r, _, hpre, hb, hl, hs, ev => by
    simp only [bbFrom] at ev
    obtain ⟨v, _, bnd, dx, mt, db⟩ := evalExpr_let_inv ev
    obtain ⟨p, dp, ld⟩ := evalExpr_load_inv dx
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl dp
    rcases stream_inv hs ld with ⟨rfl, rfl⟩ | ⟨x, xs, tail, rfl, rfl, htail⟩
    · rw [consPat, match_construct_ne_ctor _ _ (by decide)] at mt
      cases mt
    · rw [consPat, match_construct2_bind _ _ node_ctor] at mt
      cases mt
      have hnd : (pre.reverse ++ b :: c :: bs).Nodup := by
        rw [hpre, bNamesRev_eq]; exact List.nodup_reverse.mpr bNames_nodup
      have hbpre : b ∉ pre := fun hm =>
        (List.nodup_append.mp hnd).2.2 b (List.mem_reverse.mpr hm) b List.mem_cons_self rfl
      have hbmem : b ∈ bNames := mem_bNames_of_rev hpre
      have hbl : b ≠ "l" := fun e => l_notMem (e ▸ hbmem)
      have hlpre : "l" ∉ pre := fun hm => by
        apply l_notMem; rw [← bNames_eq_rev, ← hpre]; simp [hm]
      have hb2 : Bound ([(b, bv x), ("l", tail)] ++ locals) (b :: pre) (x :: ys) := by
        refine .cons (by simp) (bound_skip _ ?_ hb)
        intro n hn e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · intro e'; simp only at e'; exact hbpre (e' ▸ hn)
        · intro e'; simp only at e'; exact hlpre (e' ▸ hn)
      obtain ⟨rfl, hle, rfl⟩ := bbFrom_inv lib (c :: bs) (b :: pre) (x :: ys) (by simp)
        (by simpa using hpre) hb2 (by simp [hbl]) htail db
      exact ⟨rfl, by simp at hle ⊢; omega, by simp⟩

include lib in
/-- **`Blake3::bytes_to_block`**: converts the first 64 bytes of a reversed byte accumulator
stream into `Blake3.Pure.blockWords`. -/
theorem eval_bytes_to_block {acc r : SourceValue F} {bytes : List UInt8} {h h' : Heap F}
    (hs : Stream h bytes acc) (ev : EvalFn world "Blake3::bytes_to_block" [acc] h r h') :
    h' = h ∧ 64 ≤ bytes.length ∧ r = vecV (Blake3.Pure.blockWords (bytes.take 64).reverse) := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_bytes_to_block
    (hasNoControl_bbFrom bNamesRev "byte_acc") ev
  obtain ⟨rfl, hle, rfl⟩ := bbFrom_inv lib bNamesRev [] [] (by simp [bNamesRev, bNames]) (by rfl)
    .nil (by simp) hs body
  have hlen : bNamesRev.length = 64 := rfl
  rw [hlen] at hle ⊢
  refine ⟨rfl, hle, ?_⟩
  rw [List.append_nil, words4_eq (bytes.take 64).reverse (by simp; omega)]

/-! ### `Blake3::pad_block` -/

include hc lib in
/-- **`Blake3::pad_block(acc, n)`**: prepends `n` zero bytes onto `acc` (for `n < 1024`). -/
theorem eval_pad_block :
    ∀ (n : Nat) {acc r : SourceValue F} {bytes : List UInt8} {h h' : Heap F},
      n < 1024 → Stream h bytes acc →
      EvalFn world "Blake3::pad_block" [acc, .field (n : F)] h r h' →
      Heap.Extends h h' ∧ Stream h' (List.replicate n 0 ++ bytes) r
  | 0, acc, r, bytes, h, h', _, hs, ev => by
    obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_pad_block rfl ev
    obtain ⟨vn, _, evn, hbr⟩ := evalExpr_match_lit_wild_inv body
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evn
    rcases hbr with ⟨_, hb0⟩ | ⟨hne, _⟩
    · obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) hb0
      exact ⟨Heap.Extends.refl _, by simpa using hs⟩
    · exact absurd (by simp) hne
  | n + 1, acc, r, bytes, h, h', hn, hs, ev => by
    obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_pad_block rfl ev
    obtain ⟨vn, _, evn, hbr⟩ := evalExpr_match_lit_wild_inv body
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evn
    rcases hbr with ⟨heq0, _⟩ | ⟨_, hbW⟩
    · have h0 : n + 1 = 0 :=
        u32Compat_small_inj hc hn (by omega) (by push_cast; exact Value.field.inj heq0)
      omega
    · obtain ⟨v1, v2, _, _, ev1, ev2, calRec⟩ := evalExpr_call2_inv hbW
      obtain ⟨vc, _, evc, rfl, rfl⟩ := evalExpr_store_inv ev1
      obtain ⟨vb0, vacc, _, evb0, evacc, rfl⟩ := evalExpr_construct_stream2_inv evc
      obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) evb0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evacc
      obtain ⟨vn', v1', _, evn', ev1', opSub⟩ := evalExpr_binary_inv ev2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evn'
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1'
      obtain rfl := binop_sub opSub
      have hcast : (n : F) + 1 - 1 = (n : F) := by ring
      have hbv0 : (Value.field ((0 : Nat) : F) : SourceValue F) = bv 0 := by simp [bv]
      rw [type_construct, hbv0, hcast] at calRec
      obtain ⟨ext, hr⟩ := eval_pad_block n (by omega) (stream_cons_snoc (x := 0) hs) calRec
      refine ⟨(Heap.Extends.snoc _ _).trans ext, ?_⟩
      simpa [List.replicate_succ'] using hr


private theorem bIdx_ne_digest (n : Nat) (hn : n < 8) : (s!"b{n}" == "digest") = false := by
  have hall : ((List.range 8).all fun i => !(s!"b{i}" == "digest")) = true := by decide
  have := List.all_eq_true.mp hall n (List.mem_range.mpr hn)
  simpa using this

private theorem bIdx_ne_raw (n : Nat) (hn : n < 32) : (s!"b{n}" == "raw") = false := by
  have hall : ((List.range 32).all fun i => !(s!"b{i}" == "raw")) = true := by decide
  have := List.all_eq_true.mp hall n (List.mem_range.mpr hn)
  simpa using this


omit [DecidableEq F] in
private theorem proj_wv (w : UInt32) (j : Nat) (hj : j < 4) :
    projectValue (wv (F := F) w) j = .ok (bv (Blake3.Pure.wordBytes w)[j]) := by
  interval_cases j <;> rfl

private theorem evalExpr_digestBytesGo_inv (lib : Blake3LibraryWorld world) {cv : Blake3.Pure.CV} :
    ∀ (k : Nat) (hk : k ≤ 8) {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      locals.find? (·.1 == "digest") = some ("digest", vecV cv) →
      (∀ i (hi : i < 8 - k), locals.find? (·.1 == s!"b{i}") = some (s!"b{i}", wv cv[i])) →
      EvalExpr world [] locals (digestBytesGo k) h r h' →
      r = digestV (Blake3.Pure.cvBytes cv) ∧ h' = h
  | 0, _, locals, h, h', r, _, hb, ev => by
    simp only [digestBytesGo] at ev
    obtain ⟨rfl, rfl⟩ := evalExpr_array_map_inv (List.range 32)
      (g := fun i => if hi : i < 32 then bv (Blake3.Pure.wordBytes cv[i / 4])[i % 4] else .tuple [])
      (fun i hi h1 rv h2 ei => by
        have hilt : i < 32 := List.mem_range.mp hi
        simp only [hilt, ↓reduceDIte]
        obtain ⟨vb, evb, pr⟩ := evalExpr_index_inv ei
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hb (i / 4) (by omega)) evb
        exact ⟨(Except.ok.inj ((proj_wv cv[i / 4] (i % 4) (Nat.mod_lt i (by omega))).symm.trans pr)).symm, rfl⟩) ev
    refine ⟨?_, rfl⟩
    unfold digestV
    exact congrArg Value.tuple (List.ext_getElem (by simp) fun i h1 _ => by
      simp only [List.length_map, List.length_range] at h1
      simp [h1, Blake3.Pure.cvBytes])
  | k + 1, hk, locals, h, h', r, hdig, hb, ev => by
    simp only [digestBytesGo] at ev
    set idx := 8 - (k + 1)
    obtain ⟨vb, _, evb, kb⟩ := evalExpr_let_bind_inv ev
    obtain ⟨vw, _, evw, calTB⟩ := evalExpr_call1_inv evb
    obtain ⟨vd, evd, pr⟩ := evalExpr_index_inv evw
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hdig evd
    obtain rfl := Except.ok.inj ((proj_vecV cv idx (by omega)).symm.trans pr)
    obtain ⟨rfl, rfl⟩ := eval_u32_to_bytes lib calTB
    have hdig' : ((s!"b{idx}", wv (cv[idx]'(by omega))) :: locals).find? (·.1 == "digest") =
        some ("digest", vecV cv) := by
      simp only [List.find?_cons, bIdx_ne_digest idx (by omega), hdig]
    have hb' : ∀ i (hi : i < 8 - k),
        ((s!"b{idx}", wv (cv[idx]'(by omega))) :: locals).find? (·.1 == s!"b{i}") =
          some (s!"b{i}", wv cv[i]) := by
      intro i hi
      by_cases heq : i = idx
      · subst heq; simp
      · simp only [List.find?_cons, bIdx_ne_bIdx (by omega) (by omega) (Ne.symm heq),
          hb i (by omega)]
    exact evalExpr_digestBytesGo_inv lib k (by omega) hdig' hb' kb

include lib in
/-- **`Blake3::digest_bytes`**: unpacks an 8-word chaining value into its 32 little-endian bytes
(`Blake3.Pure.cvBytes`). -/
theorem eval_digest_bytes {cv : Blake3.Pure.CV} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::digest_bytes" [vecV cv] h r h') :
    r = digestV (Blake3.Pure.cvBytes cv) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_digest_bytes rfl ev
  exact evalExpr_digestBytesGo_inv lib 8 (by omega) (by simp) (fun _ hi => by omega) body

private theorem evalArgs_map_exists {α : Type*} {locals : Environment F Nat}
    {f : α → Aiur.Generic.Expr F} {P : α → SourceValue F → Prop}
    (xs : List α)
    (heach : ∀ x ∈ xs, ∀ h r h', EvalExpr world [] locals (f x) h r h' → P x r ∧ h' = h)
    {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals (xs.map f) h vs h') :
    List.Forall₂ P xs vs ∧ h' = h := by
  induction xs generalizing h vs with
  | nil => cases ev; exact ⟨.nil, rfl⟩
  | cons x tl ih =>
    cases ev with
    | cons hd tlEv =>
      obtain ⟨hx, rfl⟩ := heach x List.mem_cons_self _ _ _ hd
      obtain ⟨htl, rfl⟩ := ih (fun y hy => heach y (List.mem_cons_of_mem _ hy)) tlEv
      exact ⟨.cons hx htl, rfl⟩

include lib in
/-- **`Blake3::address_to_fields`**: reads the 32 entries of its input as field elements
(`UInt8::to_field` is the identity on a byte value). -/
theorem eval_address_to_fields {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::address_to_fields" [x] h r h') :
    h' = h ∧ ∃ (l : List (SourceValue F)) (hl : l.length = 32), r = .tuple l ∧
      ∀ i (hi : i < 32), projectValue x i = .ok (l[i]'(hl ▸ hi)) := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_address_to_fields rfl ev
  cases body with
  | array hargs =>
    obtain ⟨hrel, rfl⟩ := evalArgs_map_exists (List.range 32)
      (P := fun i v => projectValue x i = .ok v)
      (fun i _ h1 rv h2 ei => by
        obtain ⟨vi, _, evi, cal⟩ := evalExpr_call1_inv ei
        obtain ⟨vt, evt, pr⟩ := evalExpr_index_inv evi
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt
        obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib cal
        exact ⟨pr, rfl⟩) hargs
    have hlen : _ = 32 := (List.forall₂_iff_get.mp hrel).1.symm.trans (List.length_range (n := 32))
    refine ⟨rfl, _, hlen, rfl, ?_⟩
    intro i hi
    have hget := (List.forall₂_iff_get.mp hrel).2 i (by simp [hi]) (by omega)
    simpa [List.getElem_range] using hget

include lib in
/-- **`Blake3::address_to_fields` on a represented 32-byte digest**: equals
`Aiur.Library.Blake3.addressToFields F addr`. -/
theorem eval_address_to_fields_digestV {addr : Blake3.Pure.Digest} {r : SourceValue F}
    {h h' : Heap F} (ev : EvalFn world "Blake3::address_to_fields" [digestV addr] h r h') :
    r = .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field) ∧ h' = h := by
  obtain ⟨rfl, l, hlen, rfl, hproj⟩ := eval_address_to_fields lib ev
  refine ⟨?_, rfl⟩
  exact congrArg Value.tuple (List.ext_getElem (by simp [hlen]) fun i h1 _ => by
    have hi : i < 32 := by omega
    have hli : l[i] = bv addr[i] :=
      (Except.ok.inj ((proj_digestV addr i hi).symm.trans (hproj i hi))).symm
    rw [hli]
    simp [bv, Aiur.Library.Blake3.addressToFields])

private theorem evalExpr_addrFromFieldsGo_inv (lib : Blake3LibraryWorld world)
    {raw : SourceValue F} :
    ∀ (k : Nat) (hk : k ≤ 16) (acc : List UInt8),
      acc.length = 2 * (16 - k) →
      (∀ i (hi : i < acc.length), projectValue raw i = .ok (bv acc[i])) →
      ∀ {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
        locals.find? (·.1 == "raw") = some ("raw", raw) →
        (∀ i (hi : i < acc.length), locals.find? (·.1 == s!"b{i}") = some (s!"b{i}", bv acc[i])) →
        EvalExpr world [] locals (addrFromFieldsGo k) h r h' →
        ∃ d : Blake3.Pure.Digest, r = digestV d ∧
          (∀ i (hi : i < 32), projectValue raw i = .ok (bv d[i])) ∧ h' = h
  | 0, _, acc, hlen, hpr, locals, h, h', r, _, hb, ev => by
    simp only [addrFromFieldsGo] at ev
    have h32 : acc.length = 32 := by omega
    let d : Blake3.Pure.Digest := Vector.ofFn fun i : Fin 32 => acc[i.val]'(by omega)
    obtain ⟨rfl, rfl⟩ := evalExpr_array_map_inv (List.range 32)
      (g := fun i => if hi : i < 32 then bv d[i] else .tuple [])
      (fun i hi _ _ _ ei => by
        have hilt : i < 32 := List.mem_range.mp hi
        simp only [hilt, ↓reduceDIte, d, Vector.getElem_ofFn]
        exact evalExpr_var_eq (hb i (by omega)) ei) ev
    refine ⟨d, ?_, ?_, rfl⟩
    · unfold digestV
      exact congrArg Value.tuple (List.ext_getElem (by simp) fun i h1 _ => by
        simp only [List.length_map, List.length_range] at h1
        simp [h1])
    · intro i hi
      simp only [d, Vector.getElem_ofFn]
      exact hpr i (by omega)
  | k + 1, hk, acc, hlen, hpr, locals, h, h', r, hraw, hb, ev => by
    simp only [addrFromFieldsGo] at ev
    set idx := 16 - (k + 1)
    set i0 := 2 * idx
    set i1 := 2 * idx + 1
    obtain ⟨vb0, vb1, _, evPair, kb⟩ := evalExpr_let_tuple2_inv ev
    obtain ⟨v0, v1, _, _, ev0, ev1, calFF⟩ := evalExpr_call2_inv evPair
    obtain ⟨vr0, evr0, pr0⟩ := evalExpr_index_inv ev0
    obtain ⟨he0, rfl⟩ := evalExpr_var_eq hraw evr0
    rw [he0] at pr0
    obtain ⟨vr1, evr1, pr1⟩ := evalExpr_index_inv ev1
    obtain ⟨he1, rfl⟩ := evalExpr_var_eq hraw evr1
    rw [he1] at pr1
    obtain ⟨c0, c1, rfl, rfl, hpair, rfl⟩ := eval_u8_from_fields lib calFF
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have hlen' : (acc ++ [c0, c1]).length = 2 * (16 - k) := by simp [hlen]; omega
    have hpr' : ∀ i (hi : i < (acc ++ [c0, c1]).length),
        projectValue raw i = .ok (bv (acc ++ [c0, c1])[i]) := by
      intro i hi
      by_cases hlt : i < acc.length
      · rw [List.getElem_append_left hlt]; exact hpr i hlt
      · rw [List.getElem_append_right (by omega)]
        by_cases h0 : i = i0
        · subst h0
          have he0 : i0 - acc.length = 0 := by omega
          simpa [he0] using pr0
        · have h1 : i = i1 := by simp [hlen] at hi; omega
          subst h1
          have he1 : i1 - acc.length = 1 := by omega
          simpa [he1] using pr1
    have hraw' : ((s!"b{i0}", bv (F := F) c0) :: (s!"b{i1}", bv c1) :: locals).find? (·.1 == "raw") =
        some ("raw", raw) := by
      simp only [List.find?_cons, bIdx_ne_raw i0 (by omega), bIdx_ne_raw i1 (by omega), hraw]
    have hb' : ∀ i (hi : i < (acc ++ [c0, c1]).length),
        ((s!"b{i0}", bv (F := F) c0) :: (s!"b{i1}", bv c1) :: locals).find? (·.1 == s!"b{i}") =
          some (s!"b{i}", bv (acc ++ [c0, c1])[i]) := by
      intro i hi
      by_cases h0 : i = i0
      · subst h0
        have he0 : (acc ++ [c0, c1])[i0]'(by omega) = c0 := by
          rw [List.getElem_append_right (by omega)]; simp [show i0 - acc.length = 0 by omega]
        simp [he0]
      · by_cases h1 : i = i1
        · subst h1
          have he1 : (acc ++ [c0, c1])[i1]'(by omega) = c1 := by
            rw [List.getElem_append_right (by omega)]; simp [show i1 - acc.length = 1 by omega]
          simp only [List.find?_cons, bIdx_ne_bIdx (by omega) (by omega) (Ne.symm h0),
            beq_self_eq_true, he1]
        · have hlt : i < acc.length := by simp [hlen] at hi; omega
          rw [List.getElem_append_left hlt]
          simp only [List.find?_cons,
            bIdx_ne_bIdx (by omega) (by omega) (Ne.symm h0),
            bIdx_ne_bIdx (by omega) (by omega) (Ne.symm h1),
            hb i hlt]
    exact evalExpr_addrFromFieldsGo_inv lib k (by omega) (acc ++ [c0, c1]) hlen' hpr' hraw' hb' kb

include lib in
/-- **`Blake3::address_from_fields`**: range-checks 32 raw field elements into bytes and returns
the represented 32-byte digest `digestV d`. -/
theorem eval_address_from_fields {raw r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::address_from_fields" [raw] h r h') :
    ∃ d : Blake3.Pure.Digest, r = digestV d ∧
      (∀ i (hi : i < 32), projectValue raw i = .ok (bv d[i])) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_address_from_fields rfl ev
  exact evalExpr_addrFromFieldsGo_inv lib 16 (by omega) [] (by simp) (fun _ hi => by simp at hi)
    (by simp) (fun _ hi => by simp at hi) body


end PrimitivesAndBlocks

end IxCC.AiurBackend.Blake3Spec
