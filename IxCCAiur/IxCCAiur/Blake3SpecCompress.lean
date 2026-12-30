import IxCCAiur.Blake3SpecCore
import Mathlib.Tactic.IntervalCases
import Batteries.Tactic.OpenPrivate

/-! # Operational `EvalFn` Contracts for `UInt32` Fused Ops & BLAKE3 Compression (`IxCCAiur.Blake3SpecCompress`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Blake3Spec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Gadgets IxCC.AiurBackend.World IxCC.AiurBackend.TypedGadgets
open Internal
open private gByte u8f u32WordFieldsExpr u32Add3XorRotrBody permuteStateIndices finalizeOutputsExpr from IxCCAiur.Blake3Core

section PrimitivesCompress

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (hc : U32.Compatible F) (lib : Blake3LibraryWorld world)

include hc lib in
private theorem evalExpr_u32Add3XorRotr_inv {a b c d : UInt32} {o0 o1 o2 o3 : String}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr world [] [("a", wv a), ("b", wv b), ("c", wv c), ("d", wv d)]
      (u32Add3XorRotrBody o0 o1 o2 o3) h r h') :
    ∃ (r0 r1 r2 r3 : UInt8) (locals : Environment F Nat) (vr : SourceValue F),
      Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3 = a + b + c ∧
      r = .tuple [wv (a + b + c), vr] ∧
      locals.find? (·.1 == "x0") = some ("x0", bv ((Blake3.Pure.wordBytes d)[0] ^^^ r0)) ∧
      locals.find? (·.1 == "x1") = some ("x1", bv ((Blake3.Pure.wordBytes d)[1] ^^^ r1)) ∧
      locals.find? (·.1 == "x2") = some ("x2", bv ((Blake3.Pure.wordBytes d)[2] ^^^ r2)) ∧
      locals.find? (·.1 == "x3") = some ("x3", bv ((Blake3.Pure.wordBytes d)[3] ^^^ r3)) ∧
      EvalExpr world [] locals (.array [.var o0, .var o1, .var o2, .var o3]) h vr h' := by
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv ev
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
    have hstep : ∀ {locals : Environment F Nat} (i : Nat) (di : UInt8)
        {h1 h2 : Heap F} {rv : SourceValue F},
        locals.find? (·.1 == "d") = some ("d", wv d) →
        locals.find? (·.1 == "raw") = some ("raw", vraw) →
        projectValue (wv d : SourceValue F) i = .ok (bv di) →
        EvalExpr world [] locals
          (.call "UInt8::xor_check_right" (some []) [.index (.var "d") i, .index (.var "raw") i])
          h1 rv h2 →
        ∃ ri : UInt8, rv = .tuple [bv (di ^^^ ri), bv ri] ∧ h2 = h1 := by
      intro locals i di h1 h2 rv hld hlraw hpd e
      obtain ⟨vd, vr', _, _, evd, evr', cal⟩ := evalExpr_call2_inv e
      obtain ⟨vtd, evtd, prd⟩ := evalExpr_index_inv evd
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hld evtd
      obtain rfl := Except.ok.inj (hpd.symm.trans prd)
      obtain ⟨vtr, evtr, _⟩ := evalExpr_index_inv evr'
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlraw evtr
      obtain ⟨ri, _, hres, rfl⟩ := eval_u8_xor_check_right hc lib cal
      exact ⟨ri, hres, rfl⟩
    obtain ⟨vx0, vr0, _, evx0, k2⟩ := evalExpr_let_tuple2_inv k1
    obtain ⟨r0, he0, rfl⟩ := hstep 0 _ (by simp) (by simp) (proj_w4_0 _ _ _ _) evx0
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he0
    obtain ⟨rfl, rfl⟩ := he0
    obtain ⟨vx1, vr1, _, evx1, k3⟩ := evalExpr_let_tuple2_inv k2
    obtain ⟨r1, he1, rfl⟩ := hstep 1 _ (by simp) (by simp) (proj_w4_1 _ _ _ _) evx1
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
    obtain ⟨rfl, rfl⟩ := he1
    obtain ⟨vx2, vr2, _, evx2, k4⟩ := evalExpr_let_tuple2_inv k3
    obtain ⟨r2, he2, rfl⟩ := hstep 2 _ (by simp) (by simp) (proj_w4_2 _ _ _ _) evx2
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
    obtain ⟨rfl, rfl⟩ := he2
    obtain ⟨vx3, vr3, _, evx3, k5⟩ := evalExpr_let_tuple2_inv k4
    obtain ⟨r3, he3, rfl⟩ := hstep 3 _ (by simp) (by simp) (proj_w4_3 _ _ _ _) evx3
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he3
    obtain ⟨rfl, rfl⟩ := he3
    obtain ⟨vres, _, evRes, k6⟩ := evalExpr_let_bind_inv k5
    obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evRes
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
    obtain ⟨vcarry, _, evCarry, k7⟩ := evalExpr_let_bind_inv k6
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
    obtain ⟨_, _, evAss, k8⟩ := evalExpr_let_wildcard_inv k7
    obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
    obtain ⟨vp1, vp2, _, evp1, evp2, opMul2⟩ := evalExpr_binary_inv evl
    obtain ⟨vc1, vc2, _, evc1, evc2, opMul1⟩ := evalExpr_binary_inv evp1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
    obtain ⟨vc3, v1, _, evc3, evLit1, opSub1⟩ := evalExpr_binary_inv evc2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc3
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit1
    obtain rfl := binop_sub opSub1
    obtain rfl := binop_mul opMul1
    obtain ⟨vc4, v2, _, evc4, evLit2, opSub2⟩ := evalExpr_binary_inv evp2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc4
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit2
    obtain rfl := binop_sub opSub2
    obtain rfl := binop_mul opMul2
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr
    have hchk := Value.field.inj heq
    have key := (U32.add3_words_check_iff hc (word_lt a) (word_lt b) (word_lt c)
      (word_lt (Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3))).1
      (by simpa [U32.base] using hchk)
    have hresEq : Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3 = a + b + c := by
      apply UInt32.ext
      rw [key, UInt32.toNat_add, UInt32.toNat_add]
      simp only [U32.base]
      omega
    obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExpr_tuple2_inv k8
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evo1
    refine ⟨r0, r1, r2, r3, _, vo2, hresEq, ?_, by simp, by simp,
      by simp, by simp, evo2⟩
    have hw4 : w4 (F := F) r0 r1 r2 r3 = wv (a + b + c) := by
      rw [← wv_wordOfBytes, hresEq]
    exact congrArg (fun x => Value.tuple [x, vo2]) hw4

include hc lib in
theorem eval_u32_add3_xor_rotr16 {a b c d : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::add3_xor_rotr16" [wv a, wv b, wv c, wv d] h r h') :
    r = .tuple [wv (a + b + c), wv (Blake3.Pure.rotateRight (d ^^^ (a + b + c)) 16)] ∧
      h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_add3_xor_rotr16 rfl ev
  obtain ⟨r0, r1, r2, r3, _, _, hresEq, rfl, hx0, hx1, hx2, hx3, evArr⟩ :=
    evalExpr_u32Add3XorRotr_inv hc lib body
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evArr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx3 e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx0 e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 e3
  refine ⟨?_, rfl⟩
  have hrot : w4 (F := F) ((Blake3.Pure.wordBytes d)[2] ^^^ r2)
      ((Blake3.Pure.wordBytes d)[3] ^^^ r3)
      ((Blake3.Pure.wordBytes d)[0] ^^^ r0)
      ((Blake3.Pure.wordBytes d)[1] ^^^ r1) =
      wv (Blake3.Pure.rotateRight (d ^^^ (a + b + c)) 16) := by
    rw [← wv_wordOfBytes, ← Aiur.Library.Blake3.rotr16_spec, ← Aiur.Library.Blake3.xor_spec,
      wv_bytes, hresEq]
  exact congrArg (fun x => Value.tuple [wv (a + b + c), x]) hrot

include hc lib in
theorem eval_u32_add3_xor_rotr8 {a b c d : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::add3_xor_rotr8" [wv a, wv b, wv c, wv d] h r h') :
    r = .tuple [wv (a + b + c), wv (Blake3.Pure.rotateRight (d ^^^ (a + b + c)) 8)] ∧
      h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_add3_xor_rotr8 rfl ev
  obtain ⟨r0, r1, r2, r3, _, _, hresEq, rfl, hx0, hx1, hx2, hx3, evArr⟩ :=
    evalExpr_u32Add3XorRotr_inv hc lib body
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evArr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx3 e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx0 e3
  refine ⟨?_, rfl⟩
  have hrot : w4 (F := F) ((Blake3.Pure.wordBytes d)[1] ^^^ r1)
      ((Blake3.Pure.wordBytes d)[2] ^^^ r2)
      ((Blake3.Pure.wordBytes d)[3] ^^^ r3)
      ((Blake3.Pure.wordBytes d)[0] ^^^ r0) =
      wv (Blake3.Pure.rotateRight (d ^^^ (a + b + c)) 8) := by
    rw [← wv_wordOfBytes, ← Aiur.Library.Blake3.rotr8_spec, ← Aiur.Library.Blake3.xor_spec,
      wv_bytes, hresEq]
  exact congrArg (fun x => Value.tuple [wv (a + b + c), x]) hrot

include hc lib in
theorem eval_u32_add_xor_rotr12 {c d b : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::add_xor_rotr12" [wv c, wv d, wv b] h r h') :
    r = .tuple [wv (c + d), wv (Blake3.Pure.rotateRight (b ^^^ (c + d)) 12)] ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_add_xor_rotr12 rfl ev
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  obtain ⟨_, _, _, evKc, evKd, _⟩ := evalExpr_tuple2_inv evKey
  obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKc
  obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKd
  have hstep : ∀ {locals : Environment F Nat} (i : Nat) (bi : UInt8)
      {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == "b") = some ("b", wv b) →
      locals.find? (·.1 == "raw") = some ("raw", vraw) →
      projectValue (wv b : SourceValue F) i = .ok (bv bi) →
      EvalExpr world [] locals
        (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") i, .index (.var "raw") i])
        h1 rv h2 →
      ∃ ri : UInt8,
        rv = .tuple [.tuple [.field (((bi ^^^ ri).toNat / 16 : Nat) : F),
                             .field ((((bi ^^^ ri).toNat % 16) * 16 : Nat) : F)], bv ri] ∧
        h2 = h1 := by
    intro locals i bi h1 h2 rv hlb hlraw hpb e
    obtain ⟨vb, vr', _, _, evb, evr', cal⟩ := evalExpr_call2_inv e
    obtain ⟨vtb, evtb, prb⟩ := evalExpr_index_inv evb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlb evtb
    obtain rfl := Except.ok.inj (hpb.symm.trans prb)
    obtain ⟨vtr, evtr, _⟩ := evalExpr_index_inv evr'
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlraw evtr
    obtain ⟨ri, _, hres, rfl⟩ := eval_u8_xor_split4_check_right hc lib cal
    exact ⟨ri, hres, rfl⟩
  obtain ⟨vp0, vr0, _, evp0, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨r0, he0, rfl⟩ := hstep 0 _ (by simp) (by simp) (proj_w4_0 _ _ _ _) evp0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he0
  obtain ⟨rfl, rfl⟩ := he0
  obtain ⟨vp1, vr1, _, evp1, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨r1, he1, rfl⟩ := hstep 1 _ (by simp) (by simp) (proj_w4_1 _ _ _ _) evp1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl⟩ := he1
  obtain ⟨vp2, vr2, _, evp2, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨r2, he2, rfl⟩ := hstep 2 _ (by simp) (by simp) (proj_w4_2 _ _ _ _) evp2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl⟩ := he2
  obtain ⟨vp3, vr3, _, evp3, k5⟩ := evalExpr_let_tuple2_inv k4
  obtain ⟨r3, he3, rfl⟩ := hstep 3 _ (by simp) (by simp) (proj_w4_3 _ _ _ _) evp3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he3
  obtain ⟨rfl, rfl⟩ := he3
  obtain ⟨vres, _, evRes, k6⟩ := evalExpr_let_bind_inv k5
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evRes
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  obtain ⟨vcarry, _, evCarry, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨vnum, vden, _, evNum, evDen, opDiv⟩ := evalExpr_binary_inv evCarry
  obtain ⟨vsum, vcres, _, evSum, evCres, opSub⟩ := evalExpr_binary_inv evNum
  obtain ⟨vcc, vcd, _, evCc, evCd, opAdd⟩ := evalExpr_binary_inv evSum
  obtain ⟨vc', _, evc', calCc⟩ := evalExpr_call1_inv evCc
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCc
  obtain ⟨vd', _, evd', calCd⟩ := evalExpr_call1_inv evCd
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evd'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCd
  obtain rfl := binop_add opAdd
  obtain ⟨vr', _, evr', calCr⟩ := evalExpr_call1_inv evCres
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact lib calCr
  obtain rfl := binop_sub opSub
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evDen
  have hbase : (4294967296 : F) ≠ 0 := by
    simpa [U32.base] using U32.base_ne_zero hc
  obtain rfl := binop_div hbase opDiv
  obtain ⟨_, _, evAss, k8⟩ := evalExpr_let_wildcard_inv k7
  obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
  obtain ⟨vc1, vc2, _, evc1, evc2, opMul⟩ := evalExpr_binary_inv evl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
  obtain ⟨vc3, v1, _, evc3, evLit1, opSub1⟩ := evalExpr_binary_inv evc2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit1
  obtain rfl := binop_sub opSub1
  obtain rfl := binop_mul opMul
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr
  have hchk := Value.field.inj heq
  have key := (U32.add_words_check_iff hc (word_lt c) (word_lt d)
    (word_lt (Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3))).1
    (by simpa [U32.base] using hchk)
  have hresEq : Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3 = c + d := by
    apply UInt32.ext
    rw [key, UInt32.toNat_add]
    rfl
  obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExpr_tuple2_inv k8
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evo1
  obtain ⟨w0, w1, w2, w3, _, _, _, ew0, ew1, ew2, ew3, rfl⟩ := evalExpr_array4_inv evo2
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
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew0
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew1
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew2
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew3
  refine ⟨?_, rfl⟩
  have hw4 : w4 (F := F) r0 r1 r2 r3 = wv (c + d) := by
    rw [← wv_wordOfBytes, hresEq]
  have hspec := Aiur.Library.Blake3.xor_rotr12_spec (Blake3.Pure.wordBytes b)[0]
    (Blake3.Pure.wordBytes b)[1] (Blake3.Pure.wordBytes b)[2] (Blake3.Pure.wordBytes b)[3]
    r0 r1 r2 r3
  rw [wv_bytes, hresEq] at hspec
  rw [hspec, wv_wordOfBytes]
  refine congrArg₂ (fun x y => Value.tuple [x, y]) hw4 ?_
  simp only [w4, bv]
  congr 1
  simp only [List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [toNat_ofNat_lt (U32.joined_nibbles_lt (byte_lt _) (byte_lt _))]
    simp only [UInt8.toNat_xor]
    push_cast; ring

include hc lib in
theorem eval_u32_add_xor_rotr7 {c d b : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::add_xor_rotr7" [wv c, wv d, wv b] h r h') :
    r = .tuple [wv (c + d), wv (Blake3.Pure.rotateRight (b ^^^ (c + d)) 7)] ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_add_xor_rotr7 rfl ev
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  obtain ⟨_, _, _, evKc, evKd, _⟩ := evalExpr_tuple2_inv evKey
  obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKc
  obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKd
  have hstep : ∀ {locals : Environment F Nat} (i : Nat) (bi : UInt8)
      {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == "b") = some ("b", wv b) →
      locals.find? (·.1 == "raw") = some ("raw", vraw) →
      projectValue (wv b : SourceValue F) i = .ok (bv bi) →
      EvalExpr world [] locals
        (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") i, .index (.var "raw") i])
        h1 rv h2 →
      ∃ ri : UInt8,
        rv = .tuple [.tuple [.field (((bi ^^^ ri).toNat / 128 : Nat) : F),
                             .field ((((bi ^^^ ri).toNat % 128) * 2 : Nat) : F)], bv ri] ∧
        h2 = h1 := by
    intro locals i bi h1 h2 rv hlb hlraw hpb e
    obtain ⟨vb, vr', _, _, evb, evr', cal⟩ := evalExpr_call2_inv e
    obtain ⟨vtb, evtb, prb⟩ := evalExpr_index_inv evb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlb evtb
    obtain rfl := Except.ok.inj (hpb.symm.trans prb)
    obtain ⟨vtr, evtr, _⟩ := evalExpr_index_inv evr'
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlraw evtr
    obtain ⟨ri, _, hres, rfl⟩ := eval_u8_xor_split7_check_right hc lib cal
    exact ⟨ri, hres, rfl⟩
  obtain ⟨vp0, vr0, _, evp0, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨r0, he0, rfl⟩ := hstep 0 _ (by simp) (by simp) (proj_w4_0 _ _ _ _) evp0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he0
  obtain ⟨rfl, rfl⟩ := he0
  obtain ⟨vp1, vr1, _, evp1, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨r1, he1, rfl⟩ := hstep 1 _ (by simp) (by simp) (proj_w4_1 _ _ _ _) evp1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl⟩ := he1
  obtain ⟨vp2, vr2, _, evp2, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨r2, he2, rfl⟩ := hstep 2 _ (by simp) (by simp) (proj_w4_2 _ _ _ _) evp2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl⟩ := he2
  obtain ⟨vp3, vr3, _, evp3, k5⟩ := evalExpr_let_tuple2_inv k4
  obtain ⟨r3, he3, rfl⟩ := hstep 3 _ (by simp) (by simp) (proj_w4_3 _ _ _ _) evp3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he3
  obtain ⟨rfl, rfl⟩ := he3
  obtain ⟨vres, _, evRes, k6⟩ := evalExpr_let_bind_inv k5
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evRes
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  obtain ⟨vcarry, _, evCarry, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨vnum, vden, _, evNum, evDen, opDiv⟩ := evalExpr_binary_inv evCarry
  obtain ⟨vsum, vcres, _, evSum, evCres, opSub⟩ := evalExpr_binary_inv evNum
  obtain ⟨vcc, vcd, _, evCc, evCd, opAdd⟩ := evalExpr_binary_inv evSum
  obtain ⟨vc', _, evc', calCc⟩ := evalExpr_call1_inv evCc
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCc
  obtain ⟨vd', _, evd', calCd⟩ := evalExpr_call1_inv evCd
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evd'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCd
  obtain rfl := binop_add opAdd
  obtain ⟨vr', _, evr', calCr⟩ := evalExpr_call1_inv evCres
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact lib calCr
  obtain rfl := binop_sub opSub
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evDen
  have hbase : (4294967296 : F) ≠ 0 := by
    simpa [U32.base] using U32.base_ne_zero hc
  obtain rfl := binop_div hbase opDiv
  obtain ⟨_, _, evAss, k8⟩ := evalExpr_let_wildcard_inv k7
  obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
  obtain ⟨vc1, vc2, _, evc1, evc2, opMul⟩ := evalExpr_binary_inv evl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
  obtain ⟨vc3, v1, _, evc3, evLit1, opSub1⟩ := evalExpr_binary_inv evc2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit1
  obtain rfl := binop_sub opSub1
  obtain rfl := binop_mul opMul
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr
  have hchk := Value.field.inj heq
  have key := (U32.add_words_check_iff hc (word_lt c) (word_lt d)
    (word_lt (Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3))).1
    (by simpa [U32.base] using hchk)
  have hresEq : Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3 = c + d := by
    apply UInt32.ext
    rw [key, UInt32.toNat_add]
    rfl
  obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExpr_tuple2_inv k8
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evo1
  obtain ⟨w0, w1, w2, w3, _, _, _, ew0, ew1, ew2, ew3, rfl⟩ := evalExpr_array4_inv evo2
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
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew0
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew1
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew2
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew3
  refine ⟨?_, rfl⟩
  have hw4 : w4 (F := F) r0 r1 r2 r3 = wv (c + d) := by
    rw [← wv_wordOfBytes, hresEq]
  have hspec := Aiur.Library.Blake3.xor_rotr7_spec (Blake3.Pure.wordBytes b)[0]
    (Blake3.Pure.wordBytes b)[1] (Blake3.Pure.wordBytes b)[2] (Blake3.Pure.wordBytes b)[3]
    r0 r1 r2 r3
  rw [wv_bytes, hresEq] at hspec
  rw [hspec, wv_wordOfBytes]
  refine congrArg₂ (fun x y => Value.tuple [x, y]) hw4 ?_
  simp only [w4, bv]
  congr 1
  simp only [List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [toNat_ofNat_lt (U32.joined_seven_bits_lt (byte_lt _) (byte_lt _))]
    simp only [UInt8.toNat_xor]
    push_cast; ring


end PrimitivesCompress

/-! ## Section 5: Operational `EvalFn` Contracts for BLAKE3 Compression -/

section Compression

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (hc : U32.Compatible F) (lib : Blake3LibraryWorld world)

omit [DecidableEq F] in
private theorem stateL_length (s m : Blake3.Pure.Block) :
    (stateL (F := F) s m).length = 32 := by
  simp [stateL]

omit [DecidableEq F] in
private theorem proj_stateV_lo (s m : Blake3.Pure.Block) (i : Nat) (hi : i < 16) :
    projectValue (stateV (F := F) s m) i = .ok (wv s[i]) := by
  have hl : i < (stateL (F := F) s m).length := by rw [stateL_length]; omega
  have hl' : i < (List.ofFn (fun k : Fin 16 => (wv s[k] : SourceValue F))).length := by
    simpa using hi
  rw [stateV, proj_getElem _ _ hl]
  simp only [stateL]
  rw [List.getElem_append_left hl', List.getElem_ofFn]
  rfl

omit [DecidableEq F] in
private theorem proj_stateV_hi (s m : Blake3.Pure.Block) (j : Nat) (hj : j < 16) :
    projectValue (stateV (F := F) s m) (16 + j) = .ok (wv m[j]) := by
  have hl : 16 + j < (stateL (F := F) s m).length := by rw [stateL_length]; omega
  have hl' : (List.ofFn (fun k : Fin 16 => (wv s[k] : SourceValue F))).length ≤ 16 + j := by
    simp
  rw [stateV, proj_getElem _ _ hl]
  simp only [stateL]
  rw [List.getElem_append_right hl', List.getElem_ofFn]
  simp

private theorem mapM_some_eq {α β : Type} (f : α → Option β) (g : α → β)
    (hfg : ∀ a, f a = some (g a)) : ∀ l : List α, l.mapM f = some (l.map g)
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, hfg, mapM_some_eq f g hfg l]

private theorem zipIdx_map_set {α : Type} (vs : List α) (i : Nat) (x : α) :
    (vs.zipIdx.map fun p => if p.2 == i then x else p.1) = vs.set i x := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_set]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun e => hij e.symm
    simp [hij, hji]

private theorem mapM_zipIdx_set {α : Type} (vs : List α) (i : Nat) (x : α) :
    (vs.zipIdx.mapM fun p => if (p.2 == i) = true then (some x : Option α) else some p.1) =
      some (vs.set i x) := by
  rw [mapM_some_eq _ (fun p => if (p.2 == i) = true then x else p.1)
    (fun p => by by_cases h : (p.2 == i) = true <;> simp [h]), zipIdx_map_set]

omit [Field F] [DecidableEq F] in
private theorem update_index (types : List (String × Aiur.Generic.Ty)) (vs : List (SourceValue F))
    (i n : Nat) (x : SourceValue F) (hn : vs.length = n) :
    Update.value types [[.index i n]] [.tuple vs, x] = .ok (.tuple (vs.set i x)) := by
  subst hn
  simp only [Update.value, Update.apply, Update.replace, Update.unpack, Update.pack,
    UpdateStep.owner, UpdateStep.width, UpdateStep.position, ↓reduceIte, bind, Option.bind, pure]
  erw [mapM_zipIdx_set]

omit [DecidableEq F] in
private theorem ofFn_set (v : Vector UInt32 16) (i : Nat) (hi : i < 16) (w : UInt32) :
    (List.ofFn fun k : Fin 16 => (wv (F := F) v[k])).set i (wv w) =
      List.ofFn fun k : Fin 16 => (wv (F := F) (v.set i w hi)[k]) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_set, List.getElem_ofFn, Fin.getElem_fin, Vector.getElem_set]
  by_cases h : i = k <;> simp [h]

omit [DecidableEq F] in
private theorem update_stateV_lo (types : List (String × Aiur.Generic.Ty))
    (s m : Blake3.Pure.Block) (i : Fin 16) (w : UInt32) :
    Update.value types [[.index i.val 32]] [stateV (F := F) s m, wv w] =
      .ok (stateV (s.set i w) m) := by
  rw [stateV, update_index types (stateL s m) i.val 32 (wv w) (stateL_length s m), stateV]
  congr 2
  have hi : i.val < (List.ofFn (fun k : Fin 16 => (wv (F := F) s[k]))).length := by simp
  simp only [stateL]
  rw [List.set_append_left i.val (wv w) hi, ofFn_set s i.val i.isLt w]

omit [DecidableEq F] in
private theorem update_stateV_hi (types : List (String × Aiur.Generic.Ty))
    (s m : Blake3.Pure.Block) (j : Fin 16) (w : UInt32) :
    Update.value types [[.index (16 + j.val) 32]] [stateV (F := F) s m, wv w] =
      .ok (stateV s (m.set j w)) := by
  rw [stateV, update_index types (stateL s m) (16 + j.val) 32 (wv w) (stateL_length s m), stateV]
  congr 2
  apply List.ext_getElem (by simp [stateL])
  intro k h1 h2
  simp only [stateL, List.getElem_set]
  by_cases hlt : k < 16
  · have hne : 16 + j.val ≠ k := by omega
    have hl : k < (List.ofFn (fun i : Fin 16 => (wv (F := F) s[i]))).length := by simpa using hlt
    simp only [hne, ↓reduceIte, List.getElem_append_left hl]
  · have hge : (List.ofFn (fun i : Fin 16 => (wv (F := F) s[i]))).length ≤ k := by simp; omega
    rw [List.getElem_append_right hge, List.getElem_append_right hge]
    simp only [List.length_ofFn, List.getElem_ofFn, Fin.getElem_fin, Vector.getElem_set]
    by_cases heq : 16 + j.val = k
    · subst heq; simp
    · have hj' : j.val ≠ k - 16 := by omega
      simp [heq, hj']

/-! ### `Blake3::iv` -/

include lib in
theorem eval_iv {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::iv" [] h r h') :
    r = vecV Blake3.Pure.iv ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_iv rfl ev
  have heach : ∀ q ∈ ivWordBytes, ∀ h1 rv h2,
      EvalExpr world [] []
        (.call "UInt32::from_bytes" (some [])
          [.array [gByte q.1, gByte q.2.1, gByte q.2.2.1, gByte q.2.2.2]]) h1 rv h2 →
      rv = w4 (UInt8.ofNat q.1) (UInt8.ofNat q.2.1)
              (UInt8.ofNat q.2.2.1) (UInt8.ofNat q.2.2.2) ∧ h2 = h1 := by
    intro ⟨a, b, c, d⟩ hmem h1 rv h2 e
    have hlt : a ∈ ivByteNums ∧ b ∈ ivByteNums ∧ c ∈ ivByteNums ∧ d ∈ ivByteNums ∧
        a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256 := by
      simp only [ivWordBytes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
    obtain ⟨va, _, eva, cal⟩ := evalExpr_call1_inv e
    obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv eva
    obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes a hlt.1) e0
    obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes b hlt.2.1) e1
    obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes c hlt.2.2.1) e2
    obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes d hlt.2.2.2.1) e3
    obtain ⟨rfl, rfl⟩ := eval_u32_from_bytes lib cal
    exact ⟨by simp [w4, bv_ofNat hlt.2.2.2.2.1, bv_ofNat hlt.2.2.2.2.2.1,
      bv_ofNat hlt.2.2.2.2.2.2.1, bv_ofNat hlt.2.2.2.2.2.2.2], rfl⟩
  obtain ⟨rfl, rfl⟩ := evalExpr_array_map_inv ivWordBytes heach body
  refine ⟨?_, rfl⟩
  rw [← Aiur.Library.Blake3.iv_spec]
  simp only [vecV, List.ofFn_succ, List.ofFn_zero, ivWordBytes, List.map_cons, List.map_nil,
    Fin.getElem_fin]
  rfl

/-! ### `Blake3::g_function` and `Blake3::compress_inner_j` -/

include hc lib in
theorem eval_g_function {a b c d x y : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::g_function" [wv a, wv b, wv c, wv d, wv x, wv y] h r h') :
    r = vecV (Blake3.Pure.mix a b c d x y) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_g_function rfl ev
  -- (a1, d1) = add3_xor_rotr16(a, b, x, d)
  obtain ⟨va1, vd1, _, ev1, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨u0, u1, u2, u3, _, _, _, _, e0, e1, e2, e3, cal1⟩ := evalExpr_call4_inv ev1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  obtain ⟨hres1, rfl⟩ := eval_u32_add3_xor_rotr16 hc lib cal1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres1
  obtain ⟨rfl, rfl⟩ := hres1
  -- (c1, b1) = add_xor_rotr12(c, d1, b)
  obtain ⟨vc1, vb1, _, ev2, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨u4, u5, u6, _, _, _, e4, e5, e6, cal2⟩ := evalExpr_call3_inv ev2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e6
  obtain ⟨hres2, rfl⟩ := eval_u32_add_xor_rotr12 hc lib cal2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres2
  obtain ⟨rfl, rfl⟩ := hres2
  -- (a2, d2) = add3_xor_rotr8(a1, b1, y, d1)
  obtain ⟨va2, vd2, _, ev3, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨u7, u8, u9, u10, _, _, _, _, e7, e8, e9, e10, cal3⟩ := evalExpr_call4_inv ev3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e7
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e8
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e9
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e10
  obtain ⟨hres3, rfl⟩ := eval_u32_add3_xor_rotr8 hc lib cal3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres3
  obtain ⟨rfl, rfl⟩ := hres3
  -- (c2, b2) = add_xor_rotr7(c1, d2, b1)
  obtain ⟨vc2, vb2, _, ev4, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨u11, u12, u13, _, _, _, e11, e12, e13, cal4⟩ := evalExpr_call3_inv ev4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e11
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e12
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e13
  obtain ⟨hres4, rfl⟩ := eval_u32_add_xor_rotr7 hc lib cal4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres4
  obtain ⟨rfl, rfl⟩ := hres4
  -- [a2, b2, c2, d2]
  obtain ⟨r0, r1, r2, r3, _, _, _, er0, er1, er2, er3, rfl⟩ := evalExpr_array4_inv k4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) er0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) er1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) er2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) er3
  exact ⟨rfl, rfl⟩

private theorem evalExpr_updStep_inv {locals : Environment F Nat}
    {s m : Blake3.Pure.Block} {i : Fin 16} {n : String} {w : UInt32}
    {rest : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hs : locals.find? (·.1 == "state") = some ("state", stateV s m))
    (hn : locals.find? (·.1 == n) = some (n, wv w))
    (ev : EvalExpr world [] locals
      (.letValue (.bind "state") (.update [[.index i.val 32]] [.var "state", .var n]) rest) h r h') :
    EvalExpr world [] (("state", stateV (s.set i w) m) :: locals) rest h r h' := by
  obtain ⟨v, _, evUp, kb⟩ := evalExpr_let_bind_inv ev
  obtain ⟨vb, vr, _, evb, evr, hup⟩ := evalExpr_update1_inv evUp
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs evb
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hn evr
  rw [update_stateV_lo] at hup
  cases hup
  exact kb

private theorem evalExpr_gStep_inv (hc : U32.Compatible F) (lib : Blake3LibraryWorld world)
    {locals : Environment F Nat} {s m : Blake3.Pure.Block} {a b c d : Fin 16}
    {jx jy : Nat} (hjx : jx < 16) (hjy : jy < 16)
    {rest : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hloc : locals.find? (·.1 == "state") = some ("state", stateV s m))
    (ev : EvalExpr world [] locals (gStep a b c d jx jy rest) h r h') :
    ∃ locals' : Environment F Nat,
      locals'.find? (·.1 == "state") =
        some ("state", stateV (Blake3.Pure.g s a b c d m[jx] m[jy]) m) ∧
      EvalExpr world [] locals' rest h r h' := by
  unfold gStep at ev
  obtain ⟨va, vb, vc, vd, _, evG, kb⟩ := evalExpr_let_array4_inv ev
  obtain ⟨u0, u1, u2, u3, u4, u5, _, _, _, _, _, _, e0, e1, e2, e3, e4, e5, calG⟩ :=
    evalExpr_call6_inv evG
  have hlo : ∀ (idx : Fin 16) {rv : SourceValue F} {h1 h2 : Heap F},
      EvalExpr world [] locals (.index (.var "state") idx.val) h1 rv h2 →
      rv = wv s[idx.val] ∧ h2 = h1 := by
    intro idx rv h1 h2 e
    obtain ⟨vst, evst, pr⟩ := evalExpr_index_inv e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hloc evst
    exact ⟨(Except.ok.inj ((proj_stateV_lo s m idx.val idx.isLt).symm.trans pr)).symm, rfl⟩
  have hhi : ∀ (idx : Nat) (hidx : idx < 16) {rv : SourceValue F} {h1 h2 : Heap F},
      EvalExpr world [] locals (.index (.var "state") (16 + idx)) h1 rv h2 →
      rv = wv m[idx] ∧ h2 = h1 := by
    intro idx hidx rv h1 h2 e
    obtain ⟨vst, evst, pr⟩ := evalExpr_index_inv e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hloc evst
    exact ⟨(Except.ok.inj ((proj_stateV_hi s m idx hidx).symm.trans pr)).symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := hlo a e0
  obtain ⟨rfl, rfl⟩ := hlo b e1
  obtain ⟨rfl, rfl⟩ := hlo c e2
  obtain ⟨rfl, rfl⟩ := hlo d e3
  obtain ⟨rfl, rfl⟩ := hhi jx hjx e4
  obtain ⟨rfl, rfl⟩ := hhi jy hjy e5
  obtain ⟨hmix, rfl⟩ := eval_g_function hc lib calG
  set mx := Blake3.Pure.mix s[a.val] s[b.val] s[c.val] s[d.val] m[jx] m[jy]
  have hv4 : (vecV mx : SourceValue F) = .tuple [wv mx[0], wv mx[1], wv mx[2], wv mx[3]] := rfl
  rw [hv4] at hmix
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hmix
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hmix
  have hst0 : ([("a", wv mx[0]), ("b", wv mx[1]), ("c", wv mx[2]), ("d", wv mx[3])] ++ locals).find?
      (·.1 == "state") = some ("state", stateV s m) := by simpa using hloc
  have kb1 := evalExpr_updStep_inv hst0 (by simp; rfl) kb
  have kb2 := evalExpr_updStep_inv (by simp; rfl) (by simp; rfl) kb1
  have kb3 := evalExpr_updStep_inv (by simp; rfl) (by simp; rfl) kb2
  have kb4 := evalExpr_updStep_inv (by simp; rfl) (by simp; rfl) kb3
  exact ⟨_, by simp [Blake3.Pure.g, mx], kb4⟩

include hc lib in
theorem eval_compress_inner_j {s m : Blake3.Pure.Block} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::compress_inner_j" [stateV s m] h r h') :
    r = stateV (Aiur.Library.Blake3.compressInnerJ s m) m ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_compress_inner_j rfl ev
  obtain ⟨l1, h1, d1⟩ := evalExpr_gStep_inv hc lib (a := 0) (b := 4) (c := 8) (d := 12)
    (jx := 0) (jy := 1) (by decide) (by decide) (by simp; rfl) body
  obtain ⟨l2, h2, d2⟩ := evalExpr_gStep_inv hc lib (a := 1) (b := 5) (c := 9) (d := 13)
    (jx := 2) (jy := 3) (by decide) (by decide) h1 d1
  obtain ⟨l3, h3, d3⟩ := evalExpr_gStep_inv hc lib (a := 2) (b := 6) (c := 10) (d := 14)
    (jx := 4) (jy := 5) (by decide) (by decide) h2 d2
  obtain ⟨l4, h4, d4⟩ := evalExpr_gStep_inv hc lib (a := 3) (b := 7) (c := 11) (d := 15)
    (jx := 6) (jy := 7) (by decide) (by decide) h3 d3
  obtain ⟨l5, h5, d5⟩ := evalExpr_gStep_inv hc lib (a := 0) (b := 5) (c := 10) (d := 15)
    (jx := 8) (jy := 9) (by decide) (by decide) h4 d4
  obtain ⟨l6, h6, d6⟩ := evalExpr_gStep_inv hc lib (a := 1) (b := 6) (c := 11) (d := 12)
    (jx := 10) (jy := 11) (by decide) (by decide) h5 d5
  obtain ⟨l7, h7, d7⟩ := evalExpr_gStep_inv hc lib (a := 2) (b := 7) (c := 8) (d := 13)
    (jx := 12) (jy := 13) (by decide) (by decide) h6 d6
  obtain ⟨l8, h8, d8⟩ := evalExpr_gStep_inv hc lib (a := 3) (b := 4) (c := 9) (d := 14)
    (jx := 14) (jy := 15) (by decide) (by decide) h7 d7
  exact evalExpr_var_eq h8 d8

/-! ### `Blake3::compress` and `Blake3::compress_init` -/

/-- `n` rounds of `Blake3::compress` (each round applies `compressInnerJ` and `permute`). -/
def compressRounds : Nat → Blake3.Pure.Block → Blake3.Pure.Block →
    Blake3.Pure.Block × Blake3.Pure.Block
  | 0, s, m => (s, m)
  | n + 1, s, m =>
    compressRounds n (Aiur.Library.Blake3.compressInnerJ s m) (Aiur.Library.Blake3.permute m)

theorem compressRounds_seven (s m : Blake3.Pure.Block) :
    (compressRounds 7 s m).1 = Aiur.Library.Blake3.compressInnerI s m := rfl

include lib in
theorem eval_permute_state {s m : Blake3.Pure.Block} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::permute_state" [stateV s m] h r h') :
    r = stateV s (Aiur.Library.Blake3.permute m) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_permute_state rfl ev
  have hi32 : ∀ x ∈ permuteStateIndices, x < 32 := by decide
  obtain ⟨rfl, rfl⟩ := evalExpr_array_map_inv permuteStateIndices
    (g := fun i =>
      if hi : i < 16 then wv (F := F) s[i]
      else if hi2 : i - 16 < 16 then wv (F := F) m[i - 16]
      else .tuple [])
    (fun i hi _ _ _ ei => by
      obtain ⟨vst, evst, pr⟩ := evalExpr_index_inv ei
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evst
      by_cases hlt : i < 16
      · simp only [hlt, ↓reduceDIte]
        exact ⟨(Except.ok.inj ((proj_stateV_lo s m i hlt).symm.trans pr)).symm, trivial⟩
      · have hi2 : i - 16 < 16 := by have := hi32 i hi; omega
        have hproj : projectValue (stateV s m : SourceValue F) i = .ok (wv m[i - 16]) := by
          have h16 : 16 + (i - 16) = i := by omega
          simpa only [h16] using proj_stateV_hi s m (i - 16) hi2
        simp only [hlt, ↓reduceDIte, hi2]
        exact ⟨(Except.ok.inj (hproj.symm.trans pr)).symm, trivial⟩) body
  exact ⟨rfl, rfl⟩

private theorem output_ne_s7 (n : Nat) (hn : n < 8) : (s!"output{n}" == "s7") = false := by
  interval_cases n <;> decide

private theorem output_ne_output {m n : Nat} (hm : m < 8) (hn : n < 8) (hne : m ≠ n) :
    (s!"output{m}" == s!"output{n}") = false := by
  interval_cases m <;> interval_cases n <;> first | exact absurd rfl hne | decide

private theorem evalExpr_finalizeOutputs_inv (hc : U32.Compatible F)
    (lib : Blake3LibraryWorld world) {s7 m : Blake3.Pure.Block} :
    ∀ (k : Nat) (hk : k ≤ 8) {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      locals.find? (·.1 == "s7") = some ("s7", stateV s7 m) →
      (∀ i (hi : i < 8 - k), locals.find? (·.1 == s!"output{i}") =
        some (s!"output{i}", wv (s7[i]'(by omega) ^^^ s7[i + 8]'(by omega)))) →
      EvalExpr world [] locals (finalizeOutputsExpr k) h r h' →
      r = vecV (Aiur.Library.Blake3.finalizeState s7) ∧ h' = h
  | 0, _, _, _, _, _, _, hout, ev => by
    simp only [finalizeOutputsExpr] at ev
    obtain ⟨rfl, rfl⟩ := evalExpr_array_map_inv (List.range 8)
      (g := fun i => if hi : i < 8 then wv (s7[i]'(by omega) ^^^ s7[i + 8]'(by omega)) else .tuple [])
      (fun i hi _ _ _ ei => by
        have hilt : i < 8 := List.mem_range.mp hi
        simp only [hilt, ↓reduceDIte]
        exact evalExpr_var_eq (hout i (by omega)) ei) ev
    refine ⟨?_, rfl⟩
    simp only [vecV, Aiur.Library.Blake3.finalizeState]
    congr 1
  | k + 1, hk, locals, _, _, _, hs7, hout, ev => by
    simp only [finalizeOutputsExpr] at ev
    set idx := 8 - (k + 1)
    obtain ⟨vo, _, evo, kb⟩ := evalExpr_let_bind_inv ev
    obtain ⟨va, vb, _, _, eva, evb, calX⟩ := evalExpr_call2_inv evo
    obtain ⟨vsa, evsa, pra⟩ := evalExpr_index_inv eva
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs7 evsa
    obtain rfl := Except.ok.inj ((proj_stateV_lo s7 m idx (by omega)).symm.trans pra)
    obtain ⟨vsb, evsb, prb⟩ := evalExpr_index_inv evb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs7 evsb
    obtain rfl := Except.ok.inj ((proj_stateV_lo s7 m (idx + 8) (by omega)).symm.trans prb)
    obtain ⟨rfl, rfl⟩ := eval_u32_xor hc lib calX
    have hs7' : ((s!"output{idx}", wv (s7[idx]'(by omega) ^^^ s7[idx + 8]'(by omega))) :: locals).find?
        (·.1 == "s7") = some ("s7", stateV s7 m) := by
      simp only [List.find?_cons, output_ne_s7 idx (by omega), hs7]
    have hout' : ∀ i (hi : i < 8 - k),
        ((s!"output{idx}", wv (s7[idx]'(by omega) ^^^ s7[idx + 8]'(by omega))) :: locals).find?
          (·.1 == s!"output{i}") =
          some (s!"output{i}", wv (s7[i]'(by omega) ^^^ s7[i + 8]'(by omega))) := by
      intro i hi
      by_cases hieq : i = idx
      · subst hieq; simp
      · simp only [List.find?_cons, output_ne_output (by omega) (by omega) (Ne.symm hieq),
          hout i (by omega)]
    exact evalExpr_finalizeOutputs_inv hc lib k (by omega) hs7' hout' kb

private theorem lo_word (c : UInt64) :
    Aiur.Library.Blake3.wordOfBytes (u64b c 0) (u64b c 1) (u64b c 2) (u64b c 3) = c.toUInt32 := by
  apply UInt32.ext
  rw [Aiur.Library.Blake3.wordOfBytes_toNat, UInt64.toNat_toUInt32]
  simp only [u64b_toNat, U32.pack]
  omega

private theorem hi_word (c : UInt64) :
    Aiur.Library.Blake3.wordOfBytes (u64b c 4) (u64b c 5) (u64b c 6) (u64b c 7) =
      (c >>> 32).toUInt32 := by
  apply UInt32.ext
  rw [Aiur.Library.Blake3.wordOfBytes_toNat, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  have hshift : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [hshift, Nat.shiftRight_eq_div_pow]
  simp only [u64b_toNat, U32.pack]
  omega

omit [DecidableEq F] in
private theorem small_word {n : Nat} (hn : n < 256) :
    (.tuple [.field (n : F), .field 0, .field 0, .field 0] : SourceValue F) = wv n.toUInt32 := by
  have e : Aiur.Library.Blake3.wordOfBytes (UInt8.ofNat n) 0 0 0 = n.toUInt32 := by
    apply UInt32.ext
    rw [Aiur.Library.Blake3.wordOfBytes_toNat, toNat_ofNat_lt hn, Nat.toUInt32_eq, UInt32.toNat_ofNat']
    simp only [U32.pack, UInt8.toNat_zero]
    omega
  rw [← e, wv_wordOfBytes, w4]
  simp [bv_ofNat hn]

private theorem evalArgs_append_inv {types : Types} {locals : Environment F Nat}
    {xs ys : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world types locals (xs ++ ys) h vs h') :
    ∃ vxs vys hm, vs = vxs ++ vys ∧
      EvalArgs world types locals xs h vxs hm ∧
      EvalArgs world types locals ys hm vys h' := by
  induction xs generalizing h vs with
  | nil => exact ⟨[], vs, h, rfl, .nil, ev⟩
  | cons x tl ih =>
    cases ev with
    | cons hd tlEv =>
      obtain ⟨vxs, vys, hm, rfl, hxs, hys⟩ := ih tlEv
      exact ⟨_ :: vxs, vys, hm, rfl, .cons hd hxs, hys⟩

include hc lib in
/-- **`Blake3::compress`** runs all 7 BLAKE3 compression rounds and finalization in one
branchless row, computing `Blake3.Pure.compress` on its chaining value, 16-word message block,
64-bit counter, byte length (`< 256`), and flags (`< 256`). -/
theorem eval_compress {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len fl : Nat} (hlen : len < 256) (hfl : fl < 256) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::compress"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl : F)] h r h') :
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl.toUInt32) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_compress rfl ev
  obtain ⟨viv, _, eviv, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨rfl, rfl⟩ := eval_iv lib (evalExpr_call0_inv eviv)
  obtain ⟨viv0, _, eviv0, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨vt0, evt0, pr0⟩ := evalExpr_index_inv eviv0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt0
  obtain rfl := Except.ok.inj ((proj_vecV Blake3.Pure.iv 0 (by decide)).symm.trans pr0)
  obtain ⟨viv1, _, eviv1, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨vt1, evt1, pr1⟩ := evalExpr_index_inv eviv1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt1
  obtain rfl := Except.ok.inj ((proj_vecV Blake3.Pure.iv 1 (by decide)).symm.trans pr1)
  obtain ⟨viv2, _, eviv2, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨vt2, evt2, pr2⟩ := evalExpr_index_inv eviv2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt2
  obtain rfl := Except.ok.inj ((proj_vecV Blake3.Pure.iv 2 (by decide)).symm.trans pr2)
  obtain ⟨viv3, _, eviv3, k5⟩ := evalExpr_let_bind_inv k4
  obtain ⟨vt3, evt3, pr3⟩ := evalExpr_index_inv eviv3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt3
  obtain rfl := Except.ok.inj ((proj_vecV Blake3.Pure.iv 3 (by decide)).symm.trans pr3)
  obtain ⟨vcl, _, evcl, k6⟩ := evalExpr_let_bind_inv k5
  obtain ⟨vsl, _, evsl, calCL⟩ := evalExpr_call1_inv evcl
  obtain ⟨vc1, evc1, hsl1⟩ := evalExpr_slice_inv evsl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
  obtain rfl := Except.ok.inj ((show sliceValue (u64v c : SourceValue F) 0 (some 4) =
    .ok (w4 (u64b c 0) (u64b c 1) (u64b c 2) (u64b c 3)) from rfl).symm.trans hsl1)
  obtain ⟨rfl, rfl⟩ := eval_u32_from_bytes lib calCL
  obtain ⟨vch, _, evch, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨vsh, _, evsh, calCH⟩ := evalExpr_call1_inv evch
  obtain ⟨vc2, evc2, hsl2⟩ := evalExpr_slice_inv evsh
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc2
  obtain rfl := Except.ok.inj ((show sliceValue (u64v c : SourceValue F) 4 (some 8) =
    .ok (w4 (u64b c 4) (u64b c 5) (u64b c 6) (u64b c 7)) from rfl).symm.trans hsl2)
  obtain ⟨rfl, rfl⟩ := eval_u32_from_bytes lib calCH
  obtain ⟨vlen, _, evlen, k8⟩ := evalExpr_let_bind_inv k7
  obtain ⟨vla, _, evla, calLen⟩ := evalExpr_call1_inv evlen
  obtain ⟨l0, l1, l2, l3, _, _, _, el0, el1, el2, el3, rfl⟩ := evalExpr_array4_inv evla
  obtain ⟨vlf, _, evlf, calLFF⟩ := evalExpr_call1_inv el0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evlf
  obtain ⟨rfl, rfl⟩ := eval_u8_from_field_lit lib calLFF
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) el1
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) el2
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) el3
  obtain ⟨rfl, rfl⟩ := eval_u32_from_bytes lib calLen
  obtain ⟨vfl, _, evfl, k9⟩ := evalExpr_let_bind_inv k8
  obtain ⟨vfa, _, evfa, calFl⟩ := evalExpr_call1_inv evfl
  obtain ⟨f0, f1, f2, f3, _, _, _, ef0, ef1, ef2, ef3, rfl⟩ := evalExpr_array4_inv evfa
  obtain ⟨vff, _, evff, calFFF⟩ := evalExpr_call1_inv ef0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evff
  obtain ⟨rfl, rfl⟩ := eval_u8_from_field_lit lib calFFF
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) ef1
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) ef2
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) ef3
  obtain ⟨rfl, rfl⟩ := eval_u32_from_bytes lib calFl
  obtain ⟨vst, _, evstAsc, k10⟩ := evalExpr_let_bind_inv k9
  have evst := evalExpr_ascribe_inv evstAsc
  cases evst with
  | array hargs =>
    obtain ⟨v12, v3, _, rfl, h12, h3⟩ := evalArgs_append_inv hargs
    obtain ⟨v1, v2, _, rfl, h1, h2⟩ := evalArgs_append_inv h12
    obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 8)
      (g := fun i => if hi : i < 8 then wv cv[i] else .tuple [])
      (fun i hi _ _ _ ei => by
        have hilt : i < 8 := List.mem_range.mp hi
        simp only [hilt, ↓reduceDIte]
        obtain ⟨vt, evt, pr⟩ := evalExpr_index_inv ei
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt
        exact ⟨(Except.ok.inj ((proj_vecV cv i hilt).symm.trans pr)).symm, rfl⟩) h1
    cases h2 with | cons e20 t20 =>
    cases t20 with | cons e21 t21 =>
    cases t21 with | cons e22 t22 =>
    cases t22 with | cons e23 t23 =>
    cases t23 with | cons e24 t24 =>
    cases t24 with | cons e25 t25 =>
    cases t25 with | cons e26 t26 =>
    cases t26 with | cons e27 t27 =>
    cases t27
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e20
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e21
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e22
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e23
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e24
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e25
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e26
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e27
    obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 16)
      (g := fun i => if hi : i < 16 then wv m[i] else .tuple [])
      (fun i hi _ _ _ ei => by
        have hilt : i < 16 := List.mem_range.mp hi
        simp only [hilt, ↓reduceDIte]
        obtain ⟨vt, evt, pr⟩ := evalExpr_index_inv ei
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt
        exact ⟨(Except.ok.inj ((proj_vecV m i hilt).symm.trans pr)).symm, rfl⟩) h3
    have hstEq : Value.tuple
        (((List.range 8).map fun i => if hi : i < 8 then wv (F := F) cv[i] else .tuple []) ++
         [wv Blake3.Pure.iv[0], wv Blake3.Pure.iv[1], wv Blake3.Pure.iv[2], wv Blake3.Pure.iv[3],
          w4 (u64b c 0) (u64b c 1) (u64b c 2) (u64b c 3),
          w4 (u64b c 4) (u64b c 5) (u64b c 6) (u64b c 7),
          .tuple [.field (len : F), .field 0, .field 0, .field 0],
          .tuple [.field (fl : F), .field 0, .field 0, .field 0]] ++
         ((List.range 16).map fun i => if hi : i < 16 then wv (F := F) m[i] else .tuple [])) =
        stateV (Blake3.Pure.initialWords cv c len.toUInt32 fl.toUInt32) m := by
      rw [small_word hlen, small_word hfl, ← wv_wordOfBytes (u64b c 0), lo_word,
        ← wv_wordOfBytes (u64b c 4), hi_word]
      simp only [stateV, stateL]
      congr 1
    rw [hstEq] at k10
    have hround : ∀ {locals : Environment F Nat} {vName nextName : String}
        {s m' : Blake3.Pure.Block} {rest : Aiur.Generic.Expr F} {h1 h2 : Heap F}
        {rv : SourceValue F},
        locals.find? (·.1 == vName) = some (vName, stateV s m') →
        EvalExpr world [] locals
          (.letValue (.bind nextName)
            (.call "Blake3::permute_state" (some [])
              [.call "Blake3::compress_inner_j" (some []) [.var vName]]) rest) h1 rv h2 →
        EvalExpr world []
          ((nextName, stateV (Aiur.Library.Blake3.compressInnerJ s m')
            (Aiur.Library.Blake3.permute m')) :: locals)
          rest h1 rv h2 := by
      intro locals vName nextName s m' rest h1 h2 rv hloc e
      obtain ⟨vs, _, evs, kb⟩ := evalExpr_let_bind_inv e
      obtain ⟨vcij, _, evcij, calPerm⟩ := evalExpr_call1_inv evs
      obtain ⟨vst, _, evst, calCij⟩ := evalExpr_call1_inv evcij
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hloc evst
      obtain ⟨rfl, rfl⟩ := eval_compress_inner_j hc lib calCij
      obtain ⟨rfl, rfl⟩ := eval_permute_state lib calPerm
      exact kb
    have k11 := hround (by simp only [List.find?_cons, beq_self_eq_true]; rfl) k10
    have k12 := hround (by simp only [List.find?_cons, beq_self_eq_true]; rfl) k11
    have k13 := hround (by simp only [List.find?_cons, beq_self_eq_true]; rfl) k12
    have k14 := hround (by simp only [List.find?_cons, beq_self_eq_true]; rfl) k13
    have k15 := hround (by simp only [List.find?_cons, beq_self_eq_true]; rfl) k14
    have k16 := hround (by simp only [List.find?_cons, beq_self_eq_true]; rfl) k15
    obtain ⟨vs7, _, evs7, k17⟩ := evalExpr_let_bind_inv k16
    obtain ⟨vs6, _, evs6, calCij7⟩ := evalExpr_call1_inv evs7
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp only [List.find?_cons, beq_self_eq_true]; rfl) evs6
    obtain ⟨rfl, rfl⟩ := eval_compress_inner_j hc lib calCij7
    obtain ⟨rfl, rfl⟩ := evalExpr_finalizeOutputs_inv hc lib 8 (by omega)
      (by simp only [List.find?_cons, beq_self_eq_true]; rfl) (fun _ hi => by omega) k17
    exact ⟨congrArg vecV (Aiur.Library.Blake3.compress_spec cv m c len.toUInt32 fl.toUInt32), rfl⟩

include hc lib in
/-- **`Blake3::compress_init`** computes `Blake3.Pure.compress` on its chaining value,
16-word message block, 64-bit counter, byte length (`< 256`), and flags (`< 256`). -/
theorem eval_compress_init {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len fl : Nat} (hlen : len < 256) (hfl : fl < 256) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::compress_init"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl : F)] h r h') :
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl.toUInt32) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_compress_init rfl ev
  obtain ⟨v0, v1, v2, v3, v4, _, _, _, _, _, e0, e1, e2, e3, e4, cal⟩ := evalExpr_call5_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
  exact eval_compress hc lib hlen hfl cal

include hc lib in
/-- `Blake3::compress_init` with flags supplied as a `UInt32` (`fl.toNat < 256`). -/
theorem eval_compress_init' {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len : Nat} {fl : UInt32} (hlen : len < 256) (hfl : fl.toNat < 256) {r : SourceValue F}
    {h h' : Heap F}
    (ev : EvalFn world "Blake3::compress_init"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl.toNat : F)] h r h') :
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl) ∧ h' = h := by
  obtain ⟨rfl, rfl⟩ := eval_compress_init hc lib hlen hfl ev
  exact ⟨by rw [show fl.toNat.toUInt32 = fl from UInt32.ofNat_toNat], rfl⟩

end Compression


section PackAPI

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (lib : Blake3LibraryWorld world)

include lib in
/-- **`Blake3::pack_word`**: compacts a 32-bit word into its scalar field value. -/
theorem eval_pack_word {w : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::pack_word" [wv w] h r h') :
    r = .field (w.toNat : F) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_pack_word rfl ev
  obtain ⟨vc, _, evc, calCF⟩ := evalExpr_call1_inv body
  obtain ⟨vw, _, evw, calC⟩ := evalExpr_call1_inv evc
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calC
  exact eval_u32_compact_field lib calCF

include lib in
/-- **`Blake3::pack_digest`**: packs an 8-word chaining value into 8 field elements, matching
`Aiur.Library.Blake3.packDigest F cv`. -/
theorem eval_pack_digest {cv : Blake3.Pure.CV} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::pack_digest" [vecV cv] h r h') :
    r = .tuple ((Aiur.Library.Blake3.packDigest F cv).toList.map .field) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_pack_digest rfl ev
  obtain ⟨rfl, rfl⟩ := evalExpr_array_map_inv (List.range 8)
    (g := fun i => if hi : i < 8 then .field (cv[i].toNat : F) else .tuple [])
    (fun i hi _ _ _ ei => by
      have hilt : i < 8 := List.mem_range.mp hi
      simp only [hilt, ↓reduceDIte]
      obtain ⟨vw, _, evw, calPW⟩ := evalExpr_call1_inv ei
      obtain ⟨vh, evh, pr⟩ := evalExpr_index_inv evw
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evh
      obtain rfl := Except.ok.inj ((proj_vecV cv i hilt).symm.trans pr)
      exact eval_pack_word lib calPW) body
  refine ⟨?_, rfl⟩
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [h1, Aiur.Library.Blake3.packDigest]


end PackAPI

end IxCC.AiurBackend.Blake3Spec
