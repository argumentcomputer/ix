import IxCCAiur.Blake3Core

/-! # Operational `EvalFn` Contracts for `UInt8` XOR / Join Primitives (`IxCCAiur.BlakeU8Spec`)

Extracted from `IxCCAiur.Blake3Spec` so `IxCCAiur.Blake2bSpec` can compile in parallel
with `IxCCAiur.Blake3Spec` without duplicating any `UInt8` XOR/join contracts. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Blake3Spec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Gadgets IxCC.AiurBackend.World IxCC.AiurBackend.TypedGadgets

section U8Primitives

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (hc : U32.Compatible F) (lib : Blake3LibraryWorld world)

include lib in
theorem eval_u8_from_field {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::from_field" [v] h r h') :
    ∃ b : UInt8, v = bv b ∧ r = bv b ∧ h' = h := by
  obtain ⟨rfl, rfl, x, hx, rfl⟩ := lib.maps.from_field _ _ _ _ ev
  exact ⟨UInt8.ofNat x, (bv_ofNat hx).symm, (bv_ofNat hx).symm, rfl⟩

include lib in
theorem eval_u8_from_field_lit {x : Nat} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::from_field" [.field (x : F)] h r h') :
    r = .field (x : F) ∧ h' = h := by
  obtain ⟨rfl, rfl, _, _, _⟩ := lib.maps.from_field _ _ _ _ ev
  exact ⟨rfl, rfl⟩

include lib in
theorem eval_u8_from_fields {v1 v2 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::from_fields" [v1, v2] h r h') :
    ∃ a b : UInt8, v1 = bv a ∧ v2 = bv b ∧ r = .tuple [bv a, bv b] ∧ h' = h := by
  obtain ⟨_, b⟩ := evalFn_noControl_inv lib.u8_from_fields rfl ev
  obtain ⟨_, _, hcall, hret⟩ := evalExpr_let_wildcard_inv b
  obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  obtain ⟨_, rfl, a, b', ha, hb, rfl, rfl⟩ := lib.maps.range_pair _ _ _ _ _ cal
  obtain ⟨va', vb', _, eva', evb', rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
  exact ⟨UInt8.ofNat a, UInt8.ofNat b', (bv_ofNat ha).symm, (bv_ofNat hb).symm,
    by rw [bv_ofNat ha, bv_ofNat hb], rfl⟩

include hc lib in
theorem eval_u8_xor {a b : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::xor" [bv a, bv b] h r h') :
    r = bv (a ^^^ b) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_xor rfl ev
  obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  obtain ⟨rfl, a', b', ha', hb', haEq, hbEq, rfl⟩ := lib.maps.raw_xor _ _ _ _ _ cal
  have hae := u32Compat_byte_inj hc (byte_lt a) ha' (Value.field.inj haEq)
  have hbe := u32Compat_byte_inj hc (byte_lt b) hb' (Value.field.inj hbEq)
  subst hae hbe
  refine ⟨?_, rfl⟩
  have hx : (a ^^^ b).toNat = Nat.xor a.toNat b.toNat := UInt8.toNat_xor a b
  simp [bv, hx]

include hc lib in
theorem eval_u8_xor_split4 {a b : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::xor_split4" [bv a, bv b] h r h') :
    r = .tuple [.field (((a ^^^ b).toNat / 16 : Nat) : F),
                .field ((((a ^^^ b).toNat % 16) * 16 : Nat) : F)] ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_xor_split4 rfl ev
  obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  obtain ⟨rfl, a', b', ha', hb', haEq, hbEq, rfl⟩ := lib.maps.raw_xor_split4 _ _ _ _ _ cal
  have hae := u32Compat_byte_inj hc (byte_lt a) ha' (Value.field.inj haEq)
  have hbe := u32Compat_byte_inj hc (byte_lt b) hb' (Value.field.inj hbEq)
  subst hae hbe
  have hx : (a ^^^ b).toNat = Nat.xor a.toNat b.toNat := UInt8.toNat_xor a b
  simp [hx]

include hc lib in
theorem eval_u8_xor_split7 {a b : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::xor_split7" [bv a, bv b] h r h') :
    r = .tuple [.field (((a ^^^ b).toNat / 128 : Nat) : F),
                .field ((((a ^^^ b).toNat % 128) * 2 : Nat) : F)] ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_xor_split7 rfl ev
  obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  obtain ⟨rfl, a', b', ha', hb', haEq, hbEq, rfl⟩ := lib.maps.raw_xor_split7 _ _ _ _ _ cal
  have hae := u32Compat_byte_inj hc (byte_lt a) ha' (Value.field.inj haEq)
  have hbe := u32Compat_byte_inj hc (byte_lt b) hb' (Value.field.inj hbEq)
  subst hae hbe
  have hx : (a ^^^ b).toNat = Nat.xor a.toNat b.toNat := UInt8.toNat_xor a b
  simp [hx]

include hc lib in
theorem eval_u8_xor_check_right {a : UInt8} {vb r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::xor_check_right" [bv a, vb] h r h') :
    ∃ b : UInt8, vb = bv b ∧ r = .tuple [bv (a ^^^ b), bv b] ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_xor_check_right rfl ev
  obtain ⟨vx, vb', _, evx, evb', rfl⟩ := evalExpr_tuple2_inv body
  obtain ⟨va, vb0, _, _, eva, evb0, cal⟩ := evalExpr_call2_inv evx
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb0
  obtain ⟨rfl, a', b', ha', hb', haEq, rfl, rfl⟩ := lib.maps.raw_xor _ _ _ _ _ cal
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
  have hae := u32Compat_byte_inj hc (byte_lt a) ha' (Value.field.inj haEq)
  subst hae
  refine ⟨UInt8.ofNat b', (bv_ofNat hb').symm, ?_, rfl⟩
  have hx : (a ^^^ UInt8.ofNat b').toNat = Nat.xor a.toNat b' := by
    rw [UInt8.toNat_xor, toNat_ofNat_lt hb']; rfl
  simp only [bv, hx, toNat_ofNat_lt hb']

include hc lib in
theorem eval_u8_xor_split4_check_right {a : UInt8} {vb r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::xor_split4_check_right" [bv a, vb] h r h') :
    ∃ b : UInt8, vb = bv b ∧
      r = .tuple [.tuple [.field (((a ^^^ b).toNat / 16 : Nat) : F),
                          .field ((((a ^^^ b).toNat % 16) * 16 : Nat) : F)], bv b] ∧
      h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_xor_split4_check_right rfl ev
  obtain ⟨vp, vb', _, evp, evb', rfl⟩ := evalExpr_tuple2_inv body
  obtain ⟨va, vb0, _, _, eva, evb0, cal⟩ := evalExpr_call2_inv evp
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb0
  obtain ⟨rfl, a', b', ha', hb', haEq, rfl, rfl⟩ := lib.maps.raw_xor_split4 _ _ _ _ _ cal
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
  have hae := u32Compat_byte_inj hc (byte_lt a) ha' (Value.field.inj haEq)
  subst hae
  refine ⟨UInt8.ofNat b', (bv_ofNat hb').symm, ?_, rfl⟩
  have hx : (a ^^^ UInt8.ofNat b').toNat = Nat.xor a.toNat b' := by
    rw [UInt8.toNat_xor, toNat_ofNat_lt hb']; rfl
  simp only [bv, hx, toNat_ofNat_lt hb']

include hc lib in
theorem eval_u8_xor_split7_check_right {a : UInt8} {vb r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::xor_split7_check_right" [bv a, vb] h r h') :
    ∃ b : UInt8, vb = bv b ∧
      r = .tuple [.tuple [.field (((a ^^^ b).toNat / 128 : Nat) : F),
                          .field ((((a ^^^ b).toNat % 128) * 2 : Nat) : F)], bv b] ∧
      h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_xor_split7_check_right rfl ev
  obtain ⟨vp, vb', _, evp, evb', rfl⟩ := evalExpr_tuple2_inv body
  obtain ⟨va, vb0, _, _, eva, evb0, cal⟩ := evalExpr_call2_inv evp
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb0
  obtain ⟨rfl, a', b', ha', hb', haEq, rfl, rfl⟩ := lib.maps.raw_xor_split7 _ _ _ _ _ cal
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
  have hae := u32Compat_byte_inj hc (byte_lt a) ha' (Value.field.inj haEq)
  subst hae
  refine ⟨UInt8.ofNat b', (bv_ofNat hb').symm, ?_, rfl⟩
  have hx : (a ^^^ UInt8.ofNat b').toNat = Nat.xor a.toNat b' := by
    rw [UInt8.toNat_xor, toNat_ofNat_lt hb']; rfl
  simp only [bv, hx, toNat_ofNat_lt hb']

include lib in
theorem eval_u8_join4 {x0 x1 y0 y1 : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::join4"
      [.tuple [.field x0, .field x1], .tuple [.field y0, .field y1]] h r h') :
    r = .field (x0 + y1) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_join4 rfl ev
  obtain ⟨vl, vr, _, evl, evr, hop⟩ := evalExpr_binary_inv body
  obtain ⟨vh, evh, prh⟩ := evalExpr_project_inv evl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evh
  obtain rfl := proj_inv (by simp) prh
  obtain ⟨vlo, evlo, prlo⟩ := evalExpr_project_inv evr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evlo
  obtain rfl := proj_inv (by simp) prlo
  exact ⟨binop_add hop, rfl⟩

include lib in
theorem eval_u8_join7 {x0 x1 y0 y1 : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::join7"
      [.tuple [.field x0, .field x1], .tuple [.field y0, .field y1]] h r h') :
    r = .field (x0 + y1) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_join7 rfl ev
  obtain ⟨vl, vr, _, evl, evr, hop⟩ := evalExpr_binary_inv body
  obtain ⟨vh, evh, prh⟩ := evalExpr_project_inv evl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evh
  obtain rfl := proj_inv (by simp) prh
  obtain ⟨vlo, evlo, prlo⟩ := evalExpr_project_inv evr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evlo
  obtain rfl := proj_inv (by simp) prlo
  exact ⟨binop_add hop, rfl⟩

end U8Primitives

end IxCC.AiurBackend.Blake3Spec
