import IxCCAiur.Compression.Refine.Core
import IxCCAiur.Compression.WireBridge.FriFold
import Ix.Cert.MultiStarkSource.FriFold
import IxCCAiur.Compression.Refine.Pcs.OpenRep

/-! # The cubic extension arithmetic of `Pcs` against the mirror (`Refine.Pcs`)

`Pcs::eg3_add`, `eg3_sub`, `eg3_neg`, `eg3_mul`, `eg3_inv_nonzero`, `eg3_div_nonzero` and
`eg3_eq` delegate to the `Goldilocks` library over the field itself. A mirror element `e : ExtGl`
is the deployed triple `extV e`, which is `egV (toF3 e)`: the triple of the coefficients of its
image in `K` (`extV_eq`). The library contracts (`MultiStarkSource.Aggregate.Field`) compute in
`K`, the mirror's `toF3_…` lemmas (`WireBridge.ExtModel`) compute its operations in `K`, and the
mirror's results are canonical, so they are the deployed results (`RepExt`).

* `eg3_add_refines`, `eg3_sub_refines`, `eg3_neg_refines`, `eg3_mul_refines`: the ring
  operations `extAdd`, `extSub`, `extNeg`, `extMul`;
* `eg3_inv_nonzero_refines`: the deployed inverse fails at `0` (the norm's inverse is checked
  by `gl_inv_nonzero`), so the argument is not zero (`extIsZero a = 0`) and the result is the
  mirror's `extInvDirect a`; `eg3_div_nonzero_refines` is `extMul a (extInvDirect b)`;
* `eg3_eq_refines`: the indicator `extEq a b`. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Ix.Cert.MultiStark (K)
open Cryptix.CertiFRI.P3 (Fp3Model)
open MultiStarkSource.Aggregate.Field (egV Pure Pure.congr pure_var pure_literal pure_index
  pure_binary pure_array3 pure_let pure_add pure_sub pure_mul gl_inv_nonzero_spec eg_add_spec
  eg_sub_spec eg_mul_spec)
open WireBridge (toF3 ExtCanon)

/-! ## Representation -/

theorem glPrime_val : glPrime = 18446744069414584321 := rfl

theorem canon_iff (n : Nat) : Canon n ↔ n < glPrime := by
  rw [glPrime_val]; exact Iff.rfl

theorem extOk_iff (e : ExtGl) : ExtOk e ↔ ExtCanon e := by
  simp only [ExtOk, ExtCanon, canon_iff]

/-- The deployed triple of a mirror element is the triple of its image in `K`. -/
theorem extV_eq (e : ExtGl) : extV e = egV (toF3 e) := rfl

/-- Canonical elements with the same image in `K` are equal. -/
theorem ext_eq_of_toF3 {a b : ExtGl} (ha : ExtOk a) (hb : ExtOk b) (h : toF3 a = toF3 b) :
    a = b := by
  rw [extOk_iff] at ha hb
  have h0 := congrArg Fp3Model.c0 h
  have h1 := congrArg Fp3Model.c1 h
  have h2 := congrArg Fp3Model.c2 h
  simp only [WireBridge.toF3_c0, WireBridge.toF3_c1, WireBridge.toF3_c2] at h0 h1 h2
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  simp only [ExtGl.mk.injEq]
  exact ⟨WireBridge.cast_inj_of_lt ha.1 hb.1 h0, WireBridge.cast_inj_of_lt ha.2.1 hb.2.1 h1,
    WireBridge.cast_inj_of_lt ha.2.2 hb.2.2 h2⟩

/-- A mirror element is represented by the deployed triple of any element with its image. -/
theorem repExt_of_toF3 {h : Heap F} {e : ExtGl} {x : K} (he : ExtOk e) (hx : toF3 e = x) :
    RepExt h e (egV x) := ⟨by rw [extV_eq, hx], he⟩

theorem glAdd_canon (a b : Nat) : Canon (glAdd a b) := (canon_iff _).2 (Nat.mod_lt _ (by decide))

theorem glSub_canon (a b : Nat) : Canon (glSub a b) := (canon_iff _).2 (Nat.mod_lt _ (by decide))

theorem glMul_canon (a b : Nat) : Canon (glMul a b) := (canon_iff _).2 (Nat.mod_lt _ (by decide))

theorem glNeg_canon (a : Nat) : Canon (glNeg a) := by
  rw [canon_iff]
  unfold glNeg
  split
  · decide
  · have : 0 < a % glPrime := by
      rename_i hne
      simp only [beq_iff_eq] at hne
      omega
    have : 0 < glPrime := by decide
    omega

theorem extAdd_ok (a b : ExtGl) : ExtOk (extAdd a b) :=
  ⟨glAdd_canon _ _, glAdd_canon _ _, glAdd_canon _ _⟩

theorem extSub_ok (a b : ExtGl) : ExtOk (extSub a b) :=
  ⟨glSub_canon _ _, glSub_canon _ _, glSub_canon _ _⟩

theorem extNeg_ok (a : ExtGl) : ExtOk (extNeg a) :=
  ⟨glNeg_canon _, glNeg_canon _, glNeg_canon _⟩

theorem extMul_ok (a b : ExtGl) : ExtOk (extMul a b) :=
  ⟨glAdd_canon _ _, glAdd_canon _ _, glAdd_canon _ _⟩

theorem extScale_ok (a : ExtGl) (k : Nat) : ExtOk (extScale a k) :=
  ⟨glMul_canon _ _, glMul_canon _ _, glMul_canon _ _⟩

theorem extZero_ok : ExtOk extZero := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [extZero, Canon]

theorem extInvDirect_ok (a : ExtGl) : ExtOk (extInvDirect a) := by
  unfold extInvDirect
  split
  · exact extZero_ok
  · exact extScale_ok _ _

/-! ## Calls as pure expressions -/

/-- A call of a one-argument function with a contract returning `w` on `v`. -/
theorem pure_call1 {nm : String} {v w : SourceValue F}
    (spec : ∀ {r : SourceValue F} {h h' : Heap F}, EvalFn W nm [v] h r h' → r = w ∧ h' = h)
    {locals : Environment F Nat} {e : Generic.Expr F} (p : Pure locals e v) :
    Pure locals (.call nm (some []) [e]) w := by
  intro h r h' ev
  obtain ⟨vs, m, args, callee⟩ := ev.call_inv
  obtain ⟨v1, vs1, m1, rfl, d1, args1⟩ := args.cons_inv
  obtain ⟨rfl, rfl⟩ := p d1
  obtain ⟨rfl, rfl⟩ := args1.nil_inv
  rw [instanceName_plain_some] at callee
  exact spec callee

/-- A call of a two-argument function with a contract returning `w` on `v₁, v₂`. -/
theorem pure_call2v {nm : String} {v₁ v₂ w : SourceValue F}
    (spec : ∀ {r : SourceValue F} {h h' : Heap F}, EvalFn W nm [v₁, v₂] h r h' →
      r = w ∧ h' = h)
    {locals : Environment F Nat} {e₁ e₂ : Generic.Expr F} (p₁ : Pure locals e₁ v₁)
    (p₂ : Pure locals e₂ v₂) : Pure locals (.call nm (some []) [e₁, e₂]) w := by
  intro h r h' ev
  obtain ⟨vs, m, args, callee⟩ := ev.call_inv
  obtain ⟨v1, vs1, m1, rfl, d1, args1⟩ := args.cons_inv
  obtain ⟨rfl, rfl⟩ := p₁ d1
  obtain ⟨v2, vs2, m2, rfl, d2, args2⟩ := args1.cons_inv
  obtain ⟨rfl, rfl⟩ := p₂ d2
  obtain ⟨rfl, rfl⟩ := args2.nil_inv
  rw [instanceName_plain_some] at callee
  exact spec callee

/-- A local looked up by evaluation. -/
local macro "lk%" : term => `(pure_var (by first | rfl | simp))

/-- A coefficient of a local extension element. -/
local macro "cf%" : term => `(pure_index (pure_var (by first | rfl | simp)) (by rfl))

/-! ## Library contracts -/

/-- **`Fields::is_zero(x)`** is the indicator of `x = 0`. -/
theorem fields_is_zero_spec {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fields::is_zero" [.field x] h r h') :
    r = .field (if x = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨k0, hk0⟩ := MultiStarkSource.Aggregate.Mirrors.«Fields::is_zero».of_eval ev
  have run := hk0 (k0 + 1) (by omega)
  simp only [MultiStarkSource.Aggregate.Mirrors.«Fields::is_zero»] at run
  by_cases hx : x = 0
  · subst hx
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨by simp, rfl⟩
  · have hne : (Value.field x : SourceValue F) ≠ .field 0 := fun e => hx (Value.field.inj e)
    simp only [hne, ite_false, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨by simp [hx], rfl⟩

theorem gl_neg_spec {a : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_neg" [.field a] h r h') : r = .field (-a) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.gl_neg.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.gl_neg, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.gl_neg] at body
  exact Pure.congr (pure_binary (a := 0) (b := a) (pure_literal 0)
    (pure_var (v := .field a) (by simp)) rfl) (by simp) body

theorem gl_eq_spec {a b : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_eq" [.field a, .field b] h r h') :
    r = .field (if a = b then 1 else 0) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.gl_eq.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.gl_eq, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.gl_eq] at body
  exact Pure.congr (pure_call1 fields_is_zero_spec
    (pure_binary (a := a) (b := b) (pure_var (v := .field a) (by simp))
      (pure_var (v := .field b) (by simp)) rfl)) (by simp [sub_eq_zero]) body

theorem eg_neg_spec {a : K} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::eg_neg" [egV a] h r h') : r = egV (-a) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.eg_neg.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.eg_neg, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.eg_neg] at body
  exact Pure.congr (pure_array3 (pure_call1 gl_neg_spec cf%) (pure_call1 gl_neg_spec cf%)
    (pure_call1 gl_neg_spec cf%))
    (by simp [egV, Fp3Model.neg_c0, Fp3Model.neg_c1, Fp3Model.neg_c2]; exact ⟨rfl, rfl, rfl⟩)
    body

/-- The indicator of `a = b` in `K`, as the product of the coefficient indicators. -/
theorem eq_indicator (a b : K) :
    ((if Fp3Model.c0 a = Fp3Model.c0 b then 1 else 0) *
        (if Fp3Model.c1 a = Fp3Model.c1 b then 1 else 0) *
        (if Fp3Model.c2 a = Fp3Model.c2 b then 1 else 0) : F) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ↓reduceIte]
    have : ¬ (Fp3Model.c0 a = Fp3Model.c0 b ∧ Fp3Model.c1 a = Fp3Model.c1 b ∧
        Fp3Model.c2 a = Fp3Model.c2 b) := fun ⟨e0, e1, e2⟩ => hab (Fp3Model.ext e0 e1 e2)
    by_cases e0 : Fp3Model.c0 a = Fp3Model.c0 b <;> by_cases e1 : Fp3Model.c1 a = Fp3Model.c1 b <;>
      by_cases e2 : Fp3Model.c2 a = Fp3Model.c2 b <;> simp_all

theorem eg_eq_spec {a b : K} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::eg_eq" [egV a, egV b] h r h') :
    r = .field (if a = b then 1 else 0) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.eg_eq.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.eg_eq, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.eg_eq] at body
  exact Pure.congr (pure_binary (pure_binary (pure_call2v gl_eq_spec cf% cf%)
    (pure_call2v gl_eq_spec cf% cf%) rfl) (pure_call2v gl_eq_spec cf% cf%) rfl)
    (congrArg Value.field (eq_indicator a b)) body

/-- **`Goldilocks::eg_inv_nonzero(a)`** fails at `0` (its norm's inverse is checked) and
otherwise returns `a⁻¹`. -/
theorem eg_inv_nonzero_spec {a : K} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::eg_inv_nonzero" [egV a] h r h') :
    a ≠ 0 ∧ r = egV a⁻¹ ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.eg_inv_nonzero.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.eg_inv_nonzero, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.eg_inv_nonzero] at body
  -- `s`
  obtain ⟨v1, m1, bs1, de1, mt1, d1⟩ := body.letValue_inv
  obtain ⟨rfl, rfl⟩ := (pure_add cf% cf% : Pure _ _ (.field (a.c0 + a.c2))) de1
  rw [matchPattern_bind] at mt1
  simp only [Except.ok.injEq, Option.some.injEq] at mt1
  subst mt1
  -- `d0`, `d1`, `d2`
  obtain ⟨v2, m2, bs2, de2, mt2, d2⟩ := d1.letValue_inv
  obtain ⟨rfl, rfl⟩ := (Pure.congr (w := .field (Fp3Model.adjugate a).c0)
    (pure_sub (pure_mul lk% lk%) (pure_mul cf% (pure_add cf% cf%))) (by rfl)) de2
  rw [matchPattern_bind] at mt2
  simp only [Except.ok.injEq, Option.some.injEq] at mt2
  subst mt2
  obtain ⟨v3, m3, bs3, de3, mt3, d3⟩ := d2.letValue_inv
  obtain ⟨rfl, rfl⟩ := (Pure.congr (w := .field (Fp3Model.adjugate a).c1)
    (pure_sub (pure_mul cf% cf%) (pure_mul cf% cf%)) (by rfl)) de3
  rw [matchPattern_bind] at mt3
  simp only [Except.ok.injEq, Option.some.injEq] at mt3
  subst mt3
  obtain ⟨v4, m4, bs4, de4, mt4, d4⟩ := d3.letValue_inv
  obtain ⟨rfl, rfl⟩ := (Pure.congr (w := .field (Fp3Model.adjugate a).c2)
    (pure_sub (pure_mul cf% cf%) (pure_mul cf% lk%)) (by rfl)) de4
  rw [matchPattern_bind] at mt4
  simp only [Except.ok.injEq, Option.some.injEq] at mt4
  subst mt4
  -- the norm
  obtain ⟨v5, m5, bs5, de5, mt5, d5⟩ := d4.letValue_inv
  obtain ⟨rfl, rfl⟩ := (Pure.congr (w := .field (Fp3Model.norm a))
    (pure_add (pure_add (pure_mul cf% lk%) (pure_mul cf% lk%)) (pure_mul cf% lk%)) (by rfl)) de5
  rw [matchPattern_bind] at mt5
  simp only [Except.ok.injEq, Option.some.injEq] at mt5
  subst mt5
  -- its checked inverse
  obtain ⟨v6, m6, bs6, de6, mt6, d6⟩ := d5.letValue_inv
  obtain ⟨vs, m7, args, callee⟩ := de6.call_inv
  obtain ⟨u1, us1, m8, rfl, du1, args1⟩ := args.cons_inv
  obtain ⟨rfl, rfl⟩ := (lk% : Pure _ _ (.field (Fp3Model.norm a))) du1
  obtain ⟨rfl, rfl⟩ := args1.nil_inv
  rw [instanceName_plain_some] at callee
  obtain ⟨hn, rfl, rfl⟩ := gl_inv_nonzero_spec callee
  rw [matchPattern_bind] at mt6
  simp only [Except.ok.injEq, Option.some.injEq] at mt6
  subst mt6
  obtain ⟨rfl, rfl⟩ := (pure_array3 (pure_mul lk% lk%) (pure_mul lk% lk%)
    (pure_mul lk% lk%)) d6
  have ha : a ≠ 0 := by
    rintro rfl
    exact hn (by simp [Fp3Model.norm]; rfl)
  exact ⟨ha, (MultiStarkSource.Aggregate.Field.egV_inv a).symm, rfl⟩

/-! ## The `Pcs` wrappers -/

/-- **`Pcs::eg3_add`** is `extAdd`. -/
theorem eg3_add_refines {a b : ExtGl} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Pcs::eg3_add" [extV a, extV b] h r h') :
    h' = h ∧ RepExt h' (extAdd a b) r := by
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.FriFold.eg3_add_spec (a := toF3 a)
    (b := toF3 b) ev
  exact ⟨rfl, repExt_of_toF3 (extAdd_ok a b) (WireBridge.toF3_extAdd a b)⟩

/-- **`Pcs::eg3_mul`** is `extMul`. -/
theorem eg3_mul_refines {a b : ExtGl} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Pcs::eg3_mul" [extV a, extV b] h r h') :
    h' = h ∧ RepExt h' (extMul a b) r := by
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.FriFold.eg3_mul_spec (a := toF3 a)
    (b := toF3 b) ev
  exact ⟨rfl, repExt_of_toF3 (extMul_ok a b) (WireBridge.toF3_extMul a b)⟩

/-- **`Pcs::eg3_sub`** is `extSub`. -/
theorem eg3_sub_refines {a b : ExtGl} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Pcs::eg3_sub" [extV a, extV b] h r h') :
    h' = h ∧ RepExt h' (extSub a b) r := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Pcs.eg3_sub.lookup
    (by simp [MultiStarkSource.Aggregate.Pcs.eg3_sub, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Pcs.eg3_sub] at body
  obtain ⟨rfl, rfl⟩ := (pure_call2v (eg_sub_spec (a := toF3 a) (b := toF3 b))
    (lk% : Pure _ _ (egV (toF3 a))) (lk% : Pure _ _ (egV (toF3 b)))) body
  exact ⟨rfl, repExt_of_toF3 (extSub_ok a b) (WireBridge.toF3_extSub a b)⟩

/-- **`Pcs::eg3_neg`** is `extNeg`. -/
theorem eg3_neg_refines {a : ExtGl} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Pcs::eg3_neg" [extV a] h r h') :
    h' = h ∧ RepExt h' (extNeg a) r := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Pcs.eg3_neg.lookup
    (by simp [MultiStarkSource.Aggregate.Pcs.eg3_neg, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Pcs.eg3_neg] at body
  obtain ⟨rfl, rfl⟩ := (pure_call1 (eg_neg_spec (a := toF3 a))
    (lk% : Pure _ _ (egV (toF3 a)))) body
  exact ⟨rfl, repExt_of_toF3 (extNeg_ok a) (WireBridge.toF3_extNeg a)⟩

/-- **`Pcs::eg3_eq`** is the indicator `extEq`. -/
theorem eg3_eq_refines {a b : ExtGl} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Pcs::eg3_eq" [extV a, extV b] h r h') :
    h' = h ∧ RepNat h' (extEq a b) r := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Pcs.eg3_eq.lookup
    (by simp [MultiStarkSource.Aggregate.Pcs.eg3_eq, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Pcs.eg3_eq] at body
  obtain ⟨rfl, rfl⟩ := (pure_call2v (eg_eq_spec (a := toF3 a) (b := toF3 b))
    (lk% : Pure _ _ (egV (toF3 a))) (lk% : Pure _ _ (egV (toF3 b)))) body
  refine ⟨rfl, ?_, ?_⟩
  · by_cases hab : toF3 a = toF3 b
    · rw [(WireBridge.toF3_eq_iff a b).1 hab]
      simp [hab]
    · have : extEq a b = 0 := by
        rcases WireBridge.extEq_zero_or_one a b with e | e
        · exact e
        · exact absurd ((WireBridge.toF3_eq_iff a b).2 e) hab
      rw [this]
      simp [hab]
  · rcases WireBridge.extEq_zero_or_one a b with e | e <;> rw [e, canon_iff] <;> decide

/-- **`Pcs::eg3_inv_nonzero`** fails at `0` and is otherwise `extInvDirect`. -/
theorem eg3_inv_nonzero_refines {a : ExtGl} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Pcs::eg3_inv_nonzero" [extV a] h r h') :
    extIsZero a = 0 ∧ h' = h ∧ RepExt h' (extInvDirect a) r := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Pcs.eg3_inv_nonzero.lookup
    (by simp [MultiStarkSource.Aggregate.Pcs.eg3_inv_nonzero, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Pcs.eg3_inv_nonzero] at body
  obtain ⟨vs, m, args, callee⟩ := body.call_inv
  obtain ⟨u1, us1, m1, rfl, du1, args1⟩ := args.cons_inv
  obtain ⟨rfl, rfl⟩ := (lk% : Pure _ _ (egV (toF3 a))) du1
  obtain ⟨rfl, rfl⟩ := args1.nil_inv
  rw [instanceName_plain_some] at callee
  obtain ⟨ha, rfl, rfl⟩ := eg_inv_nonzero_spec callee
  refine ⟨?_, rfl, repExt_of_toF3 (extInvDirect_ok a) (WireBridge.toF3_extInvDirect a)⟩
  rcases WireBridge.extIsZero_zero_or_one a with e | e
  · exact e
  · exact absurd ((WireBridge.toF3_eq_zero_iff a).2 e) ha

/-- **`Pcs::eg3_div_nonzero`** fails when the divisor is `0` and is otherwise
`extMul a (extInvDirect b)`. -/
theorem eg3_div_nonzero_refines {a b : ExtGl} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Pcs::eg3_div_nonzero" [extV a, extV b] h r h') :
    extIsZero b = 0 ∧ h' = h ∧ RepExt h' (extMul a (extInvDirect b)) r := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Pcs.eg3_div_nonzero.lookup
    (by simp [MultiStarkSource.Aggregate.Pcs.eg3_div_nonzero, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Pcs.eg3_div_nonzero] at body
  obtain ⟨vs, m, args, callee⟩ := body.call_inv
  obtain ⟨u1, us1, m1, rfl, du1, args1⟩ := args.cons_inv
  obtain ⟨rfl, rfl⟩ := (lk% : Pure _ _ (egV (toF3 a))) du1
  obtain ⟨u2, us2, m2, rfl, du2, args2⟩ := args1.cons_inv
  obtain ⟨rfl, rfl⟩ := args2.nil_inv
  obtain ⟨vs', m', args', callee'⟩ := du2.call_inv
  obtain ⟨w1, ws1, m3, rfl, dw1, args1'⟩ := args'.cons_inv
  obtain ⟨rfl, rfl⟩ := (lk% : Pure _ _ (egV (toF3 b))) dw1
  obtain ⟨rfl, rfl⟩ := args1'.nil_inv
  rw [instanceName_plain_some] at callee callee'
  obtain ⟨hb, rfl, rfl, -⟩ := eg3_inv_nonzero_refines (a := b) callee'
  obtain ⟨rfl, hr⟩ := eg3_mul_refines (a := a) (b := extInvDirect b) callee
  exact ⟨hb, rfl, hr⟩

end Refine.Pcs
