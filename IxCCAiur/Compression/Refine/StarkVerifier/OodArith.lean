import IxCCAiur.Compression.Refine.StarkVerifier.OodTac

/-! # The scalar helpers of the out-of-domain check (`Refine.StarkVerifier`)

The helpers of `StarkVerifier::ood_loop` that compute on extension elements and field elements
refine the mirror's (`CompressWrapPure`, `StarkWire`):

* `ood_fold_refines` (`oodFold`), `from_ext_basis_refines` (`fromExtBasis`),
  `triple_mul_refines` (`tripleMul`), `quotient_eval_refines` (`quotientEval`);
* `ext_exp_pow2_refines` (`extExpPow2`), `pow2_refines` (`glPow2`), `two_adic_gen_refines`
  (`glTwoAdicGen`, for `k ≤ 32`), `trace_vanishing_refines`, `trace_selectors_refines`
  (`traceSelectors`; the deployed selectors check that `ζ ≠ 1`, `ζ ≠ g⁻¹` and `ζ^n ≠ 1`);
* `ext_is_zero_refines` (`extIsZero`), `ext_is_one_refines` (`extEq · extOne`),
  `quotient_degree_of_refines` (`quotientDegreeOf`).

The deployed counters are field elements; a canonical natural `k` selects the arm `0` exactly
when `k = 0`, and `k - 1` is the field element of `k - 1`. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open IxVM.Refinement.Ingress (binop_add binop_sub binop_mul)

/-! ## Naturals as field elements -/

theorem canon_lt {n : Nat} (h : n < 2 ^ 63) : Canon n := by
  have : (2 : Nat) ^ 63 < Aiur.Library.U32.Goldilocks.modulus := by decide
  unfold Canon p
  omega

theorem natV_succ_ne_zero {k : Nat} (hk : Canon (k + 1)) : natV (k + 1) ≠ .field 0 := by
  intro e
  have := natCast_inj (b := 0) hk (by unfold Canon p; decide) (by simpa using Value.field.inj e)
  omega

theorem natV_eq_lit {k n : Nat} (hk : Canon k) (hn : Canon n) (e : natV k = .field (n : F)) :
    k = n :=
  natCast_inj hk hn (Value.field.inj e)

theorem sub_one_natV {k : Nat} {v : SourceValue F}
    (e : evalBinOp .sub (natV (k + 1)) (.field 1) = .ok v) : v = natV k := by
  rw [binop_sub e]
  simp

/-! ## `ood_fold` -/

/-- **`StarkVerifier::ood_fold(acc, α, x)`** is `oodFold`: `acc · α + x`. -/
theorem ood_fold_refines {acc alpha x : ExtGl} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkVerifier::ood_fold" [extV acc, extV alpha, extV x] h r h') :
    h' = h ∧ RepExt h' (oodFold acc alpha x) r := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, e1, e2, -⟩ := MultiStarkSource.Aggregate.Obs.«StarkVerifier::ood_fold».obs ob
  ext_walk
  exact ⟨rfl, rfl, Refine.Pcs.extAdd_ok _ _⟩

/-! ## `ext_exp_pow2` -/

theorem ext_exp_pow2_obs : ∀ (k : Nat) {e : ExtGl} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, Canon k → RepExt h e v →
    ObsFn W "StarkVerifier::ext_exp_pow2" [v, natV k] h r h' cs →
    h' = h ∧ RepExt h' (extExpPow2 e k) r
  | 0, e, v, r, h, h', cs, _, he, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::ext_exp_pow2».obs ob with
      ⟨-, rfl, rfl, -⟩ | ⟨_, _, _, _, _, hne, -⟩
    · exact ⟨rfl, he⟩
    · exact (hne (by simp)).elim
  | k + 1, e, v, r, h, h', cs, hk, he, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::ext_exp_pow2».obs ob with
      ⟨hz, -, -, -⟩ | ⟨_, _, _, _, _, -, e1, hsub, e2, -⟩
    · exact absurd hz (natV_succ_ne_zero hk)
    · obtain ⟨rfl, -⟩ := he
      obtain ⟨rfl, hm⟩ := Refine.Pcs.eg3_mul_refines e1.erase
      obtain rfl := sub_one_natV hsub
      exact ext_exp_pow2_obs k (by unfold Canon at hk ⊢; omega) hm e2

/-- **`StarkVerifier::ext_exp_pow2(e, k)`** is `extExpPow2 e k`: `e^(2^k)` by `k` squarings. -/
theorem ext_exp_pow2_refines {k : Nat} {e : ExtGl} {v r : SourceValue F} {h h' : Heap F}
    (hk : Canon k) (he : RepExt h e v)
    (ev : EvalFn W "StarkVerifier::ext_exp_pow2" [v, natV k] h r h') :
    h' = h ∧ RepExt h' (extExpPow2 e k) r :=
  let ⟨_, ob⟩ := ev.observe
  ext_exp_pow2_obs k hk he ob

/-! ## Zero and one tests -/

theorem gl_is_zero_spec {a : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_is_zero" [.field a] h r h') :
    r = .field (if a = 0 then 1 else 0) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.gl_is_zero.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.gl_is_zero, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.gl_is_zero] at body
  exact Refine.Pcs.pure_call1 Refine.Pcs.fields_is_zero_spec
    (MultiStarkSource.Aggregate.Field.pure_var (by simp)) body

theorem glIsZero_field (c : Nat) :
    ((glIsZero c : Nat) : F) = if (c : F) = 0 then 1 else 0 := by
  unfold glIsZero
  by_cases hc : c % glPrime = 0
  · simp [hc, (castF_zero_iff c).2 hc]
  · have : ¬ (c : F) = 0 := fun e => hc ((castF_zero_iff c).1 e)
    simp [hc, this]

theorem extIsZero_field (e : ExtGl) :
    ((extIsZero e : Nat) : F) =
      (if (e.c0 : F) = 0 then 1 else 0) * (if (e.c1 : F) = 0 then 1 else 0) *
        (if (e.c2 : F) = 0 then 1 else 0) := by
  have h0 := glIsZero_field e.c0
  have h1 := glIsZero_field e.c1
  have h2 := glIsZero_field e.c2
  unfold extIsZero
  unfold glIsZero at h0 h1 h2 ⊢
  by_cases a0 : (e.c0 : F) = 0 <;> by_cases a1 : (e.c1 : F) = 0 <;>
    by_cases a2 : (e.c2 : F) = 0 <;> simp_all

/-- **`StarkVerifier::ext_is_zero(e)`** is `extIsZero e`. -/
theorem ext_is_zero_refines {e : ExtGl} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (he : RepExt h e v)
    (ob : ObsFn W "StarkVerifier::ext_is_zero" [v] h r h' cs) :
    Heap.Extends h h' ∧ r = natV (extIsZero e) := by
  obtain ⟨rfl, -⟩ := he
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, p0, z0, p1, z1, m1, p2, z2, m2, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::ext_is_zero».obs ob
  ext_walk
  obtain ⟨rfl, rfl⟩ := gl_is_zero_spec z0.erase
  obtain ⟨rfl, rfl⟩ := gl_is_zero_spec z1.erase
  obtain ⟨rfl, rfl⟩ := gl_is_zero_spec z2.erase
  rw [binop_mul m1] at m2
  rw [binop_mul m2]
  exact ⟨Heap.Extends.refl _, by rw [natV, extIsZero_field]⟩

/-- **`StarkVerifier::ext_is_one(e)`** is `extEq e extOne`, on canonical `e`. -/
theorem ext_is_one_refines {e : ExtGl} {v r : SourceValue F} {h h' : Heap F}
    (he : RepExt h e v) (ev : EvalFn W "StarkVerifier::ext_is_one" [v] h r h') :
    h' = h ∧ r = natV (extEq e extOne) := by
  obtain ⟨rfl, -⟩ := he
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, e1, -⟩ := MultiStarkSource.Aggregate.Obs.«StarkVerifier::ext_is_one».obs ob
  rw [← extV_one] at e1
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_eq_refines e1.erase
  exact ⟨rfl, rfl⟩

/-! ## `from_ext_basis`, `triple_mul` -/

theorem fromExtBasis_ok (c0 c1 c2 : ExtGl) : ExtOk (fromExtBasis c0 c1 c2) :=
  ⟨Refine.Pcs.glAdd_canon _ _, Refine.Pcs.glAdd_canon _ _, Refine.Pcs.glAdd_canon _ _⟩

/-- **`StarkVerifier::from_ext_basis(c0, c1, c2)`** is `fromExtBasis`. -/
theorem from_ext_basis_refines {c0 c1 c2 : ExtGl} {v0 v1 v2 r : SourceValue F} {h h' : Heap F}
    (h0 : RepExt h c0 v0) (h1 : RepExt h c1 v1) (h2 : RepExt h c2 v2)
    (ev : EvalFn W "StarkVerifier::from_ext_basis" [v0, v1, v2] h r h') :
    h' = h ∧ RepExt h' (fromExtBasis c0 c1 c2) r := by
  obtain ⟨rfl, -⟩ := h0
  obtain ⟨rfl, -⟩ := h1
  obtain ⟨rfl, -⟩ := h2
  obtain ⟨_, ob⟩ := ev.observe
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::from_ext_basis».obs ob
  ext_walk
  subst_vars
  refine ⟨rfl, ?_, fromExtBasis_ok c0 c1 c2⟩
  simp only [extV, natV, fromExtBasis, castF_glAdd]

/-- A triple of extension elements as the deployed `(Ext, Ext, Ext)`. -/
def RepTriple (_h : Heap F) (t : ExtTriple) (v : SourceValue F) : Prop :=
  v = .tuple [extV t.e0, extV t.e1, extV t.e2] ∧ ExtOk t.e0 ∧ ExtOk t.e1 ∧ ExtOk t.e2

theorem repTriple_mono : HeapMono₂ RepTriple := fun _ _ _ _ _ r => r

theorem tripleMul_ok (a b : ExtTriple) :
    ExtOk (tripleMul a b).e0 ∧ ExtOk (tripleMul a b).e1 ∧ ExtOk (tripleMul a b).e2 :=
  ⟨Refine.Pcs.extAdd_ok _ _, Refine.Pcs.extAdd_ok _ _, Refine.Pcs.extAdd_ok _ _⟩

/-- **`StarkVerifier::triple_mul(a0, a1, a2, b0, b1, b2)`** is `tripleMul`: Karatsuba in
`Ext[Y] / (Y³ - Y - 1)`. -/
theorem triple_mul_refines {a b : ExtTriple} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkVerifier::triple_mul"
      [extV a.e0, extV a.e1, extV a.e2, extV b.e0, extV b.e1, extV b.e2] h r h') :
    h' = h ∧ RepTriple h' (tripleMul a b) r := by
  obtain ⟨_, ob⟩ := ev.observe
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::triple_mul».obs ob
  ext_walk
  subst_vars
  exact ⟨rfl, rfl, tripleMul_ok a b⟩

/-! ## `quotient_eval`, `quotient_degree_of` -/

theorem quotientEval_ok : ∀ (sl : ExtGlList) (zpn pw : ExtGl), ExtOk (quotientEval sl zpn pw)
  | .nil, _, _ => Refine.Pcs.extZero_ok
  | .cons _ _, _, _ => Refine.Pcs.extAdd_ok _ _

/-- **`StarkVerifier::quotient_eval(slices, ζⁿ, pow)`** is `quotientEval`. -/
theorem quotient_eval_obs : ∀ (sl : ExtGlList) {zpn pw : ExtGl} {vs vz vp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepExtList h sl vs → RepExt h zpn vz → RepExt h pw vp →
    ObsFn W "StarkVerifier::quotient_eval" [vs, vz, vp] h r h' cs →
    h' = h ∧ RepExt h' (quotientEval sl zpn pw) r
  | sl, zpn, pw, vs, vz, vp, r, h, h', cs, hs, hz, hp, ob => by
    obtain ⟨rfl, hzok⟩ := hz
    obtain ⟨rfl, hpok⟩ := hp
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::quotient_eval».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨x_c, x_rest, _, _, _, _, _, _, _, _, _, _, ld, e1, e2, e3, e4, -⟩
    · rcases repList_load_inv hs ld with ⟨hnil, -⟩ | ⟨x, xs', hv, tp, -, he, -, -⟩
      · cases sl with
        | nil => exact ⟨rfl, by rw [← extV_zero]; exact ⟨rfl, Refine.Pcs.extZero_ok⟩⟩
        | cons _ _ => simp [ExtGlList.toL] at hnil
      · exact absurd he nil_ne_cons
    · rcases repList_load_inv hs ld with ⟨-, he⟩ | ⟨x, xs', hv, tp, hxs, he, hx, hr⟩
      · exact absurd he cons_ne_nil
      · obtain ⟨rfl, rfl⟩ := cons_inj he
        cases sl with
        | nil => simp [ExtGlList.toL] at hxs
        | cons c rest =>
          simp only [ExtGlList.toL, List.cons.injEq] at hxs
          obtain ⟨rfl, rfl⟩ := hxs
          obtain ⟨rfl, -⟩ := hx
          obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines e1.erase
          obtain ⟨rfl, hpz⟩ := Refine.Pcs.eg3_mul_refines e2.erase
          obtain ⟨rfl, hq⟩ := quotient_eval_obs rest hr ⟨rfl, hzok⟩ hpz e3
          obtain ⟨rfl, -⟩ := hq
          obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines e4.erase
          exact ⟨rfl, rfl, Refine.Pcs.extAdd_ok _ _⟩

/-- **`StarkVerifier::quotient_eval(slices, ζⁿ, pow)`** is `quotientEval`: the sum of the
slices weighted by `pow · (ζⁿ)^i`. -/
theorem quotient_eval_refines {sl : ExtGlList} {zpn pw : ExtGl} {vs vz vp r : SourceValue F}
    {h h' : Heap F} (hs : RepExtList h sl vs) (hz : RepExt h zpn vz) (hp : RepExt h pw vp)
    (ev : EvalFn W "StarkVerifier::quotient_eval" [vs, vz, vp] h r h') :
    h' = h ∧ RepExt h' (quotientEval sl zpn pw) r :=
  let ⟨_, ob⟩ := ev.observe
  quotient_eval_obs sl hs hz hp ob

end Refine.StarkVerifier
