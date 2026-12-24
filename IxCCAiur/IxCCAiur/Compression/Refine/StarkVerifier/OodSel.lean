import IxCCAiur.Compression.Refine.StarkVerifier.OodArith
import IxCCAiur.Compression.WireBridge.OodSel

/-! # The trace domain at the out-of-domain point (`Refine.StarkVerifier`)

* `pow2_refines`: `StarkVerifier::pow2(l)` is `glPow2 l`, the height `2^l` as a field element;
* `two_adic_gen_refines`: `StarkVerifier::two_adic_gen(k)` is `glTwoAdicGen k` for `k ≤ 32`
  (the contract `FriFold.two_adic_gen_spec` and the mirror's table, `cast_glTwoAdicGen`);
* `trace_vanishing_refines`: `ζ^(2^l) - 1`;
* `trace_selectors_refines`: `StarkVerifier::trace_selectors(ζ, l)` is `traceSelectors ζ l`.
  The deployed function divides by `ζ - 1`, `ζ - g⁻¹` and `ζ^(2^l) - 1` with checked inverses,
  so each is nonzero; the mirror's total inverse agrees there. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open IxVM.Refinement.Ingress (binop_add binop_sub binop_mul)

/-! ## `pow2` -/

theorem pow2_obs : ∀ (l : Nat) {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon l → ObsFn W "StarkVerifier::pow2" [natV l] h r h' cs →
    h' = h ∧ r = natV (glPow2 l)
  | 0, r, h, h', cs, _, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pow2».obs ob with
      ⟨-, rfl, rfl, -⟩ | ⟨_, _, _, hne, -⟩
    · exact ⟨rfl, by simp [glPow2]⟩
    · exact (hne (by simp)).elim
  | l + 1, r, h, h', cs, hl, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pow2».obs ob with
      ⟨hz, -⟩ | ⟨_, _, _, -, hsub, e1, hmul, -⟩
    · exact absurd hz (natV_succ_ne_zero hl)
    · obtain rfl := sub_one_natV hsub
      obtain ⟨rfl, rfl⟩ := pow2_obs l (by unfold Canon at hl ⊢; omega) e1
      rw [binop_mul hmul]
      refine ⟨rfl, ?_⟩
      simp only [natV, glPow2, castF_glAdd]
      ring_nf

/-- **`StarkVerifier::pow2(l)`** is `glPow2 l`. -/
theorem pow2_refines {l : Nat} {r : SourceValue F} {h h' : Heap F} (hl : Canon l)
    (ev : EvalFn W "StarkVerifier::pow2" [natV l] h r h') :
    h' = h ∧ r = natV (glPow2 l) :=
  let ⟨_, ob⟩ := ev.observe
  pow2_obs l hl ob

/-! ## `two_adic_gen` -/

/-- **`StarkVerifier::two_adic_gen(k)`** is `glTwoAdicGen k`, for `k ≤ 32`. -/
theorem two_adic_gen_refines {k : Nat} {r : SourceValue F} {h h' : Heap F} (hk : k ≤ 32)
    (ev : EvalFn W "StarkVerifier::two_adic_gen" [natV k] h r h') :
    h' = h ∧ r = natV (glTwoAdicGen k) := by
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.FriFold.two_adic_gen_spec hk ev
  exact ⟨rfl, congrArg Value.field (WireBridge.cast_glTwoAdicGen (by omega)).symm⟩

/-! ## The vanishing polynomial and the selectors -/

theorem extExpPow2_ok : ∀ (k : Nat) {e : ExtGl}, ExtOk e → ExtOk (extExpPow2 e k)
  | 0, _, he => he
  | k + 1, e, _ => extExpPow2_ok k (Refine.Pcs.extMul_ok e e)

/-- **`StarkVerifier::trace_vanishing(ζ, l)`** is `ζ^(2^l) - 1`. -/
theorem trace_vanishing_refines {zeta : ExtGl} {l : Nat} {vz r : SourceValue F} {h h' : Heap F}
    (hl : Canon l) (hz : RepExt h zeta vz)
    (ev : EvalFn W "StarkVerifier::trace_vanishing" [vz, natV l] h r h') :
    h' = h ∧ RepExt h' (extSub (extExpPow2 zeta l) extOne) r := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, e1, e2, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::trace_vanishing».obs ob
  obtain ⟨rfl, rfl, -⟩ := ext_exp_pow2_refines hl hz e1.erase
  rw [← extV_one] at e2
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines e2.erase
  exact ⟨rfl, rfl, Refine.Pcs.extSub_ok _ _⟩

/-- The selectors' values as the deployed tuple
`(is_first, is_last, is_transition, inv_vanishing, g, ζⁿ)`. -/
def selV (s : TraceSelectors) : SourceValue F :=
  .tuple [extV s.isFirst, extV s.isLast, extV s.isTrans, extV s.invVan, natV s.gen,
    extV s.zetaPowN]

theorem traceSelectors_ok {zeta : ExtGl} (hz : ExtOk zeta) (l : Nat) :
    ExtOk (traceSelectors zeta l).isFirst ∧ ExtOk (traceSelectors zeta l).isLast ∧
      ExtOk (traceSelectors zeta l).isTrans ∧ ExtOk (traceSelectors zeta l).invVan ∧
      ExtOk (traceSelectors zeta l).zetaPowN := by
  simp only [traceSelectors]
  exact ⟨Refine.Pcs.extMul_ok _ _, Refine.Pcs.extMul_ok _ _, Refine.Pcs.extSub_ok _ _,
    Refine.Pcs.extInvDirect_ok _, extExpPow2_ok l hz⟩

/-- **`StarkVerifier::trace_selectors(ζ, l)`** is `traceSelectors ζ l`, for `l ≤ 32`; the
vanishing polynomial `ζ^(2^l) - 1` is not zero. -/
theorem trace_selectors_refines {zeta : ExtGl} {l : Nat} {vz r : SourceValue F} {h h' : Heap F}
    (hl : l ≤ 32) (hz : RepExt h zeta vz)
    (ev : EvalFn W "StarkVerifier::trace_selectors" [vz, natV l] h r h') :
    h' = h ∧ extIsZero (extSub (traceSelectors zeta l).zetaPowN extOne) = 0 ∧
      r = selV (traceSelectors zeta l) := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨rfl, hzok⟩ := hz
  have hlc : Canon l := canon_lt (by omega)
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::trace_selectors».obs ob
  rename_i e_exp e_sub1 e_gen e_inv e_sub2 e_div1 e_sub3 e_div2 e_sub4 e_inv2 hr hh _
  subst hr hh
  obtain ⟨rfl, rfl, -⟩ := ext_exp_pow2_refines hlc ⟨rfl, hzok⟩ e_exp.erase
  rw [← extV_one] at e_sub1 e_sub2
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines e_sub1.erase
  obtain ⟨rfl, rfl⟩ := two_adic_gen_refines hl e_gen.erase
  obtain ⟨-, rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_inv_nonzero_spec e_inv.erase
  rw [← castF_glInv, ← extV_ofBase] at e_sub3 e_sub4
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines e_sub2.erase
  obtain ⟨-, rfl, rfl, -⟩ := Refine.Pcs.eg3_div_nonzero_refines e_div1.erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines e_sub3.erase
  obtain ⟨-, rfl, rfl, -⟩ := Refine.Pcs.eg3_div_nonzero_refines e_div2.erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines e_sub4.erase
  obtain ⟨hnz, rfl, rfl, -⟩ := Refine.Pcs.eg3_inv_nonzero_refines e_inv2.erase
  refine ⟨rfl, by simpa only [traceSelectors] using hnz, ?_⟩
  simp only [selV, traceSelectors]

end Refine.StarkVerifier
