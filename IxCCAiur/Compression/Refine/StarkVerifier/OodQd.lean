import IxCCAiur.Compression.Refine.StarkVerifier.OodArith

/-! # The number of quotient chunks (`Refine.StarkVerifier`)

`StarkVerifier::quotient_degree_of(md)` tabulates the least power of two at least `md - 1` for
`md ≤ 17` and answers `32` otherwise, as the mirror's `quotientDegreeOf` does. The deployed match
takes the first arm whose literal equals `md`, so a derivation through the last arm has
`md ∉ {0, …, 17}`. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-- **`StarkVerifier::quotient_degree_of(md)`** is `quotientDegreeOf md`. -/
theorem quotient_degree_of_refines {md : Nat} {r : SourceValue F} {h h' : Heap F}
    (hmd : Canon md) (ev : EvalFn W "StarkVerifier::quotient_degree_of" [natV md] h r h') :
    h' = h ∧ r = natV (quotientDegreeOf md) := by
  have body := ev.function_inv MultiStarkSource.Aggregate.StarkVerifier.quotient_degree_of.lookup
    (by simp [MultiStarkSource.Aggregate.StarkVerifier.quotient_degree_of,
      ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.StarkVerifier.quotient_degree_of] at body
  obtain ⟨inp, mid, bs, b, de, sel, db⟩ := body.matchValue_inv
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.pure_var (v := natV md) (by simp) de
  have lit : ∀ k : Nat, k < 18 → (md : F) = (k : F) → md = k := fun k _ e =>
    natCast_inj hmd (canon_lt (by omega)) e
  iterate 18
    rcases selectArm_literal_inv sel with ⟨hv, rfl, rfl⟩ | ⟨_, sel⟩
    · obtain ⟨rfl, rfl⟩ := db.literal_inv
      have hv' := Value.field.inj hv
      first
        | (rw [← Nat.cast_zero] at hv'; obtain rfl := lit 0 (by norm_num) hv')
        | (rw [← Nat.cast_one] at hv'; obtain rfl := lit 1 (by norm_num) hv')
        | (rw [← Nat.cast_ofNat] at hv'; obtain rfl := lit _ (by norm_num) hv')
      exact ⟨rfl, by simp [quotientDegreeOf]⟩
  obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel
  obtain ⟨rfl, rfl⟩ := db.literal_inv
  refine ⟨rfl, ?_⟩
  by_cases hmd18 : md < 18
  · exfalso
    interval_cases md <;> simp_all
  · have : quotientDegreeOf md = 32 := by
      simp [quotientDegreeOf, show ¬ md ≤ 2 by omega, show ¬ md ≤ 5 by omega,
        show ¬ md ≤ 9 by omega, show ¬ md ≤ 17 by omega, show md ≠ 3 by omega]
    rw [this]
    simp

end Refine.StarkVerifier
