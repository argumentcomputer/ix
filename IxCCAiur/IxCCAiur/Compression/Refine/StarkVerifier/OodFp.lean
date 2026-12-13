import IxCCAiur.Compression.Refine.StarkVerifier.OodArith

/-! # The fingerprint of a claim (`Refine.StarkVerifier`)

`StarkVerifier::fingerprint_vals(γ, vals)` checks every word of a claim canonical
(`Goldilocks::gl_lt_p`, the mirror's `glLtPBytes`) and folds the words' field values
(`Goldilocks::gl_val`, the mirror's `glValBytes`) with `γ` (`fingerprint_vals_refines`, the
mirror's `fingerprintVals`, together with `u64ListAllLtP vals = 1`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Field (Pure Pure.congr pure_var pure_literal pure_index pure_let)
open MultiStarkSource.Aggregate.Rows (pure_badd pure_bsub pure_bmul pure_call1 u8_toField_spec
  isZero_spec)

/-- `UInt8::to_field(x[i])` of a local word `x`. -/
local macro "tf%" : term => `(pure_call1 (f := id) u8_toField_spec
  (pure_index (pure_var (by rfl)) (by rfl)))

theorem castF_glValBytes (x : U64Bytes) :
    ((glValBytes x : Nat) : F) = (x.b0 : F) + 256 * x.b1 + 65536 * x.b2 + 16777216 * x.b3 +
      4294967296 * x.b4 + 1099511627776 * x.b5 + 281474976710656 * x.b6 +
      72057594037927936 * x.b7 := by
  simp only [glValBytes, glOfU32Pair, castF_glAdd, castF_glMul]
  push_cast
  ring

/-- **`Goldilocks::gl_val(x)`** is `glValBytes x`. -/
theorem gl_val_spec {x : U64Bytes} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_val" [u64V x] h r h') :
    r = natV (glValBytes x) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.gl_val.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.gl_val, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.gl_val] at body
  refine Pure.congr (pure_badd (pure_badd (pure_badd (pure_badd (pure_badd (pure_badd
    (pure_badd tf% (pure_bmul (pure_literal _) tf%)) (pure_bmul (pure_literal _) tf%))
    (pure_bmul (pure_literal _) tf%)) (pure_bmul (pure_literal _) tf%))
    (pure_bmul (pure_literal _) tf%)) (pure_bmul (pure_literal _) tf%))
    (pure_bmul (pure_literal _) tf%)) ?_ body
  rw [natV, castF_glValBytes]
  simp

theorem glLtPBytes_field {x : U64Bytes} (hx : U64Ok x) :
    ((glLtPBytes x : Nat) : F) =
      1 - (if ((x.b4 : F) + x.b5 + x.b6 + x.b7 - 1020) = 0 then 1 else 0) *
        (1 - if ((x.b0 : F) + x.b1 + x.b2 + x.b3) = 0 then 1 else 0) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  have ehi : ((x.b4 : F) + x.b5 + x.b6 + x.b7 - 1020 = 0) ↔ x.b4 + x.b5 + x.b6 + x.b7 = 1020 := by
    rw [sub_eq_zero]
    constructor
    · intro e
      exact natCast_inj (canon_lt (by omega)) (canon_lt (by omega)) (by push_cast; exact e)
    · intro e
      have := congrArg (Nat.cast : Nat → F) e
      push_cast at this
      exact this
  have elo : ((x.b0 : F) + x.b1 + x.b2 + x.b3 = 0) ↔ x.b0 + x.b1 + x.b2 + x.b3 = 0 := by
    constructor
    · intro e
      exact natCast_inj (canon_lt (by omega)) (canon_lt (by omega)) (by push_cast; exact e)
    · intro e
      have := congrArg (Nat.cast : Nat → F) e
      push_cast at this
      exact this
  unfold glLtPBytes
  by_cases a : x.b4 + x.b5 + x.b6 + x.b7 = 1020 <;> by_cases b : x.b0 + x.b1 + x.b2 + x.b3 = 0 <;>
    simp [a, b, ehi, elo]

/-- **`Goldilocks::gl_lt_p(x)`** on a word of bytes is `glLtPBytes x`. -/
theorem gl_lt_p_spec' {x : U64Bytes} {r : SourceValue F} {h h' : Heap F} (hx : U64Ok x)
    (ev : EvalFn W "Goldilocks::gl_lt_p" [u64V x] h r h') :
    r = natV (glLtPBytes x) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.gl_lt_p.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.gl_lt_p, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.gl_lt_p] at body
  refine Pure.congr
    (pure_let
      (pure_call1 isZero_spec
        (pure_bsub (pure_badd (pure_badd (pure_badd tf% tf%) tf%) tf%) (pure_literal 1020)))
      (pure_let
        (pure_call1 isZero_spec (pure_badd (pure_badd (pure_badd tf% tf%) tf%) tf%))
        (pure_bsub (pure_literal 1)
          (pure_bmul (pure_var (by rfl)) (pure_bsub (pure_literal 1) (pure_var (by rfl)))))))
    ?_ body
  rw [natV, glLtPBytes_field hx]
  simp

/-- The words of a represented list are checked bytes. -/
theorem u64L_eq_cons {vs : U64List} {a : U64Bytes} {l : List U64Bytes} (h : vs.toL = a :: l) :
    ∃ rest, vs = .cons a rest ∧ rest.toL = l := by
  cases vs with
  | nil => simp [U64List.toL] at h
  | cons x rest =>
    simp only [U64List.toL, List.cons.injEq] at h
    exact ⟨rest, by rw [h.1], h.2⟩

theorem u64L_eq_nil {vs : U64List} (h : vs.toL = []) : vs = .nil := by
  cases vs with
  | nil => rfl
  | cons _ _ => simp [U64List.toL] at h

theorem fingerprintVals_ok (fch : ExtGl) : ∀ vals : U64List, ExtOk (fingerprintVals fch vals)
  | .nil => Refine.Pcs.extZero_ok
  | .cons _ _ => Refine.Pcs.extAdd_ok _ _

theorem fingerprint_vals_obs {fch : ExtGl} :
    ∀ (vals : U64List) {vv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepU64List h vals vv →
    ObsFn W "StarkVerifier::fingerprint_vals" [extV fch, vv] h r h' cs →
    h' = h ∧ u64ListAllLtP vals = 1 ∧ RepExt h (fingerprintVals fch vals) r
  | vals, vv, r, h, h', cs, hv, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::fingerprint_vals».obs ob with
      ⟨ld, rfl, rfl, -⟩ |
      ⟨x_v, x_rest, v1, m1, _, _, v2, v3, m2, _, m3, _, v4, m4, _, ld, e1, hlt, e2, e3, e4, e5, -⟩
    · obtain rfl := u64L_eq_nil (repList_load_nil hv ld)
      exact ⟨rfl, rfl, by rw [← extV_zero]; exact ⟨rfl, Refine.Pcs.extZero_ok⟩⟩
    · obtain ⟨w, ws, hxs, ⟨rfl, hw⟩, hrest⟩ := repList_load_cons hv ld
      obtain ⟨rest, rfl, rfl⟩ := u64L_eq_cons hxs
      obtain ⟨rfl, rfl⟩ := gl_lt_p_spec' hw e1.erase
      obtain ⟨rfl, rfl⟩ := gl_val_spec e2.erase
      obtain ⟨rfl, hall, hr⟩ := fingerprint_vals_obs rest hrest e3
      obtain ⟨rfl, -⟩ := hr
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines e4.erase
      rw [← extV_ofBase] at e5
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines e5.erase
      have hlt1 : glLtPBytes w = 1 := by
        have h01 : glLtPBytes w ≤ 1 := by
          unfold glLtPBytes; dsimp only; split <;> (try split) <;> omega
        exact natCast_inj (canon_lt (by omega)) (canon_lt (by omega))
          (by simpa using Value.field.inj hlt)
      refine ⟨rfl, ?_, rfl, Refine.Pcs.extAdd_ok _ _⟩
      simp [u64ListAllLtP, hlt1, hall]

/-- **`StarkVerifier::fingerprint_vals(γ, vals)`** is `fingerprintVals γ vals`, and every word is
canonical (`u64ListAllLtP vals = 1`). -/
theorem fingerprint_vals_refines {fch : ExtGl} {vals : U64List} {vv r : SourceValue F}
    {h h' : Heap F} (hv : RepU64List h vals vv)
    (ev : EvalFn W "StarkVerifier::fingerprint_vals" [extV fch, vv] h r h') :
    h' = h ∧ u64ListAllLtP vals = 1 ∧ RepExt h (fingerprintVals fch vals) r :=
  let ⟨_, ob⟩ := ev.observe
  fingerprint_vals_obs vals hv ob

end Refine.StarkVerifier
