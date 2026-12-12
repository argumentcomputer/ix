import IxCCAiur.Compression.Refine.Mmcs.Rep
import Ix.Cert.MultiStarkSource.Blake3
import IxVM_A_Refinement.Lib.Words

/-! # Library contracts the MMCS verifier uses, in the aggregator's world (`Refine.Mmcs.Lib`)

`UInt32::less_than_fields`, `UInt64::eq` and `Fields::is_zero` are the word library's, which the
aggregator and IxVM share: `lib_agree` checks by evaluation that the two worlds agree on the
functions and maps they reach, so IxVM's specifications (`IxVM.Refinement.Lib`) hold in the
aggregator's world `W`. -/

set_option autoImplicit false

namespace Refine.Mmcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Transfer
open MultiStarkSource.Aggregate (W)

/-- The library functions and maps the MMCS verifier's comparisons reach. -/
def libNames : List String :=
  multistark_closure% "UInt32::less_than_fields" ++ multistark_closure% "UInt64::eq" ++
  multistark_closure% "Fields::is_zero"

/-- **The aggregator's world and IxVM's agree on the comparisons.** -/
theorem lib_agree : Agree W IxVM_A.source.world (· ∈ libNames) :=
  agree_of_sourceAgree (fuel := 2) (by decide +kernel) rfl

theorem toIxVM {name : String} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} (hn : name ∈ libNames) (ev : EvalFn W name args h r h') :
    ∃ cs, ObsFn IxVM_A.source.world name args h r h' cs :=
  (EvalFn.transfer lib_agree ev hn).observe

/-- **`UInt32::less_than_fields(a, b)`**: both arguments are below `2^32`, the result is `1`
exactly when `a.val < b.val`, and the heap is left. -/
theorem lt_fields {a b : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt32::less_than_fields" [.field a, .field b] h r h') :
    a.val < 4294967296 ∧ b.val < 4294967296 ∧ (r = .field 1 ↔ a.val < b.val) ∧
      (r = .field 0 ∨ r = .field 1) ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  exact IxVM.Refinement.Lib.less_than_fields_field ob

/-- **`Fields::is_zero(x)`** is the indicator of `x = 0`. -/
theorem is_zero {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fields::is_zero" [.field x] h r h') :
    r = .field (if x = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨_, ob⟩ := ev.observe
  exact MultiStarkSource.Aggregate.Keyed.fields_isZero_k' ob

/-- A canonical natural's field element has it as value. -/
theorem val_natCast {n : Nat} (hn : Canon n) : ((n : F)).val = n :=
  ZMod.val_cast_of_lt hn

/-- A word of checked bytes is the library's word of its machine word. -/
theorem libRepU64 (h : Heap F) {x : U64Bytes} (hx : U64Ok x) :
    Aiur.Library.RepU64 h (wordU x) (u64V x) := by
  have ht := wordU_toNat hx
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  simp only [Aiur.Library.RepU64, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append, ht, WireBridge.u64Val, u64V,
    natV, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> norm_num <;> omega

/-- **`UInt64::eq(a, b)`** on two words of checked bytes: `1` exactly when they are equal. -/
theorem u64_eq {a b : U64Bytes} {r : SourceValue F} {h h' : Heap F} (ha : U64Ok a)
    (hb : U64Ok b) (ev : EvalFn W "UInt64::eq" [u64V a, u64V b] h r h') :
    r = .field (if a = b then 1 else 0) ∧ h' = h := by
  obtain ⟨_, ob⟩ := toIxVM (by decide +kernel) ev
  obtain ⟨rfl, rfl⟩ := IxVM.Refinement.Lib.u64_eq_spec (libRepU64 h ha) (libRepU64 h hb) ob
  refine ⟨?_, rfl⟩
  rw [wordU_toNat ha, wordU_toNat hb]
  by_cases e : a = b
  · subst e; simp
  · have : WireBridge.u64Val a ≠ WireBridge.u64Val b := by
      intro e'
      apply e
      have := congrArg (fun n => (UInt64.ofNat n : UInt64)) e'
      exact wordU_inj' ha hb this
    simp [this, e]
where
  wordU_inj' {x y : U64Bytes} (hx : U64Ok x) (hy : U64Ok y) (e : wordU x = wordU y) : x = y := by
    have e' := congrArg UInt64.toNat e
    rw [wordU_toNat hx, wordU_toNat hy] at e'
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := x
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := y
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hx
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hy
    simp only [WireBridge.u64Val] at e' a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
    simp only [U64Bytes.mk.injEq]
    omega

theorem u64BytesEq_eq (a b : U64Bytes) : u64BytesEq a b = if a = b then 1 else 0 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
  by_cases e : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    simp [u64BytesEq]
  · have : ¬ (U64Bytes.mk a0 a1 a2 a3 a4 a5 a6 a7 = U64Bytes.mk b0 b1 b2 b3 b4 b5 b6 b7) := by
      simp only [U64Bytes.mk.injEq]; exact e
    simp only [this, ↓reduceIte]
    simp only [u64BytesEq, Bool.and_eq_true, beq_iff_eq]
    split_ifs with h
    · exact absurd ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2,
        h.1.1.2, h.1.2, h.2⟩ e
    · rfl

theorem digestBytesEq_eq (a b : DigestBytes) : digestBytesEq a b = if a = b then 1 else 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [digestBytesEq, u64BytesEq_eq, DigestBytes.mk.injEq]
  by_cases e0 : a0 = b0 <;> by_cases e1 : a1 = b1 <;> by_cases e2 : a2 = b2 <;>
    by_cases e3 : a3 = b3 <;> simp [e0, e1, e2, e3]

end Refine.Mmcs
