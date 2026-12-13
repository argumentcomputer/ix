import IxCCAiur.Compression.Refine.Transcript.Sample
import Ix.Cert.MultiStarkSource.Obs.MLib

/-! # Goldilocks bytes against the mirror (`Refine.Goldilocks`)

* `gl_val_spec`: `Goldilocks::gl_val` of the eight bytes of a word is the word as a field
  element (`Ix.Cert.MultiStarkRefinement.glValModel`).
* `gl_val_refines`: on a mirror word below the order it is the mirror's `glValBytes`.
* `gl_to_bytes_refines`: `Goldilocks::gl_to_bytes(v)` returns the eight bytes of the canonical
  value of `v`, the mirror's `u64BytesOfNat v.val`; the hinted bytes are pinned by the checks
  `gl_val(r) = v` and `gl_lt_p(r) = 1`. -/

set_option autoImplicit false

namespace Refine.Goldilocks

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Field (Pure pure_var pure_index pure_literal)
open MultiStarkSource.Aggregate.Rows (pure_badd pure_bmul pure_call1 u8_toField_spec)
open IxVM.Refinement.Ingress (bv u64v u64b)

local macro "tf%" : term => `(pure_call1 (f := id) u8_toField_spec
  (pure_index (pure_var (by rfl)) (by rfl)))

/-- **`Goldilocks::gl_val(x)`** on the bytes of a word is the word as a field element, and
leaves the heap. -/
theorem gl_val_spec {w : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_val" [u64v w] h r h') :
    r = .field (w.toNat : F) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.gl_val.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.gl_val, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.gl_val] at body
  obtain ⟨rfl, rfl⟩ := (MultiStarkSource.Aggregate.Field.Pure.congr
    (pure_badd (pure_badd (pure_badd (pure_badd (pure_badd (pure_badd (pure_badd tf%
      (pure_bmul (pure_literal 256) tf%)) (pure_bmul (pure_literal 65536) tf%))
      (pure_bmul (pure_literal 16777216) tf%)) (pure_bmul (pure_literal 4294967296) tf%))
      (pure_bmul (pure_literal 1099511627776) tf%)) (pure_bmul (pure_literal 281474976710656) tf%))
      (pure_bmul (pure_literal 72057594037927936) tf%))
    (w := .field (Ix.Cert.MultiStarkRefinement.glValModel (fun i => u64b w i))) rfl) body
  refine ⟨?_, rfl⟩
  rw [Ix.Cert.MultiStarkRefinement.glValModel_eq_natCast,
    MultiStarkSource.Aggregate.Rows.leBytes8Nat_u64b]

/-- **`Goldilocks::gl_val(x)`** on a mirror word is the field element of its little-endian
value; below the order that is the mirror's `glValBytes`. -/
theorem gl_val_refines {x : U64Bytes} (hx : U64Ok x) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_val" [u64V x] h r h') :
    h' = h ∧ r = natV (CompressWrapSpec.u64BytesToNat x) := by
  obtain ⟨w, hv, hw⟩ := Refine.Transcript.u64V_eq_u64v hx
  rw [hv] at ev
  obtain ⟨rfl, rfl⟩ := gl_val_spec ev
  exact ⟨rfl, by rw [hw]⟩

theorem glValBytes_eq {x : U64Bytes} (hx : U64Ok x) (hlt : glLtPBytes x = 1) :
    glValBytes x = CompressWrapSpec.u64BytesToNat x :=
  (CompressWrapSpec.glValBytes_of_ltP hx hlt).1

/-- The bytes of the little-endian value of eight bytes are those bytes. -/
theorem u64BytesOfNat_leNat (c0 c1 c2 c3 c4 c5 c6 c7 : UInt8) :
    u64V (u64BytesOfNat (MultiStarkSource.Sample.leNat [c0, c1, c2, c3, c4, c5, c6, c7])) =
      .tuple [bv c0, bv c1, bv c2, bv c3, bv c4, bv c5, bv c6, bv c7] := by
  have h0 := c0.toNat_lt; have h1 := c1.toNat_lt; have h2 := c2.toNat_lt
  have h3 := c3.toNat_lt; have h4 := c4.toNat_lt; have h5 := c5.toNat_lt
  have h6 := c6.toNat_lt; have h7 := c7.toNat_lt
  simp only [u64V, u64BytesOfNat, StarkWire.byteOf_eq, MultiStarkSource.Sample.leNat, natV, bv, Value.tuple.injEq,
    List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨congrArg _ ?_, congrArg _ ?_, congrArg _ ?_, congrArg _ ?_, congrArg _ ?_,
    congrArg _ ?_, congrArg _ ?_, congrArg _ ?_⟩ <;> omega

theorem u64Ok_u64BytesOfNat (n : Nat) : U64Ok (u64BytesOfNat n) := by
  simp only [U64Ok, u64BytesOfNat, StarkWire.byteOf_eq]; omega

/-- **`Goldilocks::gl_to_bytes(v)`** returns the eight bytes of the canonical value of `v` (the
mirror's `u64BytesOfNat v.val`), and leaves the heap. -/
theorem gl_to_bytes_refines {v : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_to_bytes" [.field v] h r h') :
    h' = h ∧ r = u64V (u64BytesOfNat v.val) := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨k, m1, cs1, a0, a1, c0, c1, m2, cs2, a2, a3, c2, c3, m3, cs3, a4, a5, c4, c5, m4, cs4,
    a6, a7, c6, c7, vg, m5, cs5, vl, m6, cs6, -, -, -, f01, -, -, f23, -, -, f45, -, -, f67, evg,
    hvg, evl, hvl, hr, hh, -⟩ := MultiStarkSource.Aggregate.Obs.«Goldilocks::gl_to_bytes».obs ob
  obtain ⟨b0, b1, -, -, e01, rfl⟩ := MultiStarkSource.Aggregate.Leaf.u8_fromFields f01.erase
  obtain ⟨b2, b3, -, -, e23, rfl⟩ := MultiStarkSource.Aggregate.Leaf.u8_fromFields f23.erase
  obtain ⟨b4, b5, -, -, e45, rfl⟩ := MultiStarkSource.Aggregate.Leaf.u8_fromFields f45.erase
  obtain ⟨b6, b7, -, -, e67, rfl⟩ := MultiStarkSource.Aggregate.Leaf.u8_fromFields f67.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e01 e23 e45 e67
  obtain ⟨rfl, rfl⟩ := e01
  obtain ⟨rfl, rfl⟩ := e23
  obtain ⟨rfl, rfl⟩ := e45
  obtain ⟨rfl, rfl⟩ := e67
  let l : List UInt8 := [b0, b1, b2, b3, b4, b5, b6, b7]
  have hN : MultiStarkSource.Sample.leNat l < 2 ^ 64 := by
    have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
    have h3 := b3.toNat_lt; have h4 := b4.toNat_lt; have h5 := b5.toNat_lt
    have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
    simp only [l, MultiStarkSource.Sample.leNat]; omega
  have hw : (UInt64.ofNat (MultiStarkSource.Sample.leNat l)).toNat =
      MultiStarkSource.Sample.leNat l := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hN]
  have hv := MultiStarkSource.Sample.u64v_of_leNat (l := l) rfl hw
  have hv' : (Value.tuple [bv b0, bv b1, bv b2, bv b3, bv b4, bv b5, bv b6, bv b7] :
      SourceValue F) = u64v (UInt64.ofNat (MultiStarkSource.Sample.leNat l)) := hv.symm
  rw [hv'] at evg evl
  obtain ⟨rfl, rfl⟩ := gl_val_spec evg.erase
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Rows.gl_lt_p_spec evl.erase
  have hlt := MultiStarkSource.Aggregate.Rows.canonical_of_gl_lt_p (Value.field.inj hvl)
  rw [hw] at hlt
  injection hvg with hvg
  have hval : v.val = MultiStarkSource.Sample.leNat l := by
    rw [← hvg, hw, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq hlt (by decide))]
  subst hr hh
  refine ⟨rfl, ?_⟩
  rw [hval]
  exact (u64BytesOfNat_leNat b0 b1 b2 b3 b4 b5 b6 b7).symm

end Refine.Goldilocks
