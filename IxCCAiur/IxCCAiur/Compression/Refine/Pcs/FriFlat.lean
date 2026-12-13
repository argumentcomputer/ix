import IxCCAiur.Compression.Refine.Pcs.FriBits
import IxCCAiur.Compression.Refine.ProofDes.Leaves
import Ix.Cert.MultiStarkSource.Obs.MLib

/-! # Opened rows as words (`Refine.Pcs`)

A query's opened row of a commit-phase round is the pair `(e0, e1)` written as six words
(`Pcs::flatten2`), each coefficient through `Goldilocks::gl_to_bytes`.

* `gl_to_bytes_obs`: `gl_to_bytes(v)` checks a hinted byte decomposition (each pair of bytes is
  looked up in `UInt8::range_pair`), that its little-endian value is `v`, and that the value is
  below the Goldilocks order (`gl_lt_p`). The value is then `v.val`, and the bytes are the
  mirror's `u64BytesOfNat v.val` (`u64BytesOfNat_toNat`).
* `flatten2_obs`: `Pcs::flatten2(e0, e1)` is the mirror's `flatten2 e0 e1` on canonical
  coefficients. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV)
open CompressWrapSpec (u64BytesToNat)

/-! ## Words -/

/-- A word of bytes is the encoding of its little-endian value. -/
theorem u64BytesOfNat_toNat {x : U64Bytes} (hx : U64Ok x) :
    u64BytesOfNat (u64BytesToNat x) = x := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  rcases x with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [u64BytesOfNat, StarkWire.byteOf_eq, u64BytesToNat, U64Bytes.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem u64Ok_ofNat (n : Nat) : U64Ok (u64BytesOfNat n) := by
  simp only [U64Ok, u64BytesOfNat, StarkWire.byteOf_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.mod_lt _ (by decide)

/-! ## `Goldilocks::gl_to_bytes` -/

/-- **`Goldilocks::gl_to_bytes(v)`** returns the eight bytes of `v.val`, little-endian. -/
theorem gl_to_bytes_obs {v : F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Goldilocks::gl_to_bytes" [.field v] h r h' cs) :
    h' = h ∧ r = u64V (u64BytesOfNat v.val) := by
  obtain ⟨k, m1, cs1, p0, p1, c0, c1, m2, cs2, p2, p3, c2, c3, m3, cs3, p4, p5, c4, c5, m4, cs4,
    p6, p7, c6, c7, w, m5, cs5, lt, m6, cs6, -, -, -, f01, -, -, f23, -, -, f45, -, -, f67, gv, hw,
    glt, hlt, hr, hh, -⟩ := MultiStarkSource.Aggregate.Obs.«Goldilocks::gl_to_bytes».obs ev
  obtain ⟨a0, a1, -, -, e01, rfl⟩ := MultiStarkSource.Aggregate.Leaf.u8_fromFields f01.erase
  obtain ⟨a2, a3, -, -, e23, rfl⟩ := MultiStarkSource.Aggregate.Leaf.u8_fromFields f23.erase
  obtain ⟨a4, a5, -, -, e45, rfl⟩ := MultiStarkSource.Aggregate.Leaf.u8_fromFields f45.erase
  obtain ⟨a6, a7, -, -, e67, rfl⟩ := MultiStarkSource.Aggregate.Leaf.u8_fromFields f67.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e01 e23 e45 e67
  obtain ⟨rfl, rfl⟩ := e01
  obtain ⟨rfl, rfl⟩ := e23
  obtain ⟨rfl, rfl⟩ := e45
  obtain ⟨rfl, rfl⟩ := e67
  have hx := u64Ok_ofBytes a0 a1 a2 a3 a4 a5 a6 a7
  have gv' : ObsFn W "Goldilocks::gl_val" [u64V (u64OfBytes a0 a1 a2 a3 a4 a5 a6 a7)] m4 w m5
    cs5 := gv
  have glt' : ObsFn W "Goldilocks::gl_lt_p" [u64V (u64OfBytes a0 a1 a2 a3 a4 a5 a6 a7)] m5 lt
    m6 cs6 := glt
  obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec gv'
  obtain ⟨rfl, hlt'⟩ := Refine.ProofDes.gl_lt_p_word hx glt'
  obtain ⟨hN, -⟩ := hlt' hlt
  have hv : v = (u64BytesToNat (u64OfBytes a0 a1 a2 a3 a4 a5 a6 a7) : F) :=
    (Value.field.inj hw).symm
  subst hv hr hh
  refine ⟨rfl, ?_⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [glPrime_val] at hN; exact hN),
    u64BytesOfNat_toNat hx]
  rfl

/-! ## Rows of words in the heap -/

theorem u64NodeEnum_eq' :
    u64NodeEnum = MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>» := by
  decide +kernel

abbrev wordNode : String := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>»

theorem words_nil_snoc (m : Heap F) :
    Aiur.Library.List.RepList wordNode RepU64 (m ++ [.construct wordNode "Nil" []]) []
      (.ptr (.enum wordNode) m.length) :=
  .nil (by simp)

theorem words_cons_snoc {m : Heap F} {x : U64Bytes} {xs : List U64Bytes} {hv tl : SourceValue F}
    (hx : RepU64 m x hv) (hxs : Aiur.Library.List.RepList wordNode RepU64 m xs tl) :
    Aiur.Library.List.RepList wordNode RepU64 (m ++ [.construct wordNode "Cons" [hv, tl]])
      (x :: xs) (.ptr (.enum wordNode) m.length) :=
  .cons (by simp) hx
    (Aiur.Library.List.repList_heapMono₂ wordNode repU64_mono (Heap.Extends.snoc _ _) hxs)

theorem proj_extV (e : ExtGl) :
    projectValue (extV e : SourceValue F) 0 = .ok (natV e.c0) ∧
      projectValue (extV e : SourceValue F) 1 = .ok (natV e.c1) ∧
      projectValue (extV e : SourceValue F) 2 = .ok (natV e.c2) := by
  simp [extV, projectValue]

/-- A canonical coefficient through `gl_to_bytes`. -/
theorem gl_to_bytes_canon {c : Nat} (hc : Canon c) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "Goldilocks::gl_to_bytes" [natV c] h r h' cs) :
    h' = h ∧ RepU64 h' (u64BytesOfNat c) r := by
  obtain ⟨rfl, rfl⟩ := gl_to_bytes_obs ev
  refine ⟨rfl, ?_, u64Ok_ofNat _⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hc]

/-! ## `Pcs::flatten2` -/

/-- **`Pcs::flatten2(e0, e1)`** is the mirror's `flatten2 e0 e1` on canonical elements. -/
theorem flatten2_obs {e0 e1 : ExtGl} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (h0 : ExtOk e0) (h1 : ExtOk e1)
    (ev : ObsFn W "Pcs::flatten2" [extV e0, extV e1] h r h' cs) :
    Heap.Extends h h' ∧ RepU64List h' (flatten2 e0 e1) r := by
  obtain ⟨v0, m1, cs1, p0, mAg, v1, m2, cs2, p1, mLp, v2, m3, cs3, p2, mCm, v3, m4, cs4, p3, mZv,
    v4, m5, cs5, p4, mVw, v5, m6, cs6, p5, mXc, hr, hh, pj0, g0, hag, pj1, g1, hlp, pj2, g2, hcm,
    pj3, g3, hzv, pj4, g4, hvw, pj5, g5, hxc, -⟩ := MultiStarkSource.Aggregate.Obs.«Pcs::flatten2».obs ev
  obtain ⟨q0, q1, q2⟩ := proj_extV e0
  obtain ⟨q3, q4, q5⟩ := proj_extV e1
  rw [q0] at pj0
  rw [q1] at pj1
  rw [q2] at pj2
  rw [q3] at pj3
  rw [q4] at pj4
  rw [q5] at pj5
  cases pj0; cases pj1; cases pj2; cases pj3; cases pj4; cases pj5
  obtain ⟨rfl, w0⟩ := gl_to_bytes_canon h0.1 g0
  obtain ⟨rfl, w1⟩ := gl_to_bytes_canon h0.2.1 g1
  obtain ⟨rfl, w2⟩ := gl_to_bytes_canon h0.2.2 g2
  obtain ⟨rfl, w3⟩ := gl_to_bytes_canon h1.1 g3
  obtain ⟨rfl, w4⟩ := gl_to_bytes_canon h1.2.1 g4
  obtain ⟨rfl, w5⟩ := gl_to_bytes_canon h1.2.2 g5
  subst hxc hvw hzv hcm hlp hag hh hr
  refine ⟨((((((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans
    (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _)).trans
    (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _), ?_⟩
  unfold RepU64List
  rw [u64NodeEnum_eq']
  exact words_cons_snoc w0 (words_cons_snoc w1 (words_cons_snoc w2 (words_cons_snoc w3
    (words_cons_snoc w4 (words_cons_snoc w5 (words_nil_snoc _))))))

end Refine.Pcs
