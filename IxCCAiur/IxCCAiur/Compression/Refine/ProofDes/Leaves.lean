import IxCCAiur.Compression.Refine.ProofDes.Rep
import IxCCAiur.Compression.CompressWrapCoreSpec
import Ix.Cert.MultiStarkSource.Obs.MLib
import Ix.Cert.MultiStarkSource.Leaf
import Ix.Cert.MultiStarkSource.Rows
import Ix.Cert.MultiStarkSource.SampleField

/-! # The leaf readers of `ProofDeserialize` (`Refine.ProofDes.Leaves`)

The scalar readers on the hinted proof bytes, each as the shape of what it returns:

* `read_u8_at_shape`: a byte and the cursor `i + 1`;
* `read_u64_at_shape`: a word of eight bytes (`U64Ok`) and the cursor `i + 8`;
* `read_count_at_shape`: a count below `2^56` (`UInt64::to_field` asserts the top byte zero)
  and the cursor `i + 8`;
* `read_ext_at_shape`: an extension element with canonical coordinates (`gl_lt_p` is asserted
  of each word) and the cursor `i + 24`;
* `read_digest_at_shape`: a digest of four words and the cursor `i + 32`.

The library contracts they rest on: `UInt64::to_field` (`to_field_spec`), `Goldilocks::gl_val`
(`gl_val_spec`) and `Goldilocks::gl_lt_p` on a word (`gl_lt_p_word`), each the little-endian value
of the word's bytes (`CompressWrapSpec.u64BytesToNat`). None of them touches the heap. -/

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Refine.ProofDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire
open MultiStark (F)
open MultiStarkSource.Aggregate.Leaf (byteV)
open CompressWrapSpec (u64BytesToNat glLtPBytes_eq_one_iff)

/-! ## Arithmetic on field values -/

theorem add_ok {a b : F} {r : SourceValue F} (h : evalBinOp .add (.field a) (.field b) = .ok r) :
    r = .field (a + b) := by
  have e : evalBinOp .add (.field a : SourceValue F) (.field b) = .ok (.field (a + b)) := rfl
  rw [e] at h
  cases h
  rfl

theorem mul_ok {a b : F} {r : SourceValue F} (h : evalBinOp .mul (.field a) (.field b) = .ok r) :
    r = .field (a * b) := by
  have e : evalBinOp .mul (.field a : SourceValue F) (.field b) = .ok (.field (a * b)) := rfl
  rw [e] at h
  cases h
  rfl

theorem sub_ok {a b : F} {r : SourceValue F} (h : evalBinOp .sub (.field a) (.field b) = .ok r) :
    r = .field (a - b) := by
  have e : evalBinOp .sub (.field a : SourceValue F) (.field b) = .ok (.field (a - b)) := rfl
  rw [e] at h
  cases h
  rfl

theorem toField {a : F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::to_field" [.field a] h r h' cs) : r = .field a ∧ h' = h :=
  MultiStarkSource.Aggregate.Rows.u8_toField_spec ev.erase

theorem small_canon {n : Nat} (hn : n < 2 ^ 64 - 2 ^ 32 + 1) : Canon n := by
  unfold Canon p
  simpa using hn

/-- The little-endian value of a word's bytes is below `2^64`. -/
theorem u64BytesToNat_lt {x : U64Bytes} (hx : U64Ok x) : u64BytesToNat x < 2 ^ 64 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  unfold u64BytesToNat
  omega

/-! ## `UInt64::to_field` -/

/-- **`UInt64::to_field(x)`** on a word asserts its top byte zero and returns its little-endian
value; it leaves the heap. -/
theorem to_field_spec {x : U64Bytes} (hx : U64Ok x) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt64::to_field" [u64V x] h r h') :
    x.b7 = 0 ∧ r = .field (u64BytesToNat x : F) ∧ h' = h := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    hxv, e7, z7, e0, e1, m1, a1, e2, m2, a2, e3, m3, a3, e4, m4, a4, e5, m5, a5, e6, m6, a6, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«UInt64::to_field».obs ob
  simp only [u64V, Value.tuple.injEq, List.cons.injEq, and_true] at hxv
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hxv
  obtain ⟨rfl, rfl⟩ := toField e7
  obtain ⟨rfl, rfl⟩ := toField e0
  obtain ⟨rfl, rfl⟩ := toField e1
  obtain ⟨rfl, rfl⟩ := toField e2
  obtain ⟨rfl, rfl⟩ := toField e3
  obtain ⟨rfl, rfl⟩ := toField e4
  obtain ⟨rfl, rfl⟩ := toField e5
  obtain ⟨rfl, rfl⟩ := toField e6
  obtain rfl := mul_ok m1
  obtain rfl := add_ok a1
  obtain rfl := mul_ok m2
  obtain rfl := add_ok a2
  obtain rfl := mul_ok m3
  obtain rfl := add_ok a3
  obtain rfl := mul_ok m4
  obtain rfl := add_ok a4
  obtain rfl := mul_ok m5
  obtain rfl := add_ok a5
  obtain rfl := mul_ok m6
  obtain rfl := add_ok a6
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  have hb7 : x.b7 = 0 :=
    natCast_inj (small_canon (by omega)) (small_canon (by omega)) (by simpa using Value.field.inj z7)
  refine ⟨hb7, ?_, rfl⟩
  simp only [u64BytesToNat, hb7]
  push_cast
  ring_nf

/-! ## `Goldilocks::gl_val` and `Goldilocks::gl_lt_p` -/

/-- **`Goldilocks::gl_val(x)`** on a word returns its little-endian value as a field element. -/
theorem gl_val_spec {x : U64Bytes} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Goldilocks::gl_val" [u64V x] h r h' cs) :
    r = .field (u64BytesToNat x : F) ∧ h' = h := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    p0, e0, p1, e1, m1, a1, p2, e2, m2, a2, p3, e3, m3, a3, p4, e4, m4, a4, p5, e5, m5, a5,
    p6, e6, m6, a6, p7, e7, m7, a7, -⟩ := MultiStarkSource.Aggregate.Obs.«Goldilocks::gl_val».obs ev
  simp only [u64V, projectValue, List.getElem?_cons_zero, List.getElem?_cons_succ,
    pure, Except.pure, Except.ok.injEq] at p0 p1 p2 p3 p4 p5 p6 p7
  subst p0 p1 p2 p3 p4 p5 p6 p7
  obtain ⟨rfl, rfl⟩ := toField e0
  obtain ⟨rfl, rfl⟩ := toField e1
  obtain ⟨rfl, rfl⟩ := toField e2
  obtain ⟨rfl, rfl⟩ := toField e3
  obtain ⟨rfl, rfl⟩ := toField e4
  obtain ⟨rfl, rfl⟩ := toField e5
  obtain ⟨rfl, rfl⟩ := toField e6
  obtain ⟨rfl, rfl⟩ := toField e7
  obtain rfl := mul_ok m1
  obtain rfl := add_ok a1
  obtain rfl := mul_ok m2
  obtain rfl := add_ok a2
  obtain rfl := mul_ok m3
  obtain rfl := add_ok a3
  obtain rfl := mul_ok m4
  obtain rfl := add_ok a4
  obtain rfl := mul_ok m5
  obtain rfl := add_ok a5
  obtain rfl := mul_ok m6
  obtain rfl := add_ok a6
  obtain rfl := mul_ok m7
  obtain rfl := add_ok a7
  refine ⟨?_, rfl⟩
  simp only [u64BytesToNat]
  push_cast
  ring_nf

/-- The bytes of a word as a list. -/
def wordBytes (x : U64Bytes) : List UInt8 :=
  [UInt8.ofNat x.b0, UInt8.ofNat x.b1, UInt8.ofNat x.b2, UInt8.ofNat x.b3, UInt8.ofNat x.b4,
    UInt8.ofNat x.b5, UInt8.ofNat x.b6, UInt8.ofNat x.b7]

theorem leNat_wordBytes {x : U64Bytes} (hx : U64Ok x) :
    MultiStarkSource.Sample.leNat (wordBytes x) = u64BytesToNat x := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  simp only [wordBytes, MultiStarkSource.Sample.leNat, u64BytesToNat, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3,
    Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5, Nat.mod_eq_of_lt h6, Nat.mod_eq_of_lt h7]
  omega

/-- A word's value is the IxVM word of its little-endian value. -/
theorem u64V_eq_u64v {x : U64Bytes} (hx : U64Ok x) :
    u64V x = IxVM.Refinement.Ingress.u64v (UInt64.ofNat (u64BytesToNat x)) := by
  rw [MultiStarkSource.Sample.u64v_of_leNat (l := wordBytes x) rfl]
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
    simp only [u64V, wordBytes, List.map_cons, List.map_nil, IxVM.Refinement.Ingress.bv,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5, Nat.mod_eq_of_lt h6,
      Nat.mod_eq_of_lt h7]
  · rw [leNat_wordBytes hx, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (u64BytesToNat_lt hx)]

/-- **`Goldilocks::gl_lt_p(x)`** on a word leaves the heap, and returns `1` only when the word's
value is below the Goldilocks order. -/
theorem gl_lt_p_word {x : U64Bytes} (hx : U64Ok x) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "Goldilocks::gl_lt_p" [u64V x] h r h' cs) :
    h' = h ∧ (r = .field 1 → u64BytesToNat x < glPrime ∧ glLtPBytes x = 1) := by
  rw [u64V_eq_u64v hx] at ev
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Rows.gl_lt_p_spec ev.erase
  refine ⟨rfl, fun h1 => ?_⟩
  have hc := MultiStarkSource.Aggregate.Rows.canonical_of_gl_lt_p (Value.field.inj h1)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (u64BytesToNat_lt hx),
    ← CompressWrapSpec.glPrime_eq_p3Order] at hc
  exact ⟨hc, (glLtPBytes_eq_one_iff hx).mpr hc⟩

/-! ## Readers -/

/-- **`read_u8_at(i)`** returns a byte and the cursor `i + 1`, and leaves the heap. -/
theorem read_u8_at_shape {i : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ProofDeserialize::read_u8_at" [.field i] h r h') :
    h' = h ∧ ∃ b : Nat, b < 256 ∧ r = .tuple [natV b, .field (i + 1)] := by
  obtain ⟨b, rfl, rfl⟩ := MultiStarkSource.Aggregate.Leaf.read_u8_at_spec ev
  exact ⟨rfl, b.toNat, b.toNat_lt, rfl⟩

/-- **`read_u64_at(i)`** returns a word of eight bytes and the cursor `i + 8`, and leaves the
heap. -/
theorem read_u64_at_shape {i : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ProofDeserialize::read_u64_at" [.field i] h r h') :
    h' = h ∧ ∃ x : U64Bytes, U64Ok x ∧ r = .tuple [u64V x, .field (i + 8)] := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl, rfl⟩ :=
    MultiStarkSource.Aggregate.Leaf.read_u64_at_spec ev
  exact ⟨rfl, u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7, u64Ok_ofBytes _ _ _ _ _ _ _ _, rfl⟩

/-- **`read_count_at(i)`** returns a count below `2^56` and the cursor `i + 8`, and leaves the
heap. -/
theorem read_count_at_shape {i : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ProofDeserialize::read_count_at" [.field i] h r h') :
    h' = h ∧ ∃ c : Nat, c < countBound ∧ r = .tuple [.field (c : F), .field (i + 8)] := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, _, _, e1, hr, e2, hh, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_count_at».obs ob
  obtain ⟨rfl, x, hx, hv⟩ := read_u64_at_shape e1.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨h7, rfl, rfl⟩ := to_field_spec hx e2.erase
  subst hr hh
  refine ⟨rfl, u64BytesToNat x, ?_, rfl⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, -⟩ := hx
  simp only [u64BytesToNat, h7, countBound]
  omega

/-- **`read_ext_at(i)`** returns an extension element with canonical coordinates and the cursor
`i + 24`, and leaves the heap. -/
theorem read_ext_at_shape {i : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ProofDeserialize::read_ext_at" [.field i] h r h') :
    h' = h ∧ ∃ e : ExtGl, ExtOk e ∧ r = .tuple [extV e, .field (i + 24)] := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, ea, eb, ec, la, la1, lb, lb1, lc, lc1, hr, va, vb, vc, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_ext_at».obs ob
  obtain ⟨rfl, a, ha, hva⟩ := read_u64_at_shape ea.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva
  obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨rfl, b, hb, hvb⟩ := read_u64_at_shape eb.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvb
  obtain ⟨rfl, rfl⟩ := hvb
  obtain ⟨rfl, c, hc, hvc⟩ := read_u64_at_shape ec.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvc
  obtain ⟨rfl, rfl⟩ := hvc
  obtain ⟨rfl, pa⟩ := gl_lt_p_word ha la
  obtain ⟨rfl, pb⟩ := gl_lt_p_word hb lb
  obtain ⟨rfl, pc⟩ := gl_lt_p_word hc lc
  obtain ⟨ca, -⟩ := pa la1
  obtain ⟨cb, -⟩ := pb lb1
  obtain ⟨cc, -⟩ := pc lc1
  obtain ⟨rfl, rfl⟩ := gl_val_spec va
  obtain ⟨rfl, rfl⟩ := gl_val_spec vb
  obtain ⟨rfl, rfl⟩ := gl_val_spec vc
  subst hr hh
  refine ⟨rfl, ⟨u64BytesToNat a, u64BytesToNat b, u64BytesToNat c⟩, ⟨ca, cb, cc⟩, ?_⟩
  simp only [extV, natV]
  congr 2
  ring_nf

/-- **`read_digest_at(i)`** returns a digest of four words and the cursor `i + 32`, and leaves
the heap. -/
theorem read_digest_at_shape {i : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ProofDeserialize::read_digest_at" [.field i] h r h') :
    h' = h ∧ ∃ d : DigestBytes, DigestOk d ∧ r = .tuple [digestV d, .field (i + 32)] := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2, e3, e4, hr, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_digest_at».obs ob
  obtain ⟨rfl, a, ha, hva⟩ := read_u64_at_shape e1.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hva
  obtain ⟨rfl, rfl⟩ := hva
  obtain ⟨rfl, b, hb, hvb⟩ := read_u64_at_shape e2.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvb
  obtain ⟨rfl, rfl⟩ := hvb
  obtain ⟨rfl, c, hc, hvc⟩ := read_u64_at_shape e3.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvc
  obtain ⟨rfl, rfl⟩ := hvc
  obtain ⟨rfl, d, hd, hvd⟩ := read_u64_at_shape e4.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvd
  obtain ⟨rfl, rfl⟩ := hvd
  subst hr hh
  refine ⟨rfl, ⟨a, b, c, d⟩, ⟨ha, hb, hc, hd⟩, ?_⟩
  simp only [digestV]
  congr 2
  ring_nf

/-- **`limb_to_field(b)`** on a word returns its little-endian value as a field element. -/
theorem limb_to_field_spec {x : U64Bytes} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "ProofDeserialize::limb_to_field" [u64V x] h r h') :
    r = .field (u64BytesToNat x : F) ∧ h' = h := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, e, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::limb_to_field».obs ob
  exact gl_val_spec e

end Refine.ProofDes
