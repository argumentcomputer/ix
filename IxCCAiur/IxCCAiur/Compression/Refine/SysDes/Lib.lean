import IxCCAiur.Compression.Refine.Rep.Names
import IxCCAiur.Compression.Refine.SysDes.Mirror
import Ix.Cert.MultiStarkSource.Rows
import Ix.Cert.MultiStarkSource.Blake3
import Ix.IxVM_A.Refinement.Deserialize
import Ix.Cert.MultiStarkSource.Obs.MLib

/-! # Library contracts of the key and claims readers (`Refine.SysDes.Lib`)

The readers `SystemDeserialize::*`, `ProofDeserialize::read_u8/read_u64/read_count` and
`StarkVerifier::read_claims*` call a few library functions of the aggregator's world `W`. This
module states what every derivation of them computes:

* lists in the heap: `repList_load` inverts the load of a represented list's pointer,
  `repList_nil_snoc` / `repList_cons_snoc` represent the nodes a function appends, and
  `stream_load` reads the head byte of a byte stream;
* `UInt8::to_field` returns its byte (`toField_obs`);
* `UInt64::to_field`, `UInt32::less_than_fields` and `UInt8::bit_decomposition` are the same
  functions in IxVM's world (`lib_agree`, checked by evaluation), where IxVM's refinement proves
  them: a word whose top byte is zero as its value (`u64ToField_obs`), the comparison of two
  fields below `2^32` (`lessThanFields_obs`), the bits of a byte (`bitDecomposition_obs`);
* `Goldilocks::gl_val` is the little-endian value of eight bytes (`glVal_obs`),
  `Goldilocks::gl_lt_p` is `1` only on words below the Goldilocks order (`glLtP_one`), and
  `Goldilocks::gl_to_bytes` of a natural below `2^32` returns its four little-endian bytes and
  four zeros (`glToBytes_obs`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.SysDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV Stream)
open MultiStarkSource.Transfer
open Aiur.Library.List (RepList repList_heapMono₂)
open MultiStarkSource.Aggregate.Field (Pure Pure.congr pure_var pure_literal pure_index)
open MultiStarkSource.Aggregate.Rows (pure_badd pure_bmul pure_call1 u8_toField_spec)

/-! ## Lists in the heap -/

theorem repList_load {α : Type} {en : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {p v : SourceValue F}
    (hs : RepList en R h xs p) (hl : loadValue h p = .ok v) :
    (xs = [] ∧ v = .construct en "Nil" []) ∨
      ∃ x xs' hv q, xs = x :: xs' ∧ v = .construct en "Cons" [hv, q] ∧ R h x hv ∧
        RepList en R h xs' q := by
  cases hs with
  | nil cell =>
    rw [IxVM.Refinement.Ingress.load_cell cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | cons cell hx hq =>
    rw [IxVM.Refinement.Ingress.load_cell cell] at hl
    cases hl
    exact .inr ⟨_, _, _, _, rfl, rfl, hx, hq⟩

theorem repList_nil_snoc {α : Type} (en : String) (R : Heap F → α → SourceValue F → Prop)
    (h : Heap F) : RepList en R (h ++ [.construct en "Nil" []]) [] (.ptr (.enum en) h.length) :=
  .nil (by simp)

theorem repList_cons_snoc {α : Type} {en : String} {R : Heap F → α → SourceValue F → Prop}
    (hR : HeapMono₂ R) {h : Heap F} {x : α} {xs : List α} {hv q : SourceValue F}
    (hx : R h x hv) (hq : RepList en R h xs q) :
    RepList en R (h ++ [.construct en "Cons" [hv, q]]) (x :: xs) (.ptr (.enum en) h.length) :=
  .cons (by simp) (hR (Heap.Extends.snoc h _) hx)
    (repList_heapMono₂ en hR (Heap.Extends.snoc h _) hq)

/-- **The head byte of a stream**: a `Cons` node loaded from a stream holding `l` is the first
byte of `l` and a stream of the others. -/
theorem stream_load {h : Heap F} {l : List UInt8} {p x q : SourceValue F} (hs : Stream h l p)
    (hl : loadValue h p = .ok (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»
      "Cons" [x, q])) :
    ∃ b l', l = b :: l' ∧ x = byteV b ∧ Stream h l' q := by
  rcases repList_load hs hl with ⟨_, he⟩ | ⟨b, l', hv, q', rfl, he, hb, hq⟩
  · injection he with _ hc
    exact absurd hc (by decide)
  · injection he with _ _ hargs
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨rfl, rfl⟩ := hargs
    exact ⟨b, l', rfl, hb, hq⟩

/-! ## Field arithmetic -/

theorem order_eq : Cryptix.CertiFRI.P3.Goldilocks.order = 18446744069414584321 := rfl

theorem canon_of_order {n : Nat} (h : n < Cryptix.CertiFRI.P3.Goldilocks.order) : Canon n := by
  rw [order_eq] at h
  exact h

theorem canon_of_lt32 {n : Nat} (h : n < 4294967296) : Canon n := by
  show n < 18446744069414584321
  omega

theorem add_field (a b : F) :
    evalBinOp .add (.field a : SourceValue F) (.field b) = .ok (.field (a + b)) := rfl

theorem sub_field (a b : F) :
    evalBinOp .sub (.field a : SourceValue F) (.field b) = .ok (.field (a - b)) := rfl

theorem mul_field (a b : F) :
    evalBinOp .mul (.field a : SourceValue F) (.field b) = .ok (.field (a * b)) := rfl

/-! ## Bytes -/

theorem toField_obs {a : F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::to_field" [.field a] h r h' cs) : r = .field a ∧ h' = h :=
  u8_toField_spec ev.erase

/-- `UInt8::from_fields` returns two bytes. -/
theorem fromFields_obs {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::from_fields" [x, y] h r h' cs) :
    ∃ a b : UInt8, x = byteV a ∧ y = byteV b ∧ r = .tuple [byteV a, byteV b] ∧ h' = h :=
  MultiStarkSource.Aggregate.Leaf.u8_fromFields ev.erase

/-! ## Functions shared with IxVM -/

/-- The functions and maps `UInt64::to_field`, `UInt32::less_than_fields` and
`UInt8::bit_decomposition` reach. -/
def libNames : List String :=
  multistark_closure% "UInt64::to_field" ++ multistark_closure% "UInt32::less_than_fields" ++
    multistark_closure% "UInt8::bit_decomposition"

/-- **The aggregator's world and IxVM's agree on these library functions.** -/
theorem lib_agree : Agree W IxVM_A.source.world (· ∈ libNames) :=
  agree_of_sourceAgree (fuel := 2) (by decide +kernel) rfl

/-- The little-endian value of eight bytes. -/
def le8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Nat :=
  b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
    4294967296 * b4.toNat + 1099511627776 * b5.toNat + 281474976710656 * b6.toNat +
    72057594037927936 * b7.toNat

theorem le8_lt (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : le8 b0 b1 b2 b3 b4 b5 b6 b7 < 2 ^ 64 := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt
  unfold le8; omega

theorem le8_eq_u64Val (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    le8 b0 b1 b2 b3 b4 b5 b6 b7 = u64Val (wordOf b0 b1 b2 b3 b4 b5 b6 b7) := by
  simp only [le8, u64Val, wordOf]; omega

/-- A word of eight bytes is IxVM's word of its value. -/
theorem word_eq_u64Value (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (.tuple [byteV b0, byteV b1, byteV b2, byteV b3, byteV b4, byteV b5, byteV b6, byteV b7] :
      SourceValue F) = IxVM.Refinement.TagN.u64Value (le8 b0 b1 b2 b3 b4 b5 b6 b7) := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt
  simp only [IxVM.Refinement.TagN.u64Value, byteV, le8]
  congr 1
  simp only [List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> omega

/-- **`UInt64::to_field`** on eight bytes asserts the top byte zero and returns the word's
value. -/
theorem u64ToField_obs {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt64::to_field"
      [.tuple [byteV b0, byteV b1, byteV b2, byteV b3, byteV b4, byteV b5, byteV b6, byteV b7]]
      h r h' cs) :
    b7.toNat = 0 ∧ r = .field ((le8 b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : F) ∧ h' = h := by
  have ev' := EvalFn.transfer lib_agree ev.erase (by decide +kernel)
  rw [word_eq_u64Value] at ev'
  obtain ⟨k0, hk0⟩ := IxVM.Refinement.Mirrors.«UInt64::to_field».of_eval ev'
  have run := hk0 (k0 + 2) (by omega)
  have hlt := le8_lt b0 b1 b2 b3 b4 b5 b6 b7
  by_cases hn : le8 b0 b1 b2 b3 b4 b5 b6 b7 < 72057594037927936
  · rw [IxVM.Refinement.Deserialize.u64ToField_run hn] at run
    simp only [Option.some.injEq, Prod.mk.injEq] at run
    have h7 := b7.toNat_lt
    refine ⟨?_, run.1.symm, run.2.symm⟩
    simp only [le8] at hn
    omega
  · rw [IxVM.Refinement.Deserialize.u64ToField_none (by omega) hlt] at run
    cases run

/-- **`UInt32::less_than_fields`** compares two fields below `2^32`. -/
theorem lessThanFields_obs {a b : F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::less_than_fields" [.field a, .field b] h r h' cs) :
    a.val < 4294967296 ∧ b.val < 4294967296 ∧
      r = .field (if a.val < b.val then 1 else 0) ∧ h' = h := by
  have ev' := EvalFn.transfer lib_agree ev.erase (by decide +kernel)
  obtain ⟨k0, hk0⟩ := IxVM.Refinement.Deserialize.u32LessThanFields_complete ev'
  have run := hk0 (k0 + 1) (by omega)
  simp only [IxVM.Refinement.Mirrors.«UInt32::less_than_fields»] at run
  by_cases hab : a.val < 4294967296 ∧ b.val < 4294967296
  · simp only [hab, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at run
    exact ⟨hab.1, hab.2, run.1.symm, run.2.symm⟩
  · simp [hab] at run

/-- `less_than_fields(a, b) = 1` on canonical naturals is `a < b`. -/
theorem lessThanFields_one {a b : Nat} (ha : Canon a) (hb : Canon b) {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::less_than_fields" [natV a, natV b] h r h' cs) (hr : r = .field 1) :
    a < b ∧ h' = h := by
  obtain ⟨_, _, hv, hh⟩ := lessThanFields_obs ev
  rw [hr] at hv
  have hva : ((a : F)).val = a := ZMod.val_natCast_of_lt ha
  have hvb : ((b : F)).val = b := ZMod.val_natCast_of_lt hb
  rw [hva, hvb] at hv
  refine ⟨?_, hh⟩
  by_contra hn
  simp only [hn, ↓reduceIte] at hv
  exact absurd (Value.field.inj hv) (by decide)

/-- **`UInt8::bit_decomposition`** returns the bits of a byte, least significant first. -/
theorem bitDecomposition_obs {x : UInt8} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "UInt8::bit_decomposition" [byteV x] h r h' cs) :
    r = .tuple [.field ((x.toNat % 2 : Nat) : F), .field ((x.toNat / 2 % 2 : Nat) : F),
      .field ((x.toNat / 4 % 2 : Nat) : F), .field ((x.toNat / 8 % 2 : Nat) : F),
      .field ((x.toNat / 16 % 2 : Nat) : F), .field ((x.toNat / 32 % 2 : Nat) : F),
      .field ((x.toNat / 64 % 2 : Nat) : F), .field ((x.toNat / 128 % 2 : Nat) : F)] ∧
      h' = h :=
  IxVM.Refinement.Deserialize.u8BitDecomposition_refines x.toNat_lt
    (EvalFn.transfer lib_agree ev.erase (by decide +kernel))

/-! ## Goldilocks words -/

/-- `UInt8::to_field(x[i])` of a local word `x`. -/
local macro "tf%" : term => `(pure_call1 (f := id) u8_toField_spec
  (pure_index (pure_var (by rfl)) (by rfl)))

/-- **`Goldilocks::gl_val`** of eight field elements is their little-endian combination. -/
theorem glVal_eval {a0 a1 a2 a3 a4 a5 a6 a7 : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_val"
      [.tuple [.field a0, .field a1, .field a2, .field a3, .field a4, .field a5, .field a6,
        .field a7]] h r h') :
    r = .field (a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 + 4294967296 * a4 +
      1099511627776 * a5 + 281474976710656 * a6 + 72057594037927936 * a7) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.gl_val.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.gl_val, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.gl_val] at body
  exact (Pure.congr
    (pure_badd (pure_badd (pure_badd (pure_badd (pure_badd (pure_badd (pure_badd tf%
      (pure_bmul (pure_literal 256) tf%)) (pure_bmul (pure_literal 65536) tf%))
      (pure_bmul (pure_literal 16777216) tf%)) (pure_bmul (pure_literal 4294967296) tf%))
      (pure_bmul (pure_literal 1099511627776) tf%))
      (pure_bmul (pure_literal 281474976710656) tf%))
      (pure_bmul (pure_literal 72057594037927936) tf%))
    (w := .field (a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 + 4294967296 * a4 +
      1099511627776 * a5 + 281474976710656 * a6 + 72057594037927936 * a7)) rfl) body

theorem glVal_bytes {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Goldilocks::gl_val"
      [.tuple [byteV b0, byteV b1, byteV b2, byteV b3, byteV b4, byteV b5, byteV b6, byteV b7]]
      h r h' cs) :
    r = .field ((le8 b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : F) ∧ h' = h := by
  obtain ⟨rfl, rfl⟩ := glVal_eval ev.erase
  refine ⟨?_, rfl⟩
  congr 1
  simp only [le8]
  push_cast
  ring

/-- The word of eight bytes, as IxVM's 64-bit word. -/
def word64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofNat (le8 b0 b1 b2 b3 b4 b5 b6 b7)

theorem word64_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (word64 b0 b1 b2 b3 b4 b5 b6 b7).toNat = le8 b0 b1 b2 b3 b4 b5 b6 b7 :=
  UInt64.toNat_ofNat_of_lt' (le8_lt b0 b1 b2 b3 b4 b5 b6 b7)

theorem u64v_word64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    IxVM.Refinement.Ingress.u64v (word64 b0 b1 b2 b3 b4 b5 b6 b7) =
      (.tuple [byteV b0, byteV b1, byteV b2, byteV b3, byteV b4, byteV b5, byteV b6, byteV b7] :
        SourceValue F) := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt
  have hw := word64_toNat b0 b1 b2 b3 b4 b5 b6 b7
  have hb : ∀ i : Nat, (IxVM.Refinement.Ingress.u64b (word64 b0 b1 b2 b3 b4 b5 b6 b7) i).toNat =
      le8 b0 b1 b2 b3 b4 b5 b6 b7 / 256 ^ i % 256 := by
    intro i; rw [IxVM.Refinement.Ingress.u64b_toNat, hw]
  simp only [IxVM.Refinement.Ingress.u64v, List.ofFn_succ, List.ofFn_zero, byteV,
    IxVM.Refinement.Ingress.bv, Fin.val_zero, Fin.val_succ]
  congr 1
  simp only [List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> rw [hb] <;> simp only [le8] <;> omega

/-- **`Goldilocks::gl_lt_p` is `1` only below the Goldilocks order.** -/
theorem glLtP_one {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Goldilocks::gl_lt_p"
      [.tuple [byteV b0, byteV b1, byteV b2, byteV b3, byteV b4, byteV b5, byteV b6, byteV b7]]
      h r h' cs) (hr : r = .field 1) :
    le8 b0 b1 b2 b3 b4 b5 b6 b7 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ h' = h := by
  rw [← u64v_word64] at ev
  obtain ⟨hv, hh⟩ := MultiStarkSource.Aggregate.Rows.gl_lt_p_spec ev.erase
  rw [hr] at hv
  have := MultiStarkSource.Aggregate.Rows.canonical_of_gl_lt_p (Value.field.inj hv).symm
  rw [word64_toNat] at this
  exact ⟨this, hh⟩

/-- **`Goldilocks::gl_to_bytes`** of a natural below `2^32` returns its little-endian bytes,
the upper four zero. -/
theorem glToBytes_obs {n : Nat} (hn : n < 4294967296) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "Goldilocks::gl_to_bytes" [natV n] h r h' cs) :
    r = u64V (u64BytesOfU32 n) ∧ h' = h := by
  obtain ⟨k, m1, _, v0, v1, c0, c1, m2, _, v2, v3, c2, c3, m3, _, v4, v5, c4, c5, m4, _, v6, v7,
    c6, c7, vw, m5, _, vu, m6, _, _, p0, p1, f01, p2, p3, f23, p4, p5, f45, p6, p7, f67, egv, hvw,
    elt, hvu, hr, hh, _⟩ := MultiStarkSource.Aggregate.Obs.«Goldilocks::gl_to_bytes».obs ev
  obtain ⟨a0, a1, _, _, he01, rfl⟩ := fromFields_obs f01
  obtain ⟨a2, a3, _, _, he23, rfl⟩ := fromFields_obs f23
  obtain ⟨a4, a5, _, _, he45, rfl⟩ := fromFields_obs f45
  obtain ⟨a6, a7, _, _, he67, rfl⟩ := fromFields_obs f67
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he01 he23 he45 he67
  obtain ⟨rfl, rfl⟩ := he01
  obtain ⟨rfl, rfl⟩ := he23
  obtain ⟨rfl, rfl⟩ := he45
  obtain ⟨rfl, rfl⟩ := he67
  obtain ⟨hv, rfl⟩ := glVal_bytes egv
  obtain ⟨hlt, rfl⟩ := glLtP_one elt hvu
  subst hr hh
  rw [hvw] at hv
  have hcan : Canon (le8 a0 a1 a2 a3 a4 a5 a6 a7) := canon_of_order hlt
  have hcn : Canon n := canon_of_lt32 hn
  have heq : le8 a0 a1 a2 a3 a4 a5 a6 a7 = n := natCast_inj hcan hcn (Value.field.inj hv).symm
  refine ⟨?_, rfl⟩
  have := a0.toNat_lt; have := a1.toNat_lt; have := a2.toNat_lt; have := a3.toNat_lt
  have := a4.toNat_lt; have := a5.toNat_lt; have := a6.toNat_lt; have := a7.toNat_lt
  simp only [le8] at heq
  simp only [u64V, u64BytesOfU32, byteV, natV]
  congr 1
  simp only [List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> omega

end Refine.SysDes
