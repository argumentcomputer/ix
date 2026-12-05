import IxCCAiur.Compression.WireBridge.Prim
import Ix.Cert.MultiStarkSource.Leaf
import Ix.Cert.MultiStarkSource.Blake3
import Ix.Cert.MultiStarkSource.Source

/-! # The deployed recursive verifier's `read_u64_at` against the mirror's `readU64LE`

`MultiStark.recursionProgram` reads the proof as advice: `ProofDeserialize::read_u64_at(i)`
takes eight hinted field elements at cursor `i`, checks them pairwise as bytes
(`UInt8::from_fields`) and returns them with the cursor `i + 8`. The pure mirror
`StarkWire.readU64LE` reads the same word from the front of a `ByteList`. The two are related
by the cursor abstraction: the eight bytes the deployed function returns are the eight bytes the
mirror consumes from any stream that starts with them, and the cursor advances by the number of
bytes the mirror consumes.

* `readU64LE_eight`: the mirror on eight bytes followed by `rest` succeeds with those bytes and
  leaves `rest`.
* `readU64At_agree`: the recursive verifier's and the aggregator's source worlds agree on the
  functions and maps `read_u64_at` reaches, checked by evaluation (`sourceAgree`).
* `recursion_read_u64_at_spec`: the aggregator's contract `Leaf.read_u64_at_spec` in the
  recursive verifier's world `MultiStarkSource.Recursion.W`.
* `recursion_read_u64_at_refines_readU64LE`: every derivation of the deployed function in that
  world returns the encoding of the word `readU64LE` decodes from some eight bytes, and leaves
  the heap.

The statement is about one call. That the bytes read at cursors `i, i + 8, …` of one run form
one proof byte string is a property of the caller's cursor discipline, not of this function. -/

set_option autoImplicit false

namespace WireBridge.Deployed

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire
open MultiStark (F)
open MultiStarkSource.Transfer
open MultiStarkSource.Aggregate.Leaf (byteV)

/-! ## The mirror on eight bytes -/

/-- **`readU64LE` on eight bytes followed by `rest`** succeeds, returns the eight bytes as a
word and leaves `rest`. -/
theorem readU64LE_eight (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (rest : List UInt8) :
    readU64LE (ofBytes ([b0, b1, b2, b3, b4, b5, b6, b7] ++ rest)) =
      { ok := 1
        val := { b0 := b0.toNat, b1 := b1.toNat, b2 := b2.toNat, b3 := b3.toNat
                 b4 := b4.toNat, b5 := b5.toNat, b6 := b6.toNat, b7 := b7.toNat }
        rest := ofBytes rest } := by
  have h0 : b0.toNat < 256 := b0.toNat_lt
  have h1 : b1.toNat < 256 := b1.toNat_lt
  have h2 : b2.toNat < 256 := b2.toNat_lt
  have h3 : b3.toNat < 256 := b3.toNat_lt
  have h4 : b4.toNat < 256 := b4.toNat_lt
  have h5 : b5.toNat < 256 := b5.toNat_lt
  have h6 : b6.toNat < 256 := b6.toNat_lt
  have h7 : b7.toNat < 256 := b7.toNat_lt
  have hsum : b0.toNat / 256 + b1.toNat / 256 + b2.toNat / 256 + b3.toNat / 256 +
      b4.toNat / 256 + b5.toNat / 256 + b6.toNat / 256 + b7.toNat / 256 = 0 :=
    (div256_sum8_eq_zero_iff _ _ _ _ _ _ _ _).mpr ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  simp [List.cons_append, List.nil_append, ofBytes, readU64LE, hsum]

/-! ## The recursive verifier's world -/

/-- The functions and maps `ProofDeserialize::read_u64_at` reaches in the aggregator. -/
def readU64AtNames : List String :=
  multistark_closure% "ProofDeserialize::read_u64_at"

/-- **The recursive verifier's and the aggregator's worlds agree on `read_u64_at`.** -/
theorem readU64At_agree :
    Agree MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W (· ∈ readU64AtNames) :=
  agree_of_sourceAgree (fuel := 2) (by decide +kernel) MultiStarkSource.recursion_tables_eq

/-- **`ProofDeserialize::read_u64_at(i)` in the recursive verifier** returns eight bytes and
the cursor `i + 8`, and leaves the heap. -/
theorem recursion_read_u64_at_spec {i : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn MultiStarkSource.Recursion.W "ProofDeserialize::read_u64_at" [.field i] h r h') :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : UInt8,
      r = .tuple [.tuple [byteV b0, byteV b1, byteV b2, byteV b3, byteV b4, byteV b5,
        byteV b6, byteV b7], .field (i + 8)] ∧ h' = h :=
  MultiStarkSource.Aggregate.Leaf.read_u64_at_spec
    (EvalFn.transfer readU64At_agree ev (by decide +kernel))

/-! ## Refinement of the mirror -/

/-- A `StarkWire` word as the deployed program's value: its eight bytes as field elements. -/
def u64V (x : U64Bytes) : SourceValue F :=
  .tuple [.field (x.b0 : F), .field (x.b1 : F), .field (x.b2 : F), .field (x.b3 : F),
    .field (x.b4 : F), .field (x.b5 : F), .field (x.b6 : F), .field (x.b7 : F)]

/-- **The deployed `read_u64_at` refines the mirror's `readU64LE`.** Every derivation of
`ProofDeserialize::read_u64_at(i)` in the recursive verifier's world leaves the heap and reads
some eight bytes `bs`: on every stream `bs ++ rest`, the mirror succeeds, leaves `rest`, and the
deployed result is the mirror's word with the cursor advanced by `bs.length`. -/
theorem recursion_read_u64_at_refines_readU64LE {i : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn MultiStarkSource.Recursion.W "ProofDeserialize::read_u64_at" [.field i] h r h') :
    h' = h ∧ ∃ bs : List UInt8, bs.length = 8 ∧ ∀ rest : List UInt8,
      (readU64LE (ofBytes (bs ++ rest))).ok = 1 ∧
      (readU64LE (ofBytes (bs ++ rest))).rest = ofBytes rest ∧
      r = .tuple [u64V (readU64LE (ofBytes (bs ++ rest))).val, .field (i + (bs.length : F))] := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl, rfl⟩ := recursion_read_u64_at_spec ev
  refine ⟨rfl, [b0, b1, b2, b3, b4, b5, b6, b7], rfl, fun rest => ?_⟩
  rw [readU64LE_eight]
  refine ⟨rfl, rfl, ?_⟩
  simp only [u64V, byteV, List.length_cons, List.length_nil]
  norm_num

/-- The refinement excludes results: no derivation of `read_u64_at(i)` returns the empty
tuple. -/
theorem recursion_read_u64_at_not_unit {i : F} {h h' : Heap F} :
    ¬ EvalFn MultiStarkSource.Recursion.W "ProofDeserialize::read_u64_at" [.field i] h
      (.tuple []) h' := by
  intro ev
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟩, _⟩ := recursion_read_u64_at_spec ev

end WireBridge.Deployed
