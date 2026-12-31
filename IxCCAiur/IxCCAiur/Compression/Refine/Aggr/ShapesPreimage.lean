import IxCCAiur.Compression.Refine.Aggr.ShapesParse
import Ix.Cert.MultiStarkSource.Obs.MStarkIO

/-! # Claim preimages (`Refine.Aggregation`)

`Aggregation::aggr_load_preimage(digest)` reads a hinted byte stream from IO channel 4 and asserts
that its packed 64-byte `B2M16` digest (`B2M16::pack_digest(B2M16::hash(bytes))`) is `digest`:
`load_preimage_refines` says the returned stream holds bytes `l` whose packed `B2M16` digest is
`digest` (`b2m16KeyDigest l = dg`, hence `checkPreimageDigest64 dg (ofBytes l) = 1`). The read
itself is the `StarkIO::read_byte_stream` leaf (`ReadByteStreamLeaf`, the statement of the
vertical slice's leaf of the same name). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (Stream)
open WireBridge (ofBytes)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open Refine.Aggr.B2M16 (b2m16Prefix32 b2m16KeyDigest b2m16StmtDigest b2m16KeyDigest_ofBytes
  pack_hash_b2m16_spec)

/-- **The `read_byte_stream` leaf**: every derivation of `StarkIO::read_byte_stream(ch, idx, len)`
whose calls satisfy the execution bound builds a stream of at most `callBound` bytes. -/
def ReadByteStreamLeaf : Prop :=
  ∀ {ch idx len r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    ObsFn W "StarkIO::read_byte_stream" [ch, idx, len] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ callBound ∧ Stream h' l r

theorem digestCanon_packDigest (D : Digest32) : DigestCanon (packDigest D) := by
  have hp : (4294967296 : Nat) ≤ p := by decide
  exact ⟨lt_of_lt_of_le D.w0.toNat_lt hp, lt_of_lt_of_le D.w1.toNat_lt hp,
    lt_of_lt_of_le D.w2.toNat_lt hp, lt_of_lt_of_le D.w3.toNat_lt hp,
    lt_of_lt_of_le D.w4.toNat_lt hp, lt_of_lt_of_le D.w5.toNat_lt hp,
    lt_of_lt_of_le D.w6.toNat_lt hp, lt_of_lt_of_le D.w7.toNat_lt hp⟩

/-- Packed digests of canonical words are equal exactly when the words are. -/
theorem digestWV_inj {a b : Digest32Words} (ha : DigestCanon a) (hb : DigestCanon b)
    (e : digestWV a = digestWV b) : a = b := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := ha
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hb
  simp only [digestWV, Value.tuple.injEq, List.cons.injEq, and_true] at e
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := e
  simp only [Digest32Words.mk.injEq]
  exact ⟨natV_inj ha0 hb0 e0, natV_inj ha1 hb1 e1, natV_inj ha2 hb2 e2, natV_inj ha3 hb3 e3,
    natV_inj ha4 hb4 e4, natV_inj ha5 hb5 e5, natV_inj ha6 hb6 e6, natV_inj ha7 hb7 e7⟩

theorem digest32WordsEq_self (a : Digest32Words) : digest32WordsEq a a = 1 := by
  simp [digest32WordsEq]

/-- Verify that `bs`'s packed 64-byte `B2M16` digest equals `dg` (`Aggregation::aggr_load_preimage`). -/
def checkPreimageDigest64 (dg : Digest32Words) (bs : ByteList) : Nat :=
  digest32WordsEq (b2m16StmtDigest bs) dg

/-- **`Aggregation::aggr_load_preimage(digest)`** on a packed digest of canonical words returns a
stream of bytes whose packed 64-byte `B2M16` digest is `dg` (`b2m16KeyDigest l = dg`, and
`checkPreimageDigest64 dg (ofBytes l) = 1`). -/
theorem load_preimage_refines (rbs : ReadByteStreamLeaf) {dg : Digest32Words}
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} (hd : DigestCanon dg)
    (ob : ObsFn W "Aggregation::aggr_load_preimage" [digestWV dg] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ callBound ∧ Stream h' l r ∧
      b2m16KeyDigest l = dg ∧ checkPreimageDigest64 dg (ofBytes l) = 1 := by
  obtain ⟨k, idx, len, v, m1, cs1, vp, m2, cs2, vh, m3, cs3, -, -, ev1, evh, evp, hvp, rfl, rfl,
    rfl⟩ := «Aggregation::aggr_load_preimage».obs ob
  obtain ⟨e1, l, hll, hs⟩ := rbs ev1 (hb.mono fun x hx => by simp [hx])
  obtain ⟨e2, hpk⟩ := pack_hash_b2m16_spec (lt_of_le_of_lt hll (by decide)) hs evh evp
  subst hpk
  have heq : b2m16KeyDigest l = dg :=
    digestWV_inj (digestCanon_packDigest (b2m16Prefix32 l)) hd hvp
  refine ⟨e1.trans e2, l, hll, stream_mono e2 hs, heq, ?_⟩
  rw [checkPreimageDigest64, b2m16KeyDigest_ofBytes, heq, digest32WordsEq_self]

/-- info: 'Refine.Aggregation.load_preimage_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms load_preimage_refines

end Refine.Aggregation
