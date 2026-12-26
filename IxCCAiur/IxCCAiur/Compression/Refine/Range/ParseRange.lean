import IxCCAiur.Compression.Refine.Aggr.B2M16Refines
import IxCCAiur.Compression.Refine.SysDes.Claims
import IxCCAiur.Compression.Refine.ProofDes.Leaves
import Ix.Cert.MultiStarkSource.Obs.MAggregation1
import Ix.Cert.MultiStarkSource.Obs.MAggregation2
import Ix.Cert.MultiStarkSource.Obs.MAggregation3
import Ix.Cert.MultiStarkSource.Obs.MAggrHint1

/-! # The 64-byte range statement parser (`Refine.Range.ParseRange`)

`Aggregation::aggr_parse_range(bytes)` reads a 64-byte `B2M16` range statement: the tag `82`,
a 64-byte batch digest (`B2M16::Address64Ref`), canonical words `lo` and `hi`, the three
canonical coordinates of the residual, and nothing else. `aggr_parse_range_refines`: on the bytes
of a stream, a run makes `parseRange64` accept, and the result is the batch digest (a stored
64-byte address `RepAddr64`), `lo`, `hi`, and residual. -/

set_option autoImplicit false

namespace Refine.Range

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Sample (stream_nil_inv)
open MultiStarkSource.Aggregate.Leaf (Stream byteV)
open WireBridge (ofBytes)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 readAddr64 parseRange64
  read_byte_refines64 to_field_refines64 read_address64_refines readAddr64_ofBytes)

/-- The world of the aggregator. -/
abbrev W : World F := MultiStarkSource.Aggregate.W

/-- **`Aggregation::aggr_read_address`** on a stream takes 64 bytes `a`, stores them as a
`B2M16::Address64Ref` in an extension of the heap, and `readAddr64` reads that address from
the same bytes, leaving the same rest. -/
def ReadAddressLeaf : Prop :=
  ∀ {l : List UInt8} {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Stream h l s → ObsFn W "Aggregation::aggr_read_address" [s] h r h' cs →
    Heap.Extends h h' ∧ ∃ (d : Addr64) (l' : List UInt8) (addr rest : SourceValue F),
      readAddr64 (ofBytes l) = some (d, ofBytes l') ∧
      r = .tuple [addr, rest] ∧ RepAddr64 h' d addr ∧ Stream h' l' rest

theorem readAddressLeaf64 : ReadAddressLeaf := by
  intro l s r h h' cs hs ob
  obtain ⟨ext, h64, av, rest, hr, hrep, hs'⟩ := read_address64_refines hs ob
  exact ⟨ext, _, l.drop 64, av, rest, readAddr64_ofBytes l h64, hr, hrep, hs'⟩

theorem byte_eq_82 {b : UInt8} (e : byteV b = (.field 82 : SourceValue F)) : b.toNat = 82 :=
  natCast_inj (lt_of_lt_of_le b.toNat_lt (by decide)) (by simp [Canon, p]; decide)
    (by simpa using Value.field.inj e)

theorem glLtP_of_word {x : U64Bytes} (hx : U64Ok x) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "Goldilocks::gl_lt_p" [u64V x] h r h' cs)
    (h1 : r = .field 1) : h' = h ∧ glLtPBytes x = 1 ∧ glValBytes x = CompressWrapSpec.u64BytesToNat x := by
  obtain ⟨rfl, f⟩ := ProofDes.gl_lt_p_word hx ev
  obtain ⟨-, hlt⟩ := f h1
  exact ⟨rfl, hlt, (CompressWrapSpec.glValBytes_of_ltP hx hlt).1⟩

/-- **`Aggregation::aggr_parse_range(bytes)`** on the bytes of a stream: `parseRange64` accepts,
and the result is its 64-byte batch digest (a stored `B2M16::Address64Ref`), `lo`, `hi` and
residual, in an extension of the heap. -/
theorem aggr_parse_range_refines (La : ReadAddressLeaf) {s : ByteList} {sp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hs : RepBytes h s sp)
    (ob : ObsFn W "Aggregation::aggr_parse_range" [sp] h r h' cs) :
    Heap.Extends h h' ∧ (parseRange64 s).ok = 1 ∧ ∃ dv : SourceValue F,
      r = .tuple [dv, u64V (parseRange64 s).lo, u64V (parseRange64 s).hi,
        extV (parseRange64 s).residual] ∧ RepAddr64 h' (parseRange64 s).batchDigest dv := by
  obtain ⟨l, rfl, hs⟩ := hs
  obtain ⟨m1, cs1, xtag, xs, vt, m2, cs2, m3, cs3, xd, xs2, m4, cs4, xlo, xs3, m5, cs5, xhi, xs4,
    m6, cs6, xr0, xs5, m7, cs7, xr1, xs6, m8, cs8, xr2, xstop, g1, m9, cs9, g2, m10, cs10, g3, m11,
    cs11, g4, m12, cs12, g5, m13, cs13, v0, v1, v2, m14, cs14, m15, cs15, m16, cs16,
    erb, etf, h82, era, eu1, eu2, eu3, eu4, eu5, ld, eg1, hg1, eg2, hg2, eg3, hg3, eg4, hg4, eg5,
    hg5, hr, ev0, ev1, ev2, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_parse_range».obs ob
  -- the tag
  obtain ⟨rfl, -, b, l1, rest1, rfl, hrb, hs1⟩ := read_byte_refines64 hs erb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrb
  obtain ⟨rfl, rfl⟩ := hrb
  obtain ⟨rfl, rfl, -⟩ := to_field_refines64 etf
  have hb := byte_eq_82 h82
  -- the 64-byte batch digest
  obtain ⟨x3, d, l2, addr, rest2, hrd, hra, haddr, hs2⟩ := La hs1 era
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hra
  obtain ⟨rfl, rfl⟩ := hra
  -- the five words
  obtain ⟨rfl, o1, q1, hq1, u1, hs3⟩ := ProofDeserialize.read_u64_refines ⟨l2, rfl, hs2⟩ eu1.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hq1
  obtain ⟨rfl, rfl⟩ := hq1
  obtain ⟨rfl, o2, q2, hq2, u2, hs4⟩ := ProofDeserialize.read_u64_refines hs3 eu2.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hq2
  obtain ⟨rfl, rfl⟩ := hq2
  obtain ⟨rfl, o3, q3, hq3, u3, hs5⟩ := ProofDeserialize.read_u64_refines hs4 eu3.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hq3
  obtain ⟨rfl, rfl⟩ := hq3
  obtain ⟨rfl, o4, q4, hq4, u4, hs6⟩ := ProofDeserialize.read_u64_refines hs5 eu4.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hq4
  obtain ⟨rfl, rfl⟩ := hq4
  obtain ⟨rfl, o5, q5, hq5, u5, hs7⟩ := ProofDeserialize.read_u64_refines hs6 eu5.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hq5
  obtain ⟨rfl, rfl⟩ := hq5
  -- nothing after them
  obtain ⟨l7, e7, hs7'⟩ := hs7
  have hnil := stream_nil_inv hs7' ld
  subst hnil
  -- the canonicity checks
  obtain ⟨rfl, c1, -⟩ := glLtP_of_word u1 eg1 hg1
  obtain ⟨rfl, c2, -⟩ := glLtP_of_word u2 eg2 hg2
  obtain ⟨rfl, c3, e3⟩ := glLtP_of_word u3 eg3 hg3
  obtain ⟨rfl, c4, e4⟩ := glLtP_of_word u4 eg4 hg4
  obtain ⟨rfl, c5, e5⟩ := glLtP_of_word u5 eg5 hg5
  -- the residual
  obtain ⟨rfl, rfl⟩ := ProofDes.gl_val_spec ev0
  obtain ⟨rfl, rfl⟩ := ProofDes.gl_val_spec ev1
  obtain ⟨rfl, rfl⟩ := ProofDes.gl_val_spec ev2
  subst hh
  -- the 64-byte mirror
  have hm : parseRange64 (ofBytes (b :: l1)) =
      { ok := 1, batchDigest := d, lo := (readU64LE (ofBytes l2)).val,
        hi := (readU64LE (readU64LE (ofBytes l2)).rest).val,
        residual := { c0 := glValBytes (readU64LE (readU64LE (readU64LE (ofBytes l2)).rest).rest).val
                      c1 := glValBytes (readU64LE (readU64LE (readU64LE (readU64LE
                        (ofBytes l2)).rest).rest).rest).val
                      c2 := glValBytes (readU64LE (readU64LE (readU64LE (readU64LE (readU64LE
                        (ofBytes l2)).rest).rest).rest).rest).val } } := by
    unfold parseRange64
    rw [SysDes.readU8_cons]
    simp [hb, hrd, o1, o2, o3, o4, o5, c1, c2, c3, c4, c5, e7, ofBytes]
  rw [hm]
  refine ⟨x3, rfl, xd, ?_, haddr⟩
  rw [hr]
  simp only [extV, natV, e3, e4, e5]

end Refine.Range
