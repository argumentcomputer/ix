import IxCCAiur.Compression.Refine.Aggr.EntryLeavesClosed
import IxCCAiur.Compression.Refine.ProofDes.Leaves
import IxCCAiur.Compression.Refine.Aggr.FixedLoader

/-! # The two entry indices in the authenticated aggregation identity

The deployed conversions check the high byte on each index. Recover the
exact little-endian naturals from the same blob as the two key digests.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Refine.Aggr.FixedAllowed

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure AggregatePure WireBridge
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)
open CompressWrapSpec (u64BytesToNat)

def indexAt (blob : List UInt8) (offset : Nat) : Nat :=
  u64BytesToNat (readU64LE (ofBytes (blob.drop offset))).val

def params (blob : List UInt8) : AllowedParams :=
  ⟨allowedV blob, indexAt blob 32, allowedA blob, indexAt blob 72⟩

private theorem indexValue {bs : List UInt8} {s w rest v : SourceValue F}
    {h t m n : Heap F} {cs ds : List (Call F)}
    (stream : Stream h bs s)
    (read : ObsFn W "ProofDeserialize::read_u64" [s] h (.tuple [w, rest]) t cs)
    (cast : ObsFn W "UInt64::to_field" [w] m v n ds) :
    v = natV (u64BytesToNat (readU64LE (ofBytes bs)).val) ∧
      Canon (u64BytesToNat (readU64LE (ofBytes bs)).val) := by
  obtain ⟨_, _, _, eq, ok, _⟩ := ProofDeserialize.read_u64_refines
    (s := ofBytes bs) ⟨bs, rfl, stream⟩ read.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  rw [eq.1] at cast
  obtain ⟨hi, result, _⟩ := ProofDes.to_field_spec ok cast.erase
  refine ⟨result, ProofDes.small_canon ?_⟩
  unfold u64BytesToNat
  unfold U64Ok at ok
  omega

theorem entry_blob
    {vi ai aidx vb dh vpd addr1 as1 w1 as2 addr2 as3 w2 astop vP sP : SourceValue F}
    {mV mA h m1 mh mpd m2 m3 m4 m5 mP mS : Heap F}
    {cV cA cs1 csh cspd c2 c3 c4 c5 cP cS : List (Call F)}
    (ev1 : ObsFn W "StarkIO::read_byte_stream" [.field 3, aidx, .field 80] h vb m1 cs1)
    (evh : ObsFn W "Blake3::hash" [vb] m1 dh mh csh)
    (evp : ObsFn W "Blake3::pack_digest" [dh] mh vpd mpd cspd)
    (era1 : ObsFn W "Aggregation::aggr_read_address" [vb] mpd (.tuple [addr1, as1]) m2 c2)
    (eu1 : ObsFn W "ProofDeserialize::read_u64" [as1] m2 (.tuple [w1, as2]) m3 c3)
    (era2 : ObsFn W "Aggregation::aggr_read_address" [as2] m3 (.tuple [addr2, as3]) m4 c4)
    (eu2 : ObsFn W "ProofDeserialize::read_u64" [as3] m4 (.tuple [w2, astop]) m5 c5)
    (epa1 : ObsFn W "Aggregation::aggr_pack_address" [addr1] m5 vP mP cP)
    (epa2 : ObsFn W "Aggregation::aggr_pack_address" [addr2] mP sP mS cS)
    (evi : ObsFn W "UInt64::to_field" [w1] mS vi mV cV)
    (eai : ObsFn W "UInt64::to_field" [w2] mV ai mA cA) :
    ∃ blob : List UInt8, blob.length = 80 ∧ vpd = wordsV (keyDigest blob) ∧
      vP = wordsV (allowedV blob) ∧ sP = wordsV (allowedA blob) ∧
      vi = natV (indexAt blob 32) ∧ ai = natV (indexAt blob 72) ∧
      Canon (indexAt blob 32) ∧ Canon (indexAt blob 72) := by
  obtain ⟨e1, blob, hlen, hs⟩ := MultiStarkSource.Aggregate.Leaf.read_byte_stream_spec 80
    (by decide) (by simpa using ev1.erase)
  obtain ⟨ep, rfl⟩ := Refine.Aggregation.pack_hash_spec hs (by omega) evh.erase evp.erase
  have hs' := Aiur.Library.Bytes.repByteStream_heapMono₂ _ ep hs
  obtain ⟨hv1, hs1⟩ := entryLeaves_closed.read_pack_address hs' era1
    (eu1.heap_extends.trans (era2.heap_extends.trans eu2.heap_extends)) epa1
  obtain ⟨-, hs2⟩ := entryLeaves_closed.read_u64 hs1 eu1
  obtain ⟨hv2, hs3⟩ := entryLeaves_closed.read_pack_address hs2 era2
    (eu2.heap_extends.trans epa1.heap_extends) epa2
  obtain ⟨viEq, viCanon⟩ := indexValue hs1 eu1 evi
  obtain ⟨aiEq, aiCanon⟩ := indexValue hs3 eu2 eai
  simp only [List.drop_drop] at hv2 aiEq aiCanon
  exact ⟨blob, hlen, rfl, hv1, hv2, viEq, aiEq, viCanon, aiCanon⟩

/-- info: 'Refine.Aggr.FixedAllowed.entry_blob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entry_blob

end Refine.Aggr.FixedAllowed
