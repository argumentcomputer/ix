import IxCCAiur.Compression.Refine.Aggr.Dyn
import Ix.Cert.MultiStarkSource.Obs.MEntry

/-! # The entry `MultiStark::ix_aggr` (`Refine.Aggr.Entry`)

`MultiStark::ix_aggr(allowed_digest, out_claim_digest)` reads the 80-byte allowed blob from
channel `3`, checks that its packed BLAKE3 digest is `allowed_digest`, and parses it as the
IxVM key address (bytes `0 … 31`), the verify entry index, the aggregator key address (bytes
`40 … 71`) and the aggregation entry index. It packs the two addresses into the key digests
`dV`, `dA`, reads the shape byte from channel `6`, and dispatches to the shape with `dV`, `dA`.
`ix_aggr_good`: every execution has the blob, and its calls are good for the digests the blob
pins (`IxAggrGood`).

`EntryLeaves` holds the two byte readers of the blob abstracted here (and discharged
unconditionally in `Refine.Aggr.EntryLeavesClosed`): `aggr_read_address` then `aggr_pack_address`
on a stream gives the packed words of its first 32 bytes; `ProofDeserialize::read_u64` on a stream
consumes 8 bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)

/-- **The entry's blob readers.** -/
structure EntryLeaves : Prop where
  /-- `aggr_read_address` on a stream, then `aggr_pack_address` on the address in a later heap:
  the packed words of the first 32 bytes, and the stream of the bytes after them. -/
  read_pack_address : ∀ {l : List UInt8} {s addr rest r : SourceValue F}
      {h m m' h' : Heap F} {cs1 cs2 : List (Call F)},
    Stream h l s →
    ObsFn W "Aggregation::aggr_read_address" [s] h (.tuple [addr, rest]) m cs1 →
    Heap.Extends m m' →
    ObsFn W "Aggregation::aggr_pack_address" [addr] m' r h' cs2 →
    r = wordsV (addrWords (l.take 32)) ∧ Stream m (l.drop 32) rest
  /-- `ProofDeserialize::read_u64` on a stream consumes its first 8 bytes. -/
  read_u64 : ∀ {l : List UInt8} {s w rest : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
    Stream h l s → ObsFn W "ProofDeserialize::read_u64" [s] h (.tuple [w, rest]) h' cs →
    Heap.Extends h h' ∧ Stream h' (l.drop 8) rest

/-- **The allowed blob**: an 80-byte stream whose packed BLAKE3 digest is the value checked
against `allowed_digest`, and the packed key addresses are the digests it pins. -/
theorem entry_blob {R : RepIface} (L : SliceLeaves R) (E : EntryLeaves)
    {aidx vb dh vpd addr1 as1 w1 as2 addr2 as3 w2 astop vP sP : SourceValue F}
    {h m1 mh mpd m2 m3 m4 m5 mP mS : Heap F}
    {cs1 csh cspd c2 c3 c4 c5 cP cS : List (Call F)}
    (ev1 : ObsFn W "StarkIO::read_byte_stream" [.field 3, aidx, .field 80] h vb m1 cs1)
    (evh : ObsFn W "Blake3::hash" [vb] m1 dh mh csh)
    (evp : ObsFn W "Blake3::pack_digest" [dh] mh vpd mpd cspd)
    (era1 : ObsFn W "Aggregation::aggr_read_address" [vb] mpd (.tuple [addr1, as1]) m2 c2)
    (eu1 : ObsFn W "ProofDeserialize::read_u64" [as1] m2 (.tuple [w1, as2]) m3 c3)
    (era2 : ObsFn W "Aggregation::aggr_read_address" [as2] m3 (.tuple [addr2, as3]) m4 c4)
    (eu2 : ObsFn W "ProofDeserialize::read_u64" [as3] m4 (.tuple [w2, astop]) m5 c5)
    (epa1 : ObsFn W "Aggregation::aggr_pack_address" [addr1] m5 vP mP cP)
    (epa2 : ObsFn W "Aggregation::aggr_pack_address" [addr2] mP sP mS cS) :
    ∃ blob : List UInt8, blob.length = 80 ∧ vpd = wordsV (keyDigest blob) ∧
      vP = wordsV (allowedV blob) ∧ sP = wordsV (allowedA blob) := by
  obtain ⟨e1, blob, hlen, hs⟩ := MultiStarkSource.Aggregate.Leaf.read_byte_stream_spec 80
    (by decide) (by simpa using ev1.erase)
  obtain ⟨ep, rfl⟩ := L.pack_hash hs (by omega) evh.erase evp.erase
  have hs' := Aiur.Library.Bytes.repByteStream_heapMono₂ _ ep hs
  obtain ⟨hv1, hs1⟩ := E.read_pack_address hs' era1
    (eu1.heap_extends.trans (era2.heap_extends.trans eu2.heap_extends)) epa1
  obtain ⟨-, hs2⟩ := E.read_u64 hs1 eu1
  obtain ⟨hv2, -⟩ := E.read_pack_address hs2 era2
    (eu2.heap_extends.trans epa1.heap_extends) epa2
  refine ⟨blob, hlen, rfl, hv1, ?_⟩
  rw [hv2, List.drop_drop]
  rfl

/-- Assemble `Good` of the entry `MultiStark::ix_aggr`, including `dynamic_link_good` and all
shape lemmas, threading `FieldArgsBounded` in `O(1)` per list node. -/
macro "good_seg_entry" L:term "," hb:ident : tactic =>
  `(tactic| (revert $hb; repeat (first
    | (intro _; exact Good.nil _ _ _)
    | (intro hb'; exact dynamic_link_good $L (by assumption) (hb'.mono fun _ h => List.mem_cons_of_mem _ h))
    | (intro hb'; refine good_append_fab hb' ?_ ?_)
    | (intro hb'; refine good_cons_fab hb' (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb'; exact wrap_good $L (by assumption) hb')
    | (intro hb'; exact pair_good $L (by assumption) hb')
    | (intro hb'; exact pair_structural_good $L (by assumption) hb')
    | (intro hb'; exact discharge_binding_good $L (by assumption) hb')
    | (intro hb'; exact cross_binding_good $L (by assumption) hb')
    | (intro hb'; exact catalog_join_good $L (by assumption) hb')
    | (intro hb'; exact discharge_eval_good $L (by assumption) hb')
    | (intro hb'; exact range_join_good $L (by assumption) hb')
    | (intro hb'; exact range_root_good $L (by assumption) hb')
    | (intro _; exact (InnerSeg.of_obs (by assumption) (by decide +kernel)).good))))

/-- **Every accepting `ix_aggr` execution checks its children against the digests the allowed
blob pins.** -/
theorem ix_aggr_good {R : RepIface} (L : SliceLeaves R) (E : EntryLeaves) : IxAggrGood R := by
  intro ad od r h cs ob hb
  cases MultiStarkSource.Aggregate.Obs.«MultiStark::ix_aggr».obs ob <;> subst_vars <;>
  · obtain ⟨blob, hl, had, hv, hs⟩ := entry_blob L E (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption)
    subst hv hs
    exact ⟨blob, hl, had, by good_seg_entry L, hb⟩

end Refine.Aggr
