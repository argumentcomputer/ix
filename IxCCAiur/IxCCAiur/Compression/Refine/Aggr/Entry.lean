import IxCCAiur.Compression.Refine.Aggr.Dyn
import Ix.Cert.MultiStarkSource.Obs.MEntry

/-! # The 64-byte `B2M16` entry `MultiStark::ix_aggr` (`Refine.Aggr.Entry`)

`MultiStark::ix_aggr(allowed_digest, out_claim_digest)` reads the 144-byte allowed blob from
channel `3`, checks that its packed `B2M16` digest is `allowed_digest`, and parses it as the
64-byte IxVM key address (bytes `0 … 63`), the verify entry index (`64 … 71`), the 64-byte
aggregator key address (`72 … 135`) and the aggregation entry index (`136 … 143`). It passes
the two `B2M16::Address64Ref` pointers `ixvm_vk_addr`, `self_vk_addr` directly to the shape
selected by the shape byte on channel `6`. `ix_aggr_good`: every execution has the 144-byte
blob, and its calls are 64-byte good (`IxAggrGood64`) for the two 64-byte addresses the blob
pins.

`EntryLeaves` holds the two byte readers of the blob abstracted here (and discharged
unconditionally in `Refine.Aggr.EntryLeavesClosed`): `aggr_read_address` reads 64 bytes into a
`RepAddr64` pointer; `ProofDeserialize::read_u64` consumes 8 bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 addr64OfList allowedV64 allowedA64
  b2m16KeyDigest pack_hash_b2m16_spec)

/-- **The entry's 64-byte blob readers.** -/
structure EntryLeaves : Prop where
  /-- `aggr_read_address` on a stream reads 64 bytes into a `B2M16::Address64Ref` and returns
  the stream of remaining bytes. -/
  read_address : ∀ {l : List UInt8} {s addr rest : SourceValue F}
      {h m : Heap F} {cs : List (Call F)},
    Stream h l s →
    ObsFn W "Aggregation::aggr_read_address" [s] h (.tuple [addr, rest]) m cs →
    Heap.Extends h m ∧ 64 ≤ l.length ∧
      RepAddr64 m (addr64OfList (l.take 64)) addr ∧ Stream m (l.drop 64) rest
  /-- `ProofDeserialize::read_u64` on a stream consumes its first 8 bytes. -/
  read_u64 : ∀ {l : List UInt8} {s w rest : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
    Stream h l s → ObsFn W "ProofDeserialize::read_u64" [s] h (.tuple [w, rest]) h' cs →
    Heap.Extends h h' ∧ Stream h' (l.drop 8) rest

/-- **Every accepting `ix_aggr` execution checks its children against the 64-byte `B2M16`
addresses the 144-byte allowed blob pins**: it reads a 144-byte allowed blob whose packed
`B2M16` digest is its first public input, and every child check in its calls accepts its child
with `b2m16Addr kb` matching `allowedV64 blob` or `allowedA64 blob` (or is the external check
of `aggr_dynamic_link`). -/
def IxAggrGood64 (R : RepIface) : Prop :=
  ∀ {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)},
    ObsFn W "MultiStark::ix_aggr" [ad, od] [] r h cs → FieldArgsBounded cs callBound →
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      Good64 R (allowedV64 blob) (allowedA64 blob) cs

/-- **The 144-byte allowed blob**: a 144-byte stream whose packed `B2M16` digest is the value
checked against `allowed_digest`, and whose parsed `B2M16::Address64Ref` pointers represent
`allowedV64 blob` and `allowedA64 blob`. -/
theorem entry_blob (E : EntryLeaves)
    {aidx vb dh vpd addr1 as1 w1 as2 addr2 as3 w2 astop : SourceValue F}
    {h m1 mh mpd m2 m3 m4 m5 : Heap F}
    {cs1 csh cspd c2 c3 c4 c5 : List (Call F)}
    (ev1 : ObsFn W "StarkIO::read_byte_stream" [.field 3, aidx, .field 144] h vb m1 cs1)
    (evh : ObsFn W "B2M16::hash" [vb] m1 dh mh csh)
    (evp : ObsFn W "B2M16::pack_digest" [dh] mh vpd mpd cspd)
    (era1 : ObsFn W "Aggregation::aggr_read_address" [vb] mpd (.tuple [addr1, as1]) m2 c2)
    (eu1 : ObsFn W "ProofDeserialize::read_u64" [as1] m2 (.tuple [w1, as2]) m3 c3)
    (era2 : ObsFn W "Aggregation::aggr_read_address" [as2] m3 (.tuple [addr2, as3]) m4 c4)
    (eu2 : ObsFn W "ProofDeserialize::read_u64" [as3] m4 (.tuple [w2, astop]) m5 c5) :
    ∃ blob : List UInt8, blob.length = 144 ∧ vpd = wordsV (b2m16KeyDigest blob) ∧
      RepAddr64 m5 (allowedV64 blob) addr1 ∧ RepAddr64 m5 (allowedA64 blob) addr2 := by
  obtain ⟨_, blob, hlen, hs⟩ := MultiStarkSource.Aggregate.Leaf.read_byte_stream_spec 144
    (by decide) (by simpa using ev1.erase)
  obtain ⟨ep, rfl⟩ := pack_hash_b2m16_spec (by omega) hs evh evp
  have hs' := stream_mono ep hs
  obtain ⟨_, _, hrep1, hs1⟩ := E.read_address hs' era1
  obtain ⟨eu1Ext, hs2⟩ := E.read_u64 hs1 eu1
  obtain ⟨ea2Ext, _, hrep2, _⟩ := E.read_address hs2 era2
  have eu2Ext := eu2.heap_extends
  rw [List.drop_drop, show (64 + 8 : Nat) = 72 from rfl] at hrep2
  exact ⟨blob, hlen, rfl,
    hrep1.mono (eu1Ext.trans (ea2Ext.trans eu2Ext)),
    hrep2.mono eu2Ext⟩

/-- Assemble `Good64` of the entry `MultiStark::ix_aggr`, including `dynamic_link_good` and all
shape lemmas, threading `FieldArgsBounded` in `O(1)` per list node. -/
macro "good_seg_entry" L:term "," hb:ident : tactic =>
  `(tactic| (revert $hb; repeat (first
    | (intro _; exact Good64.nil _ _ _)
    | (intro hb'; refine good64_append_fab hb' ?_ ?_)
    | (intro hb'; refine dynamic_link_good $L ?_ ?_ (by assumption) (hb'.mono fun _ h => List.mem_cons_of_mem _ h) <;> rep_addr64)
    | (intro hb'; refine good64_cons_fab hb' (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro _; exact (InnerSeg.of_obs (by assumption) (by decide +kernel)).good64)
    | (intro hb'; refine wrap_good $L ?_ ?_ (by assumption) hb' <;> rep_addr64)
    | (intro hb'; refine pair_good $L ?_ ?_ (by assumption) hb' <;> rep_addr64)
    | (intro hb'; refine pair_structural_good $L ?_ ?_ (by assumption) hb' <;> rep_addr64)
    | (intro hb'; refine discharge_binding_good $L ?_ ?_ (by assumption) hb' <;> rep_addr64)
    | (intro hb'; refine cross_binding_good $L ?_ ?_ (by assumption) hb' <;> rep_addr64)
    | (intro hb'; refine catalog_join_good $L ?_ ?_ (by assumption) hb' <;> rep_addr64)
    | (intro hb'; refine discharge_eval_good $L ?_ ?_ (by assumption) hb' <;> rep_addr64)
    | (intro hb'; refine range_join_good $L ?_ ?_ (by assumption) hb' <;> rep_addr64)
    | (intro hb'; refine range_root_good $L ?_ ?_ (by assumption) hb' <;> rep_addr64))))

/-- **Every accepting `ix_aggr` execution checks its children against the 64-byte `B2M16`
addresses the 144-byte allowed blob pins.** -/
theorem ix_aggr_good {R : RepIface} (L : SliceLeaves R) (E : EntryLeaves) : IxAggrGood64 R := by
  intro ad od r h cs ob hb
  cases MultiStarkSource.Aggregate.Obs.«MultiStark::ix_aggr».obs ob <;> subst_vars <;>
  · obtain ⟨blob, hl, had, hv, ha⟩ := entry_blob E (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    exact ⟨blob, hl, had, by good_seg_entry L, hb⟩

/-- info: 'Refine.Aggr.ix_aggr_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_aggr_good

end Refine.Aggr
