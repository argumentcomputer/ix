import IxCCAiur.Compression.Refine.StarkVerifier.FixedBatchRows
import IxCCAiur.Compression.Refine.StarkVerifier.SharedSource
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsClosure
import IxCCAiur.Compression.WireBridge.FixedChildPolicy
import Aiur.Generic.Elaborate

/-! # Shared calls in the prepared fixed-key verifier

The fixed program adds tables, so it cannot use the generic verifier's
whole-program equality. Check the transitive closures of the shared
helpers. The observations remain in the caller's world until transferred,
including the actual heap and arguments at each call.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Refine.StarkVerifier.FixedSource

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer
open StarkWire CompressWrapPure WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open MultiStark.FixedIxvmKey (FlatIxvmTables)

/-- Fixed leaves use the first group of helpers. Recursive children
also use the ordinary loader and child verifier. -/
def roots : List String :=
  ["StarkVerifier::batch_rows", "StarkVerifier::assert_shard_count_ok",
   "StarkVerifier::assert_closure_pairs", "ProofDeserialize::read_batch",
   "StarkVerifier::batch_claims", "StarkVerifier::assert_same_claims",
   "StarkVerifier::messages_acc", "StarkVerifier::ext_is_zero",
   "Aggregation::aggr_load_sys", "Aggregation::aggr_verify_child"]

/-- Discover instantiated callees, including specialized list helpers.
This is a candidate list only. The checked closure test rejects any
missing call, even if traversal runs out of fuel. -/
private def reachable (start : List String) : List String := Id.run do
  let mut seen := start
  let mut pending := start
  for _ in [:2048] do
    let name :: rest := pending | break
    pending := rest
    if let some f := MultiStarkSource.Aggregate.program.sourceFunction? name then
      for c in sourceCalls f.types f.body do
        unless seen.contains c.symbol do
          seen := c.symbol :: seen
          pending := c.symbol :: pending
  return seen

def sharedNames : List String := roots ++ reachable roots

def check (s : Source F) : Bool :=
  sharedCalls s MultiStarkSource.Aggregate.source sharedNames

variable {s : Source F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}

theorem transfer {name : String} {args : List (SourceValue F)}
    (hs : check s = true) (mem : name ∈ roots)
    (ob : ObsFn s.world name args h r h' cs) : ObsFn W name args h r h' cs :=
  obs_of_sharedCalls hs (List.mem_append_left _ mem) ob

/-- Use the key and table from the static child check. An observation of
the row accumulator on these ordered weights proves both row tests. -/
theorem rows {kb : ByteArray} {tbl : FlatIxvmTables} {k : Key} {ws : NatList}
    {H : ShardHeaderList} {wv hv : SourceValue F} {pre : Stark.BatchPreamble Goldilocks Digest}
    (hs : check s = true) (key : FixedChild.keyChecks tbl kb k = true)
    (hw : fixedRowWeightsWithRom tbl = some ws)
    (weights : RepNatList h ws wv) (headers : RepHeaders h H hv)
    (ob : ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, natV 0] h r h' cs)
    (rel : LRel HeaderRel (shardHeaderListToList H) pre.headers.toList) :
    h' = h ∧ batchRowsOk ws H 0 = 1 ∧ Ix.Cert.MultiStark.Pinned.batchRowsOk k pre = true := by
  simp only [FixedChild.keyChecks, Bool.and_eq_true] at key
  obtain ⟨⟨⟨⟨⟨hkey, -⟩, cover⟩, -⟩, -⟩, -⟩ := key
  simp only [Ix.Cert.MultiStark.Pinned.keyOk, Bool.and_eq_true] at hkey
  have wire := hkey.1.2
  have obs := transfer hs (name := "StarkVerifier::batch_rows") (by decide +kernel) ob
  obtain ⟨hh, hm⟩ := fixed_batch_rows_refines wire cover hw weights headers obs
  exact ⟨hh, hm, batchRowsOk_of_fixed_with_rom cover hw rel hm⟩

theorem count {x : F} (hs : check s = true)
    (ob : ObsFn s.world "StarkVerifier::assert_shard_count_ok" [.field x] h r h' cs) :
    h' = h ∧ r = .field 1 ∧ x.val ≠ 0 ∧ x.val ≤ 65536 := by
  obtain ⟨hh, hr, ok⟩ := assert_shard_count_ok_refines
    (transfer hs (by decide +kernel) ob)
  refine ⟨hh, hr, ?_⟩
  simpa [shardCountOk] using ok

theorem pairs {ms : BatchMessageList} {mv : SourceValue F}
    (hs : check s = true) (hm : RepMessages h ms mv)
    (ob : ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, .field 0, .field 0] h r h' cs) :
    h' = h ∧ r = .field 1 ∧ assertClosurePairs ms u64Zero u64Zero 0 = 1 :=
  assert_closure_pairs_refines hm (transfer hs (by decide +kernel) ob)

/-- info: 'Refine.StarkVerifier.FixedSource.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transfer
/-- info: 'Refine.StarkVerifier.FixedSource.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rows
/-- info: 'Refine.StarkVerifier.FixedSource.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms count
/-- info: 'Refine.StarkVerifier.FixedSource.pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairs
end Refine.StarkVerifier.FixedSource
