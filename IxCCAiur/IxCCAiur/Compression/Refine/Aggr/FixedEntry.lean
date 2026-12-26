import IxCCAiur.Compression.Refine.Aggr.FixedDispatch
import IxCCAiur.Compression.Refine.Aggr.FixedAllowed

/-! # The 144-byte `B2M16` allowed-key blob and shape selected by the fixed aggregator -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["MultiStark::ix_aggr"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed entry paths"
  -- The deriver assigns the Lean namespace Entry to the MultiStark module.
  let generated := (extText names run).replace "MultiStarkSource.Aggregate.Entry."
    "Refine.Aggr.FixedDispatch.Code.MultiStark."
  let paths := (adapt generated names).replace "Refine.Aggr.FixedDispatch.Code.MultiStark."
    "MultiStarkSource.Aggregate.Entry."
  let paths := paths.replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedEntry."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedEntry.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  elabText "fixed aggregation entry" paths

namespace Refine.Aggr.FixedEntry

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer
open FixedDispatch (matchesFunction lookup_of_match)
open FixedAllowed (indexAt)
open Refine.Aggr.B2M16 (RepAddr64 allowedV64 allowedA64 b2m16KeyDigest)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def helpers := ["StarkIO::read_byte_stream", "B2M16::hash", "B2M16::pack_digest",
  "Aggregation::aggr_read_address", "ProofDeserialize::read_u64", "UInt64::to_field"]

def check (s : Source F) : Bool :=
  matchesFunction s "MultiStark::ix_aggr" MultiStarkSource.Aggregate.Entry.ix_aggr &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

private theorem shared {s : Source F} {name : String} {args : List (SourceValue F)}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ok : check s = true) (ob : ObsFn s.world name args h r t cs) (mem : name ∈ helpers) :
    ObsFn MultiStarkSource.Aggregate.W name args h r t cs :=
  obs_of_sharedCalls (Bool.and_eq_true_iff.mp ok).2 (List.mem_append_left _ mem) ob

def name : Nat → String
  | 0 | 1 => "Aggregation::aggr_wrap"
  | 2 | 3 | 4 | 5 => "Aggregation::aggr_pair"
  | 6 | 7 | 8 | 9 => "Aggregation::aggr_pair_structural"
  | 10 => "Aggregation::aggr_range_leaf"
  | 11 => "Aggregation::aggr_range_join"
  | 12 => "Aggregation::aggr_range_root"
  | 13 | 14 => "Aggregation::aggr_discharge_binding"
  | 15 => "Aggregation::aggr_cross_binding"
  | 16 => "Aggregation::aggr_catalog_join"
  | 17 => "Aggregation::aggr_dynamic_link"
  | 18 => "Aggregation::aggr_discharge_eval"
  | _ => ""

/-- The selected entry's full arguments, carrying the heap-allocated `B2M16::Address64Ref`
values `vAddr` and `aAddr` read from the 144-byte allowed blob. -/
def args (shape : Nat) (vAddr aAddr : SourceValue F) (blob : List UInt8)
    (od : SourceValue F) : List (SourceValue F) :=
  let common := [vAddr, aAddr, natV (indexAt blob 64), natV (indexAt blob 136),
    wordsV (b2m16KeyDigest blob), od]
  match shape with
  | 0 | 13 => .field 0 :: common
  | 1 | 14 => .field 1 :: common
  | 2 | 6 => .field 0 :: .field 0 :: common
  | 3 | 7 => .field 0 :: .field 1 :: common
  | 4 | 8 => .field 1 :: .field 0 :: common
  | 5 | 9 => .field 1 :: .field 1 :: common
  | 10 => [vAddr, aAddr, od]
  | _ => common

/-- The entry authenticates the 144-byte identity blob and reaches one of the
nineteen controllers with the exact represented 64-byte addresses `vAddr`, `aAddr`
and arguments selected by the shape. -/
theorem result {s : Source F} {ad od r : SourceValue F} {h t : Heap F} {cs : List (Call F)}
    (ok : check s = true) (ob : ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      Canon (indexAt blob 64) ∧ Canon (indexAt blob 136) ∧
      ∃ (shape : Nat) (vAddr aAddr : SourceValue F) (m : Heap F) (calls : List (Call F)),
        shape < 19 ∧ calls ⊆ cs ∧
        RepAddr64 m (allowedV64 blob) vAddr ∧ RepAddr64 m (allowedA64 blob) aAddr ∧
        (⟨name shape, args shape vAddr aAddr blob od, m⟩ : Call F) ∈ cs ∧
        ObsFn s.world (name shape) (args shape vAddr aAddr blob od) m r t calls := by
  have code := lookup_of_match (Bool.and_eq_true_iff.mp ok).1
  cases Paths.«MultiStark::ix_aggr».obs code ob
  all_goals
    rename_i m _ calls _ _ alen stream hash pack digest addr1 idx1 addr2 idx2 _ vi ai
      _ _ _ hintStream hintRead _ hintToField shape trace
    subst alen
    obtain ⟨blob, size, pinned, vRep, aRep, vIdx, aIdx, cv, ca⟩ :=
      FixedAllowed.entry_blob (shared ok stream (by decide +kernel))
        (shared ok hash (by decide +kernel)) (shared ok pack (by decide +kernel))
        (shared ok addr1 (by decide +kernel)) (shared ok idx1 (by decide +kernel))
        (shared ok addr2 (by decide +kernel)) (shared ok idx2 (by decide +kernel))
        (shared ok vi (by decide +kernel)) (shared ok ai (by decide +kernel))
    have adEq := digest.symm.trans pinned
    have extHint := hintStream.heap_extends.trans (hintRead.heap_extends.trans hintToField.heap_extends)
    have vRepM := vRep.mono extHint
    have aRepM := aRep.mono extHint
    try rw [vIdx, aIdx, adEq] at shape trace
    refine ⟨blob, size, adEq, cv, ca, ?_⟩
  case' n0 => refine ⟨0, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n1 => refine ⟨1, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n2 => refine ⟨2, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n3 => refine ⟨3, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n4 => refine ⟨4, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n5 => refine ⟨5, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n6 => refine ⟨6, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n7 => refine ⟨7, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n8 => refine ⟨8, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n9 => refine ⟨9, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n10 => refine ⟨10, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n11 => refine ⟨11, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n12 => refine ⟨12, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n13 => refine ⟨13, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n14 => refine ⟨14, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n15 => refine ⟨15, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n16 => refine ⟨16, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n17 => refine ⟨17, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  case' n18 => refine ⟨18, _, _, m, calls, by decide, ?_, vRepM, aRepM, ?_, shape⟩
  all_goals
    rw [trace]
    try intro c hc
    repeat first
      | exact List.mem_cons_self
      | exact List.mem_cons_of_mem _ hc
      | apply List.mem_cons_of_mem
      | apply List.mem_append_right

/-- info: 'Refine.Aggr.FixedEntry.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedEntry
