import IxCCAiur.Compression.Refine.Aggr.FixedDispatch
import IxCCAiur.Compression.Refine.Aggr.FixedKeyDigest
import IxCCAiur.Compression.Refine.Aggr.ShapesPreimage
import IxCCAiur.Compression.Refine.Range.ParseRange

/-! # Fixed aggregation range controllers

A range join verifies two recursive children, the root verifies one
recursive child and checks a fixed preamble, and a range leaf consumes
the shard proofs directly.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["Aggregation::aggr_child_range", "Aggregation::aggr_output_range",
    "Aggregation::aggr_range_leaf", "Aggregation::aggr_range_join", "Aggregation::aggr_range_root"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed range function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedRangeEntry.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed range paths"
  let paths := (adapt (extText names run) names).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedRangeEntry."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedRangeEntry.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  elabText "fixed range paths" paths


namespace Refine.Aggr.FixedRangeEntry

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure AggregatePure WireBridge Refine.Lenient
open CompressWrapSpec RecursionEntryPure Refine.StarkVerifier
open Refine.EndToEnd.CompiledIxVMOuterAggrExtract
open Refine.EndToEnd.CompiledIxVMAggrExtract
open Refine.EndToEnd.CompiledIxVMAggrExecution (ChildResult)
open FixedDispatch (matchesFunction lookup_of_match)
open MultiStarkSource.Transfer
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def helpers := ["Aggregation::aggr_load_preimage", "Aggregation::aggr_parse_range",
  "StarkIO::read_byte_stream", "Blake3::hash", "Blake3::pack_digest"]

def check (s : Source F) : Bool :=
  matchesFunction s "Aggregation::aggr_child_range" Code.Aggregation.aggr_child_range &&
  matchesFunction s "Aggregation::aggr_output_range" Code.Aggregation.aggr_output_range &&
  matchesFunction s "Aggregation::aggr_range_leaf" Code.Aggregation.aggr_range_leaf &&
  matchesFunction s "Aggregation::aggr_range_join" Code.Aggregation.aggr_range_join &&
  matchesFunction s "Aggregation::aggr_range_root" Code.Aggregation.aggr_range_root &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers) &&
  FixedDispatch.check s && FixedClaims.check s && StarkVerifier.FixedSource.check s

variable {s : Source F} {ap : AllowedParams} {ad : Digest32Words}
  {h t : Heap F} {r od : SourceValue F} {cs : List (Call F)}

private theorem shared {name : String} {args : List (SourceValue F)}
    (ok : check s = true) (ob : ObsFn s.world name args h r t cs) (mem : name ∈ helpers) :
    ObsFn MultiStarkSource.Aggregate.W name args h r t cs := by
  simp only [check, Bool.and_eq_true] at ok
  exact obs_of_sharedCalls ok.1.1.1.2 (List.mem_append_left _ mem) ob

private theorem address : Refine.Range.ReadAddressLeaf := by
  intro l v out a b calls stream obs
  obtain ⟨ext, _, x, bs, d, rest, rd, val, rep, next, _⟩ :=
    Refine.Aggregation.read_address_refines stream obs
  exact ⟨ext, _, bs, d, rest, rd, val, rep, next⟩

/-- A range statement names its batch and both endpoints and carries
the extension-field residual recovered by the parser. -/
def Statement (digest : SourceValue F) (t : Heap F) (out : SourceValue F) : Prop :=
  ∃ bs : List UInt8, bs.length ≤ 8 * callBound + 7 ∧ digest = wordsV (keyDigest bs) ∧
    (aggrParseRange (ofBytes bs)).ok = 1 ∧ ∃ dv,
    let p := aggrParseRange (ofBytes bs)
    out = .tuple [dv, u64V p.lo, u64V p.hi, extV p.residual] ∧
    Refine.Aggregation.RepAddr t p.batchDigest dv

private theorem preimage {digest v : SourceValue F} {m : Heap F} {ds : List (Call F)}
    (ok : check s = true)
    (load : ObsFn s.world "Aggregation::aggr_load_preimage" [digest] h v m cs)
    (parse : ObsFn s.world "Aggregation::aggr_parse_range" [v] m r t ds)
    (bound : FieldArgsBounded cs callBound) : Statement digest t r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, stream, hash, pack, eq, rfl, rfl, rfl⟩ :=
    MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_load_preimage».obs
      (shared ok load (by decide +kernel))
  obtain ⟨_, bs, len, hs⟩ := Refine.Outer.read_byte_stream_bounded stream
    (bound.mono fun _ hx => by simp [hx])
  obtain ⟨ext, hv⟩ := Refine.Aggregation.pack_hash_spec hs (lt_of_le_of_lt len (by decide))
    hash.erase pack.erase
  obtain ⟨_, parsed, rest⟩ := Refine.Range.aggr_parse_range_refines address
    (s := ofBytes bs) ⟨bs, rfl, MultiStarkSource.Aggregate.Sample.stream_mono ext hs⟩
    (shared ok parse (by decide +kernel))
  exact ⟨bs, len, eq.symm.trans hv, parsed, rest⟩

theorem output (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs)
    (bound : FieldArgsBounded cs callBound) : Statement od t r := by
  have checked := ok
  simp only [check, Bool.and_eq_true] at checked
  cases Paths.«Aggregation::aggr_output_range».obs
    (lookup_of_match checked.1.1.1.1.1.1.1.2) ob
  rename_i stream hash pack eq parse trace
  obtain ⟨_, bs, len, hs⟩ := Refine.Outer.read_byte_stream_bounded
    (shared ok stream (by decide +kernel))
    (bound.mono fun _ hx => by rw [trace]; simp [hx])
  obtain ⟨ext, hv⟩ := Refine.Aggregation.pack_hash_spec hs (lt_of_le_of_lt len (by decide))
    (shared ok hash (by decide +kernel)).erase (shared ok pack (by decide +kernel)).erase
  obtain ⟨_, parsed, rest⟩ := Refine.Range.aggr_parse_range_refines address
    (s := ofBytes bs) ⟨bs, rfl, MultiStarkSource.Aggregate.Sample.stream_mono ext hs⟩
    (shared ok parse (by decide +kernel))
  exact ⟨bs, len, eq.symm.trans hv, parsed, rest⟩

/-- Exact recursive slot, bytes, and statement used by a range controller.
The recursive verifier conclusion retains its two serialization caps. -/
def Child (s : Source F) (ap : AllowedParams) (ad : Digest32Words) (key : SourceValue F)
    (h t : Heap F) (r : SourceValue F) (cs : List (Call F)) : Prop :=
  ∃ digest m calls, calls ⊆ cs ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 1, key, wordsV ap.ixvmVkDigest, wordsV ap.selfVkDigest, natV ap.verifyIdx,
        natV ap.aggrIdx, wordsV ad] h (wordsV digest) m calls ∧
    WordsCanon digest ∧ Statement (wordsV digest) t r ∧
    ∃ kb cb pb : ByteArray, keyDigest kb.data.toList = ap.selfVkDigest ∧ cb.size = 160 ∧
      BoundClaim ap.aggrIdx (kb, cb, pb) ad digest ∧
      aggrVerifyChildBytes 1 ap.ixvmVkDigest ap.selfVkDigest
        (ofUInt8List kb.data.toList) (ofUInt8List cb.data.toList) (ofUInt8List pb.data.toList) = 1 ∧
      (kb.size < 2 ^ 40 → pb.size < 2 ^ 40 → ChildResult ap ad (kb, cb, pb))

theorem child {key : SourceValue F} (ok : check s = true)
    (canon : WordsCanon ap.selfVkDigest) (idx : Canon ap.aggrIdx) (adOk : WordsCanon ad)
    (ob : ObsFn s.world "Aggregation::aggr_child_range"
      [key, wordsV ap.ixvmVkDigest, wordsV ap.selfVkDigest, natV ap.verifyIdx,
        natV ap.aggrIdx, wordsV ad] h r t cs)
    (args : FieldArgsBounded cs callBound) (sample : SampleBound 64 cs) :
    Child s ap ad key h t r cs := by
  have checked := ok
  simp only [check, Bool.and_eq_true] at checked
  cases Paths.«Aggregation::aggr_child_range».obs
    (lookup_of_match checked.1.1.1.1.1.1.1.1) ob
  rename_i dispatch load parse trace
  obtain ⟨digest, rfl, dgOk, verified⟩ :=
    FixedDispatch.recursive (ap := ap) checked.1.1.2 checked.2 checked.1.2 canon idx adOk
      dispatch (args.mono fun _ hx => by rw [trace]; simp [hx])
      (sample.mono fun _ hx => by rw [trace]; simp [hx])
  refine ⟨digest, _, _, ?_, dispatch, dgOk,
    preimage ok load parse (args.mono fun _ hx => by rw [trace]; simp [hx]), verified⟩
  intro x hx; rw [trace]; simp [hx]

/-- A subcall from the observed trace. Keeping the exact heaps and trace
inclusion lets later refinements restrict field and sample bounds. -/
def Within (s : Source F) (cs : List (Call F)) (name : String) (args : List (SourceValue F))
    (h : Heap F) (r : SourceValue F) (t : Heap F) : Prop :=
  ∃ calls, calls ⊆ cs ∧ ObsFn s.world name args h r t calls

private theorem within {name : String} {args : List (SourceValue F)} {ds : List (Call F)}
    (ob : ObsFn s.world name args h r t ds) (sub : ds ⊆ cs) :
    Within s cs name args h r t := ⟨_, sub, ob⟩

/-- A join verifies both child slots and compares the two digests, the
outer endpoints, the internal boundary and the sum of the residuals. -/
def Join (s : Source F) (ap : AllowedParams) (ad : Digest32Words) (od : SourceValue F)
    (h : Heap F) (r : SourceValue F) (t : Heap F) (cs : List (Call F)) : Prop :=
    r = .tuple [] ∧ ∃ a b c lc rc ld llo lhi lr rd rlo rhi rr d lo hi residual,
    Heap.Extends a b ∧ Heap.Extends b c ∧ lc ⊆ cs ∧ rc ⊆ cs ∧
    Child s ap ad (.field 0) h a (.tuple [ld, llo, lhi, lr]) lc ∧
    Child s ap ad (.field 1) a b (.tuple [rd, rlo, rhi, rr]) rc ∧
    Statement od c (.tuple [d, lo, hi, residual]) ∧
    ∃ m1 m2 m3 m4 m5 m6 m7 m8 m9 middle low high sum,
    Within s cs "Bytes::address_eq" [ld, rd] c (.field 1) m1 ∧
    Within s cs "Bytes::address_eq" [d, ld] m1 (.field 1) m2 ∧
    Within s cs "UInt64::to_field" [lhi] m2 middle m3 ∧
    Within s cs "UInt64::to_field" [rlo] m3 middle m4 ∧
    Within s cs "UInt64::to_field" [lo] m4 low m5 ∧
    Within s cs "UInt64::to_field" [llo] m5 low m6 ∧
    Within s cs "UInt64::to_field" [hi] m6 high m7 ∧
    Within s cs "UInt64::to_field" [rhi] m7 high m8 ∧
    Within s cs "Pcs::eg3_add" [lr, rr] m8 sum m9 ∧
    Within s cs "Pcs::eg3_eq" [sum, residual] m9 (.field 1) t

theorem join (ok : check s = true)
    (canon : WordsCanon ap.selfVkDigest) (idx : Canon ap.aggrIdx) (adOk : WordsCanon ad)
    (ob : ObsFn s.world "Aggregation::aggr_range_join"
      [wordsV ap.ixvmVkDigest, wordsV ap.selfVkDigest, natV ap.verifyIdx,
        natV ap.aggrIdx, wordsV ad, od] h r t cs)
    (args : FieldArgsBounded cs callBound) (sample : SampleBound 64 cs) :
    Join s ap ad od h r t cs := by
  unfold Join
  have checked := ok
  simp only [check, Bool.and_eq_true] at checked
  cases Paths.«Aggregation::aggr_range_join».obs
    (lookup_of_match checked.1.1.1.1.1.2) ob
  rename_i left right parent e1 a1 e2 a2 e3 e4 a4 e5 e6 a6 e7 e8 a8 e9 e10 a10 ret fin trace
  rw [a1] at e1
  rw [a2] at e2
  rw [a4] at e3
  rw [a6] at e5
  rw [a8] at e7
  rw [a10, ← fin] at e10
  refine ⟨ret, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, right.heap_extends, parent.heap_extends, ?_, ?_,
    child ok canon idx adOk left (args.mono ?_) (sample.mono ?_),
    child ok canon idx adOk right (args.mono ?_) (sample.mono ?_),
    output ok parent (args.mono ?_), _, _, _, _, _, _, _, _, _, _, _, _, _,
    within e1 ?_, within e2 ?_, within e3 ?_, within e4 ?_, within e5 ?_,
    within e6 ?_, within e7 ?_, within e8 ?_, within e9 ?_, within e10 ?_⟩
  all_goals intro x hx; rw [trace]; simp [hx]

open MultiStarkSource.Aggregate.Obs.Names

/-- A leaf verifies a slice of the preamble. This is the actual range
verifier invocation, including the two dropped lists, start, count and
residual comparison. It is not an invocation of the recursive verifier. -/
def Leaf (s : Source F) (vk expected : Digest32Words) (od r : SourceValue F)
    (t : Heap F) (cs : List (Call F)) : Prop :=
    vk = expected ∧ r = .tuple [] ∧
    ∃ a b c d lo hi residual headers messages pinned z0 lch fch input,
    Statement od a (.tuple [d, lo, hi, residual]) ∧
    Within s cs "Aggregation::aggr_load_preamble" [.field 0, d, .field 1] a
      (.tuple [headers, messages, pinned]) b ∧
    Within s cs "FixedIxvmKey::batch_challenges_fixed" [headers, messages, pinned] b
      (.tuple [z0, lch, fch, input]) c ∧
    ∃ m1 m2 m3 m4 m5 m6 m7 start finish count pidx plen j hs ps total stop,
    Within s cs "StarkVerifier::bytes8_le" [lo, hi] c (.field 1) m1 ∧
    Within s cs "UInt64::to_field" [lo] m1 start m2 ∧
    Within s cs "UInt64::to_field" [hi] m2 finish m3 ∧
    evalBinOp .sub finish start = .ok count ∧
    Within s cs "ProofDeserialize::read_count_at" [pidx] m3 (.tuple [count, j]) m4 ∧
    Within s cs «Lists::drop<ProofDeserialize::ShardHeader>» [headers, start] m4 hs m5 ∧
    Within s cs «Lists::drop<&Lists::Node<&Lists::Node<[Field; 3]>>>» [pinned, start] m5 ps m6 ∧
    Within s cs "Aggregation::aggr_verify_range_fixed"
      [hs, ps, j, start, count, input, z0, lch, fch, .tuple [.field 0, .field 0, .field 0]]
      m6 (.tuple [total, stop]) m7 ∧
    evalBinOp .add pidx plen = .ok stop ∧
    Within s cs "Pcs::eg3_eq" [total, residual] m7 (.field 1) t

theorem leaf {vk selfVk expected : Digest32Words}
    (ok : check s = true) (pin : FixedKeyDigest.check s expected = true)
    (canon : WordsCanon vk)
    (ob : ObsFn s.world "Aggregation::aggr_range_leaf"
      [wordsV vk, wordsV selfVk, od] h r t cs)
    (args : FieldArgsBounded cs callBound) :
    Leaf s vk expected od r t cs := by
  unfold Leaf
  have checked := ok
  simp only [check, Bool.and_eq_true] at checked
  cases Paths.«Aggregation::aggr_range_leaf».obs
    (lookup_of_match checked.1.1.1.1.1.1.2) ob
  rename_i key parent preamble challenge le ale lower upper sub _typed _constant read
    aCount dropH dropP verify add aStop eq aEq ret fin trace
  rw [ale] at le
  rw [aCount] at read
  rw [← aStop] at add
  rw [aEq, ← fin] at eq
  refine ⟨FixedKeyDigest.eq_of_obs pin canon key, ret,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    output ok parent (args.mono ?_), within preamble ?_, within challenge ?_,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    within le ?_, within lower ?_, within upper ?_, sub, within read ?_,
    within dropH ?_, within dropP ?_, within verify ?_, add, within eq ?_⟩
  all_goals intro x hx; rw [trace]; simp only [List.mem_cons, List.mem_append, hx, true_or, or_true]

/-- At the root the single recursive range names the batch preamble.
Recover the policy checks, balance test and ten-word claim projection
from that same preamble, with the exact outputs compared by the code. -/
def Root (s : Source F) (ap : AllowedParams) (ad expected : Digest32Words)
    (od : SourceValue F) (h : Heap F) (r : SourceValue F) (t : Heap F) (cs : List (Call F)) : Prop :=
    ap.ixvmVkDigest = expected ∧ ∃ a b c lc d lo hi residual headers messages pinned keyResult,
    lc ⊆ cs ∧ Child s ap ad (.field 0) h a (.tuple [d, lo, hi, residual]) lc ∧
    Within s cs "FixedIxvmKey::assert_vk_digest" [wordsV ap.ixvmVkDigest] a keyResult b ∧
    Within s cs "Aggregation::aggr_load_preamble" [.field 1, d, .field 1] b
      (.tuple [headers, messages, pinned]) c ∧
    ∃ m1 m2 m3 m4 m5 m6 m7 m8 m9 n,
    Within s cs «Lists::length<ProofDeserialize::ShardHeader>» [headers] c n m1 ∧
    Within s cs "StarkVerifier::assert_shard_count_ok" [n] m1 (.field 1) m2 ∧
    Within s cs "FixedIxvmKey::assert_batch_bounds_fixed" [headers] m2 (.field 1) m3 ∧
    Within s cs "FixedIxvmKey::assert_row_budget_fixed" [headers] m3 (.field 1) m4 ∧
    Within s cs "UInt64::to_field" [lo] m4 (.field 0) m5 ∧
    Within s cs "UInt64::to_field" [hi] m5 n m6 ∧
    Within s cs "StarkVerifier::assert_closure_pairs" [messages, .field 0, .field 0] m6 (.field 1) m7 ∧
    Within s cs "FixedIxvmKey::assert_closure_widths_ok_fixed" [headers, messages] m7 (.field 1) m8 ∧
    Within s cs "FixedIxvmKey::assert_unsegmented_rom_shards_ok_fixed" [headers] m8 (.field 1) m9 ∧
    ∃ m10 m11 m12 m13 m14 m15 m16 m17 m18 z0 lch fch input acc claims claim digest,
    Within s cs "FixedIxvmKey::batch_challenges_fixed" [headers, messages, pinned] m9
      (.tuple [z0, lch, fch, input]) m10 ∧
    Within s cs "StarkVerifier::messages_acc" [residual, messages, lch, fch] m10 acc m11 ∧
    Within s cs "StarkVerifier::ext_is_zero" [acc] m11 (.field 1) m12 ∧
    Within s cs "StarkVerifier::batch_claims" [headers] m12 claims m13 ∧
    Within s cs "Aggregation::aggr_only_claim" [claims] m13 claim m14 ∧
    Within s cs «Lists::length<[Field; 8]>» [claim] m14 (.field 10) m15 ∧
    Within s cs "Aggregation::aggr_claim_field" [claim, .field 0] m15 (.field 1) m16 ∧
    Within s cs "Aggregation::aggr_claim_field" [claim, .field 1] m16 (natV ap.verifyIdx) m17 ∧
    Within s cs "Aggregation::aggr_claim_digest" [claim, .field 2] m17 digest m18 ∧
    Within s cs "Aggregation::aggr_assert_digest" [digest, od] m18 r t

theorem root {expected : Digest32Words} (ok : check s = true)
    (pin : FixedKeyDigest.check s expected = true) (vk : WordsCanon ap.ixvmVkDigest)
    (canon : WordsCanon ap.selfVkDigest) (idx : Canon ap.aggrIdx) (adOk : WordsCanon ad)
    (ob : ObsFn s.world "Aggregation::aggr_range_root"
      [wordsV ap.ixvmVkDigest, wordsV ap.selfVkDigest, natV ap.verifyIdx,
        natV ap.aggrIdx, wordsV ad, od] h r t cs)
    (args : FieldArgsBounded cs callBound) (sample : SampleBound 64 cs) :
    Root s ap ad expected od h r t cs := by
  unfold Root
  have checked := ok
  simp only [check, Bool.and_eq_true] at checked
  cases Paths.«Aggregation::aggr_range_root».obs
    (lookup_of_match checked.1.1.1.1.2) ob
  rename_i left key preamble len e2 a2 e3 a3 e4 a4 e5 a5 e6 a6 e7 a7 e8 a8 e9 a9
    e10 e11 e12 a12 e13 e14 e15 a15 e16 a16 e17 a17 e18 e19 trace
  rw [a2] at e2
  rw [a3] at e3
  rw [a4] at e4
  rw [a5] at e5
  rw [a6] at e6
  rw [a7] at e7
  rw [a8] at e8
  rw [a9] at e9
  rw [a12] at e12
  rw [a15] at e15
  rw [a16] at e16
  rw [a17] at e17
  refine ⟨FixedKeyDigest.eq_of_obs pin vk key, _, _, _, _, _, _, _, _, _, _, _, _, ?_,
    child ok canon idx adOk left (args.mono ?_) (sample.mono ?_),
    within key ?_, within preamble ?_, _, _, _, _, _, _, _, _, _, _,
    within len ?_, within e2 ?_, within e3 ?_, within e4 ?_, within e5 ?_,
    within e6 ?_, within e7 ?_, within e8 ?_, within e9 ?_,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    within e10 ?_, within e11 ?_, within e12 ?_, within e13 ?_, within e14 ?_,
    within e15 ?_, within e16 ?_, within e17 ?_, within e18 ?_, within e19 ?_⟩
  all_goals intro x hx; rw [trace]; simp only [List.mem_cons, List.mem_append, hx, true_or, or_true]

/-- info: 'Refine.Aggr.FixedRangeEntry.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms child

/-- info: 'Refine.Aggr.FixedRangeEntry.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms join

/-- info: 'Refine.Aggr.FixedRangeEntry.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf

/-- info: 'Refine.Aggr.FixedRangeEntry.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms root

end Refine.Aggr.FixedRangeEntry
