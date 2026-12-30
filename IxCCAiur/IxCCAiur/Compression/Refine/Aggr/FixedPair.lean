import IxCCAiur.Compression.Refine.Aggr.FixedDispatch
import IxCCAiur.Compression.Refine.Aggr.B2M16Refines

/-! # Child checks in the prepared 64-byte `B2M16` aggregation shapes -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["Aggregation::aggr_wrap", "Aggregation::aggr_pair", "Aggregation::aggr_pair_structural"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed aggregation shape function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedPair.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed aggregation shape paths"
  let paths := (adapt (extText names run) names).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedPair."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedPair.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  elabText "fixed aggregation shape paths" paths

namespace Refine.Aggr.FixedPair

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure MultiStarkSource.Transfer
open FixedDispatch (matchesFunction lookup_of_match)
open AggregatePure
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open Refine.Aggr.B2M16 (b2m16KeyDigest pack_hash_b2m16_spec parseCheckEnv64
  assertSameContextBase64 parse_check_env64_refines assert_same_context_base64_refines)
open private digest_proj from IxCCAiur.Compression.Refine.Aggr.FixedLoader
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def helpers : List String :=
  ["Aggregation::aggr_assert_digest", "Aggregation::aggr_load_preimage",
   "Aggregation::aggr_parse_check_env", "Aggregation::aggr_assert_same_context_base",
   "StarkIO::read_byte_stream", "B2M16::hash", "B2M16::pack_digest"]

def check (s : Source F) : Bool :=
  matchesFunction s "Aggregation::aggr_wrap" Code.Aggregation.aggr_wrap &&
  matchesFunction s "Aggregation::aggr_pair" Code.Aggregation.aggr_pair &&
  matchesFunction s "Aggregation::aggr_pair_structural" Code.Aggregation.aggr_pair_structural &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

variable {s : Source F} {kind lk rk dv da vi ai ad od r : SourceValue F}
  {h t : Heap F} {cs : List (Call F)}

private theorem move {name : String} {args : List (SourceValue F)}
    (ok : check s = true) (ob : ObsFn s.world name args h r t cs) (mem : name ∈ helpers) :
    ObsFn W name args h r t cs :=
  obs_of_sharedCalls (Bool.and_eq_true_iff.mp ok).2 (List.mem_append_left _ mem) ob

/-- The wrapper dispatches on slot zero and checks the returned claim
against its own output. The equality applies to every canonical child digest. -/
theorem wrap {out : Digest32Words} (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, wordsV out] h r t cs) :
    ∃ child m calls,
      ObsFn s.world "Aggregation::aggr_child_check_env_digest"
        [kind, .field 0, dv, da, vi, ai, ad] h child m calls ∧
      calls ⊆ cs ∧ ∀ d, child = wordsV d → WordsCanon d → WordsCanon out → d = out := by
  have code := ok
  simp only [check, Bool.and_eq_true] at code
  obtain ⟨child, m, calls, _, dispatch, compare, trace⟩ :=
    Paths.«Aggregation::aggr_wrap».obs (lookup_of_match code.1.1.1) ob
  refine ⟨child, m, calls, dispatch, fun x hx => by rw [trace]; simp [hx], ?_⟩
  rintro d rfl hd ho
  exact proj8_wordsV hd ho (digest_proj (move ok compare (by decide +kernel))).1

theorem preimage {d : SourceValue F}
    (ob : ObsFn W "Aggregation::aggr_load_preimage" [d] h r t cs)
    (bound : FieldArgsBounded cs callBound) :
    ∃ l : List UInt8, Stream t l r ∧ d = wordsV (b2m16KeyDigest l) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, read, hash, pack, eq, rfl, rfl, rfl⟩ :=
    MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_load_preimage».obs ob
  obtain ⟨_, l, len, stream⟩ := Refine.Outer.read_byte_stream_bounded read
    (bound.mono fun x hx => by simp [hx])
  obtain ⟨ext, digest⟩ := pack_hash_b2m16_spec (lt_of_le_of_lt len (by decide)) stream hash pack
  exact ⟨l, stream_mono ext stream, eq.symm.trans digest⟩

def context (l : List UInt8) := parseCheckEnv64 (WireBridge.ofBytes l)

/-- Each child digest is the `B2M16` packed digest of the bytes parsed at its position in
the pair. Their 64-byte context bases agree with each other and with the output. -/
def Pair (s : Source F) (lk rk dv da vi ai ad od : SourceValue F)
    (h : Heap F) (cs : List (Call F)) : Prop :=
  ∃ l r o : List UInt8, ∃ m n cl cr,
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [lk, .field 0, dv, da, vi, ai, ad] h (wordsV (b2m16KeyDigest l)) m cl ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [rk, .field 1, dv, da, vi, ai, ad] m (wordsV (b2m16KeyDigest r)) n cr ∧
    cl ⊆ cs ∧ cr ⊆ cs ∧ od = wordsV (b2m16KeyDigest o) ∧
    (context l).ok = 1 ∧ (context r).ok = 1 ∧ (context o).ok = 1 ∧
    assertSameContextBase64 (context l).ctx (context r).ctx = 1 ∧
    assertSameContextBase64 (context l).ctx (context o).ctx = 1

set_option hygiene false in
local macro "trace_part" : tactic => `(tactic| (
  intro x hx
  rw [trace]
  repeat first
    | exact hx
    | apply List.mem_cons_of_mem
    | exact List.mem_append_left _ hx
    | apply List.mem_append_right))

set_option hygiene false in
/-- Flat and structural pairs share the same child dispatches, preimage
reads and checks on the three parsed 64-byte claims. -/
local macro "pair_prefix" : tactic => `(tactic| (
  obtain ⟨leftBytes, leftStream, dL⟩ := preimage (move ok loadL (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨rightBytes, rightStream, dR⟩ := preimage (move ok loadR (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨_, outputBytes, len, outputStream⟩ := Refine.Outer.read_byte_stream_bounded
    (move ok readO (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨hashExt, dig⟩ := pack_hash_b2m16_spec (lt_of_le_of_lt len (by decide)) outputStream
    (move ok hash (by decide +kernel)) (move ok pack (by decide +kernel))
  obtain ⟨_, goodL, _, _, _, eqL, ctxL, _⟩ :=
    parse_check_env64_refines leftStream (move ok parseL (by decide +kernel))
  obtain ⟨_, goodR, _, _, _, eqR, ctxR, _⟩ :=
    parse_check_env64_refines rightStream (move ok parseR (by decide +kernel))
  obtain ⟨_, goodO, _, _, _, eqO, ctxO, _⟩ :=
    parse_check_env64_refines (stream_mono hashExt outputStream)
      (move ok parseO (by decide +kernel))
  rw [← (StarkVerifier.tuple3_inj eqL).1] at ctxL
  rw [← (StarkVerifier.tuple3_inj eqR).1] at ctxR
  rw [← (StarkVerifier.tuple3_inj eqO).1] at ctxO
  have lr := loadR.heap_extends.trans parseR.heap_extends
  have ro := (readO.heap_extends.trans hashExt).trans parseO.heap_extends
  obtain ⟨matchR, heap⟩ := assert_same_context_base64_refines
    (ctxL.mono (lr.trans ro)) (ctxR.mono ro) (move ok compareR (by decide +kernel))
  rw [heap] at compareO
  have matchO := (assert_same_context_base64_refines
    (ctxL.mono (lr.trans ro)) ctxO (move ok compareO (by decide +kernel))).1
  rw [dL] at dispatchL
  rw [dR] at dispatchR
  exact ⟨leftBytes, rightBytes, outputBytes, _, _, _, _, dispatchL, dispatchR, by trace_part,
    by trace_part, outEq.symm.trans dig, goodL, goodR, goodO, matchR, matchO⟩))

theorem pair (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) : Pair s lk rk dv da vi ai ad od h cs := by
  have code := ok
  simp only [check, Bool.and_eq_true] at code
  cases Paths.«Aggregation::aggr_pair».obs (lookup_of_match code.1.1.2) ob
  rename_i dispatchL dispatchR loadL parseL loadR parseR _ _ readO hash pack outEq
    parseO compareR compareO _ _ _ _ _ _ _ _ _ _ _ _ _ trace
  pair_prefix

theorem structural (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) : Pair s lk rk dv da vi ai ad od h cs := by
  have code := ok
  simp only [check, Bool.and_eq_true] at code
  cases Paths.«Aggregation::aggr_pair_structural».obs (lookup_of_match code.1.2) ob
  rename_i dispatchL dispatchR loadL parseL loadR parseR _ _ readO hash pack outEq
    parseO compareR compareO _ _ _ _ _ _ _ _ _ _ _ _ trace
  pair_prefix

/-- info: 'Refine.Aggr.FixedPair.wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wrap

/-- info: 'Refine.Aggr.FixedPair.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair

/-- info: 'Refine.Aggr.FixedPair.structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms structural

end Refine.Aggr.FixedPair
