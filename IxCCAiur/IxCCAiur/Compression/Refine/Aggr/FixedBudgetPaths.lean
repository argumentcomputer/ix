import IxCCAiur.Compression.Refine.Aggr.FixedPolicy
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsRowBudget

/-! # Observations of the fixed verifier's integer row budget

Quote the three functions in the fixed template. Require their actual
lookups and both key-dependent literals in the observed world.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics MultiStark in
def Refine.Aggr.FixedBudget.zero (s : Source F) : Option (SourceValue F) :=
  constValue s.world 8 (.global "UInt64::ZERO" (some (.array .field 8)))

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let shard := "FixedIxvmKey::shard_budget_rows_fixed"
  let batch := "FixedIxvmKey::batch_budget_rows_fixed"
  let budget := "FixedIxvmKey::assert_row_budget_fixed"
  let all := [shard, batch, budget]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => all.contains f.name
  unless selected.length == all.length do throwError "missing fixed budget function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedBudget.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] }
    [] .anonymous
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  for name in all do
    let _ : Target MultiStark.F := extTarget [name]
    let run := ObsExt.run nt src (· == name)
    unless run.derived.size == 1 do throwError "missing budget paths {repr run.skipped}"
    let paths := (adapt (extText [name] run) [name]).replace
      "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedBudget."
    let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
      "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
    let paths := paths.replace "Refine.Aggr.FixedBudget.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
    if name == shard then
      elabText "fixed shard budget" paths
    else
      let [before, after] := paths.splitOn ".global_literal_inv Names."
        | throwError "expected one fixed budget literal"
      let paths := before ++ ".global_literal_inv literal\n" ++
        String.intercalate "\n" ((after.splitOn "\n").drop 1)
      let global := if name == batch then "CIRCUITS" else "MSG_LEN"
      let arg := if name == batch then "x_active" else "x_max_claim_len"
      let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
        "variable {s : Aiur.Generic.Source F} {constant : F}"
      let paths := paths.replace ("(Value.field 0), " ++ arg) ("(Value.field constant), " ++ arg)
      let paths := paths.replace ".Path (s := s)" ".Path (s := s) (constant := constant)"
      let paths := paths.replace ".obs (lookup :"
        (".obs (literal : s.world.constant \"FixedIxvmKey::" ++ global ++ "\" " ++
          "(Aiur.Generic.Ty.subst [] .field) = .ok (.literal constant)) (lookup :")
      let paths := if name == budget then
        (paths.replace ".global_value_inv Names.c9967138418156967384" ".global_value_inv zeroOk").replace
          ".obs (literal :" (".obs (zeroOk : Refine.Aggr.FixedBudget.zero s = some (.tuple " ++
            "[.field 0,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0])) (literal :")
        else paths
      elabText "fixed budget path" paths

namespace Refine.Aggr.FixedBudget

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer
open StarkWire CompressWrapPure Refine.StarkVerifier
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

def roots : List String :=
  ["UInt8::to_field", "StarkVerifier::pow2", "UInt64::from_field",
   "StarkVerifier::checked_add", "StarkVerifier::headers_claims_stats",
   "StarkVerifier::field_max", "Goldilocks::gl_to_bytes", "SystemDeserialize::u64_max",
   "StarkVerifier::checked_mul", "StarkVerifier::rows_budget_le", "StarkVerifier::budget_le"]

def shared (s : Source F) : Bool :=
  sharedCalls s MultiStarkSource.Aggregate.source (roots ++ reachable roots)

theorem transfer {s : Source F} {name : String} {args : List (SourceValue F)}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hs : shared s = true) (mem : name ∈ roots)
    (ob : ObsFn s.world name args h r t cs) : ObsFn W name args h r t cs :=
  obs_of_sharedCalls hs (List.mem_append_left _ mem) ob

def Counts (s : Source F) : Nat → SysCircuitList → Prop
  | _, .nil => True
  | i, .cons c rest =>
    (∀ {h t out v cs}, ObsFn s.world "FixedIxvmKey::key_circuit" [natV i] h out t cs →
      projectValue out 6 = .ok v → t = h ∧ v = natV (sysLookupListLen c.lookups)) ∧
    Counts s (i+1) rest

end Refine.Aggr.FixedBudget
