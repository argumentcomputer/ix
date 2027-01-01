import Ix.Cert.MultiStarkSource.Elab
import Aiur.Generic.Derive.Elab
import Aiur.Generic.Derive.ObsExt
import Aiur.Generic.Refinement.Obs
import Aiur.Generic.Refinement.ExprPath
import Aiur.Generic.ProgramLawfulBEq
import MultiStark.FixedIxvmKeyV7

/-! # Source checks for the v7 child decoder

The path proofs use functions read from the shipped compact aggregation program.
The executable check compares the selected declarations against each actual source
by lookup. The source semantics always run in that actual world, including all its
other functions, tables, and hints.
-/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic
open MultiStark (F)

def selected : List String := [
  "Lists::length", "Lists::lookup", "Lists::drop", "UInt8::to_field", "Goldilocks::gl_val",
  "AggregationV7::aggr_pack_le4", "AggregationV7::aggr_claim_field",
  "AggregationV7::aggr_claim_limb", "AggregationV7::aggr_claim_digest",
  "AggregationV7::aggr_assert_digest", "AggregationV7::aggr_checked_child_digest",
  "AggregationV7::aggr_wrap", "AggregationV7::aggr_only_claim",
  "AggregationV7::aggr_verify_child_v7"]

def dispatch := "AggregationV7::aggr_child_check_env_digest"
def fixedNames := [dispatch, "AggregationV7::aggr_verify_child_fixed"]

/-- Same preparation and lookup tables as the fixed-key exporter, before it inserts key data. -/
def fixedTemplate : Modules.Program F :=
  _root_.MultiStark.V7.stripUnusedU8Tables
    (_root_.MultiStark.withAggregateV7Libraries
      _root_.MultiStark.FixedIxvmKey.aggregateV7SourceFixedTemplate)

end Ix.Cert.Aggr.V7Child

open Ix.Cert.Aggr.V7Child in
run_cmd do
  let dyn ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    MultiStark.V7.aggregateV7CompactProgram [MultiStark.aggregateV7Entry])
  let fixed ← Lean.ofExcept (Aiur.Modules.prepareWithKey (·.val)
    fixedTemplate [MultiStark.aggregateV7Entry])
  let src := dyn.environment.source.program
  let fsrc := fixed.environment.source.program
  let fs := src.functions.filter (fun f => selected.contains f.name)
  unless fs.length == selected.length && fs.all (fun f => fsrc.findFunction? f.name == some f) do
    throwError "the v7 decoder functions must agree in both preparations"
  let generic := src.functions.filter (fun f => f.name == dispatch)
  let overridden := fsrc.functions.filter (fun f => fixedNames.contains f.name)
  unless generic.length == 1 && overridden.length == fixedNames.length do
    throwError "missing generic or fixed v7 child dispatcher"
  MultiStarkSource.Elab.emitPrepared `Ix.Cert.Aggr.V7Child.Decls {functions := fs} [] .anonymous
  MultiStarkSource.Elab.emitPrepared `Ix.Cert.Aggr.V7Child.Dynamic {functions := generic} [] .anonymous
  MultiStarkSource.Elab.emitPrepared `Ix.Cert.Aggr.V7Child.Fixed {functions := overridden} [] .anonymous
