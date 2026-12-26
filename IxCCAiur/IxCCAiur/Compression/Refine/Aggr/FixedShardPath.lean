import IxCCAiur.Compression.Refine.Aggr.FixedExecution
import IxCCAiur.Compression.Refine.StarkVerifier.VerifyShard

/-! # Observation of the fixed shard verifier

Each occurrence of a global in the template is tagged separately from
the source literals when deriving paths. The generated theorem then
takes proofs of the corresponding lookups in the populated program.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Refine.Aggr.FixedShardPath

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics StarkWire
open MultiStark (F)

def flag : OptCommit → F
  | .noCommit => 0
  | .someCommit _ => 1

private def literal (s : Source F) (name : String) (x : F) : Bool :=
  isLiteral (s.world.constant ("FixedIxvmKey::" ++ name) (Generic.Ty.subst [] .field)) x

def constants (s : Source F) (S : SysKey) : Bool :=
  literal s "PARAMS_0" S.params.logBlowup && literal s "PARAMS_1" S.params.capHeight &&
  literal s "PARAMS_2" S.params.logFinalPolyLen && literal s "PARAMS_3" S.params.maxLogArity &&
  literal s "PARAMS_4" S.params.numQueries && literal s "PARAMS_5" S.params.commitPowBits &&
  literal s "PARAMS_6" S.params.queryPowBits && literal s "CIRCUITS" (sysCircuitListLen S.circuits) &&
  literal s "HAS_COMMIT" (flag S.prepCommit)

end Refine.Aggr.FixedShardPath

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive MultiStark.FixedIxvmKey in
run_cmd do
  let name := "FixedIxvmKey::verify_shard_fixed"
  let params := ["logBlowup", "capHeight", "logFinalPolyLen", "maxLogArity",
    "numQueries", "commitPowBits", "queryPowBits"]
  let fields := params.map (fun p => "S.params." ++ p) ++ ["(StarkWire.sysCircuitListLen S.circuits)"]
  let tags := (List.range 7).map (fun i => ("PARAMS_" ++ toString i, 88001 + i)) ++ [("CIRCUITS", 88008)]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries (patchFixedIxvmModule [] tags aggregateSourceFixedTemplate))
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter (·.name == name)
  unless selected.length == 1 do throwError "missing fixed shard function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedShardPath.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] }
    [] .anonymous
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let _ : Target MultiStark.F := extTarget [name]
  let run := ObsExt.run nt src (· == name)
  unless run.derived.size == 1 do throwError "missing shard path"
  let mut paths := (adapt (extText [name] run) [name]).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedShardPath."
  paths := paths.replace "Refine.Aggr.FixedShardPath.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F} {S : StarkWire.SysKey}"
  for (i, field) in fields.zipIdx.map Prod.swap do
    let marker := "Value.field " ++ toString (88001 + i)
    unless paths.contains marker do throwError "missing fixed shard parameter {i}"
    paths := paths.replace marker ("Value.field " ++ field)
  let head :: tail := paths.splitOn ".global_literal_inv Names." | throwError "missing globals"
  let literals := ["hc", "p0", "p1", "p2", "p3", "p4", "p5", "p6", "nc", "nc"]
  unless tail.length == literals.length do throwError "unexpected shard globals"
  paths := head
  for (chunk, arg) in tail.zip literals do
    paths := paths ++ ".global_literal_inv (eq_of_isLiteral " ++ arg ++ ")\n" ++
      String.intercalate "\n" ((chunk.splitOn "\n").drop 1)
  paths := paths.replace ".obs (lookup :" ".obs (checked : constants s S = true) (lookup :"
  paths := paths.replace ".Path (s := s)" ".Path (s := s) (S := S)"
  paths := paths.replace "  have d0 := ObsFn.function_inv"
    "  simp only [constants, Bool.and_eq_true, and_assoc] at checked\n  obtain ⟨p0, p1, p2, p3, p4, p5, p6, nc, hc⟩ := checked\n  have d0 := ObsFn.function_inv"
  -- Only the commitment match reads a global inside a segment.
  paths := paths.replace "Seg_jakluetv v_" "Seg_jakluetv (s := s) v_"
  paths := paths.replace "Seg_bkcbjuvi (s := s)" "Seg_bkcbjuvi"
  paths := paths.replace "Seg_nuaxuiim (s := s)" "Seg_nuaxuiim (S := S)"
  paths := paths.replace "Seg_nuaxuiim v_" "Seg_nuaxuiim (S := S) v_"
  paths := paths.replace ".seg_nuaxuiim {" ".seg_nuaxuiim (hc : literal s \"HAS_COMMIT\" (flag S.prepCommit) = true) {"
  paths := paths.replace ".seg_nuaxuiim d" ".seg_nuaxuiim hc d"
  paths := paths.replace "| n0\n      (hv_ouourmbv" "| n0 (zero : Value.field (flag S.prepCommit) = (Value.field 0 : SourceValue F))\n      (hv_ouourmbv"
  paths := paths.replace "| other\n      (x__r :" "| other (nz : Value.field (flag S.prepCommit) ≠ (Value.field 0 : SourceValue F))\n      (x__r :"
  paths := paths.replace "clear hv1846" "skip"
  paths := paths.replace ".Seg_nuaxuiim.n0 hv" ".Seg_nuaxuiim.n0 hv1846 hv"
  paths := paths.replace ".Seg_nuaxuiim.other _" ".Seg_nuaxuiim.other hne1862 _"
  elabText "fixed shard paths" paths
