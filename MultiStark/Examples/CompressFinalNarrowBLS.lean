import MultiStark.CompressFinalNarrowBLS
import Lean.Data.Json

open Aiur MultiStark

private def naturals (rows : List (List String)) : IO (List (List Nat)) :=
  rows.mapM fun row => row.mapM fun value =>
    match value.toNat? with
    | some n => pure n
    | none => throw (IO.userError "invalid final configuration integer")

/-! Exports the BLS12-381 narrow-stage terminal relation:
`compress_final_narrow_bls_export CONFIGURATION_JSON KEY ARTIFACT [--accumulator]`.
`KEY` is the BLS12-381 narrow stage's packed key, embedded in the artifact; the
configuration (`ix-aiur-final-configuration-v1`, optional `"curve": "bls12-381"`)
carries the 192-byte anchors, their G2 coordinates, their prepared pairing
lines and the claim chunk headers. The default entry checks the pairing;
`--accumulator` exports the deferred-output entry instead. -/
def main (args : List String) : IO Unit := do
  let accumulatorOnly := args.contains "--accumulator"
  let [configurationPath, keyPath, out] := args.filter (· != "--accumulator")
    | throw (IO.userError "usage: compress_final_narrow_bls_export CONFIGURATION_JSON KEY ARTIFACT [--accumulator]")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile configurationPath))
  let format ← IO.ofExcept (json.getObjValAs? String "format")
  unless format == "ix-aiur-final-configuration-v1" do
    throw (IO.userError "unsupported final configuration format")
  if let some curve := (json.getObjValAs? String "curve").toOption then
    unless curve == "bls12-381" || curve == "bls12_381" do
      throw (IO.userError s!"expected bls12-381 final configuration, got {curve}")
  let configuration : Final.Configuration := {
    policyDigest := ← IO.ofExcept (json.getObjValAs? (List Nat) "policy_digest")
    anchors := ← IO.ofExcept (json.getObjValAs? (List Nat) "anchors")
    anchorCoordinates := ← naturals (← IO.ofExcept (json.getObjValAs? (List (List String)) "anchor_coordinates"))
    minStage := ← IO.ofExcept (json.getObjValAs? Nat "min_stage")
    maxStage := ← IO.ofExcept (json.getObjValAs? Nat "max_stage") }
  let lines ← naturals (← IO.ofExcept (json.getObjValAs? (List (List String)) "lines"))
  let headers ← (← naturals (← IO.ofExcept (json.getObjValAs? (List (List String)) "claim_headers"))).mapM
    fun | [tag, key, values] => pure ({ tag, key, values } : FinalNarrow.Header)
        | _ => throw (IO.userError "claim headers are [tag, key, values]")
  let bytes ← FinalNarrowBLS.compilePackage configuration lines headers (← IO.FS.readBinFile keyPath) accumulatorOnly
  Artifact.write out bytes
  IO.println s!"Aiur BLS12-381 narrow final package: {bytes.size} bytes"
