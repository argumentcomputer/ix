import Ix.Address.Pure
import IxCC.Src.AutoHints
import Lean.Data.Json

/-! Build one certified compression package and generate its native Rust executor.
From the repository root, run
`lake -d IxCCAiur env lean --run Scripts/BuildCompiledHop.lean wrap OUT` or
`… fixed OUT PREDECESSOR.vk`. Use `final` for the terminal fixed hop's Rust slot.
Use `IX_COMPILE`, `IXCC_AIUR`, and `IX_PROVER` for private build snapshots.
The current compression source oleans must be on `LEAN_PATH`.
Pass `--blake3-g-call` after the positional arguments to keep the verified Blake3
round function as a separate circuit in the generated package. Use `--split-word-bytes`
to encode the low eight bytes of arbitrary naturals through two bounded 32-bit halves.

`compile-args.json` contains the exact compiler argument array relative to the output directory,
including the checked equations and address-keyed schedule. With the concrete tiling input,
verifying key, and padded fixed trace, `Scripts/CheckCompiledHop.lean` replays those arguments
at pin time. The output directory is published after compiler certification, pin checks and
Rust code generation. -/

open System Lean

namespace BuildCompiledHop

inductive Mode where
  | wrap
  | fixed (vk : FilePath) (terminal : Bool)

def Mode.entry : Mode → String
  | .wrap => "CompressWrap::verify_root"
  | .fixed .. => "FixedHop::verify_root"

def Mode.root : Mode → String
  | .wrap => "VerifierEntries.verifyCompressWrap"
  | .fixed .. => "VerifierEntries.verifyFixedHop"

def Mode.kernel : Mode → String × String
  | .wrap => ("hop1", "Hop1")
  | .fixed _ false => ("fixed_hop2", "FixedHop2")
  | .fixed _ true => ("fixed_hop_final", "FixedHopFinal")

private def absolute (base p : FilePath) : FilePath := if p.isAbsolute then p else base / p

private def executable (repo : FilePath) (var : String) (fallback : FilePath) : IO String := do
  let p := absolute repo (FilePath.mk ((← IO.getEnv var).getD fallback.toString))
  unless ← p.pathExists do throw <| IO.userError s!"missing {p}; build the tool or set {var}"
  return p.toString

private def run (dir : FilePath) (cmd : String) (args : Array String) : IO Unit := do
  let child ← IO.Process.spawn { cmd, args, cwd := dir, stdout := .inherit, stderr := .inherit }
  let rc ← child.wait
  unless rc == 0 do throw <| IO.userError s!"{cmd} exited with status {rc}"

private def equations : List (String × String) :=
  [("StarkWire.sysNodeHasS2", "VerifierNodeShapes.sysNodeHasS2_eq_stage2Flag"),
   ("CompressWrapPure.buildAffs", "VerifierNodeShapes.buildAffs_eq_step"),
   ("CompressWrapPure.sysNodeLookup", "CompressionFastLookup.sysNodeLookup_eq_trie"),
   ("StarkWire.vkGet", "CompressionFastLookup.vkGet_eq_trie"),
   ("CompressWrapPure.extGlListLookup", "CompressionFastLookup.extGlListLookup_eq_trie"),
   ("StarkWire.blake3HashBytesWithCv", "CompressionFastLookup.blake3HashBytesWithCv_eq_blocksL"),
   ("StarkWire.v6MerkleLeafHashChecked", "CompressionFastLookup.v6MerkleLeafHashChecked_eq_words"),
   ("StarkWire.takeBlock64", "StarkWire.takeBlock64_eq_takeBlock64'"),
   ("StarkWire.takeU32Word", "StarkWire.takeU32Word_eq_takeU32Word'"),
   ("StarkWire.glSub", "CompressionGoldilocksEquations.glSub_eq_add_mul"),
   ("StarkWire.glNeg", "CompressionGoldilocksEquations.glNeg_eq_mul"),
   ("StarkWire.glIsZero", "CompressionGoldilocksEquations.glIsZero_eq_add"),
   ("StarkWire.glEq", "CompressionGoldilocksEquations.glEq_eq_add"),
   ("StarkWire.glInv", "CompressionGoldilocksEquations.glInv_eq_fermat"),
   ("StarkWire.u32OfNatMod", "StarkWire.u32OfNatMod_eq"),
   ("StarkWire.u32OfBytes", "CompressionGoldilocksEquations.u32OfBytes_eq_fast")]

private def privateHelpers : List String :=
  ["VerifierNodeShapes.stage2Inputs", "VerifierNodeShapes.stage2Flag",
   "VerifierNodeShapes.buildAffsNeg", "VerifierNodeShapes.buildAffsAdd",
   "VerifierNodeShapes.buildAffsSub", "VerifierNodeShapes.buildAffsMulLeft",
   "VerifierNodeShapes.buildAffsMulRight", "VerifierNodeShapes.buildAffsMul",
   "VerifierNodeShapes.buildAffsNode", "VerifierNodeShapes.buildAffsStep"]

private def prepareSidecars (work : FilePath) (selected : List (String × String)) : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (work / "source-equations.json")))
  let original ← IO.ofExcept (j.getObjValAs? (Array Json) "equations")
  let kept := original.filter fun row =>
    !(row.getObjValAs? String "definition").toOption.any
      (fun name => selected.any (·.1 == name))
  let overrides := selected.toArray.map fun (subject, theoremName) =>
    Json.mkObj [("definition", toJson subject), ("equation", toJson theoremName)]
  IO.FS.writeFile (work / "equations.json")
    ((j.setObjVal! "equations" (.arr (overrides ++ kept))).pretty ++ "\n")
  let bytes ← IO.FS.readBinFile (work / "closure.ixe")
  let env ← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv bytes bytes.size bytes.size bytes.size)
  let named ← IO.ofExcept (IxCC.Src.AutoHints.extractNamedMap env)
  let schedule ← IO.ofExcept (Json.parse (← IO.FS.readFile (work / "source-schedule.json")))
  let table ← IO.ofExcept (schedule.getObjVal? "byAddress")
  let mut rows := []
  let mut seen : Std.HashSet String := {}
  for name in privateHelpers do
    let some addr := named[name]?
      | throw <| IO.userError s!"missing circuit helper {name} in the closure"
    let key := addr.toHex
    let row ← IO.ofExcept (table.getObjVal? key)
    unless (row.getObjValAs? String "inline").toOption == some "never" do
      throw <| IO.userError s!"expected circuit_noinline for {name}"
    rows := (key, Json.mkObj [("inline", toJson "never")]) :: rows
    seen := seen.insert key
  for (fnName, intrName) in [
      ("StarkWire.blake3Compress", "blake3.compress"),
      ("StarkWire.glMul", "field.mul"),
      ("StarkWire.glAdd", "field.add")] do
    let some addr := named[fnName]?
      | throw <| IO.userError s!"missing {fnName} in the closure"
    let key := addr.toHex
    let binding ← IO.ofExcept (table.getObjVal? key)
    unless (binding.getObjValAs? String "intrinsic").toOption == some intrName do
      throw <| IO.userError s!"missing {intrName} annotation on {fnName}"
    rows := (key, Json.mkObj [("intrinsic", toJson intrName),
      ("inline", toJson "never")]) :: rows
    seen := seen.insert key
  if let .obj kvs := table then
    for (key, row) in kvs.toList do
      if !seen.contains key && (row.getObjValAs? String "inline").toOption == some "never" then
        rows := (key, Json.mkObj [("inline", toJson "never")]) :: rows
        seen := seen.insert key
  let selected := Json.mkObj [("format", toJson "ixcc/circuit-schedule/1"),
    ("byFun", Json.mkObj []), ("byAddress", Json.mkObj rows)]
  IO.FS.writeFile (work / "schedule.json") (selected.pretty ++ "\n")
  let allowlist := Json.mkObj [("format", toJson "ixcc-aiur-certified-bindings/1"),
    ("bindings", Json.arr #[])]
  IO.FS.writeFile (work / "allowlist.json") (allowlist.pretty ++ "\n")

private def checkPin (work : FilePath) (mode : Mode) : IO Unit := do
  let pin ← IO.ofExcept (Json.parse (← IO.FS.readFile (work / "hop.ixa.pin.json")))
  for flag in ["certified_build", "certified_artifact", "recursive_entry", "checked_enables"] do
    unless (pin.getObjValAs? Bool flag).toOption == some true do
      throw <| IO.userError s!"hop pin requires {flag}=true"
  unless (pin.getObjValAs? String "format").toOption == some "ixcc-aiur-pin/1" &&
      (pin.getObjValAs? String "entry").toOption == some mode.entry &&
      (pin.getObjValAs? (List String) "roots").toOption == some [mode.root] do
    throw <| IO.userError "hop pin has the wrong format, entry or source root"
  let digest := toString (Address.blake3Pure (← IO.FS.readBinFile (work / "hop.ixa")))
  unless (pin.getObjValAs? String "package_blake3").toOption == some digest do
    throw <| IO.userError "package digest differs from the compiler pin"

def build (mode : Mode) (output : FilePath) (blake3GCall splitWordBytes autoGroupGpu : Bool) : IO Unit := do
  let repo ← IO.currentDir
  let out := absolute repo output
  if ← out.pathExists then throw <| IO.userError s!"output already exists: {out}"
  let parent := out.parent.getD repo
  IO.FS.createDirAll parent
  let work := parent / s!".ix-hop-{← IO.Process.getPID}-{← IO.monoNanosNow}"
  IO.FS.createDir work
  try
    let ix ← executable repo "IX_COMPILE" ".lake/build/bin/ix-compile"
    let cc ← executable repo "IXCC_AIUR" "IxCCAiur/.lake/build/bin/ixcc-aiur"
    let prover ← executable repo "IX_PROVER" "target/release/ix-prover"
    let source ← match mode with
      | .wrap => IO.FS.readFile (repo / "IxCCAiur/IxCCAiur/Compression/CompressWrapEntry.lean")
      | .fixed vk _ => do
        let lean := (← IO.getEnv "LEAN").getD "lean"
        let r ← IO.Process.output {
          cmd := lean
          args := #["--run", (repo / "Scripts/EmitFixedHop.lean").toString, (absolute repo vk).toString] }
        unless r.exitCode == 0 do throw <| IO.userError r.stderr
        pure r.stdout
    let byteImport := if splitWordBytes then "import IxCCAiur.Compression.ByteEncoding\n" else ""
    let selected := if splitWordBytes then
      ("StarkWire.u64BytesOfNat", "CompressionByteEncoding.u64BytesOfNat_eq_splitBytes") :: equations
      else equations
    IO.FS.writeFile (work / "Hop.lean")
      (byteImport ++ "import IxCCAiur.Compression.FastLookup\nimport IxCCAiur.Compression.StarkWireWords\nimport IxCCAiur.Compression.GoldilocksEquations\nimport IxCCAiur.Compression.VerifierNodeShapes\n" ++ source)
    let extraDefs := (if splitWordBytes then ["CompressionByteEncoding.splitBytes"] else []) ++
      ["CompressionGoldilocksEquations.u32OfBytesFast"]
    let seeds := String.intercalate "," (mode.root :: extraDefs ++ selected.map Prod.snd)
    run work ix #["--no-build", "Hop.lean", "--consts", seeds, "--equations", "--word-equations",
      "--out", "closure.ixe", "--equations-out", "source-equations.json", "--circuit-schedule-out",
      "source-schedule.json"]
    prepareSidecars work selected
    let args := #["closure.ixe", "--equations", "equations.json", "--root", mode.root,
      "--certified-build", "--recursive-entry", "--no-params-entry", "--certified-word-prims",
      "--link-blake3", "--fuel-erase-min", "36028797018963968", "--entry-name", mode.entry,
      "--goldilocks-limb-fast", "--goldilocks-limb-add",
      "--no-inline-fuse", "--no-embedded-meta", "--schedule", "schedule.json",
      "--certified-bindings-allowlist", "allowlist.json",
      "--check-enables", "--stats", "-o", "hop.ixa"] ++
      (if blake3GCall then #["--blake3-g-call"] else #[]) ++
      (if autoGroupGpu then #["--auto-group", "--auto-group-policy", "gpu", "--auto-group-max-members", "64"] else #[])
    IO.FS.writeFile (work / "compile-args.json") ((toJson args).pretty ++ "\n")
    run work cc args
    checkPin work mode
    let (slot, kernel) := mode.kernel
    let gen ← IO.Process.output {
      cmd := prover
      cwd := work
      args := #["codegen", "hop.ixa", slot, kernel, "generated"] }
    unless gen.exitCode == 0 do throw <| IO.userError s!"Rust code generation failed: {gen.stderr}"
    let report ← IO.ofExcept (Json.parse gen.stdout)
    unless (report.getObjValAs? String "name").toOption == some slot &&
        (report.getObjValAs? String "executor").toOption == some kernel do
      throw <| IO.userError "generated executor does not match the hop slot"
    let fingerprint ← IO.ofExcept (report.getObjValAs? String "fingerprint")
    unless fingerprint.length == 64 && fingerprint.toList.all Char.isHexDigit do
      throw <| IO.userError "invalid generated executor fingerprint"
    unless ← (work / "generated/native" / s!"{slot}.rs").pathExists do
      throw <| IO.userError s!"missing generated {kernel} executor"
    IO.FS.writeFile (work / "codegen.json") (report.pretty ++ "\n")
    IO.FS.rename work out
    IO.println s!"{mode.entry} package, pin and {kernel} executor {fingerprint}: {out}"
  catch e =>
    throw <| IO.userError s!"{e}\nBuild inputs and partial outputs: {work}"

end BuildCompiledHop

def main (args : List String) : IO UInt32 := do
  let positional := args.takeWhile (!·.startsWith "--")
  let options := args.drop positional.length
  unless options.all (fun flag => ["--blake3-g-call", "--split-word-bytes", "--auto-group-gpu"].contains flag) do
    IO.eprintln "unknown compiled-hop option"
    return 2
  let task : Option (BuildCompiledHop.Mode × FilePath) := match positional with
    | ["wrap", out] => some (.wrap, out)
    | ["fixed", out, vk] => some (.fixed vk false, out)
    | ["final", out, vk] => some (.fixed vk true, out)
    | _ => none
  let some (mode, out) := task
    | IO.eprintln "usage: BuildCompiledHop (wrap OUT | (fixed|final) OUT PREDECESSOR.vk) [--blake3-g-call] [--split-word-bytes] [--auto-group-gpu]"; return 2
  BuildCompiledHop.build mode out (options.contains "--blake3-g-call") (options.contains "--split-word-bytes") (options.contains "--auto-group-gpu")
  return 0
