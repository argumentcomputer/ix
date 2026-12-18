import Cli
import Lean
import Ix.Cli.CompressCmd
import Ix.Cli.Options

/-!
# Compression stages in one process

`ix compress run-stages` runs the legacy pairing compression stages of a manifest
(`ix-aiur-stages-v1`, see `docs/legacy-pairing.md` and
`docs/archive/aiur-compression-architecture.md` §8): every
stage proves in this process, through `rs_stages_*`. The Lean exporters the
stages need (`wide_export`, `tiling_export2`) run here as well: a task polls
the stages for export requests and runs the exporter of each in its own dedicated task,
writing into the cache entry the request names. Rust never calls Lean.
-/

namespace Ix.Cli.AiurStages

private def exporterSpec : String → Option (String × String)
  | "wide" => some ("MultiStark/.lake/build/bin/wide_export", "multiStark/wide_export")
  | "tiling2" => some ("MultiStark/.lake/build/bin/tiling_export2", "multiStark/tiling_export2")
  | _ => none

private def ensureExporter (root : System.FilePath) (kind : String) : IO System.FilePath := do
  let some (relPath, buildTarget) := exporterSpec kind
    | throw (IO.userError s!"unknown exporter {kind}")
  let binary := root / relPath
  unless ← binary.pathExists do
    Ix.Cli.FormalAiur.command "lake" #["-q", "build", buildTarget] root
  return binary

/-- The exporters' identities for the export cache: the BLAKE3 digests of the
standalone exporter binaries (`multiStark/wide_export`, `multiStark/tiling_export2`). -/
def exporterTrace (root : System.FilePath) : IO (List (String × String)) := do
  let mut out : List (String × String) := []
  for kind in ["wide", "tiling2"] do
    let bin ← ensureExporter root kind
    let bytes ← IO.FS.readBinFile bin
    out := out ++ [(kind, toString (Address.blake3 bytes))]
  return out

private opaque StagesNonempty : NonemptyType
/-- A Rust-owned compression run: the pinned manifest, the root and the
export cache. -/
def Stages : Type := StagesNonempty.type
instance : Nonempty Stages := StagesNonempty.property

/-- Validates the manifest BLAKE3 pin, format, curve, and stage graph before
any output directory is created or modified. Returns the manifest's curve
(`"bn254"` or `"bls12-381"`). -/
@[extern "rs_stages_check_manifest"]
opaque Stages.checkManifest (manifest pin : @& String) : IO String

/-- The manifest at `manifest` checked against `pin` (BLAKE3), with
`options` a JSON object: `root_dir`, `out`, optional `memory_gb`,
`gpu_lock`, `cache`, `exporter_id`, `exporter_trace`. -/
@[extern "rs_stages_open"]
opaque Stages.open (manifest pin options : @& String) : IO Stages

/-- The next export request (`id\tkind\tdir`), blocking; empty once the
run has ended. -/
@[extern "rs_stages_next_export"]
opaque Stages.nextExport (stages : @& Stages) : IO String

/-- Answers request `id`; an empty `error` is success. -/
@[extern "rs_stages_complete_export"]
opaque Stages.completeExport (stages : @& Stages) (id : UInt64) (error : @& String) : IO Unit

/-- Proves every stage; returns the run summary (JSON). -/
@[extern "rs_stages_run"]
opaque Stages.run (stages : @& Stages) : IO String

/-- Runs the standalone exporter `kind` (`multiStark/wide_export` or
`multiStark/tiling_export2`) on `dir/input.json`, writing `layout.json`,
`fixed.bin` (and `tables.bin`) beside it, with its diagnostics in
`dir/export.log`. -/
def runExport (root : System.FilePath) (kind : String) (dir : System.FilePath) : IO Unit := do
  let file (name : String) := (dir / name).toString
  let binary ← ensureExporter root kind
  let exportArgs := match kind with
    | "wide" => #[file "input.json", file "layout.json", file "fixed.bin"]
    | "tiling2" => #[file "input.json", file "layout.json", file "fixed.bin", file "tables.bin"]
    | other => #[other]
  let out ← IO.Process.output {
    cmd := "lake"
    args := #["env", binary.toString] ++ exportArgs
    cwd := root
    env := #[("LD_LIBRARY_PATH", none)]
  }
  IO.FS.writeFile (dir / "export.log") out.stderr
  unless out.exitCode == 0 do
    throw (IO.userError s!"{kind} export failed ({out.exitCode}); see {dir / "export.log"}")

/-- Serves export requests until the run ends. -/
partial def serve (root : System.FilePath) (stages : Stages) : IO Unit := do
  let request ← stages.nextExport
  if request.isEmpty then return
  let [id, kind, dir] := request.splitOn "\t"
    | throw (IO.userError s!"malformed export request {request}")
  let id := id.toNat!.toUInt64
  let _ ← IO.asTask (prio := .dedicated) do
    try
      runExport root kind dir
      stages.completeExport id ""
    catch e =>
      stages.completeExport id (toString e)
  serve root stages

/-- Notice printed to stderr before running Aiur compression stages: there is no
bundled release L3 verifying key yet, so verification requires an independently
pinned `ix-l3-verifier-v1` bundle or deployed `IxL3PlonkVerifier.sol`. -/
def l3VerificationNotice : String :=
  "Manifests ending in terminal PLONK can produce an IXL3BN1/IXL3BL1 proof. \
  For independent verification use `ix verify --l3-verifier <bundle> \
  --l3-verifier-blake3 <trusted pin>`. This release requires an external L3 verifier bundle."

/-- Run the single-process Aiur compression stages on an unpacked `rootDir`
(`root-vk.bin`, `root-claims.bin`, `root-proof.bin`) and return the JSON summary. -/
def runStages (manifest pin rootDir out : String)
    (memoryGb? : Option Nat := none) (cache? : Option String := none)
    (gpuLock : Bool := true) : IO String := do
  IO.eprintln l3VerificationNotice
  let mut options : List (String × Lean.Json) :=
    [("root_dir", .str rootDir), ("out", .str out), ("gpu_lock", .bool gpuLock)]
  if let some gb := memoryGb? then
    options := options ++ [("memory_gb", .num gb)]
  if let some cache := cache? then
    options := options ++ [("cache", .str cache)]
  let root ← Ix.Cli.FormalAiur.repoRoot
  let trace ← exporterTrace root
  if trace.all (!·.2.isEmpty) then
    options := options ++
      [("exporter_trace", Lean.Json.mkObj (trace.map fun (k, h) => (k, .str h)))]
  let stages ← Stages.open manifest pin (Lean.Json.mkObj options).compress
  let server ← IO.asTask (prio := .dedicated) (serve root stages)
  let result ← stages.run.toBaseIO
  match ← IO.wait server with
  | .error e => IO.eprintln s!"compress run-stages: export server: {e}"
  | .ok () => pure ()
  match result with
  | .ok summary => return summary
  | .error e => throw e

/-- `ix compress` publishes the terminal proof, so its manifest must end in a
PLONK stage; partial manifests belong to `ix compress run-stages`. -/
private def requireTerminalStage (manifestPath : String) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile manifestPath))
  let stages ← IO.ofExcept (json.getObjValAs? (Array Lean.Json) "stages")
  let lastKind := stages.back?.bind fun stage => (stage.getObjValAs? String "kind").toOption
  unless lastKind == some "plonk" do
    throw (IO.userError "compression requires a final plonk stage; use ix compress run-stages for a partial manifest")

def runCmd (p : Cli.Parsed) : IO UInt32 := do
  try
    let flag (name : String) : IO String := do
      let some f := p.flag? name | throw (IO.userError s!"--{name} is required")
      return f.as! String
    let manifest ← flag "stages"
    let pin ← flag "stages-digest"
    let summary ← runStages manifest pin (← flag "root-dir") (← flag "out")
      ((p.flag? "memory-gb").map (·.as! Nat))
      ((p.flag? "cache").map (·.as! String))
      (!(p.hasFlag "no-gpu-lock"))
    IO.println summary
    return 0
  catch e =>
    IO.eprintln s!"legacy run-stages: {e}"
    return 1

/-- Compress a stored or file-backed aggregate `Ixon.Proof` using the single-process
Aiur compression stages manifest (`--aiur-stages` / `--aiur-stages-digest`), validating
the manifest BLAKE3 pin and running full `ClaimPolicy.admit` kernel admission before
writing the raw inputs to `<out>/aiur-root/` and proving. -/
def runOnProof (p : Cli.Parsed) : IO UInt32 := do
  IO.eprintln Ix.Cli.AiurCompression.legacyPairingNotice
  let (manifest, pin) ←
    try
      Ix.Cli.FormalAiur.rejectIxvmACompiledConflict p
      if Ix.Cli.FormalAiur.compiledIxvmSelected p then
        throw (IO.userError "legacy pairing flag --aiur-stages cannot be combined with the default \
          compiled IxVM (IxVM-C) backend; pass `--backend ixvm-a`")
      let req (name : String) : IO String := do
        let some f := p.flag? name | throw (IO.userError s!"--aiur-stages requires --{name}")
        return f.as! String
      let manifest ← req "aiur-stages"
      let pin ← req "aiur-stages-digest"
      if p.hasFlag "dev-srs" then
        throw (IO.userError "--dev-srs cannot be combined with --aiur-stages")
      if Ix.Cli.AiurCompression.selected p then
        throw (IO.userError "--aiur-stages cannot be combined with --aiur-gl or --aiur-chain")
      pure (manifest, pin)
    catch e =>
      IO.eprintln s!"legacy compress: {e}"
      return Ix.Cli.Options.exitUsage
  try
    let curve ← Stages.checkManifest manifest pin
    requireTerminalStage manifest
    if p.hasFlag "curve" || p.hasFlag "bn254" || p.hasFlag "bls12-381" then
      let requested ← IO.ofExcept (Ix.Cli.CompressCmd.resolveCurve p)
      if requested != curve then
        throw (IO.userError s!"requested curve {requested} differs from --aiur-stages manifest curve {curve}")
    let input := p.positionalArg! "proof" |>.as! String
    let (addr, wrapper) ← Ix.Cli.Compression.readProofInput input
    Ix.Cli.CompressCmd.checkInput wrapper false
    unless Ix.Cli.FormalCompress.isFormalRoot wrapper.proof do
      throw (IO.userError "compression requires a formal aggregate root (IXAGGR2); legacy Aiur roots are retired")
    let fixedAggr ← Ix.Cli.FormalAiur.fixedIxvmVkEnabled p
    let statementText ← Ix.Cli.ClaimPolicy.admit p wrapper.claim
      (route := .aggregate (fixedIxvmVk := fixedAggr))
    IO.eprintln s!"Compressing a proof of claim {Address.blake3 (Ix.Claim.ser wrapper.claim)} with Aiur stages ({curve}):\n{statementText}"
    let ctx ← Ix.Cli.FormalAggregate.context p
    let statement := Ix.Cli.FormalAggregate.statementBytes ctx.toKeys wrapper.claim
    let vk ← match (p.flag? "root-vk").map (·.as! String) with
      | some path => IO.FS.readBinFile path
      | none => pure ctx.aggr.key
    let raw ← Ix.Cli.FormalAggregate.rawProof .aggr wrapper.proof
    Ix.Cli.Compression.checkClaim (Ix.Claim.ser wrapper.claim) statement
    let out ← Ix.Cli.CompressCmd.outputDirectory
      { stark := none, out := (p.flag? "out").map (·.as! String) } addr
    if p.hasFlag "fresh" then
      Ix.Cli.AiurCompression.resetOutput out
    let rootDir : System.FilePath := System.FilePath.mk out / "aiur-root"
    IO.FS.createDirAll rootDir
    IO.FS.writeBinFile (rootDir / "root-vk.bin") vk
    IO.FS.writeBinFile (rootDir / "root-claims.bin") statement
    IO.FS.writeBinFile (rootDir / "root-proof.bin") raw
    Ix.Cli.Compression.releaseGpuMemory
    let summary ← runStages manifest pin rootDir.toString out
      ((p.flag? "memory-gb").map (·.as! Nat))
      ((p.flag? "cache").map (·.as! String))
      (!(p.hasFlag "no-gpu-lock"))
    let (l3, l3ProofBytes) ← Ix.Cli.CompressCmd.readStageEnvelope summary out curve
    let compressed : Ixon.Proof := { claim := wrapper.claim, proof := l3ProofBytes }
    let serialized := Ixon.Proof.ser compressed
    let artifactPath := System.FilePath.mk out / "proof.ixon-proof"
    IO.FS.writeBinFile artifactPath serialized
    let proofAddr ← StoreIO.toIO (Store.write serialized)
    IO.eprintln s!"Wrote verifiable L3 Ixon.Proof to {artifactPath} (store address {proofAddr})."
    if let (.ok bPath, .ok bPin) :=
        (l3.getObjValAs? String "verifier_bundle_path",
         l3.getObjValAs? String "verifier_bundle_blake3") then
      IO.eprintln s!"Verifier bundle from this run: {bPath} (BLAKE3 {bPin})."
    IO.eprintln Ix.Cli.AiurCompression.legacyPairingNotice
    IO.println (toString proofAddr)
    return 0
  catch e =>
    IO.eprintln s!"legacy compress: {e}"
    return 1

def runStagesCmd : Cli.Cmd :=
  Ix.Cli.Options.withFlags `[Cli|
    "run-stages" VIA runCmd;
    "Legacy pairing endpoint (BN254 or BLS12-381, not supported in production): run the compression stages of a manifest (ix-aiur-stages-v1) on a raw root in this process, emitting an L3 proof envelope (IXL3BN1/IXL3BL1) and verifier bundle (ix-l3-verifier-v1)."
    FLAGS:
      "stages" : String; "Stages manifest (ix-aiur-stages-v1)."
      "stages-digest" : String; "Independent BLAKE3 digest pin for the exact manifest bytes."
      "root-dir" : String; "Directory with root-vk.bin, root-claims.bin and root-proof.bin."
      "memory-gb" : Nat; "Memory budget in GiB (default: manifest's memory_gb)."
      "cache" : String; "Export cache directory (default: manifest's cache)."
      "no-gpu-lock"; "Allow stages to use the GPU concurrently."
  ] #[Ix.Cli.Options.outFlag "Run directory: stage outputs and reports, checks.json, stages.json."]

private def runLegacyCompressOrStages (p : Cli.Parsed) : IO UInt32 :=
  if p.hasFlag "aiur-stages" || p.hasFlag "aiur-stages-digest" then
    runOnProof p
  else
    Ix.Cli.CompressCmd.runLegacyCompressCmd p

/-- `ix legacy compress` with `--aiur-stages` support attached. -/
def legacyCompressCmd : Cli.Cmd :=
  let c := Ix.Cli.CompressCmd.legacyCompressBaseCmd
  .init c.meta runLegacyCompressOrStages c.subCmds c.extension?

end Ix.Cli.AiurStages
