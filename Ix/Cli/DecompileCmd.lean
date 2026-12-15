module
public import Cli
public import Ix.Common
public import Ix.DecompileDriver
public import Ix.TracingTexray
public import Ix.Benchmark.Results
public import Ix.Cli.Options
public import Lean.Data.Json

/-! # `ix dev decompile <path.ixe>`: Decompile Benchmark & Smoke Driver

Decompiles a serialized `.ixe` environment back to Lean constants (`Ix.DecompileM.decompileEnvConsts`).
With `--bench-out`, writes a `Ix.Benchmark.Results` row (`decompile-time`, `file-size`,
`constants`, `throughput`, `peak-rss`). Deep roundtrip fidelity is gated by
`ix dev validate-lean`. -/

public section

open System (FilePath)
open Ix.Cli.Options

namespace Ix.Cli.DecompileCmd

def decompileEnv (envPath : String) : IO (Array (Lean.Name × Lean.ConstantInfo)) :=
  Ix.DecompileM.decompileEnvConsts envPath

def runDecompileCmd (p : Cli.Parsed) : IO UInt32 := do
  let some pathArg := p.positionalArg? "path"
    | p.printError "error: must specify <path> to a .ixe file"
      return exitUsage
  let envPath := pathArg.as! String
  let benched := (p.flag? "bench-out").isSome
  if benched then
    TracingTexray.startSampler
    TracingTexray.resetPeakTreeRss
  let asJson := p.hasFlag "json"
  unless asJson do
    IO.println s!"Decompiling {envPath}"
  let start ← IO.monoMsNow
  let decompiled ← decompileEnv envPath
  let constants := decompiled.size
  let elapsed := (← IO.monoMsNow) - start
  let size := (← (FilePath.mk envPath).metadata).byteSize.toNat
  if asJson then
    IO.println (Lean.Json.mkObj [
      ("ok", Lean.Json.bool true),
      ("input", Lean.Json.str envPath),
      ("constants", Lean.toJson constants),
      ("bytes", Lean.toJson size),
      ("elapsedMs", Lean.toJson elapsed)
    ]).compress
  else
    IO.println s!"[decompile] {constants} constants in {elapsed.formatMs}"
  if let some flag := p.flag? "bench-out" then
    let key := (p.flag? "bench-name").map (·.as! String)
      |>.getD ((FilePath.mk envPath).fileStem.getD "env")
    let secs := elapsed.toFloat / 1000.0
    let tput := if elapsed > 0
      then constants.toFloat * 1000.0 / elapsed.toFloat else 0.0
    let peakRss ← TracingTexray.peakTreeRssBytes
    Ix.Benchmark.Results.writeRow (flag.as! String) key "ok"
      [ ("decompile-time", Ix.Benchmark.Results.jsonRound 3 secs)
      , ("file-size", Lean.toJson size)
      , ("constants", Lean.toJson constants)
      , ("throughput", Ix.Benchmark.Results.jsonRound 2 tput)
      , ("peak-rss", Lean.toJson peakRss) ]
  return exitOk

end Ix.Cli.DecompileCmd

open Ix.Cli.DecompileCmd Ix.Cli.Options in
def decompileCmd : Cli.Cmd :=
  withFlags `[Cli|
    decompile VIA runDecompileCmd;
    "Decompile a serialized `.ixe` env back to Lean constants (for roundtrip fidelity, use `ix dev validate-lean`)."

    ARGS:
      path : String; "Path to the serialized `.ixe` environment to decompile."
  ] (#[jsonFlag] ++ benchOutFlags)

end
