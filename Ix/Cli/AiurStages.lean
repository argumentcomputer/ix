import Cli
import Ix.Cli.CompressCmd
import Ix.Cli.Options

/-!
# Legacy BLS12-381 Pairing Compression Stages (Retired in `Ix 1.0`)

Legacy BN254 (`EP3`) was removed in Ix 0.6.0, and BLS12-381 (`EP2`) pairing/KZG
compression stages (`ix-aiur-stages-v1`) are retired in `Ix 1.0` in favor of
sovereign 128-bit post-quantum transparent/ZK STARK shrinking
(`ix compress --mode stark|stark-zk`). All `Lean.Json` / `Lean.Json.parse`
marshaling has been purged from this module; commands fail closed with an
explicit retirement message while preserving CLI symbol parity for
`Ix.Cli.LegacyCmd` and `Tests.Ix.FormalEntryPin`.
-/

set_option autoImplicit false

namespace Ix.Cli.AiurStages

/-- Fail-closed retirement diagnostic emitted by legacy pairing stage commands. -/
def retiredMessage : String :=
  "legacy pairing/KZG compression retired in Ix 1.0; use ix compress --stark / --stark-zk"

/-- Typed exporter trace identity (zero JSON). -/
def exporterTrace : List (String × String) :=
  [("wide", ""), ("tiling2", "")]

def runStages (_manifest _pin _rootDir _out : String)
    (_memoryGb? : Option Nat := none) (_cache? : Option String := none)
    (_gpuLock : Bool := true) : IO String :=
  throw (IO.userError retiredMessage)

def runCmd (_p : Cli.Parsed) : IO UInt32 := do
  IO.eprintln s!"legacy run-stages: {retiredMessage}"
  return Ix.Cli.Options.exitError

/-- Fail-closed handler for `--aiur-stages` (still explicitly rejects default
`IxVM-C` / `--ixvm-compiled` combinations before reporting retirement). -/
def runOnProof (p : Cli.Parsed) : IO UInt32 := do
  try
    Ix.Cli.FormalAiur.rejectIxvmACompiledConflict p
    if Ix.Cli.FormalAiur.compiledIxvmSelected p then
      throw (IO.userError "legacy pairing flag --aiur-stages cannot be combined with the default \
        compiled IxVM (IxVM-C) backend; pass `--backend ixvm-a`")
  catch e =>
    IO.eprintln s!"legacy compress: {e}"
    return Ix.Cli.Options.exitUsage
  IO.eprintln s!"legacy compress: {retiredMessage}"
  return Ix.Cli.Options.exitError

def runStagesCmd : Cli.Cmd :=
  Ix.Cli.Options.withFlags `[Cli|
    "run-stages" VIA runCmd;
    "Retired in Ix 1.0: legacy pairing compression stages replaced by ix compress --stark / --stark-zk."
    FLAGS:
      "stages" : String; "Retired stages manifest flag."
      "stages-digest" : String; "Retired stages manifest digest flag."
      "root-dir" : String; "Retired root directory flag."
      "memory-gb" : Nat; "Retired memory budget flag."
      "cache" : String; "Retired export cache directory flag."
      "no-gpu-lock"; "Retired GPU lock flag."
  ] #[Ix.Cli.Options.outFlag "Retired run output directory flag."]

private def runLegacyCompressOrStages (p : Cli.Parsed) : IO UInt32 :=
  if p.hasFlag "aiur-stages" || p.hasFlag "aiur-stages-digest" then
    runOnProof p
  else
    Ix.Cli.CompressCmd.runLegacyCompressCmd p

/-- `ix legacy compress` with fail-closed `--aiur-stages` retirement guard. -/
def legacyCompressCmd : Cli.Cmd :=
  let c := Ix.Cli.CompressCmd.legacyCompressBaseCmd
  .init c.meta runLegacyCompressOrStages c.subCmds c.extension?

end Ix.Cli.AiurStages
