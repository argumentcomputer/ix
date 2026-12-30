import Ix.Meta
import Tests.Ix.InstanceSymbols
import Tests.Ix.VMSource
import Tests.Ix.IxVM.SafeReferencesWalk
import Tests.Ix.MultiStarkVerifier
import Tests.Ix.FixedTables
import Tests.Ix.FormalProdGuards

/-!
Test driver for suites that import the formal `Aiur`/`IxVM`/`MultiStark`
packages (and therefore Mathlib). Kept separate from `IxTests`
(`Tests/Main.lean`) so the Nix flake and host CI builds of `IxTests` stay
free of Mathlib.

With no arguments, runs the CI checks (`instance-symbols`, `ixvm-source`,
`multistark-verifier`, `fixed-tables`, `ix-formal-prod-guards`). Named arguments select
individual entries (including `ixvm-export-safe-walk`).
-/

private def runNamed (getEnv : IO Lean.Environment) (name : String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let code ← match name with
    | "instance-symbols" => Tests.Ix.InstanceSymbols.run
    | "ixvm-source" => do Tests.Ix.VMSource.run (← getEnv)
    | "multistark-verifier" => do
      let spec ← Tests.Ix.MultiStarkVerifier.suite
      LSpec.lspecMain (LSpec.describe "multistark-verifier" spec) []
    | "ixvm-export-safe-walk" => Tests.Ix.IxVM.SafeReferencesWalk.exportWalkArtifact
    | "fixed-tables" => Tests.Ix.FixedTables.run
    | "ix-formal-prod-guards" =>
      LSpec.lspecMain (LSpec.describe "ix-formal-prod-guards" Tests.Ix.FormalProdGuards.suite) []
    | other =>
      IO.eprintln s!"[formal-package-tests] unknown entry: {other}"
      return 2
  let ms := (← IO.monoMsNow) - start
  if code == 0 then
    IO.println s!"[formal-package-tests] {name}: ok {ms} ms"
  else
    IO.println s!"[formal-package-tests] {name}: FAILED (exit {code}) {ms} ms"
  return code

def main (args : List String) : IO UInt32 := do
  let selected := if args.isEmpty then
      ["instance-symbols", "ixvm-source", "multistark-verifier", "fixed-tables",
       "ix-formal-prod-guards"] else args
  if selected.any (fun n => n != "instance-symbols" && n != "ixvm-export-safe-walk" &&
      n != "multistark-verifier" && n != "fixed-tables" && n != "ix-formal-prod-guards") then
    initLeanSearchPath
  let envRef ← IO.mkRef (none : Option Lean.Environment)
  let getEnv : IO Lean.Environment := do
    if let some env ← envRef.get then return env
    let env ← get_env!
    envRef.set (some env)
    return env
  let mut first : UInt32 := 0
  for name in selected do
    let code ← runNamed getEnv name
    if first == 0 && code != 0 then first := code
  return first
