module
public import Cli
public import Ix.Cli.CheckLeanCmd
public import Ix.Cli.FormalAiur
public import Ix.Cli.Options
public import Ix.TracingTexray

/-! # `ix check <kernel|vm>`: Certified Kernel Checking & IxVM Execution

Symmetric subcommand group:
- `ix check kernel <file.ixe>` — certified IxCK kernel checker (identical to `ixck check`)
- `ix check vm [flags] [names...]` — execute or plan the Formal-Aiur IxVM circuit
  (`ixvm-c` default or `ixvm-a`) without generating a STARK proof. -/

public section
namespace Ix.Cli.CheckCmd

open Ix.Cli.Options

/-- Install the texray subscriber with its JSON sink at `IX_TEXRAY_JSON`,
when that names a file. The sink truncates the file. -/
def texraySink : IO Unit := do
  let some path ← IO.getEnv "IX_TEXRAY_JSON" | return
  if path.isEmpty then return
  TracingTexray.init { namePrefixes := "aiur/", trackRam := false, streaming := false }
  TracingTexray.jsonSink path

def runCheckVmCmd (p : Cli.Parsed) : IO UInt32 := do
  try
    FormalAiur.rejectIxvmACompiledConflict p
    FormalAiur.checkDevKeysIxvmGuard p
  catch e =>
    IO.eprintln s!"{e}"; return exitUsage
  texraySink
  FormalAiur.run p false

def checkVmCmd : Cli.Cmd :=
  withFlags `[Cli|
    vm VIA runCheckVmCmd;
    "Execute or plan the Formal-Aiur IxVM circuit on Lean or `.ixe` constants (no proof is verified; set IX_AIUR_CIRCUIT_VERDICT=1 to enforce deferred assertions)."

    FLAGS:
      "gpu-device" : Nat;     "Use this CUDA device with the Aiur host (requires a CUDA build)."
      "keep-going";           "Continue past failures and report them at the end instead of halting on the first."
      "ixe"       : String;   "Path to a serialized `.ixe` env (defaults to compiled-in Lean env)."
      "claim"     : String;   "64-hex address of a persisted `Ix.Claim` in the store (requires `--ixe`)."
      "stats-out" : String;   "Write raw per-circuit measurements and Lean-computed FFT costs as JSON."
      "ixes"      : String;   "Path to a `.ixes` shard manifest (requires `--ixe`)."
      "shard"     : Nat;      "0-based shard index K (with `--ixe` and `--ixes`)."
      "shards"    : String;   "Restrict batch to leaves `K`, `a-b`, or a comma list (with `--ixe` and `--ixes`)."
      "jobs"      : Nat;      "Concurrent manifest claims (default 1; 0 uses available cores). Each leaf gets `budget / min(jobs, selected)`."
      "ram-budget" : Nat;     "Total RAM planning budget in GiB (divided across concurrent `--jobs`); splits over-budget leaves."
      "out-ixes"  : String;   "With `--ixes` and `--ram-budget`: write refined `.ixes` manifest on success."
      "skip-proven";          "Reuse verified proofs already recorded in the shard-proof index."
      "report"    : String;   "Write the `ix-formal-run/1` JSON report to this path."
      "batch-time" : String;  "Write wall-clock execution seconds and constant count as JSON to this path."
      "plan-only";            "Print selected manifest leaves and RAM reservations without execution."
      "assume-binding";       "Execute assuming the environment's role binding meets specifications."

    ARGS:
      ...names : String; "Fully-qualified Lean.Name(s) to check (omit to iterate all named constants)."
  ] (ixvmBackendFlags ++ benchOutFlags)

def devCheckVmCmd : Cli.Cmd :=
  renameCmd (withFlags checkVmCmd ixvmDevOnlyFlags) "vm"
    (some "Developer variant of `ix check vm` enabling `--dev-keys` and `--allow-uncertified-ixvm` (not production-secure).")

end Ix.Cli.CheckCmd

open Ix.Cli.CheckCmd Ix.Cli.Options in
def checkCmd : Cli.Cmd :=
  mkGroupCmd
    "check"
    "Check `.ixe` artifacts with the certified IxCK kernel (`kernel`) or execute/plan the IxVM circuit (`vm`)."
    #[checkKernelCmd, checkVmCmd]

open Ix.Cli.CheckCmd Ix.Cli.Options in
def devCheckCmd : Cli.Cmd :=
  mkGroupCmd
    "check"
    "Developer variant of `ix check` enabling `--dev-keys` and `--allow-uncertified-ixvm` on `vm` (not production-secure)."
    #[devCheckVmCmd]

end
