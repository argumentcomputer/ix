module
public import Cli
public import Ix.Common
public import Ix.KernelCheck
public import Ix.Cli.Options
public import Ix.Cli.RefineCmd
public import Lean.Data.Json

/-! # `ix shard <split|refine|graph|claims>`: Environment Sharding CLI

Symmetric subcommand group:
- `ix shard split <path.ixe>` — static byte/cost-balanced partitioning into `.ixes`
- `ix shard refine <path.ixe>` — in-process budget-guided refinement against per-leaf RAM
- `ix shard graph <path.ixe>` — dump static block-level reference graph (`.graph`)
- `ix shard claims <path.ixe>` — compute per-leaf `CheckEnv` claim digests
(Closure extraction moved to `ix env pack --consts`.) -/

public section

open Ix.KernelCheck Ix.Cli.Options

namespace Ix.Cli.ShardCmd

def runShardGraphCmd (p : Cli.Parsed) : IO UInt32 := do
  let some pathArg := p.positionalArg? "path"
    | p.printError "error: must specify <path> to a .ixe file"
      return exitUsage
  let envPath := pathArg.as! String
  let outPath : String :=
    match p.flag? "out" with
    | some flag => flag.as! String
    | none =>
      let base := if envPath.endsWith ".ixe" then (envPath.dropEnd 4).toString else envPath
      base ++ ".graph"
  try
    rsShardStaticGraphFFI envPath outPath
    if p.hasFlag "json" then
      IO.println (Lean.Json.mkObj [
        ("ok", Lean.Json.bool true),
        ("out", Lean.Json.str outPath)
      ]).compress
    else
      IO.println s!"[graph] wrote {outPath}"
    return exitOk
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

def shardGraphCmd : Cli.Cmd :=
  withFlags `[Cli|
    "graph" VIA runShardGraphCmd;
    "Dump a `.ixe`'s static block-level reference graph (`block`/`edge` text lines)."

    ARGS:
      path : String; "Path to the source `.ixe`."
  ] #[
    outFlag "Output text path (default: `<env-base>.graph`).",
    jsonFlag
  ]

def runShardSplitCmd (p : Cli.Parsed) : IO UInt32 := do
  let some pathArg := p.positionalArg? "path"
    | p.printError "error: must specify <path> to a .ixe file"
      return exitUsage
  let envPath := pathArg.as! String
  let backend ← match parseBackend p with
    | .ok b => pure b
    | .error e => p.printError s!"error: {e}"; return exitUsage
  let ixvmA := backend == .ixvmA
  let backendTag := if ixvmA then "IxVM-A" else "IxVM-C"
  let balancePct : Nat := ((p.flag? "balance").map (·.as! Nat)).getD 5
  let outPath : String :=
    match p.flag? "out" with
    | some flag => flag.as! String
    | none =>
      let base := if envPath.endsWith ".ixe" then (envPath.dropEnd 4).toString else envPath
      base ++ ".ixes"
  let shardsFlag : Option Nat := (p.flag? "shards").map (·.as! Nat)
  let maxRam : Option Nat := (p.flag? "max-ram").map (·.as! Nat)
  let asJson := p.hasFlag "json"
  try
    match shardsFlag, maxRam with
    | some _, some _ =>
      p.printError "error: --shards and --max-ram are mutually exclusive"
      return exitUsage
    | some n, none =>
      if n == 0 then
        p.printError "error: --shards must be positive"; return exitUsage
      unless asJson do
        IO.println s!"Sharding {envPath} into {n} shards (static strategy, {backendTag}, balance ±{balancePct}%)"
      rsShardEnvStaticForBackendFFI envPath n.toUSize 0 balancePct.toUInt64 outPath ixvmA
    | none, some gib =>
      if gib == 0 then
        p.printError "error: --max-ram must be positive"; return exitUsage
      unless asJson do
        IO.println s!"Sharding {envPath} for a {gib} GiB process budget (static block-shape seed, {backendTag}, balance ±{balancePct}%)"
      rsShardEnvStaticForBackendFFI envPath 0 gib.toUInt64 balancePct.toUInt64 outPath ixvmA
    | none, none =>
      unless asJson do
        IO.println s!"Sharding {envPath} for the default host budget (80% of physical/cgroup RAM, {backendTag}, balance ±{balancePct}%)"
      rsShardEnvStaticForBackendFFI envPath 0 0 balancePct.toUInt64 outPath ixvmA
    if asJson then
      IO.println (Lean.Json.mkObj [
        ("ok", Lean.Json.bool true),
        ("out", Lean.Json.str outPath),
        ("backend", Lean.Json.str (if ixvmA then "ixvm-a" else "ixvm-c")),
        ("balance", Lean.toJson balancePct)
      ]).compress
    else if !outPath.isEmpty then
      IO.println s!"[shard] wrote {outPath}"
    return exitOk
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

def shardSplitCmd : Cli.Cmd :=
  withFlags `[Cli|
    "split" VIA runShardSplitCmd;
    "Partition a `.ixe` env into prover shards using the static strategy (no kernel run)."

    FLAGS:
      shards    : Nat;    "Fixed number of shards N (mutually exclusive with `--max-ram`)."
      "max-ram" : Nat;    "Process RAM budget in GiB (default: 80% of physical/cgroup RAM; mutually exclusive with `--shards`)."
      backend   : String; "Target IxVM backend: `ixvm-c` (default) or `ixvm-a`."
      balance   : Nat;    "Per-bisection balance tolerance, percent (default 5)."

    ARGS:
      path : String; "Path to a serialized `.ixe` environment."
  ] #[
    outFlag "Output `.ixes` manifest path (default: `<env-base>.ixes`).",
    jsonFlag
  ]

end Ix.Cli.ShardCmd

open Ix.Cli.ShardCmd Ix.Cli.RefineCmd Ix.Cli.Options in
def shardCmd : Cli.Cmd :=
  mkGroupCmd
    "shard"
    "Partition `.ixe` environments into prover shards (`split`, `refine`, `graph`, `claims`)."
    #[shardSplitCmd, shardRefineCmd, shardGraphCmd, shardClaimsCmd]

open Ix.Cli.RefineCmd Ix.Cli.Options in
def devShardCmd : Cli.Cmd :=
  mkGroupCmd
    "shard"
    "Developer variant of `ix shard` enabling `--dev-keys` and `--allow-uncertified-ixvm` on `refine` (not production-secure)."
    #[devRefineCmd]

end
