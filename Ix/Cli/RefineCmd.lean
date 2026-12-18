module
public import Cli
public import Ix.Common
public import Ix.Aiur.Protocol
public import Ix.Shard.Check
public import Ix.Shard.Environment
public import Ix.Cli.FormalAiur
public import Ix.Cli.Options

/-! # `ix shard refine` & `ix shard claims`

- `ix shard refine <path.ixe> --ixes M.ixes -o M2.ixes [--shards SEL] [--max-ram G] [--jobs N]`:
  runs `FormalAiur.runManifest` directly in-process (no binary re-exec, no dead `--exec-ram`)
  to plan and split over-budget shards while preserving verified proofs in the shard-proof index.
- `ix shard claims <path.ixe> --ixes M.ixes [--report R.json] [--json]`:
  computes every leaf's `CheckEnv` claim digest in one env pass. -/

public section

namespace Ix.Cli.RefineCmd

open Ix.Cli.Options

/-- Resolve per-leaf prover budget in GiB: `--max-ram G`, or 80% host RAM when omitted. -/
def resolveBudget (p : Cli.Parsed) : IO Nat := do
  if let some g := (p.flag? "max-ram").map (·.as! Nat) then
    if g == 0 then
      throw (IO.userError "--max-ram must be positive")
    return g
  let gib := (← FormalAiur.resources).budgetBytes.getD 0 / 1024^3
  if gib == 0 then
    throw (IO.userError "cannot read MemTotal; pass --max-ram G")
  IO.eprintln s!"[refine] budget {gib} GiB (default: 80% of physical/cgroup RAM)"
  return gib

def runShardRefineCmd (p : Cli.Parsed) : IO UInt32 := do
  try
    FormalAiur.rejectIxvmACompiledConflict p
    FormalAiur.checkDevKeysIxvmGuard p
  catch e =>
    IO.eprintln s!"{e}"; return exitUsage
  let some pathArg := p.positionalArg? "path"
    | p.printError "error: must specify <path> to a .ixe file"; return exitUsage
  let ixePath := pathArg.as! String
  let some (manifest : String) := (p.flag? "ixes").map (·.as! String)
    | p.printError "error: --ixes <manifest.ixes> is required"; return exitUsage
  let some out := (p.flag? "out").map (·.as! String)
    | p.printError "error: -o / --out <refined.ixes> is required"; return exitUsage
  try
    let shards := (p.flag? "shards").map (·.as! String)
    let view ← IO.ofExcept (Ix.Shard.parseIxesManifest (← IO.FS.readBinFile manifest))
    let selected ← match shards with
      | some s => pure (← IO.ofExcept (Ix.Shard.Check.parseShardSelection s)).size
      | none => pure view.shards.size
    let concurrent := max 1 (min (← FormalAiur.jobCount p) selected)
    let budget ← resolveBudget p
    let baseOpts ← FormalAiur.hostOptions p concurrent
    let options := { baseOpts with ram := (budget * 1024^3) / concurrent }
    let registry ← FormalProver.Registry.new
    let selectedIxvm ← FormalAiur.artifact p registry
    FormalAiur.checkCompiledProvingIdentity p selectedIxvm
    FormalAiur.runManifest p (some selectedIxvm) options "plan" ixePath manifest concurrent
      (outIxesOverride? := some out)
      (keepGoingOverride? := some true)
      (skipProvenOverride? := some (!p.hasFlag "no-index"))
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

def shardRefineCmd : Cli.Cmd :=
  withFlags `[Cli|
    "refine" VIA runShardRefineCmd;
    "Refine an existing `.ixes` partition against a prover RAM budget in-process, splitting over-budget leaves while preserving already-proven leaves."

    FLAGS:
      ixes       : String; "The source `.ixes` manifest (required)."
      shards     : String; "Leaves to audit: `K`, `a-b`, or comma list (default: all leaves)."
      "max-ram"  : Nat;    "Positive total RAM budget in GiB (divided across concurrent `--jobs`; omit for 80% host RAM)."
      jobs       : Nat;    "Concurrent leaves executed at once (default 1; 0 uses available cores)."
      report     : String; "Write the `ix-formal-run/1` JSON report to this path."
      "no-index";          "Do not consult the shard-proof index: execute and split even leaves with existing verified proofs."
      "gpu-device" : Nat;  "CUDA device index (requires a CUDA build)."

    ARGS:
      path : String; "Path to the serialized `.ixe` environment."
  ] (#[
    outFlag "Output path for the refined `.ixes` manifest (required; written only if all selected leaves settle)."
  ] ++ ixvmBackendFlags)

def devRefineCmd : Cli.Cmd :=
  renameCmd (withFlags shardRefineCmd ixvmDevOnlyFlags) "refine"
    (some "Developer variant of `ix shard refine` enabling `--dev-keys` and `--allow-uncertified-ixvm` (not production-secure).")

def runShardClaimsCmd (p : Cli.Parsed) : IO UInt32 := do
  let some pathArg := p.positionalArg? "path"
    | p.printError "error: must specify <path> to a .ixe file"; return exitUsage
  let ixePath := pathArg.as! String
  let some manifest := (p.flag? "ixes").map (·.as! String)
    | p.printError "error: --ixes <manifest.ixes> is required"; return exitUsage
  let asJson := p.hasFlag "json"
  match (← Ix.Shard.loadEnvAndShards manifest ixePath) with
  | .error e => IO.eprintln e; return exitError
  | .ok (ixonEnv, shards) =>
    let inert := IxVM.ClaimHarness.inertUsers ixonEnv
    let ownedAll := Ix.Shard.ownedConstsPer ixonEnv shards inert
    let mut rows : Array Lean.Json := #[]
    let mut rc : UInt32 := exitOk
    for k in [0:shards.size] do
      let blocks := (shards[k]?).getD #[]
      let owned := (ownedAll[k]?).getD #[]
      match Ix.Shard.Check.claimDigestOfOwned ixonEnv owned (inert := inert) with
      | .error e => IO.eprintln s!"shard {k}: {e}"; rc := exitError
      | .ok d =>
        unless asJson do
          IO.println s!"{k} {d} {blocks.size} {owned.size}"
        rows := rows.push (Lean.Json.mkObj [("id", Lean.toJson k),
          ("claim", Lean.Json.str (toString d)), ("blocks", Lean.toJson blocks.size),
          ("consts", Lean.toJson owned.size)])
    let report := Lean.Json.mkObj [("schema", Lean.Json.str "ix-refine/0"),
      ("source", Lean.Json.mkObj [("path", Lean.Json.str manifest),
        ("shards", Lean.toJson shards.size)]),
      ("leaves", Lean.Json.arr rows)]
    if asJson then
      IO.println report.compress
    if let some out := (p.flag? "report").map (·.as! String) then
      writeAtomicString out (report.pretty ++ "\n")
      IO.eprintln s!"[claims] report → {out}"
    return rc

def shardClaimsCmd : Cli.Cmd :=
  withFlags `[Cli|
    "claims" VIA runShardClaimsCmd;
    "Print every leaf's `CheckEnv` claim digest of a `.ixes` partition (`id digest blocks consts`, one line per leaf)."

    FLAGS:
      ixes   : String; "The `.ixes` manifest (required)."
      report : String; "Also write the rows as a JSON report (`ix-refine/0`) to this path."

    ARGS:
      path : String; "Path to the serialized `.ixe` environment."
  ] #[jsonFlag]

end Ix.Cli.RefineCmd

end
