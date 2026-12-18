module
public import Cli
public import Ix.Cli.FormalAggregate
public import Ix.Cli.CatalogAggregate
public import Ix.Cli.ProveCmd
public import Ix.Cli.Options

/-! # `ix aggregate`: Recursive Proof Aggregation CLI

Folds shard proofs (`--ixe E --ixes M <shard-proof>...`) or `.ixc` catalog member roots
(`--ixc <cat.ixc> <member-root>...`) into one recursive Protocol `v6` aggregate root (`IXAGGR2`). -/

public section

namespace Ix.Cli.AggregateCmd

open Ix.Cli.Options

def runAggregateCmd (p : Cli.Parsed) : IO UInt32 := do
  try
    FormalAiur.rejectIxvmACompiledConflict p
    FormalAiur.checkDevKeysIxvmGuard p
  catch e =>
    IO.eprintln s!"{e}"; return exitUsage
  ProveCmd.initTexray p
  if let some ixc := (p.flag? "ixc").map (·.as! String) then
    return ← CatalogAggregate.aggregateCatalog p ixc
  FormalAggregate.run p

end Ix.Cli.AggregateCmd

open Ix.Cli.AggregateCmd Ix.Cli.Options in
def aggregateCmd : Cli.Cmd :=
  withFlags `[Cli|
    aggregate VIA runAggregateCmd;
    "Fold shard proofs (`--ixe` + `--ixes`) or catalog member roots (`--ixc`) into one recursive aggregate root."

    FLAGS:
      "gpu-device" : Nat;      "CUDA device index (requires a CUDA build)."
      "shard-rows" : Nat;      "Maximum rows per chip per trace shard (power of two; default 0)."
      "retention" : String;    "Trace-shard retention policy: `auto`, `retain`, or `regenerate`."
      "ixe" : String;          "Path to the bound `.ixe` environment."
      "ixes" : String;         "Path to the `.ixes` shard manifest."
      "ixc" : String;          "Path to a `.ixc` catalog directory whose member roots to fold."
      "plan-only";             "Validate coverage and print the wrap/join slot plan without proving."
      "no-cache";              "Bypass aggregate cache reads and intermediate cache writes."
      "texray";                "Stream per-phase `[texray]` timing/RSS lines to stderr."
      "no-write";              "Do not write to the proof store or aggregate cache."
      "reprove-slot" : Nat;    "Recompute Stage 2 slot N from verified cached immediate children."
      "jobs" : Nat;            "Maximum concurrent aggregate slots (default 1; 0 uses available cores)."
      "max-ram" : Nat;         "Positive total in-flight RAM budget in GiB (omit for default: 80% host RAM)."
      "structural-above" : Nat; "Use structural joins above N subject leaves (default 0: every join)."
      "exec-ahead" : Nat;      "Slots executing ahead of provers (default 1)."
      "wrap-root";             "Wrap the root proof until it is a single trace shard."
      "binding-proof" : String; "Proof of the `binding` claim (`ix prove binding`) discharged at the root."
      "subtree" : Nat;         "Prove only the plan subtree rooted at slot N (or print its shard ids with `--plan-only`)."

    ARGS:
      ...proofs : String; "Persisted 64-hex proof addresses (shard proofs or cached subtree aggregates)."
  ] (ixvmBackendFlags ++ aggrBackendFlags)

open Ix.Cli.Options in
def devAggregateCmd : Cli.Cmd :=
  renameCmd (withFlags aggregateCmd ixvmDevOnlyFlags) "aggregate"
    (some "Developer variant of `ix aggregate` enabling `--dev-keys` and `--allow-uncertified-ixvm` (not production-secure).")

end
