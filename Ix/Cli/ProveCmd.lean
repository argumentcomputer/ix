module
public import Cli
public import Ix.Cli.FormalAiur
public import Ix.Cli.FormalAggregate
public import Ix.Cli.CompressCmd
public import Ix.Cli.ProveBindingCmd
public import Ix.Cli.ProveElabCmd
public import Ix.Cli.Options
public import Ix.TracingTexray

/-! # `ix prove <claim|env|binding|elab>`: Symmetric STARK Proof Generation CLI

Symmetric subcommand group:
- `ix prove claim [flags] [names...]` — prove a persisted `Ix.Claim` (`--claim`) or constant(s)
- `ix prove env <ixe> --ixes <manifest> [flags]` — prove a sharded environment, optionally
  aggregating (`--aggregate` / `--lanes`) and shrinking (`--compress` with the exact same
  `--mode`, `--profile`, `--hops` defaults as `ix compress`)
- `ix prove binding <ixe>` — prove the role-table `Binding` claim for a bound `.ixe` -/

public section

namespace Ix.Cli.ProveCmd

open Ix.Cli.Options

/-- Install the texray subscriber when `--texray`, `IX_TEXRAY=1`, or `IX_TEXRAY_JSON`
is configured; a no-op otherwise. -/
def initTexray (p : Cli.Parsed) : IO Unit := do
  let streaming ← TracingTexray.enabled (p.hasFlag "texray")
  let jsonPath? ← match ← IO.getEnv "IX_TEXRAY_JSON" with
    | some path => pure (if path.isEmpty then none else some path)
    | none => pure none
  if !streaming && jsonPath?.isNone then return
  TracingTexray.init {
    namePrefixes := "aiur/,stark/,cuda/"
    trackRam := streaming
    streaming := streaming
  }
  if let some path := jsonPath? then
    TracingTexray.jsonSink path

def runProveClaimCmd (p : Cli.Parsed) : IO UInt32 := do
  try
    FormalAiur.rejectIxvmACompiledConflict p
    FormalAiur.checkDevKeysIxvmGuard p
  catch e =>
    IO.eprintln s!"{e}"; return exitUsage
  if p.hasFlag "fresh" && p.hasFlag "skip-proven" then
    IO.eprintln "--fresh cannot be combined with --skip-proven"
    return exitUsage
  if p.hasFlag "fresh" then
    IO.eprintln "[prove] fresh: bypassing earlier proof checkpoints"
  initTexray p
  FormalAiur.run p true

def runProveEnvCmd (p : Cli.Parsed) : IO UInt32 := do
  try
    FormalAiur.rejectIxvmACompiledConflict p
  catch e =>
    IO.eprintln s!"{e}"; return exitUsage
  unless p.hasPositionalArg "ixe" do
    p.printError "error: must specify <ixe> path"; return exitUsage
  unless p.hasFlag "ixes" do
    p.printError "error: --ixes <manifest.ixes> is required"; return exitUsage
  let fresh := p.hasFlag "fresh"
  if fresh && p.hasFlag "skip-proven" then
    IO.eprintln "--fresh cannot be combined with --skip-proven"
    return exitUsage
  if fresh then IO.eprintln "[prove] fresh: bypassing earlier proof checkpoints"
  let aggregate := p.hasFlag "lanes" || p.hasFlag "aggregate" || p.hasFlag "compress"
  if aggregate then
    for flag in #["shards-only", "assume-binding", "keep-going"] do
      if p.hasFlag flag then
        IO.eprintln s!"--{flag} cannot be combined with --aggregate, --lanes or --compress"
        return exitUsage
    if p.hasFlag "no-assume-binding" && p.hasFlag "binding-proof" then
      IO.eprintln "--no-assume-binding cannot be combined with --binding-proof"
      return exitUsage
  else if p.hasFlag "no-assume-binding" then
    IO.eprintln "--no-assume-binding requires --aggregate, --lanes or --compress"
    return exitUsage
  let canCompress := !p.hasFlag "shards-only" && !p.hasFlag "shard" && !p.hasFlag "shards"
    && !p.hasFlag "exec-only" && !p.hasFlag "plan-only"
  let compress? ← if p.hasFlag "compress" then do
      if !canCompress then
        IO.eprintln "--compress requires aggregating a whole environment (incompatible with --shards-only, --shard, --shards, --exec-only, --plan-only)"
        return exitUsage
      let ep1 ← match Ep1CompressOptions.parse p with
        | .ok o => pure o
        | .error e => IO.eprintln s!"--compress: {e}"; return exitUsage
      let opts ← (Ix.Cli.CompressCmd.Options.ofEp1 ep1).resolveDefaultHops
      try
        let setup ← Ix.Cli.CompressCmd.preflight p opts
        if ep1.mode.isZk then
          IO.eprintln Ix.Cli.StarkShrinker.zkInProgressBanner
        Ix.Cli.CompressCmd.checkTiling2Bundle opts
        IO.eprintln s!"Compression will use {setup}."
        pure (some opts)
      catch e =>
        IO.eprintln s!"--compress: {e}"; return exitError
    else do
      for flag in #["mode", "profile", "hops", "tiling2-bundle", "spill-dir"] do
        if p.hasFlag flag then
          IO.eprintln s!"--{flag} requires --compress"
          return exitUsage
      pure none
  try
    FormalAiur.checkDevKeysIxvmGuard p (allowOuterDevKeys := compress?.isSome)
  catch e =>
    IO.eprintln s!"{e}"; return exitUsage
  initTexray p
  if aggregate then
    let onRoot : Address → FormalAggregate.VerifyContext → IO Unit := match compress? with
      | none => fun _ _ => pure ()
      | some opts => fun addr vctx => do
        IO.println (toString (← Ix.Cli.CompressCmd.compressRoot p addr opts (some vctx)
          (printZkBanner := false)))
    FormalAggregate.runPipeline p onRoot
  else
    FormalAiur.run p true

def proveClaimCmd : Cli.Cmd :=
  withFlags `[Cli|
    claim VIA runProveClaimCmd;
    "Prove a persisted `Ix.Claim` (`--claim`) or individual Lean constant(s) against `--ixe` (or compiled-in env)."

    FLAGS:
      "ixe"   : String;   "Path to a bound `.ixe` env (omit to use compiled-in Lean env)."
      "claim" : String;   "64-hex address of a persisted `Ix.Claim` in the store (requires `--ixe`)."
      "assume-binding";   "Prove assuming the environment's role binding meets specifications."
      "keep-going";       "Continue past failures and report them at the end."
      "skip-proven";      "Reuse verified proofs already recorded in the shard-proof index."
      "fresh";            "Bypass prior proof checkpoints (incompatible with `--skip-proven`)."
      "no-index";         "Neither read nor write the shard-proof index."
      "max-ram" : Nat;    "Positive RAM budget in GiB (omit for default: 80% of physical/cgroup RAM)."
      "gpu-device" : Nat; "CUDA device index (requires a CUDA build)."
      "shard-rows" : Nat; "Maximum rows per chip per trace shard (power of two; default 0)."
      "retention" : String; "Trace-shard retention policy: `auto`, `retain`, or `regenerate`."
      "texray";           "Stream per-phase `[texray]` timing/RSS lines to stderr."

    ARGS:
      ...names : String; "Fully-qualified Lean.Name(s) to prove (omit to iterate all named constants)."
  ] ixvmBackendFlags

def proveEnvCmd : Cli.Cmd :=
  withFlags `[Cli|
    env VIA runProveEnvCmd;
    "Prove a sharded `.ixe` / `.ixes` environment (leaf claims by default; pass `--aggregate`, `--lanes`, or `--compress` to fold into a verified root)."

    FLAGS:
      "ixes"  : String;        "Path to the `.ixes` shard manifest (required)."
      "aggregate";             "Prove leaves and fold joins on the aggregate controller into one verified root (`--lanes` and `--compress` imply this)."
      "compress";              "Also shrink the verified aggregate root into an Endpoint 1 STARK (uses `--mode`, `--profile`, `--hops`, same defaults as `ix compress`)."
      "lanes" : Nat;           "Prove on N GPU lanes using a shared execution pool (default with `--aggregate`: all visible GPUs)."
      "jobs" : Nat;            "CPU prover lanes for manifest claims, or for `--aggregate` without GPUs (default 1; 0 uses available cores)."
      "exec-jobs" : Nat;       "Optional cap on concurrent executions per lane (default 0: uncapped)."
      "max-ram" : Nat;         "Positive process-wide RAM budget in GiB (omit for default: 80% of physical/cgroup RAM)."
      "shard" : Nat;           "0-based shard index K (claims-only mode): prove only shard K."
      "shards" : String;       "Claims-only leaf selector: `K`, `a-b`, or comma list."
      "shards-only";           "Explicitly prove each shard claim and stop (rejects `--aggregate`/`--lanes`/`--compress`)."
      "out-ixes" : String;     "Write the actually proved partition (splits included) to this `.ixes` manifest."
      "binding-proof" : String; "Proof of the `binding` claim (`ix prove binding`) discharged once at the aggregate root."
      "no-assume-binding";     "Validate the role binding inside every shard proof instead of auto-amortizing (the default from 2 shards on IxVM-C and from 8 shards with --backend ixvm-a)."
      "assume-binding";        "Claims-only: prove each shard assuming its role binding."
      "structural-above" : Nat; "With `--aggregate`: use structural joins above N subject leaves (default 0)."
      "exec-only";             "Execute and plan shards without starting a STARK prover."
      "plan-only";             "Print selected manifest leaves and RAM reservations without execution."
      "trace-shards";          "Claims-only / `--exec-only`: keep over-budget shards as trace-shard batches instead of splitting."
      "shard-rows" : Nat;      "Maximum rows per chip per trace shard (power of two; default 0)."
      "retention" : String;    "Trace-shard retention policy: `auto`, `retain`, or `regenerate`."
      "keep-going";            "With `--exec-only`: continue past failures."
      "skip-proven";           "Reuse verified proofs already recorded in the shard-proof index."
      "fresh";                 "Bypass prior leaf and aggregation checkpoints (incompatible with `--skip-proven`)."
      "no-cache";              "With `--aggregate`: bypass aggregate cache reads and writes."
      "no-index";              "Neither read nor write the shard-proof index."
      "report" : String;       "Write JSON pipeline/run report to this path."
      "texray";                "Stream per-phase `[texray]` timing/RSS lines to stderr."

    ARGS:
      ixe : String; "Path to the bound `.ixe` environment."
  ] (ep1CompressFlags ++ ixvmBackendFlags ++ aggrBackendFlags ++ verifierArtifactFlags)

def devProveClaimCmd : Cli.Cmd :=
  renameCmd (withFlags proveClaimCmd ixvmDevOnlyFlags) "claim"
    (some "Developer variant of `ix prove claim` enabling `--dev-keys` and `--allow-uncertified-ixvm` (not production-secure).")

def devProveEnvCmd : Cli.Cmd :=
  renameCmd (withFlags proveEnvCmd ixvmDevOnlyFlags) "env"
    (some "Developer variant of `ix prove env` enabling `--dev-keys` and `--allow-uncertified-ixvm` (not production-secure).")

end Ix.Cli.ProveCmd

open Ix.Cli.ProveCmd Ix.Cli.Options in
def proveCmd : Cli.Cmd :=
  mkGroupCmd
    "prove"
    "Generate STARK proofs for claims (`claim`), sharded environments (`env`), role bindings (`binding`), or frontend elaboration (`elab`)."
    #[proveClaimCmd, proveEnvCmd, proveBindingCmd, proveElabCmd]

open Ix.Cli.ProveCmd Ix.Cli.Options in
def devProveCmd : Cli.Cmd :=
  mkGroupCmd
    "prove"
    "Developer variant of `ix prove` enabling `--dev-keys` and `--allow-uncertified-ixvm` (`claim`, `env`, `binding`, `elab`; not production-secure)."
    #[devProveClaimCmd, devProveEnvCmd, devProveBindingCmd, devProveElabCmd]

end
