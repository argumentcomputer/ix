module
public import Cli
public import Ix.Cli.FormalAiur
public import Ix.Cli.FormalAggregate
public import Ix.Cli.CompressCmd
public import Ix.TracingTexray

/-!
  `ix prove`: generate a STARK proof against an `Ix.Claim`. Mirrors
  the CLI shape of `ix check`.

  With `--ixe` and `--ixes`, every manifest shard's claim is proven and its
  proof address printed: one leaf proof per shard, which `ix verify --ixes`
  checks and `ix aggregate` joins. `--aggregate`, `--lanes` or `--compress`
  instead prove the leaves and their recursive joins through one resident
  controller and print the verified root: one lane per visible GPU by
  default, or `--jobs` CPU lanes on a host without GPUs.
-/

public section

namespace Ix.Cli.ProveCmd

/-- Flags the aggregation pipeline does not read. -/
private def nonAggregateFlags : Array String :=
  #["shards-only", "assume-binding", "keep-going", "claim", "cells"]

/-- Install the texray subscriber when `IX_TEXRAY=1` or `IX_TEXRAY_JSON` is
    set; a no-op when neither is configured. -/
private def initTexray : IO Unit := do
  let streaming ← TracingTexray.enabled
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

def runProveCmd (p : Cli.Parsed) : IO UInt32 := do
  try
    FormalAiur.rejectIxvmACompiledConflict p
  catch e =>
    IO.eprintln s!"{e}"; return 1
  let fresh := p.hasFlag "fresh"
  if fresh && p.hasFlag "skip-proven" then
    IO.eprintln "--fresh cannot be combined with --skip-proven"
    return 1
  if fresh then IO.eprintln "[prove] fresh: bypassing earlier proof checkpoints"
  let aggregate := p.hasFlag "lanes" || p.hasFlag "aggregate" || p.hasFlag "compress"
  if aggregate then
    for flag in nonAggregateFlags do
      if p.hasFlag flag then
        IO.eprintln s!"--{flag} cannot be combined with --aggregate, --lanes or --compress"
        return 1
    if p.hasFlag "no-assume-binding" && p.hasFlag "binding-proof" then
      IO.eprintln "--no-assume-binding cannot be combined with --binding-proof"
      return 1
  else if p.hasFlag "no-assume-binding" then
    IO.eprintln "--no-assume-binding requires --aggregate, --lanes or --compress"
    return 1
  let ixePath : Option String := (p.flag? "ixe").map (·.as! String)
  -- Compression continues from a whole environment's aggregate root. The
  -- controller discharges `--assume-binding` at the root before it is wrapped.
  let canCompress := ixePath.isSome && p.hasFlag "ixes" && !p.hasFlag "shards-only"
    && !p.hasFlag "shard" && !p.hasFlag "shards" && !p.hasFlag "exec-only"
  let compress? ← match (p.flag? "compress").map (·.as! String) with
    | none => pure none
    | some output =>
      if !canCompress then
        IO.eprintln "--compress requires aggregating a whole environment (--ixe and --ixes)"; return 1
      match Ix.Cli.CompressCmd.finalOf output with
      | .error e => IO.eprintln s!"--compress: {e}"; return 1
      | .ok zk =>
        let compact ← Ix.Cli.CompressCmd.resolveCompact p
        let opts : Ix.Cli.CompressCmd.Options :=
          { stark := some zk
            compact
            devKeys := p.hasFlag "dev-keys"
            spillDir := (p.flag? "spill-dir").map (·.as! String)
            oneHop := p.hasFlag "1hop"
            tiling2Bundle := (p.flag? "tiling2-bundle").map (·.as! String) }
        try
          let setup ← Ix.Cli.CompressCmd.preflight p opts
          Ix.Cli.CompressCmd.checkTiling2Bundle opts
          IO.eprintln s!"Compression will use {setup}."
          pure (some opts)
        catch e => IO.eprintln s!"--compress: {e}"; return 1
  if compress?.isNone then
    for flag in #["compact", "balanced", "spill-dir", "1hop", "tiling2-bundle"] do
      if p.hasFlag flag then
        IO.eprintln s!"--{flag} requires --compress stark or --compress stark-zk"; return 1
  try
    FormalAiur.checkDevKeysIxvmGuard p (allowOuterDevKeys := compress?.isSome)
  catch e =>
    IO.eprintln s!"{e}"; return 1
  initTexray
  if p.hasFlag "lanes" || p.hasFlag "aggregate" || compress?.isSome then
    let onRoot : Address → FormalAggregate.VerifyContext → IO Unit := match compress? with
      | none => fun _ _ => pure ()
      | some opts => fun addr vctx => do
        IO.println (toString (← Ix.Cli.CompressCmd.compressRoot p addr opts (some vctx)))
    FormalAggregate.runPipeline p onRoot
  else
    FormalAiur.run p true

end Ix.Cli.ProveCmd

open Ix.Cli.ProveCmd in
def proveCmd : Cli.Cmd := `[Cli|
  prove VIA runProveCmd;
  "Generate a STARK proof for an `Ix.Claim` (mirrors `ix check`'s CLI shape)"

  FLAGS:
    "gpu-device" : Nat; "Use this CUDA device with the Aiur host (requires a CUDA build)."
    "aiur-artifact" : String; "Trusted exported IxVM artifact (admitted as compiled IxVM-C by default, or as Aiur-authored IxVM-A with --ixvm-a; otherwise resolve/cache default artifacts)."
    "aiur-artifact-digest" : String; "Refuse an IxVM artifact whose BLAKE3 digest is not this one."
    "ixvm-a"; "Use the isolated independent-TCB Aiur-authored IxVM-A backend instead of the default compiled IxVM-C backend."
    "ixvm-compiled" : String; "Override the default compiled IxVM-C artifact with an explicit IxCCAiur-compiled `.ixa` artifact (`ixcc-aiur --certified-build --preset ixvm`); verifies `<path>.pin.json` (or --ixvm-compiled-pin) fail-closed."
    "ixvm-compiled-pin" : String; "Explicit `ixcc-aiur-pin/1` JSON pin file for default compiled IxVM-C / --ixvm-compiled (default: `<--ixvm-compiled>.pin.json`)."
    "ixvm-compiled-pin-digest" : String; "Pin the 64-hex BLAKE3 digest of the `.ixa.pin.json` file bytes (or IX_IXVM_COMPILED_PIN_DIGEST)."
    "ixvm-compiled-digest" : String; "Refuse a compiled IxVM-C artifact whose BLAKE3 digest is not these 64 hex digits (or IX_IXVM_COMPILED_DIGEST)."
    "ixvm-compiled-vk-digest" : String; "Pin the 64-hex BLAKE3 digest of the compiled IxVM Protocol v6 verifying key (or IX_IXVM_COMPILED_VK_DIGEST)."
    "ixvm-compiled-entry" : Nat; "Pin the compiled IxVM entry function index (checked against the loaded artifact and/or `ixvm-c` pin)."
    "allow-uncertified-ixvm"; "With default compiled IxVM-C (or --ixvm-compiled): explicitly opt in to an uncertified compiled IxVM artifact (`certified_build: false`, `params_entry: false`, `static_hfuel_ok: false`, or `fuel_erase_min < 2^55`). Not covered by compiled-IxVM soundness theorems."
    "aggr-artifact" : String; "Trusted formal aggregation artifact for --aggregate/--lanes; otherwise compile/cache local sources."
    "aggr-artifact-digest" : String; "Refuse an aggregation artifact whose BLAKE3 digest is not this one."
    "fixed-ixvm-vk"; "Use a table-backed fixed kind=0 IxVM verifying-key aggregation circuit (MultiStark.FixedIxvmKey) instead of dynamic kind=0 VK deserialization (default for IxVM-C when `aggregation-c` is pinned; or IX_AGGR_FIXED_IXVM_VK=1)."
    "dynamic-aggr"; "Force dynamic kind=0 VK deserialization (`MultiStark::ix_aggr`, `aggregation` key) instead of fixed kind=0 IxVM-C aggregation (`aggregation-c`; or IX_AGGR_FIXED_IXVM_VK=0)."
    "verifier-artifact" : String; "Trusted formal recursive verifier artifact for --compress stark / stark-zk; otherwise compile/cache local sources."
    "verifier-artifact-digest" : String; "Refuse a recursive verifier artifact whose BLAKE3 digest is not this one."
    "direct-joins"; "With --aggregate/--lanes: accepted for compatibility; claims always join directly."
    "structural-above" : Nat; "With --aggregate/--lanes: use structural joins above N subject leaves (default 0: every join). Verify with the same value."
    "range" : Nat; "Rejected: the aggregate controller never wraps a single claim; claims join directly."
    "no-cache"; "With --aggregate/--lanes: bypass aggregate cache reads and writes; leaf proofs still follow --no-index."
    "fresh"; "Bypass prior leaf and aggregation proofs, replacing their cache entries with newly verified results, and start from the --ixes partition rather than a checkpointed refinement of it. Reuse parameters and proving keys. Incompatible with --skip-proven."
    "jobs" : Nat; "Aiur: CPU prover lanes for manifest claims, or for --aggregate on a host without GPUs (default 1; 0 uses available cores). With --aggregate, passing it proves on the CPU even when GPUs are present. One shared execution pool; prover threads are divided among lanes."
    "aggregate"; "Aiur: prove manifest claims and their joins on the aggregate controller (one lane per visible GPU, or --jobs CPU lanes without GPUs), check the root against the manifest's expected statement, and print it. Requires --ixe and --ixes. --lanes and --compress imply it."
    "report" : String; "Aiur: write per-part plans, timings and persisted proof addresses to this JSON file (with --ixes). With --aggregate/--lanes only the verified root is written; progress is the controller's `[lanes]` log."
    "shard-rows" : Nat; "Aiur: maximum rows per function/memory chip per trace shard (power of two; default 0, which lets the planner choose the largest shards within the RAM budget and, on CUDA, the device cell budget AIUR_TRACE_SHARD_MAX_CELLS, default 1.5e9, and 2^23 rows). Small caps multiply recursive verification work."
    "keep-going";       "Continue past failures and report them at the end instead of halting on the first."
    "texray";           "Stream per-phase `[texray]` timing/RSS lines (execute, witness, STARK stages) to stderr as each span closes."
    "ixe"   : String;   "Path to a serialized `.ixe` env. When set, the binary reads the env from disk instead of using the compiled-in Lean env. The file must carry a role binding: its claims are relative to it."
    "claim" : String;   "32-byte hex address of a persisted `Ix.Claim` in `~/.ix/store/`. When set, proves the persisted claim against the `--ixe` env (single proof, skips per-const iteration)."
    "ixes"  : String;   "Path to a `.ixes` shard manifest (with --ixe). By default, prove every shard's claim and print each proof's address; `ix verify --ixes` checks them and `ix aggregate` joins them. With --shard K or --shards: prove only those shards. With --aggregate, --lanes or --compress: also join the shard proofs into one root and print its address."
    "shard" : Nat;      "0-based shard index K (with --ixes and --ixe): prove that one shard's CheckEnv claim."
    "shards" : String;  "With --ixes and no --shard: prove only these leaves — `K`, `a-b`, or a comma list of those — in one process (one env load); every other leaf is carried over unchanged by --out-ixes."
    "shards-only";      "With --ixe and --ixes: prove each shard's claim and stop. This is the default; the flag makes it explicit and rejects --aggregate, --lanes and --compress."
    "out-ixes" : String; "Write the partition this run actually proved — splits included — as a `.ixes` manifest to this path: the manifest `ix verify --ixes` checks these proofs against, and the one the next run of this env should start from. Skipped if any shard failed."
    "binding-proof" : String; "With --lanes, --aggregate or --compress: a proof of the `binding` claim for the env's role binding (`ix prove-binding`), as a file or store address. Every claim then assumes its binding instead of validating it, and the controller discharges that condition once, at the root and before the root is wrapped, so the binding's roles are validated once per aggregate rather than in every claim. Multi-shard aggregates with ≥8 shards without --binding-proof or --no-assume-binding prove or reuse this automatically."
    "no-assume-binding"; "With --lanes, --aggregate or --compress: validate the environment's role binding inside every shard proof instead of automatically proving or reusing a single binding proof and discharging it at the aggregate root (the default from 2 shards on IxVM-C and from 8 shards with --ixvm-a)."
    "assume-binding";  "With --ixes: prove each shard's claim assuming the env's role binding meets the specifications (validator 4) instead of validating its roles in every shard proof. With --lanes, --aggregate or --compress it requires --binding-proof, which discharges the assumption at the root; otherwise `ix aggregate --binding-proof` discharges it, and `ix verify --binding-proof` checks the claims beside a proof of the binding claim."
    "exec-only";        "Execute each shard and measure its projected prover peak, splitting over-budget shards as usual, but never start a STARK. No proof is verified. Circuit-only assertions are skipped unless IX_AIUR_CIRCUIT_VERDICT=1."
    "trace-shards";     "With --shards-only, --shard or --shards (always on when aggregating): prove an over-budget shard as a batch of trace shards that each fit --max-ram, from one execution, instead of cutting it into parts; a shard no trace-shard count can fit stops the run rather than being cut. With --exec-only, reports the planned shard count and the heaviest shard's projected peak without proving."
    "retention" : String; "With --trace-shards: what the batch keeps between its two rounds — `retain` (every shard's stage 1, nothing recomputed), `regenerate` (headers only; each shard rebuilt for round two), or `auto` (default: retain when the RAM model says the retained batch fits --max-ram). Fixing it lets one plan be measured under both policies."
    "lanes" : Nat;      "With --ixes: prove on N GPUs using a shared execution pool (default with --aggregate or --compress: every visible GPU). --max-ram is the whole process's budget. Environment claims exceeding the 128 GiB record ceiling (AIUR_RECORD_MAX_BYTES overrides it) are bisected automatically. Rerunning resumes the checkpointed partition and completed proofs. --out-ixes writes the final partition. Prints the verified root address on stdout."
    "exec-jobs" : Nat;  "Optional cap on concurrent executions per lane (default 0: no cap beyond the available cores divided among the lanes). Memory decides how many run: with --aggregate/--lanes, up to 3 per GPU lane start as before; more start only while their predicted records (the `ix shard` record model, or the record --out-ixes measured last time), the records awaiting proof and one record share kept free for overshoot fit the record pool. Records and prover workspaces share --max-ram."
    "plan-only";        "Aiur: print selected manifest leaves and RAM reservations without execution."
    "skip-proven";      "With --ixes: before executing a leaf, look its claim up in the shard-proof index (`~/.ix/cache/formal-shard-proofs/<claim-digest>`); a recorded proof that decodes, bundles exactly that claim and verifies natively is reused — its address printed, nothing executed — instead of proving again. How a partially proved partition resumes after a refinement. Aggregation always resumes this way."
    "no-index";         "Neither read nor write the shard-proof index (every persisted proof is normally recorded there under its claim digest)."
    "compress" : String; "With --ixe and --ixes: shrink the aggregate root into a transparent STARK, `stark` (v6) or `stark-zk` (hiding v6-zk; `stark-128` and `stark-128-zk` are accepted as aliases), as `ix compress` does, and print the new proof's address after the root's. KZG/SNARK output (`kzg`, `plonk`, `groth16`) is refused: it needs `ix compress --aiur-stages` on the printed root, a legacy pairing endpoint not supported in production."
    "compact"; "With --compress stark / stark-zk: use ULTRA_COMPACT_400KB_ZK (lb=4, q=55, qpow=30 for --1hop; ULTRA_COMPACT_400KB_ZK_LB5 lb=5, q=44, qpow=30 for multi-hop; mla=3, lfp=8), the default; overrides IX_AIUR_SHRINK_FAST_POW."
    "balanced"; "With --compress stark / stark-zk: use COMPACT_400KB_BALANCED (lb=4, q=58, qpow=28 for --1hop; COMPACT_400KB_BALANCED_LB5 lb=5, q=45, qpow=28 for multi-hop; mla=3, lfp=8) instead of the default ULTRA_COMPACT_400KB_ZK."
    "spill-dir" : String; "With --compress stark / stark-zk: directory for disk-backed LDE matrix spilling (overrides IX_SHRINK_SPILL_DIR)."
    "1hop"; "With --compress stark / stark-zk: use the 1-hop wide compiled-trace-v1 shrinker (~5 MiB) instead of the default multi-hop lean-tiling2-v1 shrinker (~400 KiB)."
    "tiling2-bundle" : String; "With --compress stark / stark-zk: directory containing the lean-tiling2-v1 multi-hop bundle (`bundle.json`; overrides IX_TILING2_BUNDLE_DIR and .lake/aiur/tiling2-4hop)."
    "dev-keys"; "With --compress (unpinned development shrinker keys, as `ix compress --dev-keys` does; only `ix verify --dev-keys` accepts the result) or with an explicit custom compiled IxVM-C override (--ixvm-compiled, --aiur-artifact, or non-pinned IX_IXVM_COMPILED_ARTIFACT). Bare --dev-keys cannot bypass the committed ixvm-c pin and is unsupported with --ixvm-a (not production-secure)."
    "max-ram" : Nat;    "Aiur: the whole process's RAM budget in GiB, across all --jobs or --lanes (default: 80% of the smaller of physical RAM and the static cgroup limit). Pass it only to prove under less, such as a harness's cgroup limit."

  ARGS:
    ...names : String; "Fully-qualified Lean.Name(s) to prove. With none, iterate every named constant in the env (sorted)."
]

end
