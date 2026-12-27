module

public import Cli
public import Ix.Address
public import Ix.Store
public import Ix.Cli.ConstsFile

/-! # Shared CLI Options, Flag Groups, and Command Combinators (`Ix.Cli.Options`)

Single source of truth for:
- Standard exit codes (`0` ok, `1` runtime/verification failure, `2` CLI usage error);
- Global `--store` flag propagation and `runCli` dispatcher;
- Shared `Cli.Flag` arrays (backend, aggregation, verifier artifacts, Endpoint 1
  STARK compression, claim policy, kernel limits, legacy pairing, benchmark output);
- Typed option records parsed once from `Cli.Parsed` so prover/verifier/aggregator
  drivers consume validated values instead of re-reading raw flag strings;
- Shared atomic file-writing and hex-address / name-prefix parsing helpers.
-/

public section

namespace Ix.Cli.Options

/-- Standard CLI exit codes across `ix` and `ixck`. -/
def exitOk : UInt32 := 0
def exitError : UInt32 := 1
def exitUsage : UInt32 := 2
/-- Partial or uncertified check (e.g. `ixck` with `--consts` or `--max`, `ix compile --allow-partial`,
    `ix check vm` without `IX_AIUR_CIRCUIT_VERDICT=1`, or `ix legacy setup --dev-srs`). -/
def exitPartial : UInt32 := 4
/-- Merkle inclusion checked only against an unauthenticated `--root` or `--table` (no `--proof`). -/
def exitUnauthenticatedRoot : UInt32 := 6

/-! ## Shared `Cli.Flag` Constructors & Groups -/

def strFlag (longName description : String) (shortName? : Option String := none) : Cli.Flag :=
  { shortName?, longName, description, type := String }

def natFlag (longName description : String) (shortName? : Option String := none) : Cli.Flag :=
  { shortName?, longName, description, type := Nat }

def boolFlag (longName description : String) (shortName? : Option String := none) : Cli.Flag :=
  Cli.Flag.paramless shortName? longName description

def strArrayFlag (longName description : String) (shortName? : Option String := none) : Cli.Flag :=
  { shortName?, longName, description, type := Array String }

/-- Global store directory override flag, attached recursively to every command. -/
def storeFlag : Cli.Flag :=
  strFlag "store" "Content-addressed store directory (overrides IX_STORE_DIR and ~/.ix/store)."

def outFlag (description : String) : Cli.Flag :=
  strFlag "out" description (shortName? := some "o")

def verboseFlag (description : String := "Print verbose diagnostic output.") : Cli.Flag :=
  boolFlag "verbose" description (shortName? := some "v")

def jsonFlag (description : String := "Print machine-readable JSON to stdout.") : Cli.Flag :=
  boolFlag "json" description

def ixonFlag (description : String := "Emit canonical IxON ToolReport (E9 0F 00 06) to stdout.") : Cli.Flag :=
  boolFlag "ixon" description

/-- Benchmark row file output flags (distinct from `--json`, which prints to stdout). -/
def benchOutFlags : Array Cli.Flag := #[
  strFlag "bench-out" "Write one `Ix.Benchmark.Results` JSON row to this file.",
  strFlag "bench-name" "Row key for `--bench-out` (default: input stem or `env`)."
]

/-- Shared IxCK kernel resource-limit flags (`compile`, `check kernel` / `ixck check`, `ixck verify-host`). -/
def kernelLimitFlags : Array Cli.Flag := #[
  strFlag "workers" "Requested workers (>0; else IX_KERNEL_WORKERS, else LEAN_NUM_THREADS or CPU count).",
  strFlag "max-records" "Kernel limit: record count (else IX_KERNEL_MAX_RECORDS; default 4194304).",
  strFlag "max-blobs" "Kernel limit: blob count (else IX_KERNEL_MAX_BLOBS; default 4194304).",
  strFlag "max-total-bytes" "Kernel limit: total payload bytes (else IX_KERNEL_MAX_TOTAL_BYTES; default 17179869184).",
  strFlag "max-record-bytes" "Kernel limit: one record's payload bytes (else IX_KERNEL_MAX_RECORD_BYTES; default 268435456).",
  strFlag "max-record-univ-nodes" "Kernel limit: one record's expanded universe nodes (else IX_KERNEL_MAX_RECORD_UNIV_NODES; default 67108864).",
  strFlag "max-depth" "Kernel limit: term recursion depth (else IX_KERNEL_MAX_DEPTH; default 16384).",
  strFlag "level-budget" "Kernel limit: work budget per universe-level comparison (else IX_KERNEL_LEVEL_BUDGET; default 65536)."
]

/-- Shared IxVM backend & compiled-artifact pin flags (`check vm`, `prove *`, `aggregate`, `compress`, `verify`, `dev codegen`).
Bypass flags (`--allow-uncertified-ixvm`, `--dev-keys`) are confined strictly to `ixvmDevFlags` under `ix dev`. -/
def ixvmBackendFlags : Array Cli.Flag := #[
  strFlag "backend" "IxVM backend: `ixvm-c` (default, certified compiled IxVM) or `ixvm-a` (isolated hand-authored Aiur IxVM).",
  strFlag "aiur-artifact" "Explicit exported IxVM `.ixa` artifact path (overrides cache/build).",
  strFlag "aiur-artifact-digest" "Pin the 64-hex BLAKE3 digest of `--aiur-artifact`.",
  strFlag "ixvm-compiled" "Override the default compiled IxVM-C `.ixa` artifact (`ixcc-aiur --certified-build --preset ixvm`); verifies `<path>.pin.json` fail-closed.",
  strFlag "ixvm-compiled-pin" "Explicit `ixcc-aiur-pin/1` JSON pin file (default: `<--ixvm-compiled>.pin.json`).",
  strFlag "ixvm-compiled-pin-digest" "Pin the 64-hex BLAKE3 digest of the `.ixa.pin.json` file bytes.",
  strFlag "ixvm-compiled-digest" "Pin the 64-hex BLAKE3 digest of the compiled IxVM-C `.ixa` bytes.",
  strFlag "ixvm-compiled-vk-digest" "Pin the 64-hex BLAKE3 digest of the compiled IxVM-C Pure Protocol v7 verifying key.",
  natFlag "ixvm-compiled-entry" "Pin the compiled IxVM-C entry function index."
]

/-- Developer-only IxVM / outer-key bypass flags — confined strictly to `ix dev` (never exposed on release commands). -/
def ixvmDevFlags : Array Cli.Flag := #[
  boolFlag "allow-uncertified-ixvm" "DEV ONLY: opt in to an uncertified compiled IxVM-C or frontend artifact (not covered by soundness theorems).",
  boolFlag "dev-keys" "DEV ONLY: allow unpinned development shrinker keys or an explicit custom compiled IxVM-C / frontend override (not production-secure)."
]

/-- Shared certified frontend artifact & verifying-key pin flags (`prove elab`, `verify`). -/
def frontendArtifactFlags : Array Cli.Flag := #[
  strFlag "frontend-artifact" "Path to a compiled certified frontend `.ixa` artifact (`verifyParsePure`, `verifyElabStxPure`, `verifyElabPure`, or `verifyElabIxonLitePure`).",
  strFlag "frontend-pin" "Explicit `ixcc-aiur-pin/1` JSON provenance pin for a certified frontend artifact (default: `<--frontend-artifact>.pin.json`).",
  strFlag "frontend-pin-digest" "Pin the 64-hex BLAKE3 digest of `--frontend-pin` bytes.",
  strFlag "frontend-digest" "Pin the 64-hex BLAKE3 digest of `--frontend-artifact` bytes.",
  strFlag "frontend-vk" "Pure-Lean zero-FFI verification using raw Pure Protocol v7 frontend verifying key (file or 64-hex store address).",
  strFlag "frontend-vk-digest" "Pin the 64-hex BLAKE3 digest of the frontend Pure Protocol v7 verifying key.",
  natFlag "frontend-entry" "Pin the frontend entry function index (`IxVM::verify_claim`).",
  strFlag "frontend-circuit" "Explicit certified frontend circuit selector: `parse`, `elab-stx`, `elab`, or `ixon-lite` (auto-selected from claim if omitted)."
]

/-- Shared recursive aggregation backend & mode flags (`prove env`, `aggregate`, `compress`, `verify`, `dev codegen`). -/
def aggrBackendFlags : Array Cli.Flag := #[
  strFlag "aggr-artifact" "Explicit formal aggregation `.ixa` artifact path.",
  strFlag "aggr-artifact-digest" "Pin the 64-hex BLAKE3 digest of `--aggr-artifact`.",
  strFlag "aggr-mode" "Aggregation circuit kind=0 mode: `fixed` (FixedIxvmKeyV7, default when `aggregation-v7-c` / `aggregation-v7-a` is pinned) or `dynamic` (dynamic `MultiStark::ix_aggr_v7`)."
]

/-- Shared recursive verifier artifact override flags (`prove env`, `compress`, `verify`, `dev codegen`). -/
def verifierArtifactFlags : Array Cli.Flag := #[
  strFlag "verifier-artifact" "Explicit recursive verifier `.ixa` artifact path.",
  strFlag "verifier-artifact-digest" "Pin the 64-hex BLAKE3 digest of `--verifier-artifact`."
]

/-- Developer-only custom outer STARK verification pin flags (`ix dev verify` only; release `ix verify` uses committed bundled pins). -/
def outerVerifyFlags : Array Cli.Flag := #[
  strFlag "outer-vk" "DEV ONLY: explicit compact outer verifying key file or 64-hex store address for custom `lean-tiling2-v1` chains.",
  strFlag "outer-vk-digest" "DEV ONLY: pin the 64-hex BLAKE3 digest of `--outer-vk` bytes.",
  strFlag "outer-meta" "DEV ONLY: explicit outer metadata IxON ArtifactPin (E9 12 00 06) or legacy JSON file, or 64-hex store address, for custom `lean-tiling2-v1` chains.",
  strFlag "outer-meta-digest" "DEV ONLY: pin the 64-hex BLAKE3 digest of `--outer-meta` bytes."
]

/-- Shared Endpoint 1 STARK compression flags (`compress` and `prove env --compress`). -/
def ep1CompressFlags : Array Cli.Flag := #[
  strFlag "mode" "Endpoint 1 Pure Protocol v7 STARK/CertiWHIR mode: `stark` (default, transparent Pure v7) or `stark-zk` (hiding Pure v7-zk + CertiWHIR).",
  strFlag "profile" "Outer FRI profile: `compact` (default: q=55/qpow=30 at lb=4; q=44/qpow=30 at lb=5), `balanced` (q=58/qpow=28; lb=5 q=45/qpow=28), or `fast` (q=62/qpow=24; lb=5 q=47/qpow=24).",
  natFlag "hops" "Endpoint 1 shrinking hop count (default: 1 for fast ~5 MiB 1-hop `compiled-trace-v1`; pass 4 or `--tiling2-bundle` / IX_TILING2_BUNDLE_DIR for < 500 KiB multi-hop `lean-tiling2-v1`).",
  strFlag "tiling2-bundle" "Directory containing a `lean-tiling2-v1` multi-hop bundle (`bundle.json`; overrides IX_TILING2_BUNDLE_DIR and selects multi-hop shrinking).",
  strFlag "spill-dir" "Directory for disk-backed outer LDE spilling (overrides IX_SHRINK_SPILL_DIR; `none` disables).",
  natFlag "gpu-device" "CUDA device index (requires a CUDA build)."
]

/-- Shared fail-closed claim-policy flags (`compress` and `verify`). -/
def claimPolicyBaseFlags : Array Cli.Flag := #[
  strFlag "binding-env" "Path to a `.ixe` supplying role-table bytes for pinned literal-support checks and diagnostic off-circuit kernel table admission.",
  boolFlag "allow-custom-binding" "Accept a non-default role binding without `--binding-proof`, or a custom literal class.",
  boolFlag "allow-custom-literal-support" "With `--binding-proof`, allow custom literal-support bindings (keeps `True` and `True.intro` pinned; prints warning).",
  boolFlag "allow-axioms" "Accept claims carrying user axioms.",
  boolFlag "allow-assumed-binding" "Accept claims that assume their role binding without discharging it.",
  boolFlag "allow-assumptions" "Accept claims with undischarged typing assumptions."
]

/-- Additional claim-policy gates specific to `ix verify`. -/
def claimPolicyVerifyExtraFlags : Array Cli.Flag := #[
  boolFlag "require-theorem" "Fail closed if verification reports `theorem: none`.",
  boolFlag "allow-eval-claim" "Accept `eval` claims and Mode-2 `EvalDischargedClaim` roots (no normal-form guarantee).",
  boolFlag "allow-reveal-claim" "Accept `reveal` claims (no typing guarantee).",
  boolFlag "allow-contains-claim" "Accept `contains` claims (no typing guarantee).",
  boolFlag "allow-binding-claim" "Accept standalone `binding` claims (no typing guarantee)."
]

/-- Developer-only prover-chosen dynamic-circuit allowlist flags (`ix dev verify` only). -/
def claimPolicyDevDynamicFlags : Array Cli.Flag := #[
  strArrayFlag "allow-dynamic-circuit" "DEV ONLY: allowlist entry `VK:ENTRY:NIN:NOUT` for Tier-1 dynamic-link claims.",
  strArrayFlag "allow-linked-circuit" "DEV ONLY: allowlist entry `VK:ENTRY[:ixonAddrPair]:TARGET:CERT:EVAL` for Mode-3a linked claims."
]

/-- Legacy BLS12-381 pairing flags — confined strictly to `ix legacy` (BN254/EP3 removed in Ix 0.6.0). -/
def legacyPairingFlags : Array Cli.Flag := #[
  strFlag "aiur-stages" "Legacy `ix-aiur-stages-v1` manifest path.",
  strFlag "aiur-stages-digest" "Pin the 64-hex BLAKE3 digest of `--aiur-stages` manifest bytes.",
  strFlag "aiur-chain" "Retired legacy pairing chain manifest path.",
  strFlag "aiur-chain-digest" "Pin the 64-hex BLAKE3 digest of `--aiur-chain` manifest bytes.",
  strFlag "aiur-gl" "Retired legacy CompressGL compiler artifact path.",
  strFlag "aiur-gl-digest" "Pin the 64-hex BLAKE3 digest of `--aiur-gl` bytes.",
  strFlag "aiur-kzg-key" "Retired legacy CompressGL KZG verifier key path.",
  strFlag "aiur-kzg-key-digest" "Pin the 64-hex BLAKE3 digest of `--aiur-kzg-key` bytes.",
  natFlag "aiur-max-log-height" "Retired legacy CompressGL max log height (default 24, range 1..28).",
  natFlag "aiur-quotient-degree" "Retired legacy CompressGL quotient degree (default 2).",
  boolFlag "dev-srs" "Use known-trapdoor development KZG SRS (not production-secure).",
  strFlag "curve" "Legacy pairing curve: `bls12-381` (default; BN254/EP3 was removed in Ix 0.6.0).",
  boolFlag "bls12-381" "Shorthand for `--curve bls12-381`."
]

/-! ## `Cli.Cmd` Combinators & Global Dispatcher -/

/-- Append `extra` flags to `c`, skipping any flag whose `longName` is already present. -/
def withFlags (c : Cli.Cmd) (extra : Array Cli.Flag) : Cli.Cmd :=
  let merged := extra.foldl (init := c.meta.flags) fun acc f =>
    if acc.any (·.longName == f.longName) then acc else acc.push f
  .init { c.meta with flags := merged } c.run c.subCmds c.extension?

/-- Rename a command (and optionally replace its description) without mutating handlers or subcommands. -/
def renameCmd (c : Cli.Cmd) (newName : String) (newDesc? : Option String := none) : Cli.Cmd :=
  .init { c.meta with
      name := newName
      description := newDesc?.getD c.meta.description }
    c.run c.subCmds c.extension?

/-- Recursively refresh `parentNames` across a command tree after wrapping/renaming. -/
partial def fixParentNames (c : Cli.Cmd) (parents : Array String := #[]) : Cli.Cmd :=
  let nextParents := parents.push c.meta.name
  let subCmds := c.subCmds.map (fixParentNames · nextParents)
  .init { c.meta with parentNames := parents } c.run subCmds c.extension?

/-- Recursively attach `--store` to `c` and every subcommand. -/
partial def withGlobalStoreFlag (c : Cli.Cmd) : Cli.Cmd :=
  let c' := withFlags c #[storeFlag]
  .init c'.meta c'.run (c'.subCmds.map withGlobalStoreFlag) c'.extension?

/-- Construct a help-printing subcommand group (symmetric namespace command). -/
def mkGroupCmd (name description : String) (subCmds : Array Cli.Cmd)
    (version? : Option String := none) : Cli.Cmd :=
  let cmdMeta : Cli.Cmd.Meta :=
    Cli.Cmd.Meta.addHelpAndVersionFlags
      { name
        parentNames := #[]
        version?
        description
        furtherInformation? := none
        flags := #[]
        positionalArgs := #[]
        variableArg? := none }
  let c := Cli.Cmd.init
    cmdMeta
    (fun p => do p.printHelp; return 0)
    subCmds
    none
  fixParentNames c

/-- Peel off any leading global `--store <dir>` or `--store=<dir>` passed before a subcommand. -/
private def peelLeadingStore (args : List String) : Except String (Option String × List String) :=
  go args none
where
  go : List String → Option String → Except String (Option String × List String)
    | "--store" :: dir :: rest, _ =>
      if dir.isEmpty then .error "--store requires a non-empty directory path"
      else go rest (some dir)
    | "--store" :: [], _ =>
      .error "--store requires a directory argument"
    | arg :: rest, acc =>
      if let some val := arg.dropPrefix? "--store=" then
        let dir := val.toString
        if dir.isEmpty then .error "--store requires a non-empty directory path"
        else go rest (some dir)
      else
        .ok (acc, arg :: rest)
    | [], acc => .ok (acc, [])

/-- Whether `args` invokes a verification subcommand (`verify`, `dev verify`, or
`legacy verify`), ignoring global `--store <dir>` / `--store=<dir>` before or
between subcommand tokens. -/
def isVerifyInvocation (args : List String) : Bool :=
  match peelLeadingStore args with
  | .ok (_, "verify" :: _) => true
  | .ok (_, "dev" :: rest) | .ok (_, "legacy" :: rest) =>
    match peelLeadingStore rest with
    | .ok (_, "verify" :: _) => true
    | _ => false
  | _ => false

/-- Unified CLI runner for `ix`, `ixck`, and `ix-compile`:
- Supports global `--store <dir>` both before and after subcommands;
- Prints help on empty args, `--help`, and `--version` (exit `0`);
- Exits `2` (`exitUsage`) on all CLI parse/validation errors. -/
def runCli (root : Cli.Cmd) (args : List String) : IO UInt32 := do
  let root := fixParentNames (withGlobalStoreFlag root)
  let (leadingStore?, rest) ← match peelLeadingStore args with
    | .ok pair => pure pair
    | .error err =>
      root.printError err
      return exitUsage
  if rest.isEmpty then
    root.printHelp
    return exitOk
  match root.process rest with
  | .ok (cmd, parsed) =>
    if parsed.hasFlag "help" then
      parsed.printHelp
      return exitOk
    if parsed.cmd.meta.hasVersion && parsed.hasFlag "version" then
      parsed.printVersion!
      return exitOk
    let store? := (parsed.flag? "store").map (·.as! String) |>.orElse fun _ => leadingStore?
    if let some dir := store? then
      if dir.isEmpty then
        parsed.printError "--store requires a non-empty directory path"
        return exitUsage
      Store.setStoreDirOverride (some ⟨dir⟩)
    else
      Store.setStoreDirOverride none
    cmd.run parsed
  | .error (cmd, err) =>
    cmd.printError err
    return exitUsage

/-! ## Typed Option Records & Parsers -/

inductive IxvmBackend where
  | ixvmC
  | ixvmA
  deriving BEq, Repr, Inhabited

def parseBackend (p : Cli.Parsed) : Except String IxvmBackend :=
  match (p.flag? "backend").map (·.as! String) with
  | none | some "ixvm-c" => .ok .ixvmC
  | some "ixvm-a" => .ok .ixvmA
  | some other => .error s!"invalid --backend '{other}': expected `ixvm-c` or `ixvm-a`"

inductive AggrMode where
  | fixed
  | dynamic
  deriving BEq, Repr, Inhabited

def parseAggrMode (p : Cli.Parsed) : Except String (Option AggrMode) :=
  match (p.flag? "aggr-mode").map (·.as! String) with
  | none => .ok none
  | some "fixed" => .ok (some .fixed)
  | some "dynamic" => .ok (some .dynamic)
  | some other => .error s!"invalid --aggr-mode '{other}': expected `fixed` or `dynamic`"

inductive CompressMode where
  | stark
  | starkZk
  deriving BEq, Repr, Inhabited

def CompressMode.isZk : CompressMode → Bool
  | .stark => false
  | .starkZk => true

def CompressMode.label : CompressMode → String
  | .stark => "stark"
  | .starkZk => "stark-zk"

def parseCompressMode (p : Cli.Parsed) : Except String CompressMode :=
  match (p.flag? "mode").map (·.as! String) with
  | none | some "stark" => .ok .stark
  | some "stark-zk" => .ok .starkZk
  | some other => .error s!"invalid --mode '{other}': expected `stark` or `stark-zk`"

inductive CompressProfile where
  | compact
  | balanced
  | fast
  deriving BEq, Repr, Inhabited

def CompressProfile.label : CompressProfile → String
  | .compact => "compact"
  | .balanced => "balanced"
  | .fast => "fast"

/-- Wire selector passed to Rust FFI (`0 = balanced`, `1 = compact`, `2 = fast`). -/
def CompressProfile.code : CompressProfile → UInt8
  | .balanced => 0
  | .compact => 1
  | .fast => 2

def parseCompressProfile (p : Cli.Parsed) : Except String CompressProfile :=
  match (p.flag? "profile").map (·.as! String) with
  | none | some "compact" => .ok .compact
  | some "balanced" => .ok .balanced
  | some "fast" => .ok .fast
  | some other => .error s!"invalid --profile '{other}': expected `compact`, `balanced`, or `fast`"

/-- Validated IxVM backend and artifact/pin override options. -/
structure BackendOptions where
  backend : IxvmBackend := .ixvmC
  aiurArtifact : Option String := none
  aiurArtifactDigest : Option String := none
  ixvmCompiled : Option String := none
  ixvmCompiledPin : Option String := none
  ixvmCompiledPinDigest : Option String := none
  ixvmCompiledDigest : Option String := none
  ixvmCompiledVkDigest : Option String := none
  ixvmCompiledEntry : Option Nat := none
  allowUncertifiedIxvm : Bool := false
  devKeys : Bool := false
  deriving Repr, Inhabited

def BackendOptions.isIxvmA (o : BackendOptions) : Bool :=
  o.backend == .ixvmA

def BackendOptions.hasCompiledModifier (o : BackendOptions) : Bool :=
  o.ixvmCompiled.isSome || o.ixvmCompiledPin.isSome || o.ixvmCompiledPinDigest.isSome ||
  o.ixvmCompiledDigest.isSome || o.ixvmCompiledVkDigest.isSome || o.ixvmCompiledEntry.isSome ||
  o.allowUncertifiedIxvm

def BackendOptions.parse (p : Cli.Parsed) : Except String BackendOptions := do
  let backend ← parseBackend p
  let opts : BackendOptions := {
    backend
    aiurArtifact := (p.flag? "aiur-artifact").map (·.as! String)
    aiurArtifactDigest := (p.flag? "aiur-artifact-digest").map (·.as! String)
    ixvmCompiled := (p.flag? "ixvm-compiled").map (·.as! String)
    ixvmCompiledPin := (p.flag? "ixvm-compiled-pin").map (·.as! String)
    ixvmCompiledPinDigest := (p.flag? "ixvm-compiled-pin-digest").map (·.as! String)
    ixvmCompiledDigest := (p.flag? "ixvm-compiled-digest").map (·.as! String)
    ixvmCompiledVkDigest := (p.flag? "ixvm-compiled-vk-digest").map (·.as! String)
    ixvmCompiledEntry := (p.flag? "ixvm-compiled-entry").map (·.as! Nat)
    allowUncertifiedIxvm := p.hasFlag "allow-uncertified-ixvm"
    devKeys := p.hasFlag "dev-keys"
  }
  if opts.isIxvmA && opts.hasCompiledModifier then
    throw "--backend ixvm-a cannot be combined with compiled IxVM-C flags (--ixvm-compiled*, --allow-uncertified-ixvm)"
  return opts

/-- Validated Endpoint 1 STARK compression options shared between `ix compress` and `ix prove env --compress`. -/
structure Ep1CompressOptions where
  mode : CompressMode := .stark
  profile : CompressProfile := .compact
  hops : Option Nat := none
  tiling2Bundle : Option String := none
  spillDir : Option String := none
  gpuDevice : Option Nat := none
  devKeys : Bool := false
  deriving Repr, Inhabited

def Ep1CompressOptions.parse (p : Cli.Parsed) : Except String Ep1CompressOptions := do
  let mode ← parseCompressMode p
  let profile ← parseCompressProfile p
  let hops := (p.flag? "hops").map (·.as! Nat)
  if let some h := hops then
    if h == 0 || h > 8 then
      throw s!"--hops must be between 1 and 8 (got {h})"
  let tiling2Bundle := (p.flag? "tiling2-bundle").map (·.as! String)
  if hops == some 1 && tiling2Bundle.isSome then
    throw "--hops 1 cannot be combined with --tiling2-bundle"
  return {
    mode
    profile
    hops
    tiling2Bundle
    spillDir := (p.flag? "spill-dir").map (·.as! String)
    gpuDevice := (p.flag? "gpu-device").map (·.as! Nat)
    devKeys := p.hasFlag "dev-keys"
  }

/-! ## Shared Parsing & Atomic I/O Helpers -/

/-- Parse a 64-character hex `Address` with a contextual error label. -/
def parseHexAddr (label raw : String) : Except String Address :=
  match Address.fromString raw with
  | some a => .ok a
  | none => .error s!"invalid {label} address (expected 64 hex characters): {raw}"

/-- Parse a 64-character hex `Address` in `IO`. -/
def parseHexAddrIO (label raw : String) : IO Address :=
  IO.ofExcept (parseHexAddr label raw)

/-- Parse a comma-separated list of `Lean.Name` prefixes (replaces retired `ValidateCmd.parsePrefixes`). -/
def parsePrefixes (s : String) : List Lean.Name :=
  (Ix.Cli.ConstsFile.parseCommaList s).toList.map String.toName

/-- Atomically write binary bytes via a PID+timestamped sibling temp file and rename. -/
def writeAtomic (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  if let some parent := path.parent then
    if !parent.toString.isEmpty then
      IO.FS.createDirAll parent
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let tmp : System.FilePath := s!"{path}.tmp.{pid}.{stamp}"
  IO.FS.writeBinFile tmp bytes
  IO.FS.rename tmp path

/-- Atomically write UTF-8 text via `writeAtomic`. -/
def writeAtomicString (path : System.FilePath) (content : String) : IO Unit :=
  writeAtomic path content.toUTF8

end Ix.Cli.Options

end
