module
public import Cli
public import Ix.Cli.Compression
public import Ix.Cli.CompressionCmd
public import Ix.Cli.StarkShrinker
public import Ix.Cli.FormalAggregate
public import Ix.Cli.FormalCompress
public import Ix.Cli.AiurCompression
public import Ix.Cli.ClaimPolicy

/-! `ix compress`: compress a formal aggregate root and keep its claim.

- `--stark` / `--stark-zk` (aliases `--stark-128` / `--stark-128-zk`) shrink the root into an `IXSTARK6\0` v3
  STARK with the Lean-compiled Aiur shrinker (`CheckEnv` and `Catalog` roots).
- KZG/SNARK output runs through the Aiur compression stages
  (`--aiur-stages`, `Ix.Cli.AiurStages`, dispatched before this module), or
  through the Aiur `CompressGL` stage (`--aiur-gl`) or GL-to-BN chain
  (`--aiur-chain`): the pairing endpoints, legacy demonstrations not supported in
  production (`AiurCompression.legacyPairingNotice`). No released stage manifest is
  bundled, so a KZG/SNARK request without one of them fails before any proof is read. -/

public section
namespace Ix.Cli.CompressCmd

/-- Selected compression output and its setup policy. -/
structure Options where
  curve : String := "bn254"
  /-- `some zk` shrinks into an Endpoint 1 STARK (`--stark-zk` when `zk`);
  `none` compresses to KZG through `aiur`. -/
  stark : Option Bool := none
  compact : Bool := true
  devKzgSrs : Bool := false
  out : Option String := none
  fresh : Bool := false
  aiur : Option AiurCompression.Options := none
  /-- Shrink with unpinned development keys (`--dev-keys`) and mark the proof
  as a development proof. -/
  devKeys : Bool := false
  /-- Optional directory for disk-backed LDE spilling during `--stark` / `--stark-zk`
  proving (`--spill-dir`, or `IX_SHRINK_SPILL_DIR`; production `lb=4` proving
  spills automatically to NVMe or `~/.ix/cache/stark-spill` unless disabled). -/
  spillDir : Option String := none
  /-- Use the 1-hop wide `compiled-trace-v1` (~5 MiB) shrinker (default in 0.5, IX-26);
  pass `--multihop` (or `--tiling2-bundle`) to select multi-hop `lean-tiling2-v1` (~400 KiB). -/
  oneHop : Bool := true
  /-- Explicit opt-in to multi-hop `lean-tiling2-v1` (~400 KiB) shrinking (`--multihop`). -/
  multiHop : Bool := false
  /-- Optional directory containing a `lean-tiling2-v1` multi-hop bundle
  (`bundle.json`, default `IX_TILING2_BUNDLE_DIR` or `.lake/aiur/tiling2-4hop`). -/
  tiling2Bundle : Option String := none

/-- Resolve `--curve`, `--bn254`, and `--bls12-381` flags cleanly, rejecting
conflicting or unknown curve selections. -/
def resolveCurve (p : Cli.Parsed) : Except String String := do
  let hasBn := p.hasFlag "bn254"
  let hasBls := p.hasFlag "bls12-381"
  if hasBn && hasBls then
    throw "choose at most one of --bn254 and --bls12-381"
  let explicit? := (p.flag? "curve").map (·.as! String)
  let normalized? ← match explicit? with
    | none => pure none
    | some "bn254" => pure (some "bn254")
    | some "bls12-381" | some "bls12_381" => pure (some "bls12-381")
    | some other =>
      throw s!"unknown compression curve {other}: expected bn254 or bls12-381"
  match hasBn, hasBls, normalized? with
  | true, false, some "bls12-381" => throw "--bn254 conflicts with --curve bls12-381"
  | false, true, some "bn254" => throw "--bls12-381 conflicts with --curve bn254"
  | false, true, _ => pure "bls12-381"
  | true, false, _ => pure "bn254"
  | false, false, some c => pure c
  | false, false, none => pure "bn254"
  | true, true, _ => throw "choose at most one of --bn254 and --bls12-381"

def outputDirectory (opts : Options) (addr : Address) : IO String := do
  match opts.out with
  | some path => return path
  | none => return ((← StoreIO.toIO Store.getHomeDir) / ".ix/compression" / toString addr).toString

/-- `stark` / `stark-zk` (`ix prove --compress`; `stark-128` / `stark-128-zk` are accepted as
aliases): the STARK mode, as `Options.stark`. A KZG/SNARK output needs the Aiur stages, which
`ix prove` does not run. -/
def finalOf : String → Except String Bool
  | "stark" | "stark-128" => .ok false
  | "stark-zk" | "stark-128-zk" => .ok true
  | "kzg" | "plonk" | "groth16" =>
    .error s!"{Compression.stagesRequired}; prove with --aggregate and compress the printed root \
      with `ix compress --aiur-stages`"
  | other => .error s!"unknown compression output {other}: expected stark or stark-zk"

/-- Whether `IX_AIUR_SHRINK_FAST_POW` selects the low-PoW outer FRI profile. -/
def fastPowRequested : IO Bool := do
  return (← IO.getEnv "IX_AIUR_SHRINK_FAST_POW") matches some "1" | some "true" | some "TRUE"

/-- Resolve the outer FRI `compact` mode from `--compact`, `--balanced`, and
`IX_AIUR_SHRINK_FAST_POW`. Defaults to `true` (`ULTRA_COMPACT_400KB_ZK`) unless
`--balanced` is passed or `IX_AIUR_SHRINK_FAST_POW` is set without an explicit
`--compact`. -/
def resolveCompact (p : Cli.Parsed) : IO Bool := do
  if p.hasFlag "compact" then
    return true
  if p.hasFlag "balanced" then
    return false
  return !(← fastPowRequested)

/-- Check what can be checked before proving: the options are consistent and,
for KZG, the Aiur artifacts, keys and setup agree. Returns the setup
description. -/
def preflight (p : Cli.Parsed) (opts : Options) : IO String := do
  FormalAiur.rejectIxvmACompiledConflict p
  if FormalAiur.compiledIxvmSelected p then
    for flag in #["aiur-gl", "aiur-chain", "aiur-stages", "aiur-stages-blake3"] do
      if p.hasFlag flag then
        throw <| IO.userError s!"legacy pairing flag --{flag} cannot be combined with the \
          default compiled IxVM (IxVM-C) backend; pass --ixvm-a for legacy pairing \
          compression"
    if opts.aiur.isSome then
      throw <| IO.userError "legacy Aiur pairing compression flags cannot be combined with the \
        default compiled IxVM (IxVM-C) backend; pass --ixvm-a for legacy pairing \
        compression"
  if opts.devKeys && opts.stark.isNone then
    throw <| IO.userError "--dev-keys requires --stark or --stark-zk"
  if opts.compact && opts.stark.isNone then
    throw <| IO.userError "--compact requires --stark or --stark-zk"
  if opts.spillDir.isSome && opts.stark.isNone then
    throw <| IO.userError "--spill-dir requires --stark or --stark-zk"
  if FormalAiur.compiledIxvmSelected p && opts.stark.isNone then
    throw <| IO.userError "default compiled IxVM (IxVM-C) compression requires --stark or \
      --stark-zk (pass --ixvm-a for legacy pairing endpoints)"
  if let some zk := opts.stark then
    if p.hasFlag "compact" && p.hasFlag "balanced" then
      throw <| IO.userError "choose at most one of --compact and --balanced"
    if opts.aiur.isSome then
      throw <| IO.userError "--aiur-gl / --aiur-chain cannot be combined with --stark / --stark-zk"
    if p.hasFlag "curve" || p.hasFlag "bn254" || p.hasFlag "bls12-381" then
      throw <| IO.userError "--curve, --bn254 and --bls12-381 are not used with --stark / --stark-zk"
    if opts.devKzgSrs || opts.fresh || opts.out.isSome then
      throw <| IO.userError "--dev-kzg-srs, --fresh and --out are not used with --stark / --stark-zk"
    if p.hasFlag "1hop" && (opts.multiHop || opts.tiling2Bundle.isSome) then
      throw <| IO.userError "--1hop cannot be combined with --multihop or --tiling2-bundle"
    -- The Johnson figures are classical query-phase estimates, not theorems about the shipped
    -- verifier; 32-byte BLAKE3 gives about 85-bit post-quantum collision resistance.
    let loweringDesc := if opts.oneHop then
        "1-hop compiled-trace-v1 (~5 MiB)"
      else
        "multi-hop lean-tiling2-v1 (~400 KiB)"
    let paramsDesc := if opts.compact then
        s!"CheckEnv: Lean-compiled Aiur ULTRA_COMPACT_400KB_ZK ({loweringDesc}, IXSTARK6 v3, lb=4, q=55, qpow=30, mla=3, lfp=8, compact-v1, 137.53b classical Johnson query-phase estimate); Catalog roots use the same configuration"
      else
        s!"CheckEnv: Lean-compiled Aiur COMPACT_400KB_BALANCED ({loweringDesc}, IXSTARK6 v3, lb=4, q=58, qpow=28, mla=3, lfp=8, compact-v1, 141.39b classical Johnson query-phase estimate; IX_AIUR_SHRINK_FAST_POW=1 selects COMPACT_400KB_FAST); Catalog roots use the same configuration"
    if zk then
      return s!"Endpoint 1 native Fp^3 STARK shrinker (--stark-zk, Protocol v6-zk, zero-knowledge by design; CertiFRI proves Lean-model ROM HVZK while no hiding property is proved for the shipped Rust prover, transparent, {paramsDesc})"
    else
      return s!"Endpoint 1 native Fp^3 STARK shrinker (--stark, Protocol v6, transparent NON-ZK, {paramsDesc})"
  if p.hasFlag "compact" then
    throw <| IO.userError "--compact requires --stark or --stark-zk"
  if p.hasFlag "balanced" then
    throw <| IO.userError "--balanced requires --stark or --stark-zk"
  if opts.spillDir.isSome then
    throw <| IO.userError "--spill-dir requires --stark or --stark-zk"
  if p.hasFlag "1hop" then
    throw <| IO.userError "--1hop requires --stark or --stark-zk"
  if opts.multiHop then
    throw <| IO.userError "--multihop requires --stark or --stark-zk"
  if opts.tiling2Bundle.isSome then
    throw <| IO.userError "--tiling2-bundle requires --stark or --stark-zk"
  let some aiur := opts.aiur | throw (IO.userError Compression.stagesRequired)
  if opts.curve != "bn254" then
    throw <| IO.userError "--aiur-gl / --aiur-chain produce BN254 KZG proofs; BLS12-381 needs --aiur-stages"
  let setup ← AiurCompression.preflightOptions aiur opts.devKzgSrs
  return s!"{aiur.label} under the {setup} KZG setup (a pairing endpoint: legacy demonstration, not supported in production)"

/-- Refuse an input other than an uncompressed proof of a `CheckEnv` (or `Catalog`
for native STARK shrinking) claim. -/
def checkInput (wrapper : Ixon.Proof) (nativeStark : Bool := false) : IO Unit := do
  if Compression.isCompressed wrapper.proof || StarkShrinker.isShrunk wrapper.proof
      || FormalAggregate.isL3Proof wrapper.proof then
    throw <| IO.userError "proof is already compressed or shrunk"
  match wrapper.claim with
  | .checkEnv .. => pure ()
  | .catalog _ =>
    unless nativeStark do
      throw <| IO.userError "KZG/SNARK compression requires an aggregate CheckEnv proof"
  | _ => throw <| IO.userError "compression requires an aggregate CheckEnv proof"

/-- Admit `claim` for `ix compress`: non-catalog claims go through `ClaimPolicy.admit`;
a `.catalog` root with native STARK shrinking (`--stark` / `--stark-zk`) is formatted via
`ClaimPolicy.statement` (preserving `ClaimPolicy.admit`'s unconditional refusal for standalone
verification, since verifying the shrunk catalog proof still requires `ix verify --aggregate --ixc`). -/
def admitForCompress (p : Cli.Parsed) (claim : Ix.Claim) (nativeStark : Bool)
    (route : ClaimPolicy.Route) : IO String := do
  match claim with
  | .catalog _ =>
    unless nativeStark do
      throw <| IO.userError "KZG/SNARK compression requires an aggregate CheckEnv proof"
    let base ← IO.ofExcept (ClaimPolicy.statement claim (route := route))
    pure (base ++
      "\n  note: verifying the shrunk catalog proof requires `ix verify --aggregate --ixc <CATALOG>`")
  | _ => ClaimPolicy.admit p claim (route := route)

/-- Load the terminal envelope identified by this stage run before publishing its proof. -/
def readStageEnvelope (summary out curve : String) : IO (Lean.Json × ByteArray) := do
  let json ← IO.ofExcept (Lean.Json.parse summary)
  let l3 ← IO.ofExcept <| (json.getObjVal? "l3").mapError fun _ =>
    "the compression stages completed without producing an L3 proof"
  let verified := json.getObjVal? "checks" >>= fun checks =>
    checks.getObjValAs? Bool "l3_envelope_verified"
  unless verified.toOption == some true do
    throw (IO.userError "the compression stages did not verify the L3 envelope")
  let digest ← IO.ofExcept (l3.getObjValAs? String "envelope_blake3")
  let envelopePath := System.FilePath.mk out / "l3-proof.bin"
  let l3ProofBytes ← IO.FS.readBinFile envelopePath
  unless toString (Address.blake3 l3ProofBytes) == digest do
    throw (IO.userError s!"{envelopePath} differs from the envelope verified by this run")
  let tag ← match curve with
    | "bn254" => pure FormalAggregate.l3Bn254ProofTag
    | "bls12-381" => pure FormalAggregate.l3Bls12381ProofTag
    | _ => throw (IO.userError s!"unknown L3 curve {curve}")
  unless l3ProofBytes.extract 0 tag.size == tag do
    throw (IO.userError s!"{envelopePath} does not carry the {curve} L3 proof tag")
  return (l3, l3ProofBytes)

private def resolveTiling2BundleDir (explicit? : Option String) : IO System.FilePath := do
  if let some dir := explicit? then
    if !dir.isEmpty then return System.FilePath.mk dir
  if let some dir ← IO.getEnv "IX_TILING2_BUNDLE_DIR" then
    if !dir.isEmpty then return System.FilePath.mk dir
  let root ← FormalAiur.repoRoot
  let primary := root / ".lake" / "aiur" / "tiling2-4hop"
  if ← (primary / "bundle.json").pathExists then
    return primary
  let fallback := root / "tools" / "ep1-tiling2"
  if ← (fallback / "bundle.json").pathExists then
    return fallback
  return primary

private def resolveBundleFile (bundleDir : System.FilePath) (rel : String) : System.FilePath :=
  if rel.startsWith "/" then System.FilePath.mk rel else bundleDir / rel

private def requireBundleFile (bundleDir : System.FilePath) (label rel : String) : IO Unit := do
  if rel.isEmpty then
    throw <| IO.userError s!"tiling2 bundle {label} path is empty"
  let path := resolveBundleFile bundleDir rel
  unless ← path.pathExists do
    throw <| IO.userError s!"tiling2 bundle {label} not found at {path}"

private def optionalNonEmptyString (j : Lean.Json) (field : String) :
    Except String (Option String) := do
  match j.getObjVal? field with
  | .error _ | .ok .null => return none
  | .ok val =>
    let s ← val.getStr?.mapError fun e => s!"{field}: {e}"
    return if s.isEmpty then none else some s

/-- Whether `pinText` (`tools/formal-aiur.keys`) carries a well-formed
`shrinker <mode> <profile> <hops> <lowering> <64-hex>` pin line. -/
def hasShrinkerPin (pinText mode profile : String) (hops : Nat) (lowering : String) : Bool :=
  let targetHops := toString hops
  let isLowerHexChar (c : Char) : Bool :=
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')
  (pinText.splitOn "\n").any fun raw =>
    match raw.trimAscii.toString.splitOn " " with
    | ["shrinker", m, p, h, l, key] =>
      m == mode && p == profile && h == targetHops && l == lowering &&
        key.length == 64 && key.all isLowerHexChar
    | _ => false

/-- Parse `bundleDir/bundle.json`, verify all referenced hop artifacts exist on
disk, and return the bundle's hop count. -/
private def validateTiling2BundleFiles (bundleDir : System.FilePath) : IO Nat := do
  let manifestPath := bundleDir / "bundle.json"
  unless ← manifestPath.pathExists do
    throw <| IO.userError s!"lean-tiling2-v1 bundle manifest not found at {manifestPath} \
      (also checked tools/ep1-tiling2/bundle.json); pass --tiling2-bundle <DIR> (or set \
      IX_TILING2_BUNDLE_DIR) to a built multi-hop bundle, or pass --1hop to use the 1-hop \
      ~5 MiB wide shrinker"
  let manifestText ← IO.FS.readFile manifestPath
  let doc ← IO.ofExcept <| (Lean.Json.parse manifestText).mapError fun e =>
    s!"invalid {manifestPath}: {e}"
  let ver ← IO.ofExcept <| (doc.getObjValAs? Nat "version").mapError fun e =>
    s!"{manifestPath}: version: {e}"
  unless ver == 1 do
    throw <| IO.userError
      s!"unsupported tiling2 bundle version {ver} in {manifestPath} (expected 1)"
  let hops ← IO.ofExcept <| (doc.getObjValAs? Nat "hops").mapError fun e =>
    s!"{manifestPath}: hops: {e}"
  if hops == 0 || hops > StarkShrinker.maxAiurHops then
    throw <| IO.userError
      s!"{manifestPath}: hops={hops} out of supported range 1..={StarkShrinker.maxAiurHops}"
  let intermediate ← match doc.getObjVal? "intermediate" with
    | .error _ | .ok .null => pure #[]
    | .ok arr => IO.ofExcept <| arr.getArr?.mapError fun e =>
        s!"{manifestPath}: intermediate: {e}"
  unless hops == intermediate.size + 1 do
    throw <| IO.userError
      s!"{manifestPath}: hops={hops} disagrees with {intermediate.size} intermediate hop(s)"
  for i in [:intermediate.size] do
    let h := intermediate[i]!
    let label := s!"intermediate[{i}]"
    let pkg ← IO.ofExcept <| (h.getObjValAs? String "package").mapError fun e =>
      s!"{manifestPath}: {label}.package: {e}"
    requireBundleFile bundleDir s!"{label}.package" pkg
    if let some fri ← IO.ofExcept (optionalNonEmptyString h "fri") then
      unless fri == "binary" || fri == "balanced" || fri == "fast" || fri == "compact" do
        throw <| IO.userError
          s!"{manifestPath}: {label}.fri: unknown preset `{fri}` \
            (expected binary, balanced, fast, or compact)"
    let kind ← IO.ofExcept <| (h.getObjValAs? String "kind").mapError fun e =>
      s!"{manifestPath}: {label}.kind: {e}"
    match kind with
    | "wide" =>
      if let some layout ← IO.ofExcept (optionalNonEmptyString h "layout") then
        requireBundleFile bundleDir s!"{label}.layout" layout
    | "tiling2" =>
      let layout ← IO.ofExcept <| (h.getObjValAs? String "layout_json").mapError fun e =>
        s!"{manifestPath}: {label}.layout_json: {e}"
      let fixed ← IO.ofExcept <| (h.getObjValAs? String "fixed_bin").mapError fun e =>
        s!"{manifestPath}: {label}.fixed_bin: {e}"
      requireBundleFile bundleDir s!"{label}.layout_json" layout
      requireBundleFile bundleDir s!"{label}.fixed_bin" fixed
      if let some tables ← IO.ofExcept (optionalNonEmptyString h "tables_bin") then
        requireBundleFile bundleDir s!"{label}.tables_bin" tables
    | other =>
      throw <| IO.userError
        s!"{manifestPath}: {label}: unknown intermediate hop kind `{other}` \
          (expected `wide` or `tiling2`)"
  let outer ← IO.ofExcept <| (doc.getObjVal? "outer").mapError fun e =>
    s!"{manifestPath}: outer: {e}"
  let outerPkg ← IO.ofExcept <| (outer.getObjValAs? String "package").mapError fun e =>
    s!"{manifestPath}: outer.package: {e}"
  let outerLayout ← IO.ofExcept <| (outer.getObjValAs? String "layout_json").mapError fun e =>
    s!"{manifestPath}: outer.layout_json: {e}"
  let outerFixed ← IO.ofExcept <| (outer.getObjValAs? String "fixed_bin").mapError fun e =>
    s!"{manifestPath}: outer.fixed_bin: {e}"
  requireBundleFile bundleDir "outer.package" outerPkg
  requireBundleFile bundleDir "outer.layout_json" outerLayout
  requireBundleFile bundleDir "outer.fixed_bin" outerFixed
  if let some tables ← IO.ofExcept (optionalNonEmptyString outer "tables_bin") then
    requireBundleFile bundleDir "outer.tables_bin" tables
  return hops

/-- Verify that the `lean-tiling2-v1` multi-hop bundle manifest parses, all
referenced hop artifacts exist, and (unless `--dev-keys` is set) a matching
`shrinker` verifying-key pin exists in `tools/formal-aiur.keys` before starting
a long prove pipeline (`ix prove --compress stark[-zk]` or `ix compress --stark[-zk]`).
No-op when `--1hop` is selected or `--stark` / `--stark-zk` is not active. -/
def checkTiling2Bundle (opts : Options) : IO Unit := do
  if let some isZk := opts.stark then
    if !opts.oneHop then
      let bundleDir ← resolveTiling2BundleDir opts.tiling2Bundle
      let hops ← validateTiling2BundleFiles bundleDir
      unless opts.devKeys do
        let mode := if isZk then "stark-zk" else "stark"
        let fastPow ← fastPowRequested
        let profile := if opts.compact then "compact"
          else if fastPow then "fast"
          else "balanced"
        unless hasShrinkerPin StarkShrinker.pinText mode profile hops "lean-tiling2-v1" do
          throw <| IO.userError s!"no pinned verifying key in tools/formal-aiur.keys for \
            `shrinker {mode} {profile} {hops} lean-tiling2-v1`; populate it via \
            `lake env lean --run Scripts/CheckFormalKeys.lean --update-tiling2 {bundleDir}`, \
            pass --dev-keys for unpinned development proving, or pass --1hop"

private def isDisableCacheToken (s : String) : Bool :=
  match s.trimAscii.toString.toLower with
  | "0" | "off" | "none" | "false" => true
  | _ => false

/-- Resolve the `ProverKeyCache` directory from `IX_SHRINK_PROVER_CACHE` (with
`IX_PROVER_KEY_CACHE` accepted as a legacy alias). Disable tokens
(`0`/`off`/`none`/`false`, case-insensitive) normalize to `"none"` so the Rust
FFI disables caching instead of creating a literal `./0` directory. -/
private def resolveProverKeyCacheDir : IO String := do
  for var in #["IX_SHRINK_PROVER_CACHE", "IX_PROVER_KEY_CACHE"] do
    if let some raw ← IO.getEnv var then
      let trimmed := raw.trimAscii.toString
      if !trimmed.isEmpty then
        return if isDisableCacheToken trimmed then "none" else trimmed
  return ""

/-- Shrink the aggregate root `addr` (`CheckEnv` or `Catalog`) into an
`IXSTARK6\0` v3 envelope with the Lean-compiled Aiur shrinker. By default
(`oneHop = false`), runs the compact multi-hop `lean-tiling2-v1` (~400 KiB)
chain; with `oneHop = true` (`--1hop`), runs the 1-hop wide `compiled-trace-v1`
(~5 MiB) configuration. Keys are checked against `tools/formal-aiur.keys` unless
`devKeys = true`. -/
private def shrink (p : Cli.Parsed) (addr : Address) (wrapper : Ixon.Proof)
    (setup : String) (vk statement : ByteArray) (isZk compact devKeys : Bool)
    (spillDir : Option String) (oneHop : Bool) (tiling2Bundle : Option String) :
    IO ByteArray := do
  let (hasDevice, device) ← match (p.flag? "gpu-device").map (·.as! Nat) with
    | some d => pure (true, d.toUInt32)
    | none => do
      let gpus := (← FormalAiur.resources).gpus
      if gpus > 0 then
        let first := ((← IO.getEnv "MULTI_STARK_CUDA_DEVICE").bind String.toNat?).getD 0
        pure (true, first.toUInt32)
      else
        pure (false, (0 : UInt32))
  let spillStr := spillDir.getD ""
  let rawAggr ← FormalAggregate.rawProof .aggr wrapper.proof
  if !oneHop then
    match wrapper.claim with
    | .checkEnv .. | .catalog _ => pure ()
    | _ => throw <| IO.userError "native STARK shrinking requires a CheckEnv or Catalog claim"
    let bundleDir ← resolveTiling2BundleDir tiling2Bundle
    let _ ← validateTiling2BundleFiles bundleDir
    let cacheDir ← resolveProverKeyCacheDir
    if devKeys then
      IO.eprintln StarkShrinker.devKeysWarning
    else
      StarkShrinker.noteIgnoredDevVariables
    Compression.releaseGpuMemory
    let keysLabel := if devKeys then "unpinned development keys" else "pinned keys"
    IO.eprintln s!"Shrinking aggregate root {addr} with {setup} [lean-tiling2-v1, {keysLabel}]."
    return ← StarkShrinker.shrinkAiurTiling2Raw
      bundleDir.toString vk statement rawAggr
      isZk compact hasDevice device
      spillStr cacheDir StarkShrinker.pinText devKeys
  let verifierPath ← FormalAiur.verifierArtifactPath p
  let pinnedDigest ← StarkShrinker.pinnedVerifierDigest
  match wrapper.claim with
  | .checkEnv .. =>
    let (outerPath, outerDigest, hop1Path, hop1Layout, wideBin, wideCache) ← if devKeys then
        IO.eprintln StarkShrinker.devKeysWarning
        let root? ← try some <$> FormalAiur.repoRoot catch _ => pure none
        let (wideBin, wideCache) ← StarkShrinker.resolveWideExport root?
        let (outerPath, hop1Path, hop1Layout) ←
          StarkShrinker.resolveAiurArtifacts verifierPath true
        pure (outerPath, ByteArray.empty, hop1Path, hop1Layout, wideBin, wideCache)
      else
        StarkShrinker.noteIgnoredDevVariables
        pure (verifierPath, pinnedDigest, "", "", "", "")
    Compression.releaseGpuMemory
    let hopsLabel := if hop1Path.isEmpty then "1-hop Aiur v3"
      else "2-hop Aiur v3 (CompressWrap -> StarkShrink)"
    let keysLabel := if devKeys then "unpinned development keys" else "pinned keys"
    IO.eprintln s!"Shrinking aggregate root {addr} with {setup} [{hopsLabel}, {keysLabel}]."
    StarkShrinker.shrinkAiurRaw
      outerPath outerDigest hop1Path hop1Layout
      vk statement rawAggr
      isZk compact hasDevice device
      wideBin wideCache spillStr StarkShrinker.pinText devKeys
  | .catalog _ =>
    if devKeys then
      throw <| IO.userError "--dev-keys applies only to CheckEnv roots; \
        Catalog roots shrink with the pinned 1-hop Aiur v3 configuration"
    StarkShrinker.noteIgnoredDevVariables
    Compression.releaseGpuMemory
    IO.eprintln s!"Shrinking catalog aggregate root {addr} with {setup} [1-hop Aiur v3, pinned keys]."
    StarkShrinker.shrinkAiurRaw verifierPath pinnedDigest "" "" vk statement rawAggr
      isZk compact hasDevice device "" "" spillStr StarkShrinker.pinText false
  | _ => throw <| IO.userError "native STARK shrinking requires a CheckEnv or Catalog claim"

/-- Compress the aggregate root `addr`, persist the compressed proof under the
same claim and return its address. -/
private def compressProof (p : Cli.Parsed) (addr : Address) (wrapper : Ixon.Proof)
    (opts : Options) (setup : String)
    (vctx? : Option FormalAggregate.VerifyContext := none) : IO Address := do
  checkInput wrapper opts.stark.isSome
  unless FormalCompress.isFormalRoot wrapper.proof do
    throw <| IO.userError "compression requires a formal aggregate root (IXAGGR2); legacy Aiur roots are retired"
  checkTiling2Bundle opts
  -- The statement comes from the same aggregation context `ix verify --aggregate` uses,
  -- without loading or preparing IxVM (unless `--ixvm-compiled` is selected).
  let ctx ← match vctx? with
    | some c => pure c
    | none => FormalAggregate.verifyContext p
  let statement := ctx.statementBytes wrapper.claim
  let proof ← match opts.stark, opts.aiur with
    | some zk, _ =>
      shrink p addr wrapper setup ctx.aggr.key statement zk opts.compact opts.devKeys
        opts.spillDir opts.oneHop opts.tiling2Bundle
    | none, none => throw (IO.userError Compression.stagesRequired)
    | none, some aiur => do
      Compression.checkClaim (Ix.Claim.ser wrapper.claim) statement
      let out ← outputDirectory opts addr
      if opts.fresh then IO.eprintln s!"[compress] fresh: replacing stage artifacts in {out}"
      let raw ← FormalAggregate.rawProof .aggr wrapper.proof
      Compression.releaseGpuMemory
      IO.eprintln s!"Compressing raw aggregate root {addr} with {setup}."
      AiurCompression.runOptions aiur ctx.aggr.key raw (Ix.Claim.ser wrapper.claim) statement
        out opts.devKzgSrs opts.fresh
  if opts.aiur.isSome then IO.eprintln AiurCompression.legacyPairingNotice
  let compressed : Ixon.Proof := { claim := wrapper.claim, proof }
  StoreIO.toIO (Store.write (Ixon.Proof.ser compressed))

/-- Compress a stored aggregate proof and return the compressed proof address. -/
def compressRoot (p : Cli.Parsed) (addr : Address) (opts : Options)
    (vctx? : Option FormalAggregate.VerifyContext := none) : IO Address := do
  if opts.fresh && opts.aiur.isSome then AiurCompression.resetOutput (← outputDirectory opts addr)
  let setup ← preflight p opts
  compressProof p addr (← Compression.readProof addr) opts setup vctx?

/-- The STARK mode the flags select: `--stark-zk` (alias `--stark-128-zk`) hiding,
`--stark` (alias `--stark-128`) transparent. The aliases keep their old names, which state
more than is proved (about 124 bits for the outer proof, `BatchVerifier.outerLeanNotice`). -/
def starkOf (p : Cli.Parsed) : Except String (Option Bool) := do
  let zk := p.hasFlag "stark-zk" || p.hasFlag "stark-128-zk"
  let transparent := p.hasFlag "stark" || p.hasFlag "stark-128"
  if zk && transparent then
    throw "choose at most one of --stark and --stark-zk"
  return if zk then some true else if transparent then some false else none

def runCompressCmd (p : Cli.Parsed) : IO UInt32 := do
  try
    FormalAiur.rejectIxvmACompiledConflict p
    if p.hasFlag "aiur-stages" || p.hasFlag "aiur-stages-blake3" then
      throw <| IO.userError "--aiur-stages must be invoked through the top-level ix compress command"
    if p.hasFlag "memory-gb" || p.hasFlag "cache" || p.hasFlag "no-gpu-lock" || p.hasFlag "root-vk" then
      throw <| IO.userError "--memory-gb, --cache, --no-gpu-lock and --root-vk require --aiur-stages"
    if FormalAiur.compiledIxvmSelected p then
      for flag in #["aiur-gl", "aiur-chain", "aiur-stages", "aiur-stages-blake3"] do
        if p.hasFlag flag then
          throw <| IO.userError s!"legacy pairing flag --{flag} cannot be combined with the \
            default compiled IxVM (IxVM-C) backend; pass --ixvm-a for legacy pairing \
            compression"
      if AiurCompression.selected p then
        throw <| IO.userError "legacy Aiur pairing compression flags cannot be combined with the \
          default compiled IxVM (IxVM-C) backend; pass --ixvm-a for legacy pairing \
          compression"
    let stark ← IO.ofExcept (starkOf p)
    if p.hasFlag "aiur-shrinker" then
      IO.eprintln "compress: --aiur-shrinker is deprecated and has no effect; --stark / --stark-zk always use the Aiur shrinker"
    let curve ← IO.ofExcept (resolveCurve p)
    let aiur ← if AiurCompression.selected p then some <$> AiurCompression.options p else pure none
    let compact ← resolveCompact p
      let tiling2Bundle := (p.flag? "tiling2-bundle").map (·.as! String)
      let multiHop := p.hasFlag "multihop" || tiling2Bundle.isSome
      let opts : Options := {
      curve
      stark
      compact
      fresh := p.hasFlag "fresh"
      devKzgSrs := p.hasFlag "dev-kzg-srs"
      out := (p.flag? "out").map (·.as! String)
      aiur
      devKeys := p.hasFlag "dev-keys"
      spillDir := (p.flag? "spill-dir").map (·.as! String)
      oneHop := !multiHop
      multiHop
      tiling2Bundle }
    let input := p.positionalArg! "proof" |>.as! String
    -- Without Aiur artifacts the options are checked before the input is read;
    -- the Aiur preflight, which loads the pinned artifacts and keys, runs only
    -- after the input and its claim are admitted.
    let early ← if opts.aiur.isNone then some <$> preflight p opts else pure none
    let (addr, wrapper) ← Compression.readProofInput input
    -- the input's shape before the policy, which then sees only `CheckEnv` (or `Catalog`) claims
    checkInput wrapper stark.isSome
    let compiledMode := FormalAiur.compiledIxvmSelected p
    let prelimRoute : ClaimPolicy.Route :=
      if compiledMode then .compiledAggregated else .aggregate
    -- Enforce ClaimPolicy before loading any STARK artifact or verifying key.
    let prelimStatement ← admitForCompress p wrapper.claim stark.isSome prelimRoute
    let (vctx?, statement) ← if compiledMode then
        let c ← FormalAggregate.verifyContext p
        let s ← admitForCompress p wrapper.claim stark.isSome (c.route false)
        pure (some c, s)
      else
        pure (none, prelimStatement)
    if opts.fresh && opts.aiur.isSome then AiurCompression.resetOutput (← outputDirectory opts addr)
    let setup ← match early with
      | some setup => pure setup
      | none => preflight p opts
    IO.eprintln s!"Compressing a proof of claim {Address.blake3 (Ix.Claim.ser wrapper.claim)}:\n\
      {statement}"
    let result ← compressProof p addr wrapper opts setup vctx?
    IO.println (toString result)
    return 0
  catch e =>
    IO.eprintln s!"compress: {e}"
    return 1

end Ix.Cli.CompressCmd

open Ix.Cli.CompressCmd in
def compressCmd : Cli.Cmd := `[Cli|
  compress VIA runCompressCmd;
  "Compress an aggregate CheckEnv proof (or, with --stark / --stark-zk, a Catalog proof); preserve its claim and print the new proof address. The supported output is the transparent Endpoint 1 STARK (--stark, --stark-zk). The pairing endpoints (BN254, BLS12-381 KZG/PLONK: --aiur-stages with --aiur-stages-blake3, --aiur-gl, --aiur-chain) are legacy demonstrations, not supported in production; no released stage manifest is bundled for them."
  FLAGS:
    "aiur-stages" : String; "Legacy pairing endpoint (not supported in production): use the single-process Aiur compression stages manifest (ix-aiur-stages-v1) to produce an IXL3BN1/IXL3BL1 Ixon.Proof artifact (verified via `ix verify --l3-verifier` and on-chain via IxL3PlonkVerifier.sol)."
    "aiur-stages-blake3" : String; "Independent BLAKE3 pin for the exact --aiur-stages manifest bytes."
    "memory-gb" : Nat; "Memory budget in GiB for --aiur-stages (default: the manifest's memory_gb)."
    "cache" : String; "Export cache directory for --aiur-stages (default: the manifest's cache)."
    "no-gpu-lock"; "With --aiur-stages, let stages use the GPU concurrently instead of serializing GPU sections."
    "root-vk" : String; "With --aiur-stages: trusted root verifier key; omit to use the current aggregate backend."
    "aiur-chain" : String; "Legacy pairing endpoint (BN254 KZG, not supported in production): use the trusted GL-to-BN chain manifest with independently pinned artifacts and keys."
    "aiur-chain-blake3" : String; "Independent BLAKE3 pin for the exact --aiur-chain manifest bytes."
    "aiur-gl" : String; "Legacy pairing endpoint (BN254 KZG, not supported in production): use the Aiur CompressGL KZG stage with this independently trusted compiler artifact."
    "aiur-gl-blake3" : String; "Independent BLAKE3 pin for --aiur-gl."
    "aiur-kzg-key" : String; "Independently trusted CompressGL KZG verifier key."
    "aiur-kzg-key-blake3" : String; "Independent BLAKE3 pin for --aiur-kzg-key."
    "aiur-max-log-height" : Nat; "Fixed public Aiur trace-height bound (default 24)."
    "aiur-quotient-degree" : Nat; "Fixed public Aiur quotient-degree budget (default 2)."
    "aiur-artifact" : String; "Trusted exported IxVM artifact (admitted as compiled IxVM-C by default, or as Aiur-authored IxVM-A with --ixvm-a; otherwise resolve/cache default artifacts)."
    "aiur-artifact-digest" : String; "Require the IxVM artifact's BLAKE3 digest to equal these 64 hex digits (or IX_AIUR_ARTIFACT_DIGEST)."
    "ixvm-a"; "Use the isolated independent-TCB Aiur-authored IxVM-A backend instead of the default compiled IxVM-C backend."
    "ixvm-compiled" : String; "Override the default compiled IxVM-C artifact with an explicit IxCCAiur-compiled `.ixa` artifact (`ixcc-aiur --certified-build --preset ixvm`); verifies `<path>.pin.json` (or --ixvm-compiled-pin) fail-closed and checks the `ixvm-c` pin in tools/formal-aiur.keys."
    "ixvm-compiled-pin" : String; "Explicit `ixcc-aiur-pin/1` JSON pin file for default compiled IxVM-C / --ixvm-compiled (default: `<--ixvm-compiled>.pin.json`)."
    "ixvm-compiled-pin-digest" : String; "Pin the 64-hex BLAKE3 digest of the `.ixa.pin.json` file bytes (or IX_IXVM_COMPILED_PIN_DIGEST)."
    "ixvm-compiled-digest" : String; "Refuse a compiled IxVM-C artifact whose BLAKE3 digest is not these 64 hex digits (or IX_IXVM_COMPILED_DIGEST)."
    "ixvm-compiled-vk-digest" : String; "Pin the 64-hex BLAKE3 digest of the compiled IxVM Protocol v6 verifying key (or IX_IXVM_COMPILED_VK_DIGEST)."
    "ixvm-compiled-entry" : Nat; "Pin the compiled IxVM entry function index (checked against the loaded artifact and/or `ixvm-c` pin)."
    "allow-uncertified-ixvm"; "With default compiled IxVM-C (or --ixvm-compiled): explicitly opt in to an uncertified compiled IxVM artifact (`certified_build: false`, `params_entry: false`, `static_hfuel_ok: false`, or `fuel_erase_min < 2^55`). Not covered by compiled-IxVM soundness theorems."
    "aggr-artifact" : String; "Trusted formal aggregation artifact; otherwise compile/cache local sources."
    "aggr-artifact-digest" : String; "Require the aggregation artifact's BLAKE3 digest to equal these 64 hex digits (or IX_AGGR_ARTIFACT_DIGEST)."
    "fixed-ixvm-vk"; "Use a table-backed fixed kind=0 IxVM verifying-key aggregation circuit (MultiStark.FixedIxvmKey) instead of dynamic kind=0 VK deserialization (default for IxVM-C when `aggregation-c` is pinned; or IX_AGGR_FIXED_IXVM_VK=1)."
    "dynamic-aggr"; "Force dynamic kind=0 VK deserialization (`aggregation` key) instead of fixed kind=0 IxVM-C aggregation (`aggregation-c`; or IX_AGGR_FIXED_IXVM_VK=0)."
    "verifier-artifact" : String; "Trusted formal recursive verifier artifact for --stark / --stark-zk; otherwise compile/cache local sources."
    "verifier-artifact-digest" : String; "Require the recursive verifier artifact's BLAKE3 digest to equal these 64 hex digits (or IX_VERIFIER_ARTIFACT_DIGEST)."
    "fresh"; "Replace prior compression stages in --out (or the default output) with newly generated proofs. Reuse parameters and proving keys."
    "out" : String; "Output directory for stage proofs (default ~/.ix/compression/<root>). Aiur runs require --fresh when the directory is nonempty."
    "gpu-device" : Nat; "Prove the native STARK shrinker on this CUDA device (requires a CUDA build)."
    "spill-dir" : String; "With --stark or --stark-zk: directory for disk-backed LDE matrix spilling (overrides IX_SHRINK_SPILL_DIR; production lb=4 proving defaults to ~/.ix/cache/stark-spill)."
    "dev-kzg-srs"; "With --aiur-gl / --aiur-chain (legacy pairing endpoints): use known-trapdoor development KZG parameters (not production-secure)."
    "curve" : String; "Legacy pairing endpoints only (not supported in production): curve backend bn254 (the pairing default, ~100b classical / 0b PQ, Ignition SRS) or bls12-381 (~113b classical, limited by Cheon on the Filecoin setup / 0b PQ, EIP-2537, Filecoin challenge_19 SRS). With --aiur-stages it must match the manifest's curve."
    "bn254"; "Legacy pairing endpoint (not supported in production): use the BN254 curve backend (the pairing default, ~100b classical / 0b PQ, Ignition SRS)."
    "bls12-381"; "Legacy pairing endpoint (not supported in production): use the BLS12-381 curve backend (~113b classical, limited by Cheon on the Filecoin setup / 0b PQ, EIP-2537, Filecoin challenge_19 SRS); only with --aiur-stages."
    "stark"; "Endpoint 1: shrink into a compact transparent Protocol v6 (Fp^3) STARK (zero trusted setup, NON-ZK; proof size depends on outer FRI profile and hop count, 1..8 hops): CheckEnv and Catalog roots with the Lean-compiled Aiur shrinker (IXSTARK6 v3). `ix verify` checks the outer proof with CertiFRI's strict compact verifier (`OuterCompact.outerAcceptsStrict`), proved sound up to about 124 bits of hashing work in the random-oracle model for BLAKE3 (`OuterCompact.outerVerify_sound`; `verifyCompactSingleBytes_soundness_ep1{Balanced,UltraZk,Fast}_checked_plain_field_base_bits_124`), composed constructively with compiled-IxVM aggregation at 123 bits classical byte-ROM (`Refine.EndToEnd.CompiledIxVMOuterE2E`, `ConstructiveMultiHopE2E`, `CompiledIxVMDlcOuterE2E`) under `WellFounded Dep` and `ChildKnowledgeAfter`. About 85-bit post-quantum collision resistance with 32-byte BLAKE3. Without `--dev-keys`, keys must match their `shrinker` pins in tools/formal-aiur.keys (`1 compiled-trace-v1` or `1..=8 lean-tiling2-v1`)."
    "stark-zk"; "Endpoint 1: as --stark with Protocol v6-zk (Fp^3, zero trusted setup), blinded by design; CertiFRI proves an ROM HVZK theorem for a Lean v6-zk model, while no hiding property is proved for the shipped Rust prover. Classical ROM soundness of the hiding outer proof is proved up to 123.7 bits (123 bits simplified) by `OuterCompact.outerVerify_zk_sound_bits_123_7` / `outerVerify_zk_sound_pinnedVk_bits_123_7` / `outerVerify_zk_sound_bits_123`, composed constructively in `Refine.EndToEnd.CompiledIxVMOuterE2E`, `ConstructiveMultiHopE2E`, and `CompiledIxVMDlcOuterE2E`."
    "stark-128"; "Alias of --stark (an older name: about 124 bits are proved, not 128)."
    "stark-128-zk"; "Alias of --stark-zk (an older name: up to 123.7 / 123 bits classical ROM soundness are proved, not 128)."
    "compact"; "With --stark or --stark-zk: use ULTRA_COMPACT_400KB_ZK (lb=4, q=55, qpow=30, mla=3, lfp=8), the default; overrides IX_AIUR_SHRINK_FAST_POW."
    "balanced"; "With --stark or --stark-zk: use COMPACT_400KB_BALANCED (lb=4, q=58, qpow=28, mla=3, lfp=8; IX_AIUR_SHRINK_FAST_POW=1 selects COMPACT_400KB_FAST lb=4, q=62, qpow=24) instead of the default ULTRA_COMPACT_400KB_ZK."
    "1hop"; "With --stark or --stark-zk: use the 1-hop wide compiled-trace-v1 shrinker (~5 MiB, the 0.5 default)."
    "multihop"; "With --stark or --stark-zk: opt in to the multi-hop lean-tiling2-v1 shrinker (~400 KiB; requires a bundle via --tiling2-bundle or tools/ep1-tiling2)."
    "tiling2-bundle" : String; "With --stark or --stark-zk: directory containing the lean-tiling2-v1 multi-hop bundle (`bundle.json`; overrides IX_TILING2_BUNDLE_DIR, .lake/aiur/tiling2-4hop, and tools/ep1-tiling2)."
    "dev-keys"; "With --stark / --stark-zk on a CheckEnv root: do not check the outer shrinker key against tools/formal-aiur.keys, honour IX_STARK_SHRINK_ARTIFACT / IX_COMPRESS_WRAP_ARTIFACT / IX_COMPRESS_WRAP_LAYOUT (wide 1 or 2 hops) and IX_WIDE_EXPORT / IX_WIDE_EXPORT_CACHE or the checkout's MultiStark wide_export, and mark the proof as a development proof accepted only by `ix verify --dev-keys` (`theorem: none`). Also allows an explicit custom compiled IxVM-C override (bare --dev-keys never bypasses the committed ixvm-c pin; unsupported for inner --ixvm-a)."
    "aiur-shrinker"; "Deprecated and ignored: --stark / --stark-zk always use the Aiur shrinker."
    "binding-env" : String; "An `.ixe` whose role binding is the claim's table, with the records it binds and its evidence theorems: runs kernel diagnostic table admission over them (cache off by default; opt in via IX_TABLE_ADMISSION_CACHE=1; does not waive --allow-custom-binding)."
    "allow-custom-binding"; "Compress a claim relative to a role binding other than the default role table, or to a literal class (which no theorem covers)."
    "allow-custom-literal-support"; "Accept custom literal-support role bindings on a custom role table (checked by type only, while keeping True and True.intro pinned, matching ixck check --allow-custom-literal-support)."
    "allow-axioms"; "Compress a claim that depends on axioms beyond the standard three."
    "allow-assumed-binding"; "Compress a claim that assumes its role binding meets the specifications."
    "allow-assumptions"; "Compress a claim conditional on typing assumptions (assumed leaves)."
  ARGS:
    proof : String; "Aggregate Ixon.Proof file (including its claim), or its 64-character content address in the ix store. A hexadecimal filename needs a ./ prefix."

  SUBCOMMANDS:
    Ix.Cli.AiurCompression.keyCmd;
    Ix.Cli.AiurCompression.checkCmd;
    Ix.Cli.AiurCompression.chainKeyCmd;
    Ix.Cli.CompressionCmd.setupCmd
]
end
