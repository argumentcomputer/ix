module
public import Cli
public import Ix.Cli.Compression
public import Ix.Cli.CompressionCmd
public import Ix.Cli.StarkShrinker
public import Ix.Cli.FormalAggregate
public import Ix.Cli.FormalCompress
public import Ix.Cli.AiurCompression
public import Ix.Cli.ClaimPolicy
public import Ix.Cli.Options

/-! # `ix compress`: Endpoint 1 STARK Proof Shrinker (`Ix.Cli.CompressCmd`)

Shrinks a formal aggregate root (`IXAGGR2`, `CheckEnv` or `Catalog`) into a compact
Endpoint 1 STARK (`IXSTARK6\0` v3):
- `--mode stark|stark-zk` (default `stark`: transparent Protocol `v6`; `stark-zk`: in-progress Protocol `v6-zk`, no privacy/hiding claim)
- `--profile compact|balanced|fast` (default `compact`: `lb=4, q=55, qpow=30` for 1-hop / `lb=5, q=44, qpow=30` for multi-hop)
- `--hops <N>` (default `1` for fast ~5 MiB 1-hop `compiled-trace-v1`; pass `--hops 4` or
  `--tiling2-bundle <DIR>` / `IX_TILING2_BUNDLE_DIR` for < 500 KiB multi-hop `lean-tiling2-v1`)

All legacy BN254 / BLS12-381 KZG/PLONK pairing endpoints are confined to `ix legacy compress`
(`runLegacyCompressCmd` / `Ix.Cli.AiurStages.legacyCompressCmd`). -/

public section
namespace Ix.Cli.CompressCmd

open Ix.Cli.Options

/-- Selected compression output and its setup policy. -/
structure Options where
  curve : String := "bn254"
  /-- `some zk` shrinks into an Endpoint 1 STARK (`stark-zk` when `zk = true`;
  in progress, no privacy/hiding claim);
  `none` compresses through a legacy pairing backend (`ix legacy compress`). -/
  stark : Option Bool := some false
  /-- Outer FRI profile (`compact` default, `balanced`, or `fast`). -/
  profile : CompressProfile := .compact
  /-- Legacy KZG development SRS flag (`ix legacy compress` only). -/
  devSrs : Bool := false
  out : Option String := none
  fresh : Bool := false
  aiur : Option AiurCompression.Options := none
  /-- Shrink with unpinned development keys (`--dev-keys`). -/
  devKeys : Bool := false
  /-- Optional directory for disk-backed `lb=4` LDE spilling (`--spill-dir`). -/
  spillDir : Option String := none
  /-- Requested hop count (`some 1` or default `none` without a bundle = 1-hop
  `compiled-trace-v1`; `some N` with `N ≥ 2` or explicit `tiling2Bundle` = multi-hop
  `lean-tiling2-v1` verified against bundle). -/
  hops : Option Nat := none
  /-- Optional directory containing a `lean-tiling2-v1` multi-hop bundle (`bundle.json`). -/
  tiling2Bundle : Option String := none

/-- Whether this compression configuration selects the 1-hop wide `compiled-trace-v1` path. -/
def Options.isOneHop (opts : Options) : Bool :=
  opts.hops == some 1 || (opts.hops.isNone && opts.tiling2Bundle.isNone)

/-- Construct `Options` from validated Endpoint 1 CLI options (`ix compress` / `ix prove env --compress`). -/
def Options.ofEp1 (ep1 : Ep1CompressOptions) : Options := {
  stark := some ep1.mode.isZk
  profile := ep1.profile
  devKeys := ep1.devKeys
  spillDir := ep1.spillDir
  hops := ep1.hops
  tiling2Bundle := ep1.tiling2Bundle
}

/-- Resolve the default lowering when neither `--hops` nor `--tiling2-bundle` was passed:
if `IX_TILING2_BUNDLE_DIR` is set and non-empty, use that multi-hop `lean-tiling2-v1` bundle;
otherwise default to 1-hop `compiled-trace-v1` (`hops := some 1`) so `ix compress` works out of
the box without requiring an external multi-hop bundle. -/
def Options.resolveDefaultHops (opts : Options) : IO Options := do
  if opts.hops.isSome || opts.tiling2Bundle.isSome then
    return opts
  if let some dir ← IO.getEnv "IX_TILING2_BUNDLE_DIR" then
    if !dir.isEmpty then
      return { opts with tiling2Bundle := some dir }
  return { opts with hops := some 1 }

def resolveCurve (p : Cli.Parsed) : Except String String :=
  Ix.Cli.CompressionCmd.resolveCurve p

def outputDirectory (opts : Options) (addr : Address) : IO String := do
  match opts.out with
  | some path => return path
  | none => return ((← StoreIO.toIO Store.getHomeDir) / ".ix/compression" / toString addr).toString

/-- Check what can be checked before proving: option consistency and (for legacy KZG)
preflight of pinned artifacts/keys. Returns a human-readable setup description. -/
def preflight (p : Cli.Parsed) (opts : Options) : IO String := do
  FormalAiur.rejectIxvmACompiledConflict p
  if FormalAiur.compiledIxvmSelected p then
    for flag in #["aiur-gl", "aiur-chain", "aiur-stages", "aiur-stages-digest"] do
      if p.hasFlag flag then
        throw <| IO.userError s!"legacy pairing flag --{flag} cannot be combined with the \
          default compiled IxVM (IxVM-C) backend; use `ix legacy compress --backend ixvm-a`"
    if opts.aiur.isSome then
      throw <| IO.userError "legacy Aiur pairing compression flags cannot be combined with the \
        default compiled IxVM (IxVM-C) backend; use `ix legacy compress --backend ixvm-a`"
  if let some zk := opts.stark then
    if opts.aiur.isSome then
      throw <| IO.userError "legacy pairing flags cannot be combined with Endpoint 1 STARK shrinking"
    if let some h := opts.hops then
      if h == 0 || h > StarkShrinker.maxAiurHops then
        throw <| IO.userError s!"--hops must be between 1 and {StarkShrinker.maxAiurHops} (got {h})"
    if opts.hops == some 1 && opts.tiling2Bundle.isSome then
      throw <| IO.userError "--hops 1 cannot be combined with --tiling2-bundle"
    let loweringDesc := if opts.isOneHop then
        "1-hop compiled-trace-v1 (~5 MiB)"
      else
        match opts.hops with
        | some h => s!"{h}-hop lean-tiling2-v1 (< 500 KiB)"
        | none => "multi-hop lean-tiling2-v1 (< 500 KiB)"
    let paramsDesc := if opts.isOneHop then
        match opts.profile with
        | .compact =>
          s!"CheckEnv/Catalog: Lean-compiled Aiur ULTRA_COMPACT_400KB_ZK ({loweringDesc}, IXSTARK6 v3, lb=4, q=55, qpow=30, mla=3, lfp=8, compact-v1, 137.53b classical Johnson FRI query-phase-only estimate, not overall soundness)"
        | .balanced =>
          s!"CheckEnv/Catalog: Lean-compiled Aiur COMPACT_400KB_BALANCED ({loweringDesc}, IXSTARK6 v3, lb=4, q=58, qpow=28, mla=3, lfp=8, compact-v1, 141.39b classical Johnson FRI query-phase-only estimate, not overall soundness)"
        | .fast =>
          s!"CheckEnv/Catalog: Lean-compiled Aiur COMPACT_400KB_FAST ({loweringDesc}, IXSTARK6 v3, lb=4, q=62, qpow=24, mla=3, lfp=8, compact-v1, 145.21b classical Johnson FRI query-phase-only estimate, not overall soundness)"
      else
        match opts.profile with
        | .compact =>
          s!"CheckEnv/Catalog: Lean-compiled Aiur ULTRA_COMPACT_400KB_ZK_LB5 ({loweringDesc}, IXSTARK6 v3, lb=5, q=44, qpow=30, mla=3, lfp=8, compact-v1, 138.02b classical Johnson FRI query-phase-only estimate, not overall soundness)"
        | .balanced =>
          s!"CheckEnv/Catalog: Lean-compiled Aiur COMPACT_400KB_BALANCED_LB5 ({loweringDesc}, IXSTARK6 v3, lb=5, q=45, qpow=28, mla=3, lfp=8, compact-v1, 138.48b classical Johnson FRI query-phase-only estimate, not overall soundness)"
        | .fast =>
          s!"CheckEnv/Catalog: Lean-compiled Aiur COMPACT_400KB_FAST_LB5 ({loweringDesc}, IXSTARK6 v3, lb=5, q=47, qpow=24, mla=3, lfp=8, compact-v1, 139.39b classical Johnson FRI query-phase-only estimate, not overall soundness)"
    if zk then
      return s!"Endpoint 1 native Fp^3 STARK shrinker (--mode stark-zk, Protocol v6-zk, IN PROGRESS — NOT certified end to end and makes NO zero-knowledge/privacy/hiding claim; only single-verifier classical byte-ROM soundness at 123.7b is proved, assuming offline fixed-root facts on 4-hop pinned keys; no hiding proof exists for the shipped Rust/CUDA prover; CertiFRI's HVZK theorem covers only a Lean model prover on lb4/q55 with logTraceHeight >= 10 unconditionally or >= 9 under g-closed query sets, {paramsDesc})"
    else
      return s!"Endpoint 1 native Fp^3 STARK shrinker (--mode stark, Protocol v6, transparent NON-ZK, {paramsDesc})"
  -- Legacy pairing path (`opts.stark == none`)
  if FormalAiur.compiledIxvmSelected p then
    throw <| IO.userError "legacy pairing compression requires `--backend ixvm-a`"
  if opts.devKeys then
    throw <| IO.userError "--dev-keys applies to Endpoint 1 STARK shrinking, not legacy pairing compression"
  if opts.spillDir.isSome then
    throw <| IO.userError "--spill-dir applies to Endpoint 1 STARK shrinking, not legacy pairing compression"
  if opts.hops.isSome || opts.tiling2Bundle.isSome then
    throw <| IO.userError "--hops and --tiling2-bundle apply to Endpoint 1 STARK shrinking, not legacy pairing compression"
  let some aiur := opts.aiur | throw (IO.userError Compression.stagesRequired)
  if opts.curve != "bn254" then
    throw <| IO.userError "--aiur-gl / --aiur-chain produce BN254 KZG proofs; BLS12-381 needs --aiur-stages"
  let setup ← AiurCompression.preflightOptions aiur opts.devSrs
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

/-- Admit `claim` for compression: non-catalog claims go through `ClaimPolicy.admit`;
a `.catalog` root with native STARK shrinking is formatted via `ClaimPolicy.statement`. -/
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

/-- Load the terminal envelope identified by a legacy stage run before publishing its proof. -/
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
      (also checked tools/ep1-tiling2/bundle.json); build it via \
      `Scripts/BuildEp1Tiling2Bundle.sh`, pass `--tiling2-bundle <DIR>` (or set \
      IX_TILING2_BUNDLE_DIR), or pass `--hops 1` to use the fast ~5 MiB 1-hop shrinker"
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
referenced hop artifacts exist, hop count matches any explicit `--hops N`, and
(unless `--dev-keys` is set) a matching `shrinker` pin exists in `tools/formal-aiur.keys`. -/
def checkTiling2Bundle (opts : Options) : IO Unit := do
  if let some isZk := opts.stark then
    unless opts.isOneHop do
      let bundleDir ← resolveTiling2BundleDir opts.tiling2Bundle
      let hops ← validateTiling2BundleFiles bundleDir
      if let some requestedHops := opts.hops then
        unless hops == requestedHops do
          throw <| IO.userError s!"--hops {requestedHops} does not match bundle {bundleDir} ({hops} hops)"
      unless opts.devKeys do
        let mode := if isZk then "stark-zk" else "stark"
        let profile := s!"{opts.profile.label}-lb5"
        unless hasShrinkerPin StarkShrinker.pinText mode profile hops "lean-tiling2-v1" do
          throw <| IO.userError s!"no pinned verifying key in tools/formal-aiur.keys for \
            `shrinker {mode} {profile} {hops} lean-tiling2-v1`; populate it via \
            `lake env lean --run Scripts/CheckFormalKeys.lean --update-tiling2 {bundleDir}`, \
            use `ix dev compress --dev-keys` for unpinned development proving, or pass --hops 1"

private def isDisableCacheToken (s : String) : Bool :=
  match s.trimAscii.toString.toLower with
  | "0" | "off" | "none" | "false" => true
  | _ => false

private def resolveProverKeyCacheDir : IO String := do
  for var in #["IX_SHRINK_PROVER_CACHE", "IX_PROVER_KEY_CACHE"] do
    if let some raw ← IO.getEnv var then
      let trimmed := raw.trimAscii.toString
      if !trimmed.isEmpty then
        return if isDisableCacheToken trimmed then "none" else trimmed
  return ""

/-- Shrink the aggregate root `addr` (`CheckEnv` or `Catalog`) into an
`IXSTARK6\0` v3 envelope with the Lean-compiled Aiur shrinker. -/
private def shrink (p : Cli.Parsed) (addr : Address) (wrapper : Ixon.Proof)
    (setup : String) (vk statement : ByteArray) (isZk : Bool) (profile : CompressProfile)
    (devKeys : Bool) (spillDir : Option String) (oneHop : Bool) (tiling2Bundle : Option String) :
    IO ByteArray := do
  let profileCode := profile.code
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
      isZk profileCode hasDevice device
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
      isZk profileCode hasDevice device
      wideBin wideCache spillStr StarkShrinker.pinText devKeys
  | .catalog _ =>
    if devKeys then
      throw <| IO.userError "--dev-keys applies only to CheckEnv roots; \
        Catalog roots shrink with the pinned 1-hop Aiur v3 configuration"
    StarkShrinker.noteIgnoredDevVariables
    Compression.releaseGpuMemory
    IO.eprintln s!"Shrinking catalog aggregate root {addr} with {setup} [1-hop Aiur v3, pinned keys]."
    StarkShrinker.shrinkAiurRaw verifierPath pinnedDigest "" "" vk statement rawAggr
      isZk profileCode hasDevice device "" "" spillStr StarkShrinker.pinText false
  | _ => throw <| IO.userError "native STARK shrinking requires a CheckEnv or Catalog claim"

private def checkFormalRoot (proof : ByteArray) : IO Unit := do
  unless FormalCompress.isFormalRoot proof do
    throw <| IO.userError "compression requires a formal aggregate root (IXAGGR2); legacy Aiur roots are retired"

/-- Compress the aggregate root `addr`, persist the compressed proof under the
same claim and return its address. -/
private def compressProof (p : Cli.Parsed) (addr : Address) (wrapper : Ixon.Proof)
    (opts : Options) (setup : String)
    (vctx? : Option FormalAggregate.VerifyContext := none) : IO Address := do
  checkInput wrapper opts.stark.isSome
  checkFormalRoot wrapper.proof
  checkTiling2Bundle opts
  let ctx ← match vctx? with
    | some c => pure c
    | none => FormalAggregate.verifyContext p
  let statement := ctx.statementBytes wrapper.claim
  let proof ← match opts.stark, opts.aiur with
    | some zk, _ =>
      shrink p addr wrapper setup ctx.aggr.key statement zk opts.profile opts.devKeys
        opts.spillDir opts.isOneHop opts.tiling2Bundle
    | none, none => throw (IO.userError Compression.stagesRequired)
    | none, some aiur => do
      Compression.checkClaim (Ix.Claim.ser wrapper.claim) statement
      let out ← outputDirectory opts addr
      if opts.fresh then IO.eprintln s!"[legacy compress] fresh: replacing stage artifacts in {out}"
      let raw ← FormalAggregate.rawProof .aggr wrapper.proof
      Compression.releaseGpuMemory
      IO.eprintln s!"Compressing raw aggregate root {addr} with {setup}."
      AiurCompression.runOptions aiur ctx.aggr.key raw (Ix.Claim.ser wrapper.claim) statement
        out opts.devSrs opts.fresh
  if opts.aiur.isSome then IO.eprintln AiurCompression.legacyPairingNotice
  let compressed : Ixon.Proof := { claim := wrapper.claim, proof }
  StoreIO.toIO (Store.write (Ixon.Proof.ser compressed))

/-- Compress a stored aggregate proof and return the compressed proof address. -/
def compressRoot (p : Cli.Parsed) (addr : Address) (opts : Options)
    (vctx? : Option FormalAggregate.VerifyContext := none)
    (printZkBanner : Bool := true) : IO Address := do
  if opts.fresh && opts.aiur.isSome then AiurCompression.resetOutput (← outputDirectory opts addr)
  let setup ← preflight p opts
  if printZkBanner && opts.stark == some true then
    IO.eprintln StarkShrinker.zkInProgressBanner
  compressProof p addr (← Compression.readProof addr) opts setup vctx?

/-- Handler for production `ix compress`: Endpoint 1 STARK shrinking only. -/
def runCompressCmd (p : Cli.Parsed) : IO UInt32 := do
  let ep1 ←
    try
      FormalAiur.rejectIxvmACompiledConflict p
      IO.ofExcept (Ep1CompressOptions.parse p)
    catch e =>
      IO.eprintln s!"compress: {e}"
      return exitUsage
  let some proofArg := p.positionalArg? "proof"
    | p.printError "error: must specify <proof> address or file"; return exitUsage
  try
    let opts ← (Options.ofEp1 ep1).resolveDefaultHops
    let input := proofArg.as! String
    let setup ← preflight p opts
    if ep1.mode.isZk then
      IO.eprintln StarkShrinker.zkInProgressBanner
    let (addr, wrapper) ← Compression.readProofInput input
    checkInput wrapper true
    let compiledMode := FormalAiur.compiledIxvmSelected p
    let prelimRoute : ClaimPolicy.Route :=
      if compiledMode then .compiledAggregated else .aggregate
    let prelimStatement ← admitForCompress p wrapper.claim true prelimRoute
    checkFormalRoot wrapper.proof
    let (vctx?, statement) ← if compiledMode || (← FormalAiur.fixedIxvmVkEnabled p) then
        let c ← FormalAggregate.verifyContext p
        let s ← admitForCompress p wrapper.claim true (c.route false)
        pure (some c, s)
      else
        pure (none, prelimStatement)
    IO.eprintln s!"[compress] producer input claim {Address.blake3 (Ix.Claim.ser wrapper.claim)} \
      (producer run only; output proof is not yet independently verified — run `ix verify` on the \
      emitted proof):\n{statement}"
    let result ← compressProof p addr wrapper opts setup vctx?
    if p.hasFlag "json" then
      let fields : List (String × Lean.Json) := [
        ("ok", Lean.Json.bool true),
        ("proof", Lean.Json.str (toString result)),
        ("mode", Lean.Json.str ep1.mode.label),
        ("profile", Lean.Json.str ep1.profile.label),
        ("hops", match opts.hops with | some h => Lean.toJson h | none => Lean.Json.null)
      ] ++ (if ep1.mode.isZk then [("zkInProgress", Lean.Json.bool true)] else [])
      IO.println (Lean.Json.mkObj fields).compress
    else
      IO.println (toString result)
    return exitOk
  catch e =>
    IO.eprintln s!"compress: {e}"
    return exitError

/-- Handler for `ix legacy compress` (`--aiur-gl` / `--aiur-chain`; `--aiur-stages` is
dispatched by `Ix.Cli.AiurStages.legacyCompressCmd`). -/
def runLegacyCompressCmd (p : Cli.Parsed) : IO UInt32 := do
  IO.eprintln AiurCompression.legacyPairingNotice
  let (curve, aiur) ←
    try
      FormalAiur.rejectIxvmACompiledConflict p
      if p.hasFlag "aiur-stages" || p.hasFlag "aiur-stages-digest" then
        throw <| IO.userError "--aiur-stages is not available in this build"
      if p.hasFlag "memory-gb" || p.hasFlag "cache" || p.hasFlag "no-gpu-lock" || p.hasFlag "root-vk" then
        throw <| IO.userError "--memory-gb, --cache, --no-gpu-lock and --root-vk require --aiur-stages"
      if FormalAiur.compiledIxvmSelected p then
        throw <| IO.userError "legacy pairing compression requires `--backend ixvm-a`"
      let curve ← IO.ofExcept (resolveCurve p)
      let aiur ← if AiurCompression.selected p then some <$> AiurCompression.options p else pure none
      pure (curve, aiur)
    catch e =>
      IO.eprintln s!"legacy compress: {e}"
      return exitUsage
  let some proofArg := p.positionalArg? "proof"
    | p.printError "error: must specify <proof> address or file"; return exitUsage
  try
    let opts : Options := {
      curve
      stark := none
      fresh := p.hasFlag "fresh"
      devSrs := p.hasFlag "dev-srs"
      out := (p.flag? "out").map (·.as! String)
      aiur }
    let input := proofArg.as! String
    let early ← if opts.aiur.isNone then some <$> preflight p opts else pure none
    let (addr, wrapper) ← Compression.readProofInput input
    checkInput wrapper false
    let fixedAggr ← FormalAiur.fixedIxvmVkEnabled p
    let statement ← admitForCompress p wrapper.claim false (.aggregate (fixedIxvmVk := fixedAggr))
    if opts.fresh && opts.aiur.isSome then AiurCompression.resetOutput (← outputDirectory opts addr)
    let setup ← match early with
      | some setup => pure setup
      | none => preflight p opts
    IO.eprintln s!"[legacy compress] producer input claim {Address.blake3 (Ix.Claim.ser wrapper.claim)} \
      (producer run only; output proof is not yet independently verified — run `ix legacy verify` on the \
      emitted proof):\n{statement}"
    let result ← compressProof p addr wrapper opts setup none
    IO.println (toString result)
    return exitOk
  catch e =>
    IO.eprintln s!"legacy compress: {e}"
    return exitError

/-- Legacy pairing compress command definition (without `--aiur-stages`, which
`Ix.Cli.AiurStages.legacyCompressCmd` attaches when Mathlib exporters are linked). -/
def legacyCompressBaseCmd : Cli.Cmd :=
  withFlags `[Cli|
    compress VIA runLegacyCompressCmd;
    "Legacy pairing compression (BN254 / BLS12-381 KZG/PLONK; not supported in production — see docs/legacy-pairing.md). Production proofs use `ix compress`."
    FLAGS:
      "memory-gb" : Nat; "Memory budget in GiB for --aiur-stages (default: manifest's memory_gb)."
      "cache" : String; "Export cache directory for --aiur-stages (default: manifest's cache)."
      "no-gpu-lock"; "With --aiur-stages, allow concurrent GPU stages."
      "root-vk" : String; "With --aiur-stages: trusted root verifier key."
      "fresh"; "Replace prior compression stages in --out with newly generated proofs."
    ARGS:
      proof : String; "Aggregate Ixon.Proof file or 64-hex store address."
  ] (#[
    outFlag "Output directory for stage proofs (default ~/.ix/compression/<root>)."
  ] ++ legacyPairingFlags ++ ixvmBackendFlags ++ aggrBackendFlags ++ claimPolicyBaseFlags)

end Ix.Cli.CompressCmd

open Ix.Cli.CompressCmd Ix.Cli.Options in
def compressCmd : Cli.Cmd :=
  withFlags `[Cli|
    compress VIA runCompressCmd;
    "Shrink a formal aggregate CheckEnv or Catalog root into an Endpoint 1 STARK (IXSTARK6 v3; default: --mode stark --profile compact --hops 1, ~5 MiB). Pass --hops 4 or --tiling2-bundle <dir> (or set IX_TILING2_BUNDLE_DIR) for < 500 KiB 4-hop lean-tiling2-v1 shrinking."

    ARGS:
      proof : String; "Aggregate Ixon.Proof file or 64-hex content address in the store."
  ] (ep1CompressFlags ++ ixvmBackendFlags ++ aggrBackendFlags ++ verifierArtifactFlags ++
     claimPolicyBaseFlags ++ #[jsonFlag])

open Ix.Cli.Options in
def devCompressCmd : Cli.Cmd :=
  renameCmd (withFlags compressCmd ixvmDevOnlyFlags) "compress"
    (some "Developer variant of `ix compress` enabling `--dev-keys` and `--allow-uncertified-ixvm` (not production-secure).")

end
