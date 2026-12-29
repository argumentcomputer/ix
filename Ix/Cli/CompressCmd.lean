module
public import Cli
public import Ix.Cli.Compression
public import Ix.Cli.CompressionCmd
public import Ix.Cli.StarkShrinker
public import Ix.Cli.FormalAggregate
public import Ix.Cli.WhirD2
public import Ix.Cli.FormalCompress
public import Ix.Cli.AiurCompression
public import Ix.Cli.ClaimPolicy
public import Ix.Cli.Options

/-! # `ix compress`: Pure Protocol `v7` + Option D2 `CertiWHIR` Compression (`Ix.Cli.CompressCmd`)

Production `ix compress` compresses a verified Pure Protocol `v7` aggregate root (`CheckEnv`
or `Catalog`, `F9 00` / `IXV7AG0\0`) into a cryptographically bound Option D2 (`WHIR-in-WHIR`,
`WhirEnvelopeHeaderV2`, `envelopeVersion = 2`) proof:
- `--mode stark` emits `F9 04 00 06` Transparent (`< 512,000 B`),
- `--mode stark-zk` emits `F9 05 00 06` ZOOK MSB Hiding ZK (`< 560,000 B`, `64 B` leaf salts),
- ALWAYS cryptographically verifies the input Pure `v7` aggregate proof in BOTH Lean
  (`FormalAggregate.verifyAggrWrapper`) and Rust (`multi_stark::System::verify_batch_statement`),
  enforces frozen pinned `aggregation-v7{,-a,-c}-vk64` digests on release `ix compress`, proves
  `Hop 3` (`PROG_VERIFY_BATCH_V7`) + `Hop 4` (`WhirVerAir`), and self-verifies before writing!
- Legacy `v1` standalone PCS stubs (`envelopeVersion = 1`) are retired and never emitted.

Legacy Protocol `v6` (`Fp^3` BLAKE3: `IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`)
was retired in Ix 0.6.0 and is rejected fail-closed.

All legacy BLS12-381 KZG/PLONK pairing commands are confined to `ix legacy compress`
(`runLegacyCompressCmd` / `Ix.Cli.AiurStages.legacyCompressCmd`); legacy BN254 (`EP3`)
was removed in Ix 0.6.0. -/

public section
namespace Ix.Cli.CompressCmd

open Ix.Cli.Options

/-- Selected compression output and its setup policy. -/
structure Options where
  curve : String := "bls12-381"
  /-- `some zk` shrinks into an Endpoint 1 STARK (`stark-zk` when `zk = true`);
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
    let modeCapStr := if zk then "< 560,000 B ZK" else "< 512,000 B transparent"
    let loweringDesc := if opts.isOneHop then
        "1-hop Pure v7 contractive (mla=4, lfp=8)"
      else
        match opts.hops with
        | some h => s!"{h}-hop Pure v7 CertiWHIR ({modeCapStr})"
        | none => s!"multi-hop Pure v7 CertiWHIR ({modeCapStr})"
    let paramsDesc :=
      match opts.profile with
      | .compact =>
        s!"CheckEnv/Catalog: Pure v7 CDHZ25 compact ({loweringDesc}, F9 00 / F9 02, Fp^5 + BLAKE2b-512, lb=3, mla=4, lfp=8, q=187, qpow=28, 128-bit PQ QROM)"
      | .balanced =>
        s!"CheckEnv/Catalog: Pure v7 CDHZ25 balanced ({loweringDesc}, F9 00 / F9 02, Fp^5 + BLAKE2b-512, lb=3, mla=4, lfp=8, q=187, qpow=28, 128-bit PQ QROM)"
      | .fast =>
        s!"CheckEnv/Catalog: Pure v7 CDHZ25 fast ({loweringDesc}, F9 00 / F9 02, Fp^5 + BLAKE2b-512, lb=3, mla=4, lfp=8, q=187, qpow=28, 128-bit PQ QROM)"
    let d2Plan ← IO.ofExcept (WhirD2.resolveCompressPlan zk opts.profile)
    if zk then
      return s!"Pure Protocol v7 + Option D2 CertiWHIR (--mode stark-zk, zero-knowledge; {d2Plan.describe}; {paramsDesc})"
    else
      return s!"Pure Protocol v7 + Option D2 CertiWHIR (--mode stark, transparent NON-ZK; {d2Plan.describe}; {paramsDesc})"
  -- Legacy pairing path (`opts.stark == none`)
  if FormalAiur.compiledIxvmSelected p then
    throw <| IO.userError "legacy pairing compression requires `--backend ixvm-a`"
  if opts.devKeys then
    throw <| IO.userError "--dev-keys applies to Endpoint 1 STARK shrinking, not legacy pairing compression"
  if opts.spillDir.isSome then
    throw <| IO.userError "--spill-dir applies to Endpoint 1 STARK shrinking, not legacy pairing compression"
  if opts.hops.isSome || opts.tiling2Bundle.isSome then
    throw <| IO.userError "--hops and --tiling2-bundle apply to Endpoint 1 STARK shrinking, not legacy pairing compression"
  let some _aiur := opts.aiur | throw (IO.userError Compression.stagesRequired)
  throw <| IO.userError "legacy BN254 --aiur-gl / --aiur-chain paths were removed in Ix 0.6.0; \
    BLS12-381 requires --aiur-stages, or use production `ix compress`"

/-- Refuse an input other than an uncompressed proof of a `CheckEnv` (or `Catalog`
for native STARK shrinking) claim. -/
def checkInput (wrapper : Ixon.Proof) (nativeStark : Bool := false) : IO Unit := do
  if Compression.isCompressed wrapper.proof || StarkShrinker.isShrunk wrapper.proof
      || StarkShrinker.isCertiWhir wrapper.proof
      || FormalAggregate.isL3Proof wrapper.proof
      || FormalAggregate.isRetiredL3Bn254Proof wrapper.proof then
    throw <| IO.userError "proof is already compressed or shrunk"
  if FormalAggregate.isRetiredV6Proof wrapper.proof then
    throw <| IO.userError (FormalAggregate.retiredV6ErrorMessage "compression input")
  if nativeStark && FormalAggregate.isV7ZkEnvelopeHeader wrapper.proof then
    throw <| IO.userError "Option D2 CertiWHIR compression requires a transparent Pure Protocol v7 \
      aggregate root (IXV7AG0 or F9 00 00 06); F9 02 00 06 v7-zk roots are already hiding STARK proofs"
  match wrapper.claim with
  | .checkEnv .. => pure ()
  | .catalog _ =>
    unless nativeStark do
      throw <| IO.userError "KZG/SNARK compression requires an aggregate CheckEnv proof"
  | _ => throw <| IO.userError "compression requires an aggregate CheckEnv proof"

/-- Admit `claim` for compression: non-catalog claims go through `ClaimPolicy.admit`;
a `.catalog` root with native STARK shrinking is formatted via `ClaimPolicy.statement`. -/
def admitForCompress (p : Cli.Parsed) (claim : Ix.Claim) (nativeStark : Bool)
    (route : ClaimPolicy.Route) (vcfg : BatchVerifier.Config := {}) : IO String := do
  match claim with
  | .catalog _ =>
    unless nativeStark do
      throw <| IO.userError "KZG/SNARK compression requires an aggregate CheckEnv proof"
    let base ← IO.ofExcept (ClaimPolicy.statement claim (route := route))
    pure (base ++
      "\n  note: verifying the shrunk catalog proof requires `ix verify --aggregate --ixc <CATALOG>`")
  | _ => ClaimPolicy.admit p claim (route := route) (vcfg := vcfg)

/-- Typed summary decoded from a legacy stage envelope check. -/
structure StageEnvelopeSummary where
  envelopeDigest : String
  l3EnvelopeVerified : Bool
  verifierBundlePath : Option String := none
  verifierBundleDigest : Option String := none
  deriving BEq, Repr, Inhabited

/-- Load the terminal envelope identified by a legacy stage run before publishing its proof.
Parses the legacy stage-run summary string once at the outer edge into a typed
`StageEnvelopeSummary` (retained solely for `Tests.CompressionCli` compatibility). -/
def readStageEnvelope (summary out curve : String) : IO (StageEnvelopeSummary × ByteArray) := do
  let json ← IO.ofExcept (Lean.Json.parse summary)
  let l3 ← IO.ofExcept <| (json.getObjVal? "l3").mapError fun _ =>
    "the compression stages completed without producing an L3 proof"
  let verified := (json.getObjVal? "checks" >>= fun checks =>
    checks.getObjValAs? Bool "l3_envelope_verified").toOption.getD false
  unless verified do
    throw (IO.userError "the compression stages did not verify the L3 envelope")
  let digest ← IO.ofExcept (l3.getObjValAs? String "envelope_blake3")
  let envelopePath := System.FilePath.mk out / "l3-proof.bin"
  let l3ProofBytes ← IO.FS.readBinFile envelopePath
  unless toString (Address.blake3 l3ProofBytes) == digest do
    throw (IO.userError s!"{envelopePath} differs from the envelope verified by this run")
  let tag ← match curve with
    | "bn254" => throw (IO.userError "BN254 (EP3) was removed in Ix 0.6.0; expected bls12-381")
    | "bls12-381" => pure FormalAggregate.l3Bls12381ProofTag
    | _ => throw (IO.userError s!"unknown L3 curve {curve}")
  unless l3ProofBytes.extract 0 tag.size == tag do
    throw (IO.userError s!"{envelopePath} does not carry the {curve} L3 proof tag")
  let summaryTyped : StageEnvelopeSummary := {
    envelopeDigest := digest
    l3EnvelopeVerified := true
    verifierBundlePath := (l3.getObjValAs? String "verifier_bundle_path").toOption
    verifierBundleDigest := (l3.getObjValAs? String "verifier_bundle_blake3").toOption
  }
  return (summaryTyped, l3ProofBytes)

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

/-- Pure Protocol `v7` + `CertiWHIR` compression uses pinned Pure `v7` verifying keys
(`tools/formal-aiur.keys`) directly and does not require legacy `v6` `tiling2` bundles or
retired `shrinker` pin lines. Retained for API compatibility. -/
def checkTiling2Bundle (_opts : Options) : IO Unit :=
  pure ()

/-- Preflight admissibility check for Option D2 (`WHIR-in-WHIR`) `CertiWHIR` compression.
Production `ix compress` and `ix prove env --compress` are enabled with pinned
`aggregation-v7{,-a,-c}-vk64` + full `Hop 3` (`PROG_VERIFY_BATCH_V7`) + `Hop 4` (`WhirVerAir`)
binding; dev-only flags (`--diagnostic-pcs-only`) remain prohibited on release commands. -/
def checkCertiWhirCompressAdmissible (p : Cli.Parsed) (devMode : Bool := false) : IO Unit := do
  if !devMode && p.hasFlag "diagnostic-pcs-only" then
    throw <| IO.userError "--diagnostic-pcs-only is not available on release `ix compress`; use `ix dev compress`"

/-- Resolve the canonical Option D2 `WhirD2.CompressPlan` for `(isZk, profile, shardCount)`. -/
def optionD2CompressPlan (isZk : Bool) (profile : CompressProfile) (shardCount : Nat := 8) :
    Except String WhirD2.CompressPlan :=
  WhirD2.resolveCompressPlan isZk profile shardCount

/-- Compress a verified Pure Protocol `v7` (`F9 00` / `IXV7AG0\0`) aggregate root (`CheckEnv`
or `Catalog`) into a cryptographically bound Option D2 (`WHIR-in-WHIR`, `WhirEnvelopeHeaderV2`,
`F9 04 00 06` `< 512,000 B` Transparent or `F9 05 00 06` `< 560,000 B` ZOOK MSB ZK) proof.
ALWAYS cryptographically verifies the input Pure `v7` aggregate proof in BOTH Lean
(`FormalAggregate.verifyAggrWrapper`) and Rust (`multi_stark::System::verify_batch_statement`),
enforces frozen pinned `aggregation-v7{,-a,-c}-vk64` digests unless `allowUnpinnedDevKeys = true`
(`ix dev compress --dev-keys`), and checks strict mode-aware output caps & `v2` prefix. -/
private def shrink (p : Cli.Parsed) (addr : Address) (wrapper : Ixon.Proof)
    (setup : String) (ctx : FormalAggregate.VerifyContext) (statement : ByteArray)
    (isZk : Bool) (profile : CompressProfile) (allowUnpinnedDevKeys : Bool := false) :
    IO ByteArray := do
  match wrapper.claim with
  | .checkEnv .. | .catalog _ => pure ()
  | _ => throw <| IO.userError "CertiWHIR compression requires a CheckEnv or Catalog claim"
  -- Fail closed: cryptographically verify the input Pure v7 aggregate proof in Lean before compressing.
  FormalAggregate.verifyAggrWrapper ctx wrapper
  let (hasDevice, device) ← match (p.flag? "gpu-device").map (·.as! Nat) with
    | some d => pure (true, d.toUInt32)
    | none => do
      let gpus := (← FormalAiur.resources).gpus
      if gpus > 0 then
        let first := ((← IO.getEnv "MULTI_STARK_CUDA_DEVICE").bind String.toNat?).getD 0
        pure (true, first.toUInt32)
      else
        pure (false, (0 : UInt32))
  let presetCode : UInt8 := match profile with
    | .balanced => Ix.Cert.V7.WhirEnvelopePreset.cdhz25.code
    | .compact | .fast => Ix.Cert.V7.WhirEnvelopePreset.v7J.code
  let modeCap := Ix.Cert.Whir.whirMaxEnvelopeBytesForMode isZk
  let modeLabel := if isZk then s!"v7-whir-128-zk (F9 05 v2, < {modeCap} B)"
                   else s!"v7-whir-128 (F9 04 v2, < {modeCap} B)"
  let rawAggr ← FormalAggregate.rawProof .aggr wrapper.proof
  Compression.releaseGpuMemory
  let out ←
    if allowUnpinnedDevKeys then
      IO.eprintln s!"[DEV UNPINNED KEYS] Compressing verified Pure v7 aggregate root {addr} into Option D2 CertiWHIR {modeLabel} ({setup})."
      StarkShrinker.compressV7CertiWhirDiagnosticRaw ctx.aggr.key statement rawAggr isZk presetCode hasDevice device
    else
      IO.eprintln s!"Compressing verified Pure v7 aggregate root {addr} into bound Option D2 CertiWHIR {modeLabel} ({setup})."
      StarkShrinker.compressV7CertiWhirRaw ctx.aggr.key statement rawAggr isZk presetCode hasDevice device
  unless Ix.Cert.Whir.isWhirV2EnvelopePrefix out do
    throw <| IO.userError "Option D2 CertiWHIR compressor did not emit a canonical WhirEnvelopeHeaderV2 (envelopeVersion=2) envelope"
  unless out.size < modeCap do
    throw <| IO.userError s!"Option D2 CertiWHIR envelope ({out.size} B) violates strict mode cap (< {modeCap} B)"
  return out

/-- Compress the aggregate root `addr`, persist the compressed proof under the
same claim and return its address. -/
private def compressProof (p : Cli.Parsed) (addr : Address) (wrapper : Ixon.Proof)
    (opts : Options) (setup : String)
    (vctx? : Option FormalAggregate.VerifyContext := none)
    (vcfg : BatchVerifier.Config := {}) (devMode : Bool := false) : IO Address := do
  checkInput wrapper opts.stark.isSome
  unless FormalCompress.isCompressibleRoot wrapper.proof do
    if FormalAggregate.isV7ZkEnvelopeHeader wrapper.proof then
      throw <| IO.userError "Option D2 CertiWHIR compression requires a transparent Pure Protocol v7 \
        aggregate root (IXV7AG0 or F9 00 00 06); F9 02 00 06 v7-zk roots are already hiding STARK proofs"
    throw <| IO.userError "compression requires a transparent Pure Protocol v7 formal aggregate root (IXV7AG0 / F9 00 00 06); legacy Protocol v6 (IXAGGR2) roots were retired in Ix 0.6.0"
  checkTiling2Bundle opts
  let allowUnpinnedDevKeys := devMode && (opts.devKeys || p.hasFlag "diagnostic-pcs-only")
  let ctx ← match vctx? with
    | some c => pure c
    | none => FormalAggregate.verifyContext p vcfg
  let statement := ctx.statementBytes wrapper.claim
  let proof ← match opts.stark, opts.aiur with
    | some zk, _ =>
      shrink p addr wrapper setup ctx statement zk opts.profile
        (allowUnpinnedDevKeys := allowUnpinnedDevKeys)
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
    (vcfg : BatchVerifier.Config := {}) (devMode : Bool := false) : IO Address := do
  if opts.fresh && opts.aiur.isSome then AiurCompression.resetOutput (← outputDirectory opts addr)
  let setup ← preflight p opts
  compressProof p addr (← Compression.readProof addr) opts setup vctx? vcfg devMode

/-- Handler for `ix compress` (`devMode = false`, enforcing pinned `aggregation-v7{,-a,-c}-vk64`)
and `ix dev compress` (`devMode = true`, permitting `--dev-keys` / `--diagnostic-pcs-only` for
unpinned-key Option D2 v2 compression). -/
def runCompressCmdWith (hooks : BatchVerifier.Hooks) (p : Cli.Parsed)
    (devMode : Bool := false) : IO UInt32 := do
  let vcfg := BatchVerifier.Config.select p hooks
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
    if ep1.mode.isZk then
      IO.eprintln BatchVerifier.zkInProgressNotice
    let input := proofArg.as! String
    let setup ← preflight p opts
    let (addr, wrapper) ← Compression.readProofInput input
    checkInput wrapper true
    let compiledMode := FormalAiur.compiledIxvmSelected p
    let prelimRoute : ClaimPolicy.Route :=
      if compiledMode then .compiledAggregated else .aggregate
    let prelimStatement ← admitForCompress p wrapper.claim true prelimRoute vcfg
    -- Fail closed before loading `.ixa`/VK artifacts unless input is a transparent Pure v7 root.
    unless FormalCompress.isCompressibleRoot wrapper.proof do
      if FormalAggregate.isV7ZkEnvelopeHeader wrapper.proof then
        throw <| IO.userError "Option D2 CertiWHIR compression requires a transparent Pure Protocol v7 \
          aggregate root (IXV7AG0 or F9 00 00 06); F9 02 00 06 v7-zk roots are already hiding STARK proofs"
      throw <| IO.userError "compression requires a transparent Pure Protocol v7 formal aggregate root (IXV7AG0 / F9 00 00 06); legacy Protocol v6 (IXAGGR2) roots were retired in Ix 0.6.0"
    checkCertiWhirCompressAdmissible p devMode
    let (vctx?, statement) ← if compiledMode || (← FormalAiur.fixedIxvmVkEnabled p) then
        let c ← FormalAggregate.verifyContext p vcfg
        let s ← admitForCompress p wrapper.claim true (c.route false) vcfg
        pure (some c, s)
      else
        pure (none, prelimStatement)
    IO.eprintln s!"Compressing a proof of claim {Address.blake3 (Ix.Claim.ser wrapper.claim)}:\n\
      {statement}"
    let result ← compressProof p addr wrapper opts setup vctx? vcfg devMode
    if p.hasFlag "json" then
      let hopsStr := match opts.hops with | some h => toString h | none => "none"
      IO.println s!"ok proof={result} mode={ep1.mode.label} profile={ep1.profile.label} hops={hopsStr}"
    else
      IO.println (toString result)
    return exitOk
  catch e =>
    IO.eprintln s!"compress: {e}"
    return exitError

def runCompressCmd (p : Cli.Parsed) : IO UInt32 :=
  runCompressCmdWith {} p false

def runDevCompressCmdWith (hooks : BatchVerifier.Hooks) (p : Cli.Parsed) : IO UInt32 :=
  runCompressCmdWith hooks p true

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
    IO.eprintln s!"Compressing a proof of claim {Address.blake3 (Ix.Claim.ser wrapper.claim)}:\n\
      {statement}"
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
    "Legacy BLS12-381 pairing compression (BN254/EP3 removed in Ix 0.6.0; not supported in production — see docs/legacy-pairing.md). Production proofs use `ix compress`."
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
def compressCmdWith (hooks : Ix.Cli.BatchVerifier.Hooks) : Cli.Cmd :=
  let handler := fun p => runCompressCmdWith hooks p false
  withFlags `[Cli|
    compress VIA handler;
    "Compress a verified Pure Protocol v7 aggregate CheckEnv or Catalog root into a bound Option D2 CertiWHIR WHIR-in-WHIR proof (WhirEnvelopeHeaderV2: F9 04 < 512,000 B transparent or F9 05 < 560,000 B ZOOK MSB ZK, verified pure-Lean by `ix verify`)."

    ARGS:
      proof : String; "Aggregate Ixon.Proof file or 64-hex content address in the store."
  ] (ep1CompressFlags ++ ixvmBackendFlags ++ aggrBackendFlags ++ verifierArtifactFlags ++
     claimPolicyBaseFlags ++ #[jsonFlag])

open Ix.Cli.CompressCmd Ix.Cli.Options in
def compressCmd : Cli.Cmd := compressCmdWith {}

open Ix.Cli.CompressCmd Ix.Cli.Options in
def devCompressCmdWith (hooks : Ix.Cli.BatchVerifier.Hooks) : Cli.Cmd :=
  let handler := runDevCompressCmdWith hooks
  withFlags `[Cli|
    compress VIA handler;
    "DEV ONLY (NOT A RELEASE COMPRESSOR): Pure Protocol v7 Option D2 compression with developer flags (--dev-keys, --allow-uncertified-ixvm, --diagnostic-pcs-only for unpinned-key Option D2 WhirEnvelopeHeaderV2 envelopes)."

    ARGS:
      proof : String; "Aggregate Ixon.Proof file or 64-hex content address in the store."
  ] (ep1CompressFlags ++ ixvmBackendFlags ++ ixvmDevFlags ++ aggrBackendFlags ++
     verifierArtifactFlags ++ claimPolicyBaseFlags ++ #[
       jsonFlag,
       boolFlag "diagnostic-pcs-only" "DEV ONLY: run bound Option D2 CertiWHIR v2 compression with unpinned dev keys (verifies inner Pure v7 proof in both Lean and Rust first; zero legacy v1 PCS stubs)."
     ])

open Ix.Cli.CompressCmd Ix.Cli.Options in
def devCompressCmd : Cli.Cmd := devCompressCmdWith {}

end
