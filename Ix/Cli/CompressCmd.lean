module
public import Cli
public import Ix.Cli.Compression
public import Ix.Cli.CompressionCmd
public import Ix.Cli.StarkShrinker
public import Ix.Cli.FormalAggregate
public import Ix.Cli.FormalCompress
public import Ix.Cli.AiurCompression
public import Ix.Cli.ClaimPolicy

public section
namespace Ix.Cli.CompressCmd

/-- Selected compression output: the curve backend (for KZG/SNARK), the proof
system, and the setup policy.
`finalProof`: 0 = kzg, 1 = plonk, 2 = groth16, 3 = stark-128 (v6), 4 = stark-128-zk (v6-zk). -/
structure Options where
  curve : String := "bn254"
  finalProof : UInt8 := 0
  compact : Bool := false
  aiurShrinker : Bool := false
  devKeys : Bool := false
  blake3Air : Bool := false
  compactRoot : Bool := false
  ep1CacheDir : Option String := none
  ep1CacheMode : Option String := none
  devKzgSrs : Bool := false
  devFinalSrs : Bool := false
  out : Option String := none
  rootVk : Option String := none
  fresh : Bool := false
  aiur : Option AiurCompression.Options := none

private def parseBoolEnv (name : String) : IO Bool := do
  match ← IO.getEnv name with
  | none => return false
  | some raw =>
    match raw.trimAscii.toString.toLower with
    | "" | "0" | "false" | "no" => return false
    | "1" | "true" | "yes" => return true
    | other => throw <| IO.userError s!"invalid {name}={other}: expected 0 or 1"

private def validateCacheMode (label raw : String) : IO Unit := do
  match raw.trimAscii.toString.toLower with
  | "full" | "compact" | "no-lde" | "no_lde" | "compact-no-lde" | "compact_no_lde" => pure ()
  | other => throw <| IO.userError s!"invalid {label}={other}: expected full or compact"

private def fmtElapsed (startMs nowMs : Nat) : String :=
  let ms := nowMs - startMs
  s!"{ms / 1000}.{(ms % 1000) / 100}{(ms % 100) / 10}s"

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

/-- Whether `finalProof` selects Endpoint 1 native `Fp^3` STARK shrinking. -/
def isNativeStark (finalProof : UInt8) : Bool :=
  finalProof == 3 || finalProof == 4

/-- Select the proof system independently of its setup policy. -/
def finalOf : String → Except String UInt8
  | "kzg" => .ok 0
  | "plonk" => .ok 1
  | "groth16" => .ok 2
  | "stark-128" => .ok 3
  | "stark-128-zk" => .ok 4
  | other => .error s!"unknown compression output {other}: expected kzg, plonk, groth16, stark-128 or stark-128-zk"

/-- What the final keys of a `--dev-final-srs` run are, for the setup banner: the
banner's setup description (`Compression.describeSetupForCurve`) is the inner
KZG setup's. Development PLONK keys are set up on powers
from a fixed public seed, so anyone can derive their trapdoor and forge proofs;
development Groth16 keys come from a setup generated locally, not under a
ceremony. -/
def finalSetupNote (opts : Options) : Option String :=
  if !opts.devFinalSrs then none
  else if opts.finalProof == 1 then
    some "; final PLONK keys: a known-trapdoor development SRS derived from a public seed \
      (anyone can forge final proofs and the PlonkVerifier.sol written with them accepts \
      them; NOT production-secure, never deploy it)"
  else if opts.finalProof == 2 then
    some "; final Groth16 keys: a development setup generated locally, not under a ceremony \
      (NOT production-secure)"
  else none

/-- Check what can be checked before proving: the setup is configured and
authenticates, and the options are consistent. Returns the setup description. -/
def preflight (p : Cli.Parsed) (opts : Options) : IO String := do
  if isNativeStark opts.finalProof then
    if opts.aiur.isSome then
      throw <| IO.userError "--aiur-gl / --aiur-chain cannot be combined with --stark-128 / --stark-128-zk"
    if p.hasFlag "curve" || p.hasFlag "bn254" || p.hasFlag "bls12-381" then
      throw <| IO.userError "--curve, --bn254 and --bls12-381 are not used with --stark-128 / --stark-128-zk"
    if opts.devKzgSrs || opts.devFinalSrs || opts.fresh || opts.out.isSome then
      throw <| IO.userError "--dev-kzg-srs, --dev-final-srs, --fresh and --out are not used with --stark-128 / --stark-128-zk"
    let envBlake3Air ← parseBoolEnv "IX_EP1_BLAKE3_AIR"
    let envCompactRoot ← parseBoolEnv "IX_COMPACT_ROOT"
    let useBlake3Air := opts.blake3Air || envBlake3Air
    let useCompactRoot := opts.compactRoot || envCompactRoot
    if opts.aiurShrinker then
      if opts.blake3Air || opts.compactRoot || opts.ep1CacheDir.isSome || opts.ep1CacheMode.isSome then
        throw <| IO.userError "--blake3-air, --compact-root, --ep1-cache-dir and --ep1-cache-mode are for the Plonkish shrinker (incompatible with --aiur-shrinker)"
      let paramsDesc := if opts.compact then
        "Lean-compiled Aiur ULTRA_COMPACT_400KB_ZK (lb=4, q=55, qpow=30, mla=3, lfp=8, 137.53b classical Johnson query-phase estimate)"
      else
        "Lean-compiled Aiur COMPACT_400KB_BALANCED (lb=4, q=58, qpow=28, mla=3, lfp=8, 141.39b classical Johnson query-phase estimate)"
      let keysDesc := if opts.devKeys then ", unpinned development keys (--dev-keys)" else ", pinned keys"
      if opts.finalProof == 4 then
        return s!"Endpoint 1 Lean-compiled Aiur Fp^3 STARK shrinker (--stark-128-zk --aiur-shrinker, Protocol v6-zk, transparent, {paramsDesc}{keysDesc})"
      else
        return s!"Endpoint 1 Lean-compiled Aiur Fp^3 STARK shrinker (--stark-128 --aiur-shrinker, Protocol v6, transparent NON-ZK, {paramsDesc}{keysDesc})"
    if opts.devKeys then
      throw <| IO.userError "--dev-keys requires --aiur-shrinker with --stark-128 or --stark-128-zk"
    if useCompactRoot && opts.rootVk.isSome then
      throw <| IO.userError "--compact-root cannot be combined with --root-vk"
    match opts.ep1CacheMode with
    | some m => validateCacheMode "--ep1-cache-mode" m
    | none =>
      match ← IO.getEnv "IX_EP1_CACHE_MODE" with
      | some envM =>
        if !envM.trimAscii.toString.isEmpty then
          validateCacheMode "IX_EP1_CACHE_MODE" envM
      | none => pure ()
    let compactRootDesc ← if useCompactRoot then
        some <$> FormalCompress.compactRootProfileDesc
      else pure none
    -- The Johnson figures are classical query-phase estimates, not theorems about the shipped
    -- verifier; 32-byte BLAKE3 gives about 85-bit post-quantum collision resistance.
    let paramsDesc := if opts.compact then
      "1-circuit Plonkish ULTRA_COMPACT_400KB_ZK (lb=4, q=55, qpow=30, mla=3, lfp=8, 137.53b classical Johnson query-phase estimate, ~344-389 KiB)"
    else
      "1-circuit Plonkish COMPACT_400KB_BALANCED (lb=4, q=58, qpow=28, mla=3, lfp=8, 141.39b classical Johnson query-phase estimate, ~361-405 KiB)"
    let extraDesc :=
      (if useBlake3Air then ", Blake3Air" else "") ++
      (match compactRootDesc with
       | some desc => s!", compact 8-ary root ({desc})"
       | none => "")
    if opts.finalProof == 4 then
      return s!"Endpoint 1 native Fp^3 STARK shrinker (--stark-128-zk, Protocol v6-zk, zero-knowledge by design; CertiFRI proves Lean-model ROM HVZK while no hiding property is proved for the shipped Rust prover, transparent, {paramsDesc}{extraDesc})"
    else
      return s!"Endpoint 1 native Fp^3 STARK shrinker (--stark-128, Protocol v6, transparent NON-ZK, {paramsDesc}{extraDesc})"
  if opts.compact then
    throw <| IO.userError "--compact requires --stark-128 or --stark-128-zk"
  if opts.aiurShrinker || opts.devKeys then
    throw <| IO.userError "--aiur-shrinker and --dev-keys require --stark-128 or --stark-128-zk"
  if opts.blake3Air || opts.compactRoot || opts.ep1CacheDir.isSome || opts.ep1CacheMode.isSome then
    throw <| IO.userError "--blake3-air, --compact-root, --ep1-cache-dir and --ep1-cache-mode require --stark-128 or --stark-128-zk"
  if opts.aiur.isSome && (opts.finalProof != 0 || opts.rootVk.isSome || opts.devFinalSrs || opts.curve != "bn254") then
    throw (IO.userError "Aiur compression currently produces BN254 KZG proofs; --bls12-381, --plonk, --groth16, --root-vk and --dev-final-srs are incompatible")
  if let some aiur := opts.aiur then
    let _ ← AiurCompression.preflightOptions aiur opts.devKzgSrs
  let setup ← Compression.describeSetupForCurve opts.curve opts.devKzgSrs opts.devFinalSrs opts.finalProof
  -- The description above is the inner setup's; append what the final keys are.
  return setup ++ (finalSetupNote opts).getD ""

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

/-- Compress the aggregate root `addr`, persist the compressed proof under the
same claim and return its address. -/
private def compressProof (p : Cli.Parsed) (addr : Address) (wrapper : Ixon.Proof)
    (opts : Options) (setup : String) : IO Address := do
  let nativeStark := isNativeStark opts.finalProof
  checkInput wrapper nativeStark
  unless FormalCompress.isFormalRoot wrapper.proof do
    throw <| IO.userError "compression requires a formal aggregate root (IXAGGR2); legacy Aiur roots are retired"
  -- The statement comes from the same aggregation backend `ix verify --aggregate`
  -- uses, without loading or preparing IxVM; a trusted root key only replaces
  -- the verifying key the outer verifier checks.
  let tStart ← IO.monoMsNow
  let ctx ← FormalAggregate.aggrContext p
  let tCtx ← IO.monoMsNow
  IO.eprintln s!"[compress] aggregation context ready in {fmtElapsed tStart tCtx}."
  let statement := ctx.statementBytes wrapper.claim
  let aggrKey := ctx.aggr.key
  let vk ← match opts.rootVk with
    | some path => IO.FS.readBinFile path
    | none => pure aggrKey
  if nativeStark then
    let isZk := opts.finalProof == 4
    let envBlake3Air ← parseBoolEnv "IX_EP1_BLAKE3_AIR"
    let envCompactRoot ← parseBoolEnv "IX_COMPACT_ROOT"
    let useBlake3Air := opts.blake3Air || envBlake3Air
    let useCompactRoot := opts.compactRoot || envCompactRoot
    let device? := (p.flag? "gpu-device").map (·.as! Nat)
    let (hasDevice, deviceU32) := match device? with
      | some d => (true, d.toUInt32)
      | none => (false, (0 : UInt32))
    let proof ← match wrapper.claim with
      | .checkEnv .. => do
        if opts.aiurShrinker then
          let verifierPath ← FormalAiur.verifierArtifactPath p
          let pinnedDigest ← StarkShrinker.pinnedVerifierDigest
          let rawAggr ← FormalAggregate.rawProof .aggr wrapper.proof
          let (outerPath, outerDigest, hop1Path, hop1Layout, wideBin, wideCache) ←
            if opts.devKeys then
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
          let keysLabel := if opts.devKeys then "unpinned development keys" else "pinned keys"
          IO.eprintln s!"Shrinking aggregate root {addr} with {setup} [{hopsLabel}, {keysLabel}]."
          let tShrinkStart ← IO.monoMsNow
          let envBytes ← StarkShrinker.shrinkAiurRaw
            outerPath outerDigest hop1Path hop1Layout
            vk statement rawAggr
            isZk opts.compact hasDevice deviceU32
            wideBin wideCache StarkShrinker.pinText opts.devKeys
          let tShrinkEnd ← IO.monoMsNow
          IO.eprintln s!"[compress] shrunk root (Aiur v3) in {fmtElapsed tShrinkStart tShrinkEnd} (total {fmtElapsed tStart tShrinkEnd})."
          pure envBytes
        else
          if useCompactRoot && opts.rootVk.isSome then
            throw <| IO.userError "--compact-root cannot be combined with --root-vk"
          let layout ← Compression.releaseRootLayout vk
          let tNormStart ← IO.monoMsNow
          let (rootVk, root) ← if useCompactRoot then do
              let desc ← FormalCompress.compactRootProfileDesc
              IO.eprintln s!"Normalizing aggregate root {addr} with compact 8-ary FRI ({desc}) for Plonkish STARK shrinking."
              FormalCompress.normalizeCompact p ctx wrapper layout
            else do
              IO.eprintln s!"Normalizing aggregate root {addr} for Plonkish STARK shrinking."
              let root ← FormalCompress.normalize p ctx wrapper layout
              pure (vk, root)
          let tNormEnd ← IO.monoMsNow
          IO.eprintln s!"[compress] normalized root in {fmtElapsed tNormStart tNormEnd}."
          Compression.releaseGpuMemory
          IO.eprintln s!"Shrinking aggregate root {addr} with {setup}."
          let tShrinkStart ← IO.monoMsNow
          let envBytes ← StarkShrinker.shrinkFixedRootWithOptionsRaw rootVk layout root statement
            (opts.ep1CacheDir.getD "") (opts.ep1CacheMode.getD "")
            isZk opts.compact useBlake3Air useCompactRoot hasDevice deviceU32
          let tShrinkEnd ← IO.monoMsNow
          IO.eprintln s!"[compress] shrunk root in {fmtElapsed tShrinkStart tShrinkEnd} (total {fmtElapsed tStart tShrinkEnd})."
          pure envBytes
      | .catalog _ => do
        if opts.blake3Air || opts.compactRoot then
          throw <| IO.userError "--blake3-air and --compact-root require an aggregate CheckEnv proof (not Catalog)"
        if opts.devKeys then
          throw <| IO.userError "--dev-keys applies only to CheckEnv roots (IXSTARK6 v3); Catalog roots shrink with the standalone v1 shrinker against the pinned verifier artifact"
        let verifierPath ← FormalAiur.verifierArtifactPath p
        let pinnedDigest ← StarkShrinker.pinnedVerifierDigest
        let rawAggr ← FormalAggregate.rawProof .aggr wrapper.proof
        IO.eprintln s!"Shrinking catalog aggregate root {addr} with {setup} (v1 Aiur verifier)."
        StarkShrinker.shrinkRaw verifierPath pinnedDigest vk statement rawAggr
          isZk opts.compact hasDevice deviceU32
      | _ => throw <| IO.userError "native STARK shrinking requires a CheckEnv or Catalog claim"
    let shrunk : Ixon.Proof := { claim := wrapper.claim, proof }
    return ← StoreIO.toIO (Store.write (Ixon.Proof.ser shrunk))
  Compression.checkClaim (Ix.Claim.ser wrapper.claim) statement
  let out ← outputDirectory opts addr
  if opts.fresh then IO.eprintln s!"[compress] fresh: replacing stage artifacts in {out}"
  if let some aiur := opts.aiur then
    let raw ← FormalAggregate.rawProof .aggr wrapper.proof
    Compression.releaseGpuMemory
    IO.eprintln s!"Compressing raw aggregate root {addr} with {aiur.label} and {setup}."
    let proof ← AiurCompression.runOptions aiur aggrKey raw (Ix.Claim.ser wrapper.claim) statement
      out opts.devKzgSrs opts.fresh
    let compressed : Ixon.Proof := { claim := wrapper.claim, proof }
    return ← StoreIO.toIO (Store.write (Ixon.Proof.ser compressed))
  -- Every root is normalized to the release's one layout, whose keys the
  -- compression verifier is derived for; the statement must belong to them.
  let layout ← Compression.releaseRootLayout vk
  Compression.checkReleaseStatement (Ix.Claim.ser wrapper.claim) statement
  -- A root normalized earlier into `<out>/root` (`ix compress normalize`, for
  -- instance by a CPU build when the wrap exceeds one device) is reused; the
  -- pipeline refuses a `root/` whose key, statement or layout differ from
  -- this proof's.
  let normalized := System.FilePath.mk out / "root" / "root-proof.bin"
  let isolatedStage := match ← IO.getEnv "IX_COMPRESS_STAGE" with
    | some s => !s.isEmpty
    | none => false
  let root ← if (!opts.fresh || isolatedStage) && (← normalized.pathExists) then do
      IO.eprintln s!"Reusing the normalized root in {normalized}."
      IO.FS.readBinFile normalized
    else do
      IO.eprintln s!"Normalizing aggregate root {addr} for compression."
      FormalCompress.normalize p ctx wrapper layout
  Compression.releaseGpuMemory
  IO.eprintln s!"Compressing aggregate root {addr} with {setup}."
  let proof ← Compression.compressForCurve vk root (Ix.Claim.ser wrapper.claim) statement
    layout out (← Compression.cacheDir).toString opts.curve
    opts.devKzgSrs opts.devFinalSrs opts.finalProof opts.fresh
  if opts.devFinalSrs && opts.finalProof == 1 then
    IO.eprintln s!"WARNING: --dev-final-srs: the final PLONK keys use a development SRS whose \
      trapdoor anyone can derive from the public seed; anyone can forge proofs that the \
      PlonkVerifier.sol written under {out} accepts. Do not deploy it."
  let compressed : Ixon.Proof := { claim := wrapper.claim, proof }
  StoreIO.toIO (Store.write (Ixon.Proof.ser compressed))

/-- Compress a stored aggregate proof and return the compressed proof address. -/
def compressRoot (p : Cli.Parsed) (addr : Address) (opts : Options) : IO Address := do
  if opts.fresh && opts.aiur.isSome then AiurCompression.resetOutput (← outputDirectory opts addr)
  let setup ← preflight p opts
  compressProof p addr (← Compression.readProof addr) opts setup

def runCompressCmd (p : Cli.Parsed) : IO UInt32 := do
  try
    if p.hasFlag "aiur-stages" || p.hasFlag "aiur-stages-blake3" then
      throw <| IO.userError "--aiur-stages must be invoked through the top-level ix compress command"
    if p.hasFlag "memory-gb" || p.hasFlag "cache" || p.hasFlag "no-gpu-lock" then
      throw <| IO.userError "--memory-gb, --cache and --no-gpu-lock require --aiur-stages"
    let modeFlags := #["plonk", "groth16", "stark-128", "stark-128-zk"].filter p.hasFlag
    if modeFlags.size > 1 then
      throw <| IO.userError "choose at most one of --plonk, --groth16, --stark-128, and --stark-128-zk"
    let curve ← IO.ofExcept (resolveCurve p)
    let finalProof : UInt8 :=
      if p.hasFlag "stark-128-zk" then 4
      else if p.hasFlag "stark-128" then 3
      else if p.hasFlag "groth16" then 2
      else if p.hasFlag "plonk" then 1
      else 0
    let aiur ← if AiurCompression.selected p then some <$> AiurCompression.options p else pure none
    let opts : Options := {
      curve
      finalProof
      compact := p.hasFlag "compact"
      aiurShrinker := p.hasFlag "aiur-shrinker"
      devKeys := p.hasFlag "dev-keys"
      blake3Air := p.hasFlag "blake3-air"
      compactRoot := p.hasFlag "compact-root"
      ep1CacheDir := (p.flag? "ep1-cache-dir").map (·.as! String)
      ep1CacheMode := (p.flag? "ep1-cache-mode").map (·.as! String)
      fresh := p.hasFlag "fresh"
      devKzgSrs := p.hasFlag "dev-kzg-srs"
      devFinalSrs := p.hasFlag "dev-final-srs"
      out := (p.flag? "out").map (·.as! String)
      rootVk := (p.flag? "root-vk").map (·.as! String)
      aiur }
    let input := p.positionalArg! "proof" |>.as! String
    if opts.aiur.isSome then
      let (addr, wrapper) ← Compression.readProofInput input
      checkInput wrapper false
      let statement ← ClaimPolicy.admit p wrapper.claim (route := .aggregate)
      if opts.fresh then AiurCompression.resetOutput (← outputDirectory opts addr)
      let setup ← preflight p opts
      IO.eprintln s!"Compressing a proof of claim {Address.blake3 (Ix.Claim.ser wrapper.claim)}:\n\
        {statement}"
      let result ← compressProof p addr wrapper opts setup
      IO.println (toString result)
      return 0
    let setup ← preflight p opts
    let (addr, wrapper) ← Compression.readProofInput input
    -- the input's shape before the policy, which then sees only `CheckEnv` (or `Catalog`) claims
    checkInput wrapper (isNativeStark opts.finalProof)
    let statement ← ClaimPolicy.admit p wrapper.claim (route := .aggregate)
    IO.eprintln s!"Compressing a proof of claim {Address.blake3 (Ix.Claim.ser wrapper.claim)}:\n\
      {statement}"
    let result ← compressProof p addr wrapper opts setup
    IO.println (toString result)
    return 0
  catch e =>
    IO.eprintln s!"compress: {e}"
    return 1

end Ix.Cli.CompressCmd

open Ix.Cli.CompressCmd in
def compressCmd : Cli.Cmd := `[Cli|
  compress VIA runCompressCmd;
  "Compress an aggregate CheckEnv proof; preserve its claim and print the new proof address."
  FLAGS:
    "aiur-stages" : String; "Use the single-process Aiur compression stages manifest (ix-aiur-stages-v1) to produce an IXL3BN1/IXL3BL1 Ixon.Proof artifact (verified via `ix verify --l3-verifier` and on-chain via IxL3PlonkVerifier.sol)."
    "aiur-stages-blake3" : String; "Independent BLAKE3 pin for the exact --aiur-stages manifest bytes."
    "memory-gb" : Nat; "Memory budget in GiB for --aiur-stages (default: the manifest's memory_gb)."
    "cache" : String; "Export cache directory for --aiur-stages (default: the manifest's cache)."
    "no-gpu-lock"; "With --aiur-stages, let stages use the GPU concurrently instead of serializing GPU sections."
    "aiur-chain" : String; "Use the trusted GL-to-BN chain manifest with independently pinned artifacts and keys."
    "aiur-chain-blake3" : String; "Independent BLAKE3 pin for the exact --aiur-chain manifest bytes."
    "aiur-gl" : String; "Use the Aiur CompressGL KZG stage with this independently trusted compiler artifact."
    "aiur-gl-blake3" : String; "Independent BLAKE3 pin for --aiur-gl."
    "aiur-kzg-key" : String; "Independently trusted CompressGL KZG verifier key."
    "aiur-kzg-key-blake3" : String; "Independent BLAKE3 pin for --aiur-kzg-key."
    "aiur-max-log-height" : Nat; "Fixed public Aiur trace-height bound (default 24)."
    "aiur-quotient-degree" : Nat; "Fixed public Aiur quotient-degree budget (default 2)."
    "aiur-artifact" : String; "Trusted exported formal IxVM artifact; otherwise compile/cache local sources."
    "aiur-artifact-digest" : String; "Require the IxVM artifact's BLAKE3 digest to equal these 64 hex digits (or IX_AIUR_ARTIFACT_DIGEST)."
    "aggr-artifact" : String; "Trusted formal aggregation artifact; otherwise compile/cache local sources."
    "aggr-artifact-digest" : String; "Require the aggregation artifact's BLAKE3 digest to equal these 64 hex digits (or IX_AGGR_ARTIFACT_DIGEST)."
    "fixed-ixvm-vk"; "Use a table-backed fixed kind=0 IxVM verifying-key aggregation circuit (MultiStark.FixedIxvmKey) instead of dynamic kind=0 VK deserialization (or IX_AGGR_FIXED_IXVM_VK=1)."
    "verifier-artifact" : String; "Trusted formal recursive verifier artifact for --stark-128 / --stark-128-zk; otherwise compile/cache local sources."
    "verifier-artifact-digest" : String; "Require the recursive verifier artifact's BLAKE3 digest to equal these 64 hex digits (or IX_VERIFIER_ARTIFACT_DIGEST)."
    "fresh"; "Replace prior compression stages in --out (or the default output) with newly generated proofs. Reuse parameters, proving keys and fixed preprocessing."
    "out" : String; "Output directory for stage proofs (default ~/.ix/compression/<root>). Aiur runs require --fresh when the directory is nonempty."
    "root-vk" : String; "Trusted root verifier key; omit to use the current aggregate backend."
    "max-ram" : Nat; "RAM budget in GiB for native root normalization; does not cap Aiur KZG workspaces (default MemTotal less 20%)."
    "gpu-device" : Nat; "Prove the normalized root or native STARK shrinker on this CUDA device (requires a CUDA build)."
    "dev-kzg-srs"; "Generate local development parameters for inner KZG. With --groth16 or --plonk, also requires --dev-final-srs."
    "dev-final-srs"; "Generate and cache local development Groth16 or PLONK keys for the selected inner verifier. With --dev-kzg-srs, no ceremony parameters are required. NOT production-secure: development PLONK keys use an SRS whose trapdoor anyone can derive from a public seed, so anyone can forge final proofs, and any PlonkVerifier.DEV_INSECURE.sol written with them must never be deployed."
    "curve" : String; "Pairing curve backend: bn254 (default, ~100b classical / 0b PQ, Ignition SRS) or bls12-381 (~126–128b classical / 0b PQ, EIP-2537, Filecoin challenge_19 SRS)."
    "bn254"; "Use the BN254 pairing curve backend (default, ~100b classical / 0b PQ, Ignition SRS)."
    "bls12-381"; "Use the BLS12-381 pairing curve backend (~126–128b classical / 0b PQ, EIP-2537, Filecoin challenge_19 SRS)."
    "plonk"; "Add a final PLONK proof using the selected curve and setup."
    "groth16"; "Add a final Groth16 proof using the selected curve and prepared, independently admitted circuit keys."
    "stark-128"; "Endpoint 1: shrink into a compact (~361 KiB) transparent 1-circuit Plonkish Protocol v6 (Fp^3) STARK (zero trusted setup, NON-ZK). 128-bit classical by the query-phase estimate, not proved for this verifier; about 85-bit post-quantum collision resistance with 32-byte BLAKE3."
    "stark-128-zk"; "Endpoint 1: shrink into a compact (~405 KiB) 1-circuit Plonkish Protocol v6-zk (Fp^3) STARK (zero trusted setup), blinded by design; CertiFRI proves an ROM HVZK theorem for a Lean v6-zk model, while no hiding property is proved for the shipped Rust prover. Security level as --stark-128."
    "compact"; "With --stark-128 or --stark-128-zk: use ULTRA_COMPACT_400KB_ZK (lb=4, q=55, qpow=30, mla=3, lfp=8; default COMPACT_400KB_BALANCED lb=4, q=58, qpow=28, mla=3, lfp=8)."
    "aiur-shrinker"; "With --stark-128 or --stark-128-zk on CheckEnv roots: select the Lean-compiled Aiur FRI-tailored STARK shrinker (IXSTARK6 v3 143-byte header, zero hand-written Rust circuits) instead of the default Plonkish FixedRoot EP1-Turbo shrinker."
    "dev-keys"; "With --aiur-shrinker: shrink with unpinned development keys (honouring IX_STARK_SHRINK_ARTIFACT / IX_COMPRESS_WRAP_ARTIFACT / IX_WIDE_EXPORT); proofs are marked as development proofs and only `ix verify --dev-keys` accepts them."
    "blake3-air"; "With --stark-128 or --stark-128-zk: use the native 16-row Blake3Air chip (3-hop Endpoint 1, ~6x faster; emits IXSTARK6 v3). Also enabled by IX_EP1_BLAKE3_AIR=1."
    "compact-root"; "With --stark-128 or --stark-128-zk: normalize the aggregate root with compact 8-ary FRI (default lb=2, q=108, qpow=28, mla=3, lfp=min(8, min_log - 1), zero HBM spill on 96 GiB GPUs; override via IX_COMPACT_ROOT_LB=2|3|4). Also enabled by IX_COMPACT_ROOT=1."
    "ep1-cache-dir" : String; "With --stark-128 or --stark-128-zk: persistent ProverKeyCache directory across recursive hops (overrides IX_EP1_CACHE_DIR / MULTI_STARK_PREPROC_CACHE_DIR)."
    "ep1-cache-mode" : String; "With --stark-128 or --stark-128-zk: ProverKeyCache storage mode: full (default) or compact (omits .lde files, ~6x smaller on disk; overrides IX_EP1_CACHE_MODE)."
    "binding-env" : String; "An `.ixe` whose role binding is the claim's table, with the records it binds and its evidence theorems: the kernel admits the table over them (once per table; recorded in `~/.ix/cache/table-admission`)."
    "allow-custom-binding"; "Compress a claim relative to a role binding other than the default role table that the kernel does not admit here, or to a literal class (which no theorem covers)."
    "allow-axioms"; "Compress a claim that depends on axioms beyond the standard three."
    "allow-assumed-binding"; "Compress a claim that assumes its role binding meets the specifications."
    "allow-assumptions"; "Compress a claim conditional on typing assumptions (assumed leaves)."
  ARGS:
    proof : String; "Aggregate Ixon.Proof file (including its claim), or its 64-character content address in the ix store. A hexadecimal filename needs a ./ prefix."

  SUBCOMMANDS:
    Ix.Cli.AiurCompression.keyCmd;
    Ix.Cli.AiurCompression.checkCmd;
    Ix.Cli.AiurCompression.chainKeyCmd;
    Ix.Cli.CompressionCmd.layoutCmd;
    Ix.Cli.CompressionCmd.normalizeCmd;
    Ix.Cli.CompressionCmd.setupCmd
]
end
