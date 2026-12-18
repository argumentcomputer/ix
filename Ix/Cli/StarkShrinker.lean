module
public import Lean.Data.Json
public import FormalTiling2Keys
public import Ix.Cli.BatchVerifier
public import Ix.Cli.FormalKeys
public import Ix.Store

/-! # Endpoint 1 Native `Fp^3` STARK Shrinker Bridge (`Ix.Cli.StarkShrinker`)

FFI bindings, envelope header decoders, and pinned-VK metadata parsers for Endpoint 1
`IXSTARK6\0` v3 shrunk STARK proofs (zero trusted setup):
- Supports `--stark` (alias `--stark-128`, transparent Protocol `v6`) and `--stark-zk`
  (alias `--stark-128-zk`, Protocol `v6-zk`, in progress; makes no privacy/hiding claim —
  only single-verifier classical byte-ROM soundness at 123.7 bits, assuming offline
  fixed-root facts on 4-hop pinned keys, is proved; no hiding proof exists for the shipped
  Rust/CUDA prover, and CertiFRI's HVZK theorem covers only a Lean model prover on the
  `lb4/q55` preset with `logTraceHeight >= 10` unconditionally and `>= 9` only under
  `g`-closed query sets).
- Uses 32-byte `BLAKE3-256` (`127.71b` ideal-sponge classical ceiling; `124b` single-proof /
  `123b` multi-stage classical byte-ROM; `~61.7b` full-cap concrete ideal-sponge standard-QRO /
  `~85b` BHT collision).
- `CheckEnv` and `Catalog` roots shrink into `IXSTARK6\0` v3 envelopes (`1..=8` hops,
  `maxAiurHops = 8`, across `lean-wide-v1`, `compiled-trace-v1`, and `lean-tiling2-v1`
  lowerings). Pinned-VK `lean-tiling2-v1` envelopes (`1..=8` hops) verify via
  `verifyAiurTiling2PinnedInputsRaw` + `parseTiling2PinnedMeta`, cross-checked in Lean mode by
  `OuterCompact.outerAcceptsStrict`, `outerKeyChecksPinnedVk`, and `outerClaimOkTiling2Checked`.
- All v3 shrinker keys are checked against the `shrinker` pins in `tools/formal-aiur.keys`
  unless `--dev-keys` is explicitly passed. -/

public section
namespace Ix.Cli.StarkShrinker

/-- 9-byte magic prefix of Endpoint 1 shrunk `Fp^3` STARK envelopes (`IXSTARK6\0`). -/
def magic : ByteArray := "IXSTARK6\x00".toUTF8

/-- Whether `proof` carries an Endpoint 1 `IXSTARK6\0` shrunk STARK envelope. -/
def isShrunk (proof : ByteArray) : Bool :=
  proof.extract 0 magic.size == magic

/-- Schema version of an `IXSTARK6\0` envelope (bytes `9..11` little-endian), or
`none` if `proof` does not start with the `IXSTARK6\0` magic or is truncated.
- Version `1`: the retired standalone `.ixa` Aiur shrinker, which has no verifier.
- Version `2`: the Plonkish `FixedRoot` shrinker, which has no verifier.
- Version `3`: Lean-compiled Aiur shrinker (`CheckEnv` and `Catalog` roots; `lean-wide-v1`,
  `compiled-trace-v1`, or `lean-tiling2-v1` lowering, `1..=8` hops). -/
def envelopeVersion (proof : ByteArray) : Option UInt16 :=
  if isShrunk proof then
    match proof.data[magic.size]?, proof.data[magic.size + 1]? with
    | some lo, some hi => some (lo.toUInt16 ||| (hi.toUInt16 <<< 8))
    | _, _ => none
  else
    none

/-- Maximum supported recursion hops for `IXSTARK6\0` v3 Aiur envelopes (`MAX_AIUR_HOPS = 8`). -/
def maxAiurHops : Nat := 8

/-- Aiur outer circuit lowering carried in byte `19` (`magic.size + 10`) of an `IXSTARK6\0` v3
envelope header (`crates/stark-shrinker/src/envelope.rs::AiurLowering`). -/
inductive AiurLowering where
  | leanWideV1
  | compiledTraceV1
  | leanTiling2V1
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Hop count of a v3 envelope (byte `18`: after the magic, the envelope,
protocol and extension versions, the mode, FRI batching and codec bytes), or
`none` when `proof` is not a v3 envelope or is truncated. -/
def aiurEnvelopeHops (proof : ByteArray) : Option UInt8 :=
  if envelopeVersion proof == some 3 then proof.data[magic.size + 9]? else none

/-- Lowering tag of a v3 envelope (byte `19`: `1 = lean-wide-v1`, `2 = compiled-trace-v1`,
`3 = lean-tiling2-v1`), or `none` when `proof` is not a v3 envelope, is truncated, or carries an
unknown lowering tag. -/
def aiurEnvelopeLowering (proof : ByteArray) : Option AiurLowering :=
  if envelopeVersion proof == some 3 then
    match proof.data[magic.size + 10]? with
    | some 1 => some .leanWideV1
    | some 2 => some .compiledTraceV1
    | some 3 => some .leanTiling2V1
    | _ => none
  else
    none

/-- Whether a v3 `IXSTARK6\0` envelope uses Protocol `v6-zk` (`mode_tag = 2`,
hiding) rather than transparent Protocol `v6` (`mode_tag = 1`), or `none` when
`proof` is not a v3 envelope, is truncated, or carries another mode tag. -/
def aiurEnvelopeIsZk (proof : ByteArray) : Option Bool :=
  if envelopeVersion proof == some 3 then
    match proof.data[magic.size + 6]? with
    | some 1 => some false
    | some 2 => some true
    | _ => none
  else
    none

private def readU16Le (b : ByteArray) (pos : Nat) : Option Nat :=
  match b.data[pos]?, b.data[pos + 1]? with
  | some lo, some hi => some (lo.toNat + hi.toNat * 256)
  | _, _ => none

/-- Outer FRI profile name (`balanced`, `fast`, `compact` for `lb=4`, or
`balanced-lb5`, `fast-lb5`, `compact-lb5` for `lb=5`) carried in bytes
`20..34` of a v3 `IXSTARK6\0` envelope header, or `none` if truncated or not an
admitted profile. -/
def aiurEnvelopeProfile (proof : ByteArray) : Option String :=
  if envelopeVersion proof != some 3 then none
  else do
    let base := magic.size + 11
    let logBlowup ← readU16Le proof base
    let capHeight ← readU16Le proof (base + 2)
    let logFinalPoly ← readU16Le proof (base + 4)
    let maxLogArity ← readU16Le proof (base + 6)
    let numQueries ← readU16Le proof (base + 8)
    let commitPow ← readU16Le proof (base + 10)
    let queryPow ← readU16Le proof (base + 12)
    if capHeight == 0 && logFinalPoly == 8 && maxLogArity == 3 && commitPow == 0 then
      match logBlowup, numQueries, queryPow with
      | 4, 58, 28 => some "balanced"
      | 4, 62, 24 => some "fast"
      | 4, 55, 30 => some "compact"
      | 5, 45, 28 => some "balanced-lb5"
      | 5, 47, 24 => some "fast-lb5"
      | 5, 44, 30 => some "compact-lb5"
      | _, _, _ => none
    else
      none

/-- Compiled-in outer-VK and metadata digest pin for bundled zero-flag
`lean-tiling2-v1` verification (`tools/ep1-tiling2/manifest.json`). -/
structure BundledTiling2Pin where
  vkFile : String
  vkDigest : Address
  metaFile : String
  metaDigest : Address

/-- Look up the compiled-in `lean-tiling2-v1` outer-VK and metadata pins for
`(hops, isZk, profile)` from `Ix.FormalTiling2Keys.text`. -/
def bundledTiling2Pin (hops : Nat) (isZk : Bool) (profile : String) :
    Except String BundledTiling2Pin := do
  let j ← Lean.Json.parse Ix.FormalTiling2Keys.text |>.mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: invalid JSON: {e}"
  let ver ← (j.getObjValAs? Nat "version").mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: version: {e}"
  unless ver == 1 do
    throw s!"tools/ep1-tiling2/manifest.json: unsupported version {ver} (expected 1)"
  let pinnedHops ← (j.getObjValAs? Nat "hops").mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: hops: {e}"
  if pinnedHops == 0 then
    throw "no bundled lean-tiling2-v1 outer VK manifest is committed yet \
      (tools/ep1-tiling2/manifest.json has hops=0); pass --outer-vk and --outer-meta \
      with `ix dev verify --dev-keys` for development, or populate tools/ep1-tiling2/ via \
      `lake env lean --run Scripts/CheckFormalKeys.lean --update-tiling2 <BUNDLE_DIR>`"
  unless pinnedHops == hops do
    throw s!"tools/ep1-tiling2/manifest.json pins {pinnedHops}-hop lean-tiling2-v1, \
      not {hops}-hop; pass --outer-vk and --outer-meta explicitly for {hops}-hop proofs"
  let metaFile ← (j.getObjValAs? String "meta_file").mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: meta_file: {e}"
  let metaHex ← (j.getObjValAs? String "meta_blake3").mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: meta_blake3: {e}"
  let some metaDigest := Address.fromString metaHex
    | throw s!"tools/ep1-tiling2/manifest.json: malformed meta_blake3 '{metaHex}'"
  let entries ← (j.getObjVal? "entries").mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: entries: {e}"
  let modeName := if isZk then "stark-zk" else "stark"
  let key := s!"{modeName}-{profile}"
  let entry ← (entries.getObjVal? key).mapError fun _ =>
    s!"tools/ep1-tiling2/manifest.json pins no entry for '{key}'"
  let vkFile ← (entry.getObjValAs? String "vk_file").mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: entries.{key}.vk_file: {e}"
  let vkHex ← (entry.getObjValAs? String "vk_blake3").mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: entries.{key}.vk_blake3: {e}"
  let some vkDigest := Address.fromString vkHex
    | throw s!"tools/ep1-tiling2/manifest.json: malformed entries.{key}.vk_blake3 '{vkHex}'"
  let isSafeFileName (name : String) : Bool :=
    !name.isEmpty && !name.contains '/' && !name.contains '\\' &&
      name != "." && name != ".." && (name.splitOn "..").length == 1
  if !isSafeFileName vkFile || !isSafeFileName metaFile then
    throw s!"tools/ep1-tiling2/manifest.json: invalid filename '{vkFile}' / '{metaFile}' for '{key}'"
  return { vkFile, vkDigest, metaFile, metaDigest }

/-- Return the 32-byte BLAKE3 content digest pinned for `verifier` in
`tools/formal-aiur.keys`. -/
def pinnedVerifierDigest : IO ByteArray := do
  let pin ← FormalKeys.pinned "verifier"
  let some addr := Address.fromString pin.identity
    | throw (IO.userError s!"malformed verifier artifact pin in tools/formal-aiur.keys: {pin.identity}")
  return addr.hash

/-- `(wideExportBin, wideExportCache)` for Lean `WideExport` (`lean-wide-v1`)
lowering: `IX_WIDE_EXPORT` / `IX_WIDE_EXPORT_CACHE` when both are set, else
`repoRoot?`'s `MultiStark/.lake/build/bin/wide_export` with the cache
`.lake/aiur/wide-export-cache` when that binary exists, else `("", "")`
(standalone `.ixa` `compiled-trace-v1` lowering). Read only with development keys
(`--dev-keys`); prover and verifier must call this with the same `repoRoot?`
so they choose the same lowering. -/
def resolveWideExport (repoRoot? : Option System.FilePath := none) : IO (String × String) := do
  match (← IO.getEnv "IX_WIDE_EXPORT"), (← IO.getEnv "IX_WIDE_EXPORT_CACHE") with
  | some bin, some cache =>
    if !bin.isEmpty && !cache.isEmpty then
      return (bin, cache)
  | _, _ => pure ()
  if let some root := repoRoot? then
    let bin := root / "MultiStark" / ".lake" / "build" / "bin" / "wide_export"
    if ← bin.pathExists then
      let cache := root / ".lake" / "aiur" / "wide-export-cache"
      return (bin.toString, cache.toString)
  return ("", "")

private def nonEmptyEnv (name : String) : IO (Option String) := do
  match ← IO.getEnv name with
  | some s => return if s.isEmpty then none else some s
  | none => return none

/-- The one line `--dev-keys` prints on stderr. -/
def devKeysWarning : String :=
  "WARNING: --dev-keys: the shrinker verifying keys are not checked against \
    tools/formal-aiur.keys; proofs made this way are marked as development \
    proofs and only `ix dev verify --dev-keys` accepts them"

/-- Honest 0.5 warning banner for Protocol `v6-zk` (`--mode stark-zk`), which is not certified end
to end and makes no privacy/hiding claim. -/
def zkInProgressBanner : String :=
  "WARNING: IN PROGRESS (0.5) — Protocol v6-zk (--mode stark-zk) is NOT certified end to end and makes NO privacy/hiding claim. Only single-verifier classical byte-ROM soundness (123.7 bits, assuming offline fixed-root facts on 4-hop pinned keys) is proved. No hiding proof exists for the shipped Rust/CUDA prover; CertiFRI's HVZK theorem covers only a Lean model prover on the lb4/q55 preset (logTraceHeight >= 10 unconditionally; >= 9 only under g-closed query sets)."

/-- `(outerArtifact, hop1Artifact, hop1Layout)` for the Aiur v3 shrinker with
development keys (`--dev-keys`):
- The outer package is `IX_STARK_SHRINK_ARTIFACT` (the `StarkShrink` `.ixa`),
  else `IX_COMPRESS_WRAP_ARTIFACT`, else `verifierPath`.
- With `twoHop`, Hop 1 is `IX_COMPRESS_WRAP_ARTIFACT` (with optional
  `IX_COMPRESS_WRAP_LAYOUT`), else `IX_STARK_SHRINK_ARTIFACT`; with neither,
  the shrink runs in one hop over `verifierPath`.

Without development keys none of these variables is read: the shrinker runs
in its pinned configuration over the pinned recursive verifier artifact. -/
def resolveAiurArtifacts (verifierPath : String) (twoHop : Bool) :
    IO (String × String × String) := do
  let shrinkEnv? ← nonEmptyEnv "IX_STARK_SHRINK_ARTIFACT"
  let wrapEnv? ← nonEmptyEnv "IX_COMPRESS_WRAP_ARTIFACT"
  let layoutEnv := (← nonEmptyEnv "IX_COMPRESS_WRAP_LAYOUT").getD ""
  let outerPath := match shrinkEnv?, wrapEnv? with
    | some p, _ => p
    | none, some p => p
    | none, none => verifierPath
  let (hop1Path, hop1Layout) := if twoHop then
      match wrapEnv?, shrinkEnv? with
      | some w, _ => (w, layoutEnv)
      | none, some s => (s, layoutEnv)
      | none, none => ("", "")
    else
      ("", "")
  return (outerPath, hop1Path, hop1Layout)

/-- The environment variables only development keys read. -/
def devKeysVariables : Array String :=
  #["IX_STARK_SHRINK_ARTIFACT", "IX_COMPRESS_WRAP_ARTIFACT", "IX_COMPRESS_WRAP_LAYOUT",
    "IX_WIDE_EXPORT", "IX_WIDE_EXPORT_CACHE"]

/-- Print one line naming the set `devKeysVariables`, which the pinned
configuration ignores. -/
def noteIgnoredDevVariables : IO Unit := do
  let set ← devKeysVariables.filterM fun name => return (← nonEmptyEnv name).isSome
  unless set.isEmpty do
    IO.eprintln s!"note: ignoring {", ".intercalate set.toList} without --dev-keys: \
      the shrinker runs in its pinned configuration"

/-- The text the shrinker pins are read from (`tools/formal-aiur.keys`). -/
def pinText : String := Ix.FormalAiurKeys.text

/-- The exact v3 header has 38 parameter bytes, three 32-byte digests, the key
policy byte and a little-endian 64-bit payload length. -/
def envelopeHeaderSize : Nat := 143

/-- Check the bytes received back over the verifier interface against the original
envelope, including the length before slicing. -/
def checkPayload (envelope payload : ByteArray) : Except String Unit := do
  unless envelopeVersion envelope == some 3 && envelope.size > envelopeHeaderSize do
    throw "expected an IXSTARK6 v3 header and a non-empty payload"
  let len := (List.range 8).foldr (fun i acc => acc * 256 + envelope[135 + i]!.toNat) 0
  unless len == payload.size && envelope.size == envelopeHeaderSize + len &&
      payload == envelope.extract envelopeHeaderSize envelope.size do
    throw "outer verifier proof differs from the IXSTARK6 envelope payload"

/-- The runtime implementation in `BatchVerifierLean` decodes the key, derives
its shrinker digest and returns the recursion program's entry number. -/
abbrev WideKeyDerivation := Bool → ByteArray → Option (ByteArray × Nat)

initialize wideKeyDerivationRef : IO.Ref (Option WideKeyDerivation) ← IO.mkRef none

/-- Exactly one release pin must match this configuration. -/
def widePin (pins : String) (zk : Bool) (profile : String) : Except String ByteArray := do
  let mode := if zk then "stark-zk" else "stark"
  let prefix_ := s!"shrinker {mode} {profile} 1 compiled-trace-v1 "
  match (pins.splitOn "\n").map (·.trimAscii.toString) |>.filter (·.startsWith prefix_) with
  | [line] =>
    let digest := (line.drop prefix_.length).toString
    let some pin := Address.fromString digest
      | throw s!"invalid shrinker digest for {mode} {profile}"
    return pin.hash
  | _ => throw s!"expected one shrinker pin for {mode} {profile} 1 compiled-trace-v1"

/-- Check the one-hop release configuration independently of the Rust banner.
The header digest and the digest derived from the returned key must each match
the release pin. The entry number comes from Lean's recursion program. -/
def pinnedWideEntry (derive : WideKeyDerivation) (envelope key : ByteArray) : Except String Nat := do
  unless envelope.size > envelopeHeaderSize && aiurEnvelopeHops envelope == some 1 &&
      aiurEnvelopeLowering envelope == some .compiledTraceV1 && envelope[134]! == 0 do
    throw "wide proofs require the pinned one-hop compiled-trace-v1 configuration"
  let some zk := aiurEnvelopeIsZk envelope | throw "invalid wide proof mode"
  let some profile := aiurEnvelopeProfile envelope | throw "invalid wide proof profile"
  let pin ← widePin pinText zk profile
  unless envelope.extract 38 70 == pin do
    throw "wide envelope key digest differs from tools/formal-aiur.keys"
  let some (digest, entry) := derive zk key | throw "cannot decode the returned wide verifying key"
  unless digest == pin do
    throw "returned wide verifying key differs from tools/formal-aiur.keys"
  return entry

/-- Shrink an inner Protocol `v6` proof (`CheckEnv` or `Catalog`) into a
self-verified `IXSTARK6\0` v3 envelope with the Lean-compiled Aiur shrinker,
under `OuterFriParams` (`lb=4, mla=3, lfp=8`) with `compact-v1` encoding.
Without `devKeys` the shrink runs in the pinned configuration (1-hop
`compiled-trace-v1` over `outerArtifact`, or `1..=8`-hop `lean-tiling2-v1`
verified via `verifyAiurTiling2PinnedInputsRaw`); the derived key must equal its
`shrinker` pin in `pins`, and the Hop-1 and exporter arguments must be empty for
wide lowering. With `devKeys` the pins are not read, the envelope is marked as a
development proof, and wide lowering runs in 1 hop when `hop1Artifact = ""`, else
2 (`CompressWrap`, then `StarkShrink`). -/
@[extern "rs_stark_shrinker_shrink_aiur"]
opaque shrinkAiurRaw
  (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray)
  (hop1Artifact hop1LayoutPath : @& String)
  (innerVk innerClaims innerProof : @& ByteArray)
  (isZk : Bool) (profile : UInt8) (hasDevice : Bool) (device : UInt32)
  (wideExportBin wideExportCache spillDir : @& String)
  (pins : @& String) (devKeys : Bool) : IO ByteArray

/-- Independently verify an `IXSTARK6\0` v3 Aiur envelope against trusted local
`.ixa` package(s), expected inner VK digest, and expected claim digest,
returning the formatted honest trust & ZK metadata banner. Without `devKeys`
the envelope must be a pinned-key proof whose key, and the key derived from
`outerArtifact`, equal the `shrinker` pin in `pins`. -/
@[extern "rs_stark_shrinker_verify_aiur"]
opaque verifyAiurRaw
  (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray)
  (hop1Artifact hop1LayoutPath : @& String)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray)
  (wideExportBin wideExportCache : @& String)
  (pins : @& String) (devKeys : Bool) : IO String

/-- [`verifyAiurRaw`], returning the banner and what an independent verifier of the outer proof
reads (`OuterInputs.parse`). -/
@[extern "rs_stark_shrinker_verify_aiur_inputs"]
opaque verifyAiurInputsRaw
  (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray)
  (hop1Artifact hop1LayoutPath : @& String)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray)
  (wideExportBin wideExportCache : @& String)
  (pins : @& String) (devKeys : Bool) : IO ByteArray

/-- Independently verify a `lean-tiling2-v1` (`1..=8`-hop) `IXSTARK6\0` v3 envelope directly
from compact pinned outer VK bytes and JSON claim-shape/hop-pin metadata, gated by
`tools/formal-aiur.keys` (`1..=8 lean-tiling2-v1` pins) unless `devKeys = true`. -/
@[extern "rs_stark_shrinker_verify_aiur_tiling2_pinned"]
opaque verifyAiurTiling2PinnedRaw
  (outerVkBytes expectedOuterVkDigest : @& ByteArray)
  (metaJson : @& String)
  (expectedOuterMetaDigest : @& ByteArray)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray)
  (pins : @& String) (devKeys : Bool) : IO String

/-- [`verifyAiurTiling2PinnedRaw`], returning the banner and `OuterProofInputs` bytes
(`OuterInputs.parse`, with empty `fixed` for Lean Decision #7 pinned-VK structural checking via
`OuterCompact.outerKeyChecksPinnedVk`). -/
@[extern "rs_stark_shrinker_verify_aiur_tiling2_pinned_inputs"]
opaque verifyAiurTiling2PinnedInputsRaw
  (outerVkBytes expectedOuterVkDigest : @& ByteArray)
  (metaJson : @& String)
  (expectedOuterMetaDigest : @& ByteArray)
  (envelope expectedInnerVkDigest expectedClaimDigest : @& ByteArray)
  (pins : @& String) (devKeys : Bool) : IO ByteArray

private def parseNatArray (label : String) (j : Lean.Json) : Except String (Array Nat) := do
  let arr ← j.getArr? |>.mapError fun e => s!"{label}: {e}"
  arr.mapM fun x => x.getNat? |>.mapError fun e => s!"{label}: {e}"

private def parseRequestTemplate (label : String) (j : Lean.Json) :
    Except String (Array (Array Nat)) := do
  let rows ← j.getArr? |>.mapError fun e => s!"{label}: {e}"
  if rows.isEmpty then
    throw s!"{label}: request_template must be non-empty"
  rows.mapM fun r => parseNatArray label r

private def parseTiling2ClaimSpecJson (label : String) (j : Lean.Json) :
    Except String BatchVerifier.OuterTiling2ClaimSpec := do
  let shardWidth ← (j.getObjValAs? Nat "shard_width").mapError fun e =>
    s!"{label}.shard_width: {e}"
  let tmplJson ← (j.getObjVal? "request_template").mapError fun e =>
    s!"{label}.request_template: {e}"
  let requestTemplate ← parseRequestTemplate s!"{label}.request_template" tmplJson
  return { shardWidth, requestTemplate }

private def parseTiling2Entrypoint (name : String) : Except String Bool :=
  match name with
  | "CompressWrap::verify_root" | "FixedHop::verify_root" => .ok true
  | "MultiStark::verify_multi_stark_proof" | "FixedHop::verify_pinned" => .ok false
  | other =>
    .error s!"unknown lean-tiling2-v1 entrypoint `{other}` \
      (expected CompressWrap::verify_root, MultiStark::verify_multi_stark_proof, \
      FixedHop::verify_root, or FixedHop::verify_pinned)"

private def parseHopPinJson (idx : Nat) (j : Lean.Json) :
    Except String BatchVerifier.OuterHopPin := do
  let vkHex ← (j.getObjValAs? String "vk_digest").mapError fun e =>
    s!"hop_pins[{idx}].vk_digest: {e}"
  let some vkAddr := Address.fromString vkHex
    | throw s!"hop_pins[{idx}].vk_digest: expected 64 lowercase hex digits, got '{vkHex}'"
  let entryCallChannel ← (j.getObjValAs? Nat "entry_call_channel").mapError fun e =>
    s!"hop_pins[{idx}].entry_call_channel: {e}"
  let entryFnIndex ← (j.getObjValAs? Nat "entry_fn_index").mapError fun e =>
    s!"hop_pins[{idx}].entry_fn_index: {e}"
  let tiling2Spec? ← match j.getObjVal? "tiling2_claim_shape" with
    | .ok Lean.Json.null => pure none
    | .ok shapeJson =>
      some <$> parseTiling2ClaimSpecJson s!"hop_pins[{idx}].tiling2_claim_shape" shapeJson
    | .error _ => pure none
  return { vkDigest := vkAddr.hash, entryCallChannel, entryFnIndex, tiling2Spec? }

/-- Parse `lean-tiling2-v1` pinned-VK metadata JSON (exact Lean mirror of
`crates/ffi/src/shrinker.rs::parse_tiling2_pinned_meta`) into `BatchVerifier.OuterTiling2ClaimCheck`
for live `OuterCompact.outerClaimOkTiling2Checked` verification across `1..=8` hops. -/
def parseTiling2PinnedMeta (metaJson : String) :
    Except String BatchVerifier.OuterTiling2ClaimCheck := do
  let j ← Lean.Json.parse metaJson |>.mapError fun e =>
    s!"invalid lean-tiling2-v1 pinned metadata JSON: {e}"
  let entryName ← (j.getObjValAs? String "entrypoint").mapError fun e =>
    s!"lean-tiling2-v1 metadata entrypoint: {e}"
  let statementRoot ← parseTiling2Entrypoint entryName
  let spec ← parseTiling2ClaimSpecJson "lean-tiling2-v1 metadata" j
  let hopPins : List BatchVerifier.OuterHopPin ← match j.getObjVal? "hop_pins" with
    | .ok Lean.Json.null => pure []
    | .ok arrJson =>
      let arr ← arrJson.getArr? |>.mapError fun e => s!"lean-tiling2-v1 metadata hop_pins: {e}"
      let mut out : Array BatchVerifier.OuterHopPin := #[]
      for i in [0:arr.size] do
        out := out.push (← parseHopPinJson i arr[i]!)
      pure out.toList
    | .error _ => pure []
  let hops := hopPins.length + 1
  if hops > maxAiurHops then
    throw s!"lean-tiling2-v1 metadata specifies {hops} hops (maximum supported is {maxAiurHops})"
  if hops ≥ 2 && !statementRoot then
    throw s!"{hops}-hop lean-tiling2-v1 metadata requires a statement-root entrypoint \
      (`CompressWrap::verify_root` or `FixedHop::verify_root`), got `{entryName}`"
  return { spec, statementRoot, hopPins }

/-- What an independent verifier of an accepted `IXSTARK6\0` v3 outer proof reads: whether it
is hiding, the outer FRI profile's name (`balanced`, `fast`, `compact`), the outer verifying key
in CertiFRI's byte layout, derived by the Rust shrinker from the pinned package, the expected
claim (CertiFRI's claims encoding), the compact proof bytes of the envelope and the outer
system's fixed traces. -/
structure OuterInputs where
  zk : Bool
  profile : String
  key : ByteArray
  claims : ByteArray
  proof : ByteArray
  /-- The outer system's fixed traces, from the Rust shrinker
  (`stark_shrinker::fixed_trace_bytes`). -/
  fixed : ByteArray

private def readU32 (b : ByteArray) (pos : Nat) : Option Nat :=
  if pos + 4 ≤ b.size then
    some ((List.range 4).foldr (fun i acc => acc * 256 + (b.get! (pos + i)).toNat) 0)
  else none

private def readPart (b : ByteArray) (pos : Nat) : Option (ByteArray × Nat) := do
  let len ← readU32 b pos
  if pos + 4 + len ≤ b.size then some (b.extract (pos + 4) (pos + 4 + len), pos + 4 + len)
  else none

/-- The banner and the inputs `verifyAiurInputsRaw` returns. -/
def OuterInputs.parse (b : ByteArray) : Option (String × OuterInputs) := do
  let (banner, p0) ← readPart b 0
  let zk ← if p0 < b.size then some (b.get! p0 != 0) else none
  let (profile, p1) ← readPart b (p0 + 1)
  let (key, p2) ← readPart b p1
  let (claims, p3) ← readPart b p2
  let (proof, p4) ← readPart b p3
  let (fixed, p5) ← readPart b p4
  if p5 != b.size then none
  let banner ← String.fromUTF8? banner
  let profile ← String.fromUTF8? profile
  return (banner, { zk, profile, key, claims, proof, fixed })

/-- The `shrinker` lines of `tools/formal-aiur.keys`, derived from the
recursive verifier artifact `outerArtifact` (which must hash to
`expectedOuterDigest`): one key of the pinned configuration per admitted
`(mode, profile)`. Builds each outer system on the CPU without proving. -/
@[extern "rs_stark_shrinker_aiur_pins"]
opaque aiurPinLines (outerArtifact : @& String) (expectedOuterDigest : @& ByteArray) :
  IO String

/-- Shrink an inner Protocol `v6` proof (`CheckEnv` or `Catalog`) through a
`1..=8`-hop `lean-tiling2-v1` bundle directory (`<bundleDir>/bundle.json`) into
a compact (~400 KiB) self-verified `IXSTARK6\0` v3 envelope. -/
@[extern "rs_stark_shrinker_shrink_aiur_tiling2"]
opaque shrinkAiurTiling2Raw
  (bundleDir : @& String)
  (innerVk innerClaims innerProof : @& ByteArray)
  (isZk : Bool) (profile : UInt8) (hasDevice : Bool) (device : UInt32)
  (spillDir proverCacheDir pins : @& String) (devKeys : Bool) : IO ByteArray

/-- Derive the 6 `shrinker ... lean-tiling2-v1` pin lines and write the compact
`outer-*.vk`, `outer-meta.json`, and `manifest.json` verification assets into
`outDir` from a `lean-tiling2-v1` bundle directory. -/
@[extern "rs_stark_shrinker_export_tiling2_pins"]
opaque exportTiling2PinsRaw
  (bundleDir outDir : @& String) (hasDevice : Bool) (device : UInt32)
  (proverCacheDir : @& String) : IO String

end Ix.Cli.StarkShrinker
end
