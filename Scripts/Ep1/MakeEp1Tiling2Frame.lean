import Lean.Data.Json
import Ix.Claim
import Ix.Cert.MultiStark.OuterTiling2CompiledPinned
import Ix.Cert.MultiStark.Ep1Claim

/-! # A frame for a 4-hop EP1 verifier from a `lean-tiling2-v1` envelope (`Scripts/Ep1/MakeEp1Tiling2Frame.lean`)

Two framing modes:

1. **Claim-binding mode (`--claim-file CLAIM`, for `verifyEp1ClaimTiling2{Compact,Balanced}Pinned`):**
```
lake env lean --run Scripts/Ep1/MakeEp1Tiling2Frame.lean \
  --claim-file CLAIM [--expected-claim-digest <64-hex>] \
  ENVELOPE FRAME [DIR [KEYS]]
```
Writes `FRAME = encodeEp1Frame key claimBytes payload` (`vk ‖ Ix.Claim.ser ‖ proof`), where
`claimBytes` is validated with `Ix.Claim.de`, the envelope header's `innerVk` is verified against
`Ep1Claim.pinnedAggrCVkDigest`, the header's `claimDigest` is verified against
`BLAKE3(Ep1Claim.ep1Statement claimBytes)`, and `Ep1Claim.ep1Tiling2OuterClaims claimBytes` is
cross-checked against the terminal claims derived from `outer-meta.json`.

2. **Legacy outer-claims mode (for unrotated `verifyEp1Tiling2{Compact,Balanced}Pinned`):**
```
lake env lean --run Scripts/Ep1/MakeEp1Tiling2Frame.lean \
  [--inner-key aggregation-c|aggregation-a|aggregation|<64-hex>] \
  (--expected-claim-digest <64-hex> | --allow-unpinned-claim-digest) \
  [--allow-unpinned-inner-vk] \
  ENVELOPE FRAME [DIR [KEYS]]
```
Writes `FRAME = encodeEp1Frame key claims payload`. Fail-closed: refuses to emit a legacy frame
unless `--expected-claim-digest` is supplied (or `--allow-unpinned-claim-digest` is passed
explicitly).

Exit status `0` when the frame is written, `1` when the inputs are refused, `2` on a usage error. -/

open Ix.Cert.MultiStark

/-- The bytes of `OuterCompiled.encodeEp1Frame vk mid proof`, built with native appends.
`encodeEp1Frame` copies byte by byte through `ByteArray.data`, quadratic in the interpreter
(155 s for a 490 KB proof). -/
def t2FrameBytes (vk mid proof : ByteArray) : ByteArray :=
  let b := OuterCompiled.pushU32 ByteArray.empty vk.size ++ vk
  let b := OuterCompiled.pushU32 b mid.size ++ mid
  OuterCompiled.pushU32 b proof.size ++ proof

/-- Lower-case hexadecimal of a byte string. -/
def t2FrameHex (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

/-- Little-endian unsigned integer of `n` bytes at `pos`. -/
def t2FrameLe (b : ByteArray) (pos n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + b[pos + i]!.toNat) 0

/-- The header is 38 parameter bytes, three 32-byte digests, the key policy byte and a
little-endian 64-bit payload length. -/
def t2FrameHeaderSize : Nat := 143

/-- Outer FRI profile of the header parameters (bytes `20..34`). -/
def t2FrameProfile (env : ByteArray) : Option String :=
  let p (i : Nat) := t2FrameLe env (20 + 2 * i) 2
  if p 1 == 0 && p 2 == 8 && p 3 == 3 && p 5 == 0 then
    match p 0, p 4, p 6 with
    | 4, 58, 28 => some "balanced"
    | 4, 62, 24 => some "fast"
    | 4, 55, 30 => some "compact"
    | 5, 45, 28 => some "balanced-lb5"
    | 5, 47, 24 => some "fast-lb5"
    | 5, 44, 30 => some "compact-lb5"
    | _, _, _ => none
  else none

/-- The 32 bytes written by 64 hexadecimal digits. -/
def t2FrameDigestBytes (hex : String) : Option ByteArray :=
  (Cryptix.CertiFRI.P3.Digest.ofHex? hex).map (·.toBytes)

/-- The envelope in `input`: the bytes themselves when they start with the `IXSTARK6\0` magic,
else the `proof` field of the stored `Ixon.Proof` they serialize. -/
def t2FrameEnvelope (input : ByteArray) : Except String ByteArray :=
  if input.extract 0 9 == "IXSTARK6\x00".toUTF8 then .ok input
  else match Ixon.Proof.de input with
    | .ok p => .ok p.proof
    | .error e => .error s!"neither an IXSTARK6 envelope nor a stored Ixon.Proof ({e})"

/-- The one `shrinker <mode> <profile> <hops> lean-tiling2-v1` line of the keys file. -/
def t2FrameShrinkerPin (keys mode profile : String) (hops : Nat) : Except String String := do
  let prefix_ := s!"shrinker {mode} {profile} {hops} lean-tiling2-v1 "
  match (keys.splitOn "\n").map (·.trimAscii.toString) |>.filter (·.startsWith prefix_) with
  | [line] => return (line.drop prefix_.length).toString
  | _ => throw s!"expected one keys-file line {prefix_}<hex>"

/-- The claim template of `outer-meta.json` or of one of its hop pins. -/
def t2FrameClaimSpec (label : String) (j : Lean.Json) :
    Except String OuterCompact.Tiling2ClaimSpec := do
  let shardWidth ← (j.getObjValAs? Nat "shard_width").mapError fun e =>
    s!"{label}.shard_width: {e}"
  let template ← (j.getObjVal? "request_template").mapError fun e =>
    s!"{label}.request_template: {e}"
  let rows ← template.getArr?.mapError fun e => s!"{label}.request_template: {e}"
  let requestTemplate ← rows.mapM fun row => do
    let words ← row.getArr?.mapError fun e => s!"{label}.request_template: {e}"
    words.mapM fun w => w.getNat?.mapError fun e => s!"{label}.request_template: {e}"
  return { shardWidth, requestTemplate }

/-- A hop pin of `outer-meta.json`, in the form the claim check reads. -/
def t2FrameHopPin (idx : Nat) (j : Lean.Json) : Except String OuterCompact.OuterHopPin := do
  let hex ← (j.getObjValAs? String "vk_digest").mapError fun e =>
    s!"hop_pins[{idx}].vk_digest: {e}"
  let some vkDigest := t2FrameDigestBytes hex
    | throw s!"hop_pins[{idx}].vk_digest: expected 64 hexadecimal digits, got `{hex}`"
  let entryCallChannel ← (j.getObjValAs? Nat "entry_call_channel").mapError fun e =>
    s!"hop_pins[{idx}].entry_call_channel: {e}"
  let entryFnIndex ← (j.getObjValAs? Nat "entry_fn_index").mapError fun e =>
    s!"hop_pins[{idx}].entry_fn_index: {e}"
  let tiling2Spec? ← match j.getObjVal? "tiling2_claim_shape" with
    | .ok Lean.Json.null => pure none
    | .ok shape => some <$> t2FrameClaimSpec s!"hop_pins[{idx}].tiling2_claim_shape" shape
    | .error _ => pure none
  return { vkDigest, entryCallChannel, entryFnIndex, tiling2Spec? }

/-- `outer-meta.json` as the claim check reads it (`Ix.Cli.StarkShrinker.parseTiling2PinnedMeta`):
the terminal claim template, whether the entrypoint takes the chained statement root, and the hop
pins. -/
def t2FrameMeta (text : String) :
    Except String (OuterCompact.Tiling2ClaimSpec × Bool × List OuterCompact.OuterHopPin) := do
  let j ← (Lean.Json.parse text).mapError fun e => s!"outer-meta.json: invalid JSON: {e}"
  let entrypoint ← (j.getObjValAs? String "entrypoint").mapError fun e =>
    s!"outer-meta.json: entrypoint: {e}"
  let statementRoot ← match entrypoint with
    | "CompressWrap::verify_root" | "FixedHop::verify_root" => pure true
    | "MultiStark::verify_multi_stark_proof" | "FixedHop::verify_pinned" => pure false
    | other => throw s!"outer-meta.json: unknown entrypoint `{other}`"
  let spec ← t2FrameClaimSpec "outer-meta.json" j
  let hopPins ← match j.getObjVal? "hop_pins" with
    | .ok Lean.Json.null => pure []
    | .ok pins => do
      let arr ← pins.getArr?.mapError fun e => s!"outer-meta.json: hop_pins: {e}"
      (List.range arr.size).mapM fun i => t2FrameHopPin i arr[i]!
    | .error _ => pure []
  return (spec, statementRoot, hopPins)

/-- The Lean pin of a mode and profile, for those with a pinned verifier. -/
def t2FramePin (zk : Bool) (profile : String) : Option Cryptix.CertiFRI.P3.Digest :=
  match zk, profile with
  | false, "compact-lb5" => some OuterCompiled.pinnedTiling2CompactVkDigest
  | false, "balanced-lb5" => some OuterCompiled.pinnedTiling2BalancedVkDigest
  | true, "compact-lb5" => some OuterCompiled.pinnedTiling2ZkCompactVkDigest
  | true, "balanced-lb5" => some OuterCompiled.pinnedTiling2ZkBalancedVkDigest
  | _, _ => none

/-- Mode and profile of an envelope this tool admits, with the hop count it carries. -/
def t2FrameConfig (hops : Nat) (env : ByteArray) : Except String (Bool × String) := do
  unless env.size > t2FrameHeaderSize && env.extract 0 9 == "IXSTARK6\x00".toUTF8 &&
      t2FrameLe env 9 2 == 3 do
    throw "not an IXSTARK6 v3 envelope"
  unless env[19]! == 3 && env[134]! == 0 do
    throw "not a lean-tiling2-v1 envelope under the pinned key policy"
  unless env[18]!.toNat == hops do
    throw s!"the envelope has {env[18]!.toNat} hops, the bundled keys are for {hops}"
  let zk ← match env[15]! with
    | 1 => pure false
    | 2 => pure true
    | m => throw s!"unknown mode tag {m}"
  let some profile := t2FrameProfile env
    | throw "unknown outer FRI profile"
  return (zk, profile)

def t2IsHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Pinned inner verifying key digest (3rd whitespace field) for `program` in `tools/formal-aiur.keys`. -/
def t2InnerVkPin (keys program : String) : Except String String := do
  let lines := (keys.splitOn "\n").map (·.trimAscii.toString)
    |>.filter fun l => !l.isEmpty && !l.startsWith "#"
  let matches_ := lines.filter fun l =>
    match l.splitOn " " |>.filter (!·.isEmpty) with
    | name :: _ => name == program
    | [] => false
  match matches_ with
  | [line] =>
    match line.splitOn " " |>.filter (!·.isEmpty) with
    | _ :: _ :: vkHex :: _ =>
      if t2IsHex64 vkHex then return vkHex.toLower
      else throw s!"malformed keys-file VK digest for {program}: {line}"
    | _ => throw s!"malformed keys-file line for {program}: {line}"
  | _ => throw s!"expected one keys-file line for '{program}'"

def t2ResolveInnerVk (keys spec : String) : Except String (String × String) := do
  if t2IsHex64 spec then return ("explicit digest", spec.toLower)
  else return (s!"pinned `{spec}`", ← t2InnerVkPin keys spec)

/-- The frame of `env` and `key`, or why they are refused. When `claimBytes?` is `some cb`,
emits a claim-binding frame `vk ‖ cb ‖ proof` after validating `Ix.Claim.de cb`, pinned
`aggregation-c`, `claimDigest == BLAKE3(Ep1Claim.ep1Statement cb)`, and agreement with
`Ep1Claim.ep1Tiling2OuterClaims cb`. -/
def makeTiling2Frame (keys metaText : String) (hops : Nat) (zk : Bool) (profile : String)
    (env key : ByteArray)
    (innerKeySpec? : Option String := some "aggregation-c")
    (expectedClaimDigest? : Option String := none)
    (claimBytes? : Option ByteArray := none)
    (allowUnpinnedClaimDigest : Bool := false) : Except String (String × ByteArray) := do
  let mode := if zk then "stark-zk" else "stark"
  let some pin := t2FramePin zk profile
    | throw s!"{mode} {profile} has no pinned verifier"
  let shrinkerPin ← t2FrameShrinkerPin keys mode profile hops
  unless t2FrameHex (env.extract 38 70) == shrinkerPin do
    throw s!"header shrinker key digest {t2FrameHex (env.extract 38 70)} is not the keys-file \
      pin {shrinkerPin}"
  unless Cryptix.CertiFRI.P3.Blake3.hash key == pin do
    throw s!"BLAKE3 of the key is not the Lean pin of {mode} {profile} (wrong key file?)"
  unless env.size == t2FrameHeaderSize + t2FrameLe env 135 8 do
    throw "the header's payload length differs from the envelope size"
  let payload := env.extract t2FrameHeaderSize env.size
  let innerVk := env.extract 70 102
  let claimDigest := env.extract 102 134
  let innerVkHex := t2FrameHex innerVk
  let claimDigestHex := t2FrameHex claimDigest
  let innerLabel ← match innerKeySpec? with
    | some spec =>
      let (lbl, expHex) ← t2ResolveInnerVk keys spec
      unless innerVkHex == expHex do
        throw s!"header inner key digest {innerVkHex} does not match {lbl} ({expHex})"
      pure s!" ({lbl})"
    | none => pure " (UNPINNED)"
  if let some expClaim := expectedClaimDigest? then
    unless t2IsHex64 expClaim do
      throw s!"--expected-claim-digest must be 64 hex chars, got '{expClaim}'"
    unless claimDigestHex == expClaim.toLower do
      throw s!"header claim digest {claimDigestHex} does not match --expected-claim-digest {expClaim.toLower}"
  let (spec, statementRoot, hopPins) ← t2FrameMeta metaText
  unless hopPins.length + 1 == hops do
    throw s!"outer-meta.json has {hopPins.length} hop pins, the manifest {hops} hops"
  let some args := OuterCompact.tiling2ExpectedArgs statementRoot hopPins innerVk claimDigest
    | throw "the header digests do not chain through the hop pins"
  let some rows := OuterCompact.tiling2EncodeClaims spec args
    | throw "the terminal claim template does not admit the chained statement"
  let claims := OuterCompact.serializeMultiClaimWords rows
  unless OuterCompact.outerClaimOkTiling2Checked spec statementRoot hopPins claims innerVk
      claimDigest do
    throw "internal: the claims do not pass outerClaimOkTiling2Checked"
  match claimBytes? with
  | some claimBytes =>
    match Ix.Claim.de claimBytes with
    | .error e => throw s!"--claim-file is not a valid serialized Ix.Claim ({e})"
    | .ok _ => pure ()
    let pinnedAggrHex := Ep1Claim.pinnedAggrCVkDigest.toHex
    unless innerVkHex == pinnedAggrHex do
      throw s!"claim-binding frame requires pinned aggregation-c inner key {pinnedAggrHex}, got {innerVkHex}"
    let expectedStmtDigest := Cryptix.CertiFRI.P3.blake3 (Ep1Claim.ep1Statement claimBytes)
    let expectedStmtHex := t2FrameHex expectedStmtDigest
    unless claimDigestHex == expectedStmtHex do
      throw s!"header claim digest {claimDigestHex} does not match BLAKE3(ep1Statement(claim)) = {expectedStmtHex}"
    unless Ep1Claim.ep1Tiling2OuterClaims claimBytes == claims do
      throw "internal: Ep1Claim.ep1Tiling2OuterClaims(claim) differs from outer-meta.json terminal claims"
    let rawClaimHex := t2FrameHex (Cryptix.CertiFRI.P3.blake3 claimBytes)
    return (s!"{mode} {profile} {hops} hops (claim-binding): inner key digest {innerVkHex}{innerLabel}, \
      claim_blake3={rawClaimHex}, stmt_digest={claimDigestHex}, claim {claimBytes.size} bytes, \
      proof {payload.size} bytes", t2FrameBytes key claimBytes payload)
  | none =>
    if expectedClaimDigest?.isNone && !allowUnpinnedClaimDigest then
      throw "refusing legacy frame without --expected-claim-digest (pass --claim-file for a \
        claim-binding frame, --expected-claim-digest <64-hex> to bind the claim, or \
        --allow-unpinned-claim-digest to opt out explicitly)"
    return (s!"{mode} {profile} {hops} hops (legacy): inner key digest {innerVkHex}{innerLabel}, \
      claim digest {claimDigestHex}, {rows.size} claim row(s), proof {payload.size} bytes",
      t2FrameBytes key claims payload)

private structure T2CliOpts where
  innerKeySpec? : Option String := some "aggregation-c"
  explicitInnerKey : Bool := false
  allowUnpinned : Bool := false
  allowUnpinnedClaim : Bool := false
  devAllowUnpinned : Bool := false
  releaseMode : Bool := false
  expectedClaim? : Option String := none
  claimFile? : Option String := none
  positional : List String := []

private def t2Usage : String :=
  "usage: lake env lean --run Scripts/Ep1/MakeEp1Tiling2Frame.lean [--release] " ++
  "[--claim-file FILE] [--inner-key NAME|HEX] [--expected-claim-digest HEX] " ++
  "[--dev-allow-unpinned --allow-unpinned-inner-vk|--allow-unpinned-claim-digest] ENVELOPE FRAME [DIR [KEYS]]"

private def parseT2CliArgs : List String → T2CliOpts → Except String T2CliOpts
  | [], opts =>
    if opts.explicitInnerKey && opts.allowUnpinned then
      .error "--inner-key and --allow-unpinned-inner-vk cannot be combined"
    else if opts.expectedClaim?.isSome && opts.allowUnpinnedClaim then
      .error "--expected-claim-digest and --allow-unpinned-claim-digest cannot be combined"
    else if opts.claimFile?.isSome && (opts.allowUnpinned || opts.allowUnpinnedClaim || opts.devAllowUnpinned) then
      .error "--claim-file cannot be combined with --allow-unpinned-* or --dev-allow-unpinned"
    else
      .ok { opts with positional := opts.positional.reverse }
  | "--release" :: rest, opts =>
    parseT2CliArgs rest { opts with releaseMode := true }
  | "--dev-allow-unpinned" :: rest, opts =>
    parseT2CliArgs rest { opts with devAllowUnpinned := true }
  | "--allow-unpinned-inner-vk" :: rest, opts =>
    parseT2CliArgs rest { opts with innerKeySpec? := none, allowUnpinned := true }
  | "--allow-unpinned-claim-digest" :: rest, opts =>
    parseT2CliArgs rest { opts with allowUnpinnedClaim := true }
  | ["--claim-file"], _ =>
    .error "--claim-file requires a path"
  | "--claim-file" :: v :: rest, opts =>
    if opts.claimFile?.isSome then .error "duplicate --claim-file flag"
    else if v.startsWith "--" then .error s!"--claim-file requires a path, got flag {v}"
    else parseT2CliArgs rest { opts with claimFile? := some v }
  | ["--inner-key"], _ =>
    .error "--inner-key requires a value"
  | "--inner-key" :: v :: rest, opts =>
    if opts.explicitInnerKey then .error "duplicate --inner-key flag"
    else if v.startsWith "--" then .error s!"--inner-key requires a value, got flag {v}"
    else parseT2CliArgs rest { opts with innerKeySpec? := some v, explicitInnerKey := true }
  | ["--expected-claim-digest"], _ =>
    .error "--expected-claim-digest requires a value"
  | "--expected-claim-digest" :: v :: rest, opts =>
    if opts.expectedClaim?.isSome then .error "duplicate --expected-claim-digest flag"
    else if v.startsWith "--" then .error s!"--expected-claim-digest requires a value, got flag {v}"
    else parseT2CliArgs rest { opts with expectedClaim? := some v }
  | a :: rest, opts =>
    if a.startsWith "--" then .error s!"unknown flag {a}"
    else parseT2CliArgs rest { opts with positional := a :: opts.positional }

def main (args : List String) : IO UInt32 := do
  let envRelease := (← IO.getEnv "IX_RELEASE") == some "1"
  let opts ← match parseT2CliArgs args {} with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"MakeEp1Tiling2Frame: {e}"
      IO.eprintln t2Usage
      return 2
  if (opts.releaseMode || envRelease) &&
      (opts.allowUnpinned || opts.allowUnpinnedClaim || opts.devAllowUnpinned) then
    IO.eprintln "MakeEp1Tiling2Frame: unpinned flags (--allow-unpinned-*, --dev-allow-unpinned) are forbidden in release mode"
    return 2
  if (opts.allowUnpinned || opts.allowUnpinnedClaim) && !opts.devAllowUnpinned then
    IO.eprintln "MakeEp1Tiling2Frame: --allow-unpinned-inner-vk/--allow-unpinned-claim-digest require explicit --dev-allow-unpinned (refused fail-closed by default)"
    return 2
  let (envPath, outPath, dir, keysPath) ← match opts.positional with
    | [e, o] => pure (e, o, "tools/ep1-tiling2", "tools/formal-aiur.keys")
    | [e, o, d] => pure (e, o, d, "tools/formal-aiur.keys")
    | [e, o, d, f] => pure (e, o, d, f)
    | _ =>
      IO.eprintln t2Usage
      return 2
  let dirPath := System.FilePath.mk dir
  let input ← IO.FS.readBinFile envPath
  let keys ← IO.FS.readFile keysPath
  let manifestText ← IO.FS.readFile (dirPath / "manifest.json")
  let metaText ← IO.FS.readFile (dirPath / "outer-meta.json")
  let claimBytes? ← match opts.claimFile? with
    | some p => some <$> IO.FS.readBinFile p
    | none => pure none
  let prepared : Except String (ByteArray × Nat × Bool × String) := do
    let env ← t2FrameEnvelope input
    let j ← (Lean.Json.parse manifestText).mapError fun e => s!"manifest.json: invalid JSON: {e}"
    let hops ← (j.getObjValAs? Nat "hops").mapError fun e => s!"manifest.json: hops: {e}"
    let (zk, profile) ← t2FrameConfig hops env
    return (env, hops, zk, profile)
  match prepared with
  | .error e =>
    IO.eprintln s!"MakeEp1Tiling2Frame: {e}"
    return 1
  | .ok (env, hops, zk, profile) =>
    let mode := if zk then "stark-zk" else "stark"
    let key ← IO.FS.readBinFile (dirPath / s!"outer-{mode}-{profile}.vk")
    match makeTiling2Frame keys metaText hops zk profile env key opts.innerKeySpec?
        opts.expectedClaim? claimBytes? opts.allowUnpinnedClaim with
    | .error e =>
      IO.eprintln s!"MakeEp1Tiling2Frame: {e}"
      return 1
    | .ok (summary, frame) =>
      if opts.innerKeySpec?.isNone then
        IO.eprintln "warning: --allow-unpinned-inner-vk disabled inner verifying-key binding; do not trust ELF output as an Ix claim without checking the inner key digest"
      if claimBytes?.isNone && opts.expectedClaim?.isNone then
        IO.eprintln "warning: --allow-unpinned-claim-digest disabled claim-digest binding; compare the printed claim digest against BLAKE3(Ep1Claim.ep1Statement (Ix.Claim.ser claim)) and apply ClaimPolicy independently"
      IO.FS.writeBinFile outPath frame
      IO.println s!"{summary}; wrote {frame.size} bytes to {outPath}"
      return 0
