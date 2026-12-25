import Ix.Claim
import Ix.Cert.MultiStark.OuterCompiledPinned
import Ix.Cert.MultiStark.Ep1Claim

/-! # A frame for a 1-hop EP1 verifier ELF (`Scripts/Ep1/MakeEp1Frame.lean`)

Two framing modes:

1. **Claim-binding mode (`--claim-file CLAIM`, for `verifyEp1Claim{Compact,Balanced}Pinned`):**
```
lake env lean --run Scripts/Ep1/MakeEp1Frame.lean \
  --claim-file CLAIM [--expected-claim-digest <64-hex>] \
  ENVELOPE KEY FRAME [KEYS]
```
Writes `FRAME = encodeEp1Frame KEY claimBytes payload` (`vk ‖ Ix.Claim.ser ‖ proof`), where
`claimBytes` is validated with `Ix.Claim.de`, the envelope header's `innerVk` is verified against
`Ep1Claim.pinnedAggrCVkDigest`, and the header's `claimDigest` is verified against
`BLAKE3(Ep1Claim.ep1Statement claimBytes)`.

2. **Legacy outer-claims mode (for unrotated `verifyEp1{Compact,Balanced}Pinned`):**
```
lake env lean --run Scripts/Ep1/MakeEp1Frame.lean \
  [--inner-key aggregation-c|aggregation-a|aggregation|<64-hex>] \
  (--expected-claim-digest <64-hex> | --allow-unpinned-claim-digest) \
  [--allow-unpinned-inner-vk] \
  ENVELOPE KEY FRAME [KEYS]
```
Writes `FRAME = encodeEp1Frame KEY claims payload` (18-word outer claims). Fail-closed: refuses to
emit a legacy frame unless `--expected-claim-digest` is supplied (or `--allow-unpinned-claim-digest`
is passed explicitly).

Exit status `0` when the frame is written, `1` when the inputs are refused, `2` on a usage error. -/

open Ix.Cert.MultiStark

/-- The bytes of `OuterCompiled.encodeEp1Frame vk mid proof`, built with native appends.
`encodeEp1Frame` copies byte by byte through `ByteArray.data`, quadratic in the interpreter
(155 s for a 490 KB proof, hours for a 7 MB one). -/
def frameBytes (vk mid proof : ByteArray) : ByteArray :=
  let b := OuterCompiled.pushU32 ByteArray.empty vk.size ++ vk
  let b := OuterCompiled.pushU32 b mid.size ++ mid
  OuterCompiled.pushU32 b proof.size ++ proof

/-- Lower-case hexadecimal of a byte string. -/
def frameHex (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

/-- Little-endian unsigned integer of `n` bytes at `pos`. -/
def frameLe (b : ByteArray) (pos n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + b[pos + i]!.toNat) 0

/-- The header is 38 parameter bytes, three 32-byte digests, the key policy byte and a
little-endian 64-bit payload length. -/
def frameHeaderSize : Nat := 143

/-- Outer FRI profile of the header parameters (bytes `20..34`). -/
def frameProfile (env : ByteArray) : Option String :=
  let p (i : Nat) := frameLe env (20 + 2 * i) 2
  if p 0 == 4 && p 1 == 0 && p 2 == 8 && p 3 == 3 && p 5 == 0 then
    match p 4, p 6 with
    | 58, 28 => some "balanced"
    | 62, 24 => some "fast"
    | 55, 30 => some "compact"
    | _, _ => none
  else none

/-- The one `shrinker stark <profile> 1 compiled-trace-v1` line of the keys file. -/
def frameShrinkerPin (keys profile : String) : Except String String := do
  let prefix_ := s!"shrinker stark {profile} 1 compiled-trace-v1 "
  match (keys.splitOn "\n").map (·.trimAscii.toString) |>.filter (·.startsWith prefix_) with
  | [line] => return (line.drop prefix_.length).toString
  | _ => throw s!"expected one keys-file line {prefix_}<hex>"

/-- The envelope in `input`: the bytes themselves when they start with the `IXSTARK6\0` magic,
else the `proof` field of the stored `Ixon.Proof` they serialize. -/
def frameEnvelope (input : ByteArray) : Except String ByteArray :=
  if input.extract 0 9 == "IXSTARK6\x00".toUTF8 then .ok input
  else match Ixon.Proof.de input with
    | .ok p => .ok p.proof
    | .error e => .error s!"neither an IXSTARK6 envelope nor a stored Ixon.Proof ({e})"

def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Pinned inner verifying key digest (3rd whitespace field) for `program` in `tools/formal-aiur.keys`. -/
def frameInnerVkPin (keys program : String) : Except String String := do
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
      if isHex64 vkHex then return vkHex.toLower
      else throw s!"malformed keys-file VK digest for {program}: {line}"
    | _ => throw s!"malformed keys-file line for {program}: {line}"
  | _ => throw s!"expected one keys-file line for '{program}'"

/-- Resolve `--inner-key` (either a program name in `KEYS` or a 64-hex digest). -/
def resolveExpectedInnerVk (keys : String) (spec : String) : Except String (String × String) := do
  if isHex64 spec then
    return ("explicit digest", spec.toLower)
  else
    let hex ← frameInnerVkPin keys spec
    return (s!"pinned `{spec}`", hex)

/-- The frame of `input` and `key`, or why they are refused. When `claimBytes?` is `some cb`,
emits a claim-binding frame `vk ‖ cb ‖ proof` after validating `Ix.Claim.de cb`, pinned
`aggregation-c`, and `claimDigest == BLAKE3(Ep1Claim.ep1Statement cb)`. -/
def makeFrame (keys : String) (input key : ByteArray)
    (innerKeySpec? : Option String := some "aggregation-c")
    (expectedClaimDigest? : Option String := none)
    (claimBytes? : Option ByteArray := none)
    (allowUnpinnedClaimDigest : Bool := false) : Except String (String × ByteArray) := do
  let env ← frameEnvelope input
  unless env.size > frameHeaderSize && env.extract 0 9 == "IXSTARK6\x00".toUTF8 &&
      frameLe env 9 2 == 3 do
    throw "not an IXSTARK6 v3 envelope"
  unless env[18]! == 1 && env[19]! == 2 && env[134]! == 0 do
    throw "not a 1-hop compiled-trace-v1 envelope under the pinned key policy"
  unless env[15]! == 1 do
    throw "not a transparent Protocol v6 envelope: the pinned ELFs verify --stark proofs only"
  let some profile := frameProfile env
    | throw "unknown outer FRI profile"
  let pin ← match profile with
    | "balanced" => pure OuterCompiled.pinnedBalancedVkDigest
    | "compact" => pure OuterCompiled.pinnedCompactVkDigest
    | p => throw s!"profile {p} has no pinned ELF"
  let shrinkerPin ← frameShrinkerPin keys profile
  unless frameHex (env.extract 38 70) == shrinkerPin do
    throw s!"header shrinker key digest {frameHex (env.extract 38 70)} is not the keys-file \
      pin {shrinkerPin}"
  unless Cryptix.CertiFRI.P3.Blake3.hash key == pin do
    throw s!"BLAKE3 of the key is not the Lean pin of {profile} (wrong key file?)"
  unless env.size == frameHeaderSize + frameLe env 135 8 do
    throw "the header's payload length differs from the envelope size"
  let payload := env.extract frameHeaderSize env.size
  let innerVk := env.extract 70 102
  let claimDigest := env.extract 102 134
  let innerVkHex := frameHex innerVk
  let claimDigestHex := frameHex claimDigest
  let innerLabel ← match innerKeySpec? with
    | some spec =>
      let (lbl, expHex) ← resolveExpectedInnerVk keys spec
      unless innerVkHex == expHex do
        throw s!"header inner key digest {innerVkHex} does not match {lbl} ({expHex})"
      pure s!" ({lbl})"
    | none => pure " (UNPINNED)"
  if let some expClaim := expectedClaimDigest? then
    unless isHex64 expClaim do
      throw s!"--expected-claim-digest must be 64 hex chars, got '{expClaim}'"
    unless claimDigestHex == expClaim.toLower do
      throw s!"header claim digest {claimDigestHex} does not match --expected-claim-digest {expClaim.toLower}"
  let claims := OuterCompact.serializeSingleClaimWords
    ([1, 0] ++ OuterCompact.digestWords innerVk ++ OuterCompact.digestWords claimDigest)
  unless OuterCompact.outerClaimOkWideWithEntry 0 claims innerVk claimDigest do
    throw "internal: the claims do not have the recursive verifier's shape"
  match claimBytes? with
  | some claimBytes =>
    match Ix.Claim.de claimBytes with
    | .error e => throw s!"--claim-file is not a valid serialized Ix.Claim ({e})"
    | .ok _ => pure ()
    let pinnedAggrHex := Ep1Claim.pinnedAggrCVkDigest.toHex
    unless innerVkHex == pinnedAggrHex do
      throw s!"claim-binding frame requires pinned aggregation-c inner key {pinnedAggrHex}, got {innerVkHex}"
    let expectedStmtDigest := Cryptix.CertiFRI.P3.blake3 (Ep1Claim.ep1Statement claimBytes)
    let expectedStmtHex := frameHex expectedStmtDigest
    unless claimDigestHex == expectedStmtHex do
      throw s!"header claim digest {claimDigestHex} does not match BLAKE3(ep1Statement(claim)) = {expectedStmtHex}"
    unless Ep1Claim.ep1OuterClaims claimBytes == claims do
      throw "internal: Ep1Claim.ep1OuterClaims(claim) differs from header outer claims"
    let rawClaimHex := frameHex (Cryptix.CertiFRI.P3.blake3 claimBytes)
    return (s!"{profile} (claim-binding): inner key digest {innerVkHex}{innerLabel}, \
      claim_blake3={rawClaimHex}, stmt_digest={claimDigestHex}, claim {claimBytes.size} bytes, \
      proof {payload.size} bytes", frameBytes key claimBytes payload)
  | none =>
    if expectedClaimDigest?.isNone && !allowUnpinnedClaimDigest then
      throw "refusing legacy frame without --expected-claim-digest (pass --claim-file for a \
        claim-binding frame, --expected-claim-digest <64-hex> to bind the claim, or \
        --allow-unpinned-claim-digest to opt out explicitly)"
    return (s!"{profile} (legacy): inner key digest {innerVkHex}{innerLabel}, claim digest \
      {claimDigestHex}, proof {payload.size} bytes", frameBytes key claims payload)

private structure CliOpts where
  innerKeySpec? : Option String := some "aggregation-c"
  explicitInnerKey : Bool := false
  allowUnpinned : Bool := false
  allowUnpinnedClaim : Bool := false
  devAllowUnpinned : Bool := false
  releaseMode : Bool := false
  expectedClaim? : Option String := none
  claimFile? : Option String := none
  positional : List String := []

private def usage : String :=
  "usage: lake env lean --run Scripts/Ep1/MakeEp1Frame.lean [--release] " ++
  "[--claim-file FILE] [--inner-key NAME|HEX] [--expected-claim-digest HEX] " ++
  "[--dev-allow-unpinned --allow-unpinned-inner-vk|--allow-unpinned-claim-digest] ENVELOPE KEY FRAME [KEYS]"

private def parseCliArgs : List String → CliOpts → Except String CliOpts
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
    parseCliArgs rest { opts with releaseMode := true }
  | "--dev-allow-unpinned" :: rest, opts =>
    parseCliArgs rest { opts with devAllowUnpinned := true }
  | "--allow-unpinned-inner-vk" :: rest, opts =>
    parseCliArgs rest { opts with innerKeySpec? := none, allowUnpinned := true }
  | "--allow-unpinned-claim-digest" :: rest, opts =>
    parseCliArgs rest { opts with allowUnpinnedClaim := true }
  | ["--claim-file"], _ =>
    .error "--claim-file requires a path"
  | "--claim-file" :: v :: rest, opts =>
    if opts.claimFile?.isSome then .error "duplicate --claim-file flag"
    else if v.startsWith "--" then .error s!"--claim-file requires a path, got flag {v}"
    else parseCliArgs rest { opts with claimFile? := some v }
  | ["--inner-key"], _ =>
    .error "--inner-key requires a value"
  | "--inner-key" :: v :: rest, opts =>
    if opts.explicitInnerKey then .error "duplicate --inner-key flag"
    else if v.startsWith "--" then .error s!"--inner-key requires a value, got flag {v}"
    else parseCliArgs rest { opts with innerKeySpec? := some v, explicitInnerKey := true }
  | ["--expected-claim-digest"], _ =>
    .error "--expected-claim-digest requires a value"
  | "--expected-claim-digest" :: v :: rest, opts =>
    if opts.expectedClaim?.isSome then .error "duplicate --expected-claim-digest flag"
    else if v.startsWith "--" then .error s!"--expected-claim-digest requires a value, got flag {v}"
    else parseCliArgs rest { opts with expectedClaim? := some v }
  | a :: rest, opts =>
    if a.startsWith "--" then .error s!"unknown flag {a}"
    else parseCliArgs rest { opts with positional := a :: opts.positional }

def main (args : List String) : IO UInt32 := do
  let envRelease := (← IO.getEnv "IX_RELEASE") == some "1"
  let opts ← match parseCliArgs args {} with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"MakeEp1Frame: {e}"
      IO.eprintln usage
      return 2
  if (opts.releaseMode || envRelease) &&
      (opts.allowUnpinned || opts.allowUnpinnedClaim || opts.devAllowUnpinned) then
    IO.eprintln "MakeEp1Frame: unpinned flags (--allow-unpinned-*, --dev-allow-unpinned) are forbidden in release mode"
    return 2
  if (opts.allowUnpinned || opts.allowUnpinnedClaim) && !opts.devAllowUnpinned then
    IO.eprintln "MakeEp1Frame: --allow-unpinned-inner-vk/--allow-unpinned-claim-digest require explicit --dev-allow-unpinned (refused fail-closed by default)"
    return 2
  let (envPath, keyPath, outPath, keysPath) ← match opts.positional with
    | [e, k, o] => pure (e, k, o, "tools/formal-aiur.keys")
    | [e, k, o, f] => pure (e, k, o, f)
    | _ =>
      IO.eprintln usage
      return 2
  let env ← IO.FS.readBinFile envPath
  let key ← IO.FS.readBinFile keyPath
  let keys ← IO.FS.readFile keysPath
  let claimBytes? ← match opts.claimFile? with
    | some p => some <$> IO.FS.readBinFile p
    | none => pure none
  match makeFrame keys env key opts.innerKeySpec? opts.expectedClaim? claimBytes?
      opts.allowUnpinnedClaim with
  | .error e =>
    IO.eprintln s!"MakeEp1Frame: {e}"
    return 1
  | .ok (summary, frame) =>
    if opts.innerKeySpec?.isNone then
      IO.eprintln "warning: --allow-unpinned-inner-vk disabled inner verifying-key binding; do not trust ELF output as an Ix claim without checking the inner key digest"
    if claimBytes?.isNone && opts.expectedClaim?.isNone then
      IO.eprintln "warning: --allow-unpinned-claim-digest disabled claim-digest binding; compare the printed claim digest against BLAKE3(Ep1Claim.ep1Statement (Ix.Claim.ser claim)) and apply ClaimPolicy independently"
    IO.FS.writeBinFile outPath frame
    IO.println s!"{summary}; wrote {frame.size} bytes to {outPath}"
    return 0
