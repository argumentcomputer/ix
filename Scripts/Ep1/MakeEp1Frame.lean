import Ix.Claim
import Ix.Cert.MultiStark.Ep1Claim
import Ix.Cert.MultiStark.OuterCompiledPinned

/-! # A frame for a key-pinning EP1 verifier ELF from a 1-hop envelope (`Scripts/Ep1/MakeEp1Frame.lean`)

```
lake env lean --run Scripts/Ep1/MakeEp1Frame.lean \
  [--claim] [--claim-file PATH] \
  [--inner-key aggregation-c|aggregation-a|aggregation|<64-hex>] \
  [--expected-claim-digest <64-hex>] [--allow-unpinned-inner-vk] \
  ENVELOPE KEY FRAME [KEYS]
```

`ENVELOPE` is a transparent 1-hop `compiled-trace-v1` `IXSTARK6\0` v3 envelope
(`ix compress --stark --1hop [--balanced]`), either the envelope bytes themselves or the store
object `ix compress` writes and names by its address (`Ixon.Proof.ser`, at
`~/.ix/store/<hex 0..2>/<hex 2..4>/<hex 4..6>/<hex 6..>`, whose `proof` field is the envelope), and
`KEY` the outer key bytes of its profile
(`lake exe ep1-pinned-keys --out DIR` writes `DIR/stark-<profile>.key.bin`). Writes
`FRAME = encodeEp1Frame KEY middle payload`, the standard input of the pinned verifier ELF
(`Scripts/VerifyEp1Elf.lean`; run it with `Scripts/Ep1/Accept.lean`):
- `payload` is the envelope's proof bytes after the 143-byte header, whose length field it must
  match (the check of `Ix.Cli.StarkShrinker.checkPayload`);
- By default (neither `--claim` nor `--claim-file` passed), `middle` is `claims`, the one 18-word
  claim of the recursive verifier's entry `0` over the header's inner key digest and claim digest,
  `[1, 0] ++ digestWords innerVk ++ digestWords claimDigest`
  (`OuterCompact.outerClaimOkWideWithEntry 0`). That standalone EP1 ELF verifies only the outer
  STARK under its pinned outer verifying key against `claims` — it does not pin the inner
  aggregation verifying key or check claim policy internally. Therefore this tool enforces `innerVk`
  against the pinned aggregation key in `KEYS` (`aggregation-c` by default; override with
  `--inner-key` or opt out with `--allow-unpinned-inner-vk`) and optionally checks `claimDigest`
  against `--expected-claim-digest`
  (`BLAKE3(MultiStark.serializeClaims #[Aiur.buildClaim aggrEntry (Aggr.pubInput allowed (Ix.Claim.ser claim)) #[]])`).
  When `--expected-claim-digest` is omitted, a warning is printed to stderr reminding the caller to
  check the claim digest and apply `ClaimPolicy` independently.
- In claim-binding mode (`--claim-file PATH` reads raw `Ix.Claim.ser` bytes; `--claim` extracts
  `Ix.Claim.ser wrapper.claim` from a stored `Ixon.Proof` wrapper; fails closed if `--claim` is
  passed on a bare `IXSTARK6` envelope without `--claim-file`, or if both are passed with differing
  bytes), `middle` is the raw `claimBytes` expected by `Ix.Cert.MultiStark.OuterClaimPinned` (which
  hardcodes `Ep1Claim.pinnedAggrCVkDigest` and recomputes `Ep1Claim.ep1OuterClaims` internally).
  `--allow-unpinned-inner-vk` and any `--inner-key` other than `aggregation-c` (or its exact pinned
  hex) are refused, `BLAKE3(Ep1Claim.ep1Statement claimBytes)` is verified against the header's
  `claimDigest` (and `--expected-claim-digest` when supplied), and
  `Ep1Claim.ep1OuterClaims claimBytes` is verified to match `claims`. `ClaimPolicy` still applies
  independently to the serialized claim bytes.

Exit status `0` when the frame is written, `1` when the inputs are refused, `2` on a usage
error. -/

open Ix.Cert.MultiStark

/-- The bytes of `OuterCompiled.encodeEp1Frame vk claims proof`, built with native appends.
`encodeEp1Frame` copies byte by byte through `ByteArray.data`, quadratic in the interpreter
(155 s for a 490 KB proof, hours for a 7 MB one). -/
def frameBytes (vk claims proof : ByteArray) : ByteArray :=
  let b := OuterCompiled.pushU32 ByteArray.empty vk.size ++ vk
  let b := OuterCompiled.pushU32 b claims.size ++ claims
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

/-- Unwrap `input` into `(envelope, wrappedClaim?)`: a bare `IXSTARK6\0` envelope yields `none`,
while a stored `Ixon.Proof` yields `some p.claim`. -/
def frameInput (input : ByteArray) : Except String (ByteArray × Option Ix.Claim) :=
  if input.extract 0 9 == "IXSTARK6\x00".toUTF8 then .ok (input, none)
  else match Ixon.Proof.de input with
    | .ok p => .ok (p.proof, some p.claim)
    | .error e => .error s!"neither an IXSTARK6 envelope nor a stored Ixon.Proof ({e})"

/-- The envelope in `input`: the bytes themselves when they start with the `IXSTARK6\0` magic,
else the `proof` field of the stored `Ixon.Proof` they serialize. -/
def frameEnvelope (input : ByteArray) : Except String ByteArray :=
  (frameInput input).map Prod.fst

/-- Pinned inner verifying key digest (3rd whitespace field) for `program` in `tools/formal-aiur.keys`. -/
def frameInnerVkPin (keys program : String) : Except String String := do
  let prefix_ := s!"{program} "
  match (keys.splitOn "\n").map (·.trimAscii.toString) |>.filter (·.startsWith prefix_) with
  | [line] =>
    match line.splitOn " " |>.filter (!·.isEmpty) with
    | _ :: _ :: vkHex :: _ => return vkHex.toLower
    | _ => throw s!"malformed keys-file line for {program}: {line}"
  | _ => throw s!"expected one keys-file line starting with '{prefix_}'"

def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Resolve `--inner-key` (either a program name in `KEYS` or a 64-hex digest). -/
def resolveExpectedInnerVk (keys : String) (spec : String) : Except String (String × String) := do
  if isHex64 spec then
    return (s!"explicit digest", spec.toLower)
  else
    let hex ← frameInnerVkPin keys spec
    return (s!"pinned `{spec}`", hex)

private def checkClaimModeInnerKey (innerKeySpec? : Option String) : Except String Unit :=
  let pinnedHex := Ep1Claim.pinnedAggrCVkDigest.toHex
  match innerKeySpec? with
  | none =>
    .error "--allow-unpinned-inner-vk is not allowed in claim-binding mode (the verifier hardcodes aggregation-c)"
  | some spec =>
    if spec == "aggregation-c" || (isHex64 spec && spec.toLower == pinnedHex) then
      .ok ()
    else
      .error s!"--inner-key '{spec}' is not allowed in claim-binding mode (expected aggregation-c or {pinnedHex})"

private def resolveClaimBytes (useWrappedClaim : Bool)
    (claimFileBytes? wrappedClaimBytes? : Option ByteArray) :
    Except String (Option ByteArray) :=
  match useWrappedClaim, claimFileBytes?, wrappedClaimBytes? with
  | false, none, _ => .ok none
  | false, some fc, _ => .ok (some fc)
  | true, none, some wc => .ok (some wc)
  | true, none, none =>
    .error "--claim requires a stored Ixon.Proof wrapper (pass --claim-file PATH for a bare IXSTARK6 envelope)"
  | true, some fc, some wc =>
    if fc == wc then .ok (some fc)
    else .error "--claim-file bytes differ from Ix.Claim.ser of the stored Ixon.Proof wrapper's claim"
  | true, some fc, none => .ok (some fc)

/-- The frame of `input` and `key`, or why they are refused. -/
def makeFrame (keys : String) (input key : ByteArray)
    (innerKeySpec? : Option String := some "aggregation-c")
    (expectedClaimDigest? : Option String := none)
    (useWrappedClaim : Bool := false)
    (claimFileBytes? : Option ByteArray := none) : Except String (String × ByteArray) := do
  let isClaimMode := useWrappedClaim || claimFileBytes?.isSome
  if isClaimMode then
    checkClaimModeInnerKey innerKeySpec?
  let (env, wrappedClaim?) ← frameInput input
  let wrappedClaimBytes? := if useWrappedClaim then wrappedClaim?.map Ix.Claim.ser else none
  let claimBytes? ← resolveClaimBytes useWrappedClaim claimFileBytes? wrappedClaimBytes?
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
  unless CertiFri.P3.Blake3.hash key == pin do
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
      if isClaimMode then
        let pinnedHex := Ep1Claim.pinnedAggrCVkDigest.toHex
        unless expHex == pinnedHex do
          throw s!"{lbl} inner key digest {expHex} does not match compiled-in \
            Ep1Claim.pinnedAggrCVkDigest ({pinnedHex})"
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
  | none =>
    return (s!"{profile}: inner key digest {innerVkHex}{innerLabel}, claim digest {claimDigestHex}, \
      proof {payload.size} bytes", frameBytes key claims payload)
  | some claimBytes =>
    let stmt := Ep1Claim.ep1Statement claimBytes
    let digest := CertiFri.P3.Blake3.hash stmt
    -- `claimDigest` was already checked against `--expected-claim-digest` above when supplied.
    unless digest.toBytes == claimDigest do
      throw s!"BLAKE3 of Ep1Claim.ep1Statement(claim) ({digest.toHex}) does not match header \
        claim digest {claimDigestHex}"
    let expectedOuterClaims := Ep1Claim.ep1OuterClaims claimBytes
    unless expectedOuterClaims == claims do
      throw "internal: Ep1Claim.ep1OuterClaims does not match the envelope's 1-hop outer claims"
    return (s!"{profile} (claim-binding): inner key digest {innerVkHex}{innerLabel}, \
      claim {claimBytes.size} bytes, claim digest {claimDigestHex}, proof {payload.size} bytes",
      frameBytes key claimBytes payload)

private structure CliOpts where
  innerKeySpec? : Option String := some "aggregation-c"
  allowUnpinned : Bool := false
  expectedClaim? : Option String := none
  useWrappedClaim : Bool := false
  claimFile? : Option String := none
  positional : List String := []

private def parseCliArgs : List String → CliOpts → Except String CliOpts
  | [], opts => .ok { opts with positional := opts.positional.reverse }
  | "--allow-unpinned-inner-vk" :: rest, opts =>
    parseCliArgs rest { opts with innerKeySpec? := none, allowUnpinned := true }
  | "--inner-key" :: v :: rest, opts =>
    parseCliArgs rest { opts with innerKeySpec? := some v }
  | "--expected-claim-digest" :: v :: rest, opts =>
    parseCliArgs rest { opts with expectedClaim? := some v }
  | "--claim" :: rest, opts =>
    parseCliArgs rest { opts with useWrappedClaim := true }
  | "--claim-file" :: v :: rest, opts =>
    if opts.claimFile?.isSome then .error "duplicate --claim-file flag"
    else parseCliArgs rest { opts with claimFile? := some v }
  | ["--claim-file"], _ => .error "--claim-file requires a path argument"
  | a :: rest, opts =>
    if a.startsWith "--" then .error s!"unknown flag {a}"
    else parseCliArgs rest { opts with positional := a :: opts.positional }

private def usageLine : String :=
  "usage: lake env lean --run Scripts/Ep1/MakeEp1Frame.lean [--claim] [--claim-file PATH] [--inner-key NAME|HEX] [--expected-claim-digest HEX] [--allow-unpinned-inner-vk] ENVELOPE KEY FRAME [KEYS]"

def main (args : List String) : IO UInt32 := do
  let opts ← match parseCliArgs args {} with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"MakeEp1Frame: {e}"
      IO.eprintln usageLine
      return 2
  let (envPath, keyPath, outPath, keysPath) ← match opts.positional with
    | [e, k, o] => pure (e, k, o, "tools/formal-aiur.keys")
    | [e, k, o, f] => pure (e, k, o, f)
    | _ =>
      IO.eprintln usageLine
      return 2
  let isClaimMode := opts.useWrappedClaim || opts.claimFile?.isSome
  if isClaimMode then
    if opts.allowUnpinned then
      IO.eprintln "MakeEp1Frame: --allow-unpinned-inner-vk is not allowed in claim-binding mode (the verifier hardcodes aggregation-c)"
      return 1
    match checkClaimModeInnerKey opts.innerKeySpec? with
    | .ok () => pure ()
    | .error e =>
      IO.eprintln s!"MakeEp1Frame: {e}"
      return 1
  let env ← IO.FS.readBinFile envPath
  let key ← IO.FS.readBinFile keyPath
  let keys ← IO.FS.readFile keysPath
  let claimFileBytes? ← match opts.claimFile? with
    | some p => some <$> IO.FS.readBinFile p
    | none => pure none
  match makeFrame keys env key opts.innerKeySpec? opts.expectedClaim?
      opts.useWrappedClaim claimFileBytes? with
  | .error e =>
    IO.eprintln s!"MakeEp1Frame: {e}"
    return 1
  | .ok (summary, frame) =>
    if isClaimMode then
      IO.eprintln "note: claim-binding mode binds the serialized claim bytes and pinned aggregation-c inner key inside the frame; apply ClaimPolicy independently to those claim bytes"
    else
      if opts.innerKeySpec?.isNone then
        IO.eprintln "warning: --allow-unpinned-inner-vk disabled inner verifying-key binding; do not trust ELF output as an Ix claim without checking the inner key digest"
      if opts.expectedClaim?.isNone then
        IO.eprintln "warning: no --expected-claim-digest supplied; compare the printed claim digest against BLAKE3(MultiStark.serializeClaims #[Aiur.buildClaim aggrEntry (Aggr.pubInput allowed (Ix.Claim.ser claim)) #[]]) and apply ClaimPolicy independently"
    IO.FS.writeBinFile outPath frame
    IO.println s!"{summary}; wrote {frame.size} bytes to {outPath}"
    return 0
