import Lean.Data.Json
import Ix.Claim
import Ix.Cert.MultiStark.Ep1Claim
import Ix.Cert.MultiStark.OuterTiling2CompiledPinned
import Ix.Cert.MultiStark.OuterClaimTiling2Pinned

/-! # A frame for a 4-hop key-pinning EP1 verifier from a `lean-tiling2-v1` envelope (`Scripts/Ep1/MakeEp1Tiling2Frame.lean`)

```
lake env lean --run Scripts/Ep1/MakeEp1Tiling2Frame.lean \
  [--claim] [--claim-file PATH] \
  [--inner-key aggregation-c|aggregation-a|aggregation|<64-hex>] \
  [--expected-claim-digest <64-hex>] [--allow-unpinned-inner-vk] \
  ENVELOPE FRAME [DIR [KEYS]]
```

`ENVELOPE` is a multi-hop `lean-tiling2-v1` `IXSTARK6\0` v3 envelope under the bundled keys, either
the envelope bytes themselves or the store object `ix compress` writes (`Ixon.Proof.ser`, whose
`proof` field is the envelope). `DIR` (default `tools/ep1-tiling2`) holds `manifest.json`,
`outer-meta.json` and the terminal keys; `KEYS` defaults to `tools/formal-aiur.keys`. Writes
`FRAME = encodeEp1Frame key middle payload`, the input of the pinned verifier of the envelope's mode
and profile (`Ix.Cert.MultiStark.OuterTiling2CompiledPinned`, or
`Ix.Cert.MultiStark.OuterClaimTiling2Pinned` in claim-binding mode; for a transparent envelope the
standard input of its ELF, `Scripts/VerifyEp1Elf.lean`, run with `Scripts/Ep1/Accept.lean`):
- `key` is `DIR/outer-<mode>-<profile>.vk`, whose BLAKE3 must be the Lean pin;
- `payload` is the envelope's proof bytes after the 143-byte header, whose length field it must
  match;
- By default (neither `--claim` nor `--claim-file` passed), `middle` is `claims`, the terminal
  circuit's claim recomputed as `ix verify` does: the header's inner key digest and claim digest
  chained through the hop pins of `outer-meta.json` (`OuterCompact.tiling2ExpectedArgs`), laid out
  by the terminal claim template (`tiling2EncodeClaims`), serialized (`serializeMultiClaimWords`),
  and checked with `OuterCompact.outerClaimOkTiling2Checked`. That standalone EP1 verifier checks
  only the terminal outer STARK under its pinned outer key against `claims` — it does not pin the
  inner aggregation key or check claim policy internally. Therefore this tool enforces `innerVk`
  against the pinned aggregation key in `KEYS` (`aggregation-c` by default; override with
  `--inner-key` or opt out with `--allow-unpinned-inner-vk`) and optionally checks `claimDigest`
  against `--expected-claim-digest`. When `--expected-claim-digest` is omitted, a warning is printed
  to stderr reminding the caller to check the claim digest and apply `ClaimPolicy` independently.
- In claim-binding mode (`--claim-file PATH` reads raw `Ix.Claim.ser` bytes; `--claim` extracts
  `Ix.Claim.ser wrapper.claim` from a stored `Ixon.Proof` wrapper; fails closed if `--claim` is
  passed on a bare `IXSTARK6` envelope without `--claim-file`, or if both are passed with differing
  bytes), `middle` is the raw `claimBytes` expected by `Ix.Cert.MultiStark.OuterClaimTiling2Pinned`.
  `--allow-unpinned-inner-vk`, any `--inner-key` other than `aggregation-c` (or its exact pinned
  hex), ZK envelopes, non-4-hop bundles, and profiles other than `compact-lb5` / `balanced-lb5` are
  refused. `BLAKE3(Ep1Claim.ep1Statement claimBytes)` is verified against the header's `claimDigest`
  (and `--expected-claim-digest` when supplied), and
  `OuterCompiled.ep1Tiling2OuterClaims claimBytes` is verified to match `claims` so
  `outer-meta.json`'s hop pins and terminal template agree with the compiled-in 4-hop pins.
  `ClaimPolicy` still applies independently to the serialized claim bytes.

Exit status `0` when the frame is written, `1` when the inputs are refused, `2` on a usage
error. -/

open Ix.Cert.MultiStark

/-- The bytes of `OuterCompiled.encodeEp1Frame vk claims proof`, built with native appends.
`encodeEp1Frame` copies byte by byte through `ByteArray.data`, quadratic in the interpreter
(155 s for a 490 KB proof). -/
def t2FrameBytes (vk claims proof : ByteArray) : ByteArray :=
  let b := OuterCompiled.pushU32 ByteArray.empty vk.size ++ vk
  let b := OuterCompiled.pushU32 b claims.size ++ claims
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
  (CertiFri.P3.Digest.ofHex? hex).map (·.toBytes)

/-- Unwrap `input` into `(envelope, wrappedClaim?)`: a bare `IXSTARK6\0` envelope yields `none`,
while a stored `Ixon.Proof` yields `some p.claim`. -/
def t2FrameInput (input : ByteArray) : Except String (ByteArray × Option Ix.Claim) :=
  if input.extract 0 9 == "IXSTARK6\x00".toUTF8 then .ok (input, none)
  else match Ixon.Proof.de input with
    | .ok p => .ok (p.proof, some p.claim)
    | .error e => .error s!"neither an IXSTARK6 envelope nor a stored Ixon.Proof ({e})"

/-- The envelope in `input`: the bytes themselves when they start with the `IXSTARK6\0` magic,
else the `proof` field of the stored `Ixon.Proof` they serialize. -/
def t2FrameEnvelope (input : ByteArray) : Except String ByteArray :=
  (t2FrameInput input).map Prod.fst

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
def t2FramePin (zk : Bool) (profile : String) : Option CertiFri.P3.Digest :=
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

/-- Pinned inner verifying key digest (3rd whitespace field) for `program` in `tools/formal-aiur.keys`. -/
def t2InnerVkPin (keys program : String) : Except String String := do
  let prefix_ := s!"{program} "
  match (keys.splitOn "\n").map (·.trimAscii.toString) |>.filter (·.startsWith prefix_) with
  | [line] =>
    match line.splitOn " " |>.filter (!·.isEmpty) with
    | _ :: _ :: vkHex :: _ => return vkHex.toLower
    | _ => throw s!"malformed keys-file line for {program}: {line}"
  | _ => throw s!"expected one keys-file line starting with '{prefix_}'"

def t2IsHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def t2ResolveInnerVk (keys spec : String) : Except String (String × String) := do
  if t2IsHex64 spec then return ("explicit digest", spec.toLower)
  else return (s!"pinned `{spec}`", ← t2InnerVkPin keys spec)

private def t2CheckClaimModeInnerKey (innerKeySpec? : Option String) : Except String Unit :=
  let pinnedHex := Ep1Claim.pinnedAggrCVkDigest.toHex
  match innerKeySpec? with
  | none =>
    .error "--allow-unpinned-inner-vk is not allowed in claim-binding mode (the verifier hardcodes aggregation-c)"
  | some spec =>
    if spec == "aggregation-c" || (t2IsHex64 spec && spec.toLower == pinnedHex) then
      .ok ()
    else
      .error s!"--inner-key '{spec}' is not allowed in claim-binding mode (expected aggregation-c or {pinnedHex})"

private def t2CheckClaimModeConfig (hops : Nat) (zk : Bool) (profile : String) :
    Except String Unit := do
  if zk then
    throw "claim-binding mode does not support ZK envelopes: the claim-binding tiling2 verifiers verify transparent stark proofs only"
  unless profile == "compact-lb5" || profile == "balanced-lb5" do
    throw s!"profile '{profile}' is not supported in claim-binding mode (expected compact-lb5 or balanced-lb5)"
  unless hops == 4 do
    throw s!"claim-binding mode supports 4-hop lean-tiling2-v1 bundles only, got {hops} hops"

private def t2ResolveClaimBytes (useWrappedClaim : Bool)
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

/-- The frame of `env` and `key`, or why they are refused. -/
def makeTiling2Frame (keys metaText : String) (hops : Nat) (zk : Bool) (profile : String)
    (env key : ByteArray)
    (innerKeySpec? : Option String := some "aggregation-c")
    (expectedClaimDigest? : Option String := none)
    (claimBytes? : Option ByteArray := none) : Except String (String × ByteArray) := do
  let isClaimMode := claimBytes?.isSome
  if isClaimMode then
    t2CheckClaimModeInnerKey innerKeySpec?
    t2CheckClaimModeConfig hops zk profile
  let mode := if zk then "stark-zk" else "stark"
  let some pin := t2FramePin zk profile
    | throw s!"{mode} {profile} has no pinned verifier"
  let shrinkerPin ← t2FrameShrinkerPin keys mode profile hops
  unless t2FrameHex (env.extract 38 70) == shrinkerPin do
    throw s!"header shrinker key digest {t2FrameHex (env.extract 38 70)} is not the keys-file \
      pin {shrinkerPin}"
  unless CertiFri.P3.Blake3.hash key == pin do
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
  | none =>
    return (s!"{mode} {profile} {hops} hops: inner key digest {innerVkHex}{innerLabel}, claim digest \
      {claimDigestHex}, {rows.size} claim row(s), proof {payload.size} bytes",
      t2FrameBytes key claims payload)
  | some claimBytes =>
    let stmt := Ep1Claim.ep1Statement claimBytes
    let digest := CertiFri.P3.Blake3.hash stmt
    -- `claimDigest` was already checked against `--expected-claim-digest` above when supplied.
    unless digest.toBytes == claimDigest do
      throw s!"BLAKE3 of Ep1Claim.ep1Statement(claim) ({digest.toHex}) does not match header \
        claim digest {claimDigestHex}"
    let expectedOuterClaims := OuterCompiled.ep1Tiling2OuterClaims claimBytes
    unless expectedOuterClaims == claims do
      throw "OuterCompiled.ep1Tiling2OuterClaims does not match the outer-meta.json terminal \
        claims (hop pins or terminal template mismatch with compiled-in 4-hop pins)"
    return (s!"{mode} {profile} {hops} hops (claim-binding): inner key digest \
      {innerVkHex}{innerLabel}, claim {claimBytes.size} bytes, claim digest {claimDigestHex}, \
      {rows.size} claim row(s), proof {payload.size} bytes",
      t2FrameBytes key claimBytes payload)

private structure T2CliOpts where
  innerKeySpec? : Option String := some "aggregation-c"
  allowUnpinned : Bool := false
  expectedClaim? : Option String := none
  useWrappedClaim : Bool := false
  claimFile? : Option String := none
  positional : List String := []

private def parseT2CliArgs : List String → T2CliOpts → Except String T2CliOpts
  | [], opts => .ok { opts with positional := opts.positional.reverse }
  | "--allow-unpinned-inner-vk" :: rest, opts =>
    parseT2CliArgs rest { opts with innerKeySpec? := none, allowUnpinned := true }
  | "--inner-key" :: v :: rest, opts =>
    parseT2CliArgs rest { opts with innerKeySpec? := some v }
  | "--expected-claim-digest" :: v :: rest, opts =>
    parseT2CliArgs rest { opts with expectedClaim? := some v }
  | "--claim" :: rest, opts =>
    parseT2CliArgs rest { opts with useWrappedClaim := true }
  | "--claim-file" :: v :: rest, opts =>
    if opts.claimFile?.isSome then .error "duplicate --claim-file flag"
    else parseT2CliArgs rest { opts with claimFile? := some v }
  | ["--claim-file"], _ => .error "--claim-file requires a path argument"
  | a :: rest, opts =>
    if a.startsWith "--" then .error s!"unknown flag {a}"
    else parseT2CliArgs rest { opts with positional := a :: opts.positional }

private def t2UsageLine : String :=
  "usage: lake env lean --run Scripts/Ep1/MakeEp1Tiling2Frame.lean [--claim] [--claim-file PATH] [--inner-key NAME|HEX] [--expected-claim-digest HEX] [--allow-unpinned-inner-vk] ENVELOPE FRAME [DIR [KEYS]]"

def main (args : List String) : IO UInt32 := do
  let opts ← match parseT2CliArgs args {} with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"MakeEp1Tiling2Frame: {e}"
      IO.eprintln t2UsageLine
      return 2
  let (envPath, outPath, dir, keysPath) ← match opts.positional with
    | [e, o] => pure (e, o, "tools/ep1-tiling2", "tools/formal-aiur.keys")
    | [e, o, d] => pure (e, o, d, "tools/formal-aiur.keys")
    | [e, o, d, f] => pure (e, o, d, f)
    | _ =>
      IO.eprintln t2UsageLine
      return 2
  let isClaimMode := opts.useWrappedClaim || opts.claimFile?.isSome
  if isClaimMode then
    if opts.allowUnpinned then
      IO.eprintln "MakeEp1Tiling2Frame: --allow-unpinned-inner-vk is not allowed in claim-binding mode (the verifier hardcodes aggregation-c)"
      return 1
    match t2CheckClaimModeInnerKey opts.innerKeySpec? with
    | .ok () => pure ()
    | .error e =>
      IO.eprintln s!"MakeEp1Tiling2Frame: {e}"
      return 1
  let dirPath := System.FilePath.mk dir
  let input ← IO.FS.readBinFile envPath
  let keys ← IO.FS.readFile keysPath
  let manifestText ← IO.FS.readFile (dirPath / "manifest.json")
  let metaText ← IO.FS.readFile (dirPath / "outer-meta.json")
  let claimFileBytes? ← match opts.claimFile? with
    | some p => some <$> IO.FS.readBinFile p
    | none => pure none
  let prepared : Except String (ByteArray × Option ByteArray × Nat × Bool × String) := do
    let (env, wrappedClaim?) ← t2FrameInput input
    let wrappedClaimBytes? := if opts.useWrappedClaim then wrappedClaim?.map Ix.Claim.ser else none
    let claimBytes? ← t2ResolveClaimBytes opts.useWrappedClaim claimFileBytes? wrappedClaimBytes?
    let j ← (Lean.Json.parse manifestText).mapError fun e => s!"manifest.json: invalid JSON: {e}"
    let hops ← (j.getObjValAs? Nat "hops").mapError fun e => s!"manifest.json: hops: {e}"
    let (zk, profile) ← t2FrameConfig hops env
    if claimBytes?.isSome then
      t2CheckClaimModeConfig hops zk profile
    return (env, claimBytes?, hops, zk, profile)
  match prepared with
  | .error e =>
    IO.eprintln s!"MakeEp1Tiling2Frame: {e}"
    return 1
  | .ok (env, claimBytes?, hops, zk, profile) =>
    let mode := if zk then "stark-zk" else "stark"
    let key ← IO.FS.readBinFile (dirPath / s!"outer-{mode}-{profile}.vk")
    match makeTiling2Frame keys metaText hops zk profile env key
        opts.innerKeySpec? opts.expectedClaim? claimBytes? with
    | .error e =>
      IO.eprintln s!"MakeEp1Tiling2Frame: {e}"
      return 1
    | .ok (summary, frame) =>
      if isClaimMode then
        IO.eprintln "note: claim-binding mode binds the serialized claim bytes, pinned aggregation-c inner key, and 4-hop pins inside the frame; apply ClaimPolicy independently to those claim bytes"
      else
        if opts.innerKeySpec?.isNone then
          IO.eprintln "warning: --allow-unpinned-inner-vk disabled inner verifying-key binding; do not trust ELF output as an Ix claim without checking the inner key digest"
        if opts.expectedClaim?.isNone then
          IO.eprintln "warning: no --expected-claim-digest supplied; compare the printed claim digest against BLAKE3(MultiStark.serializeClaims #[Aiur.buildClaim aggrEntry (Aggr.pubInput allowed (Ix.Claim.ser claim)) #[]]) and apply ClaimPolicy independently"
      IO.FS.writeBinFile outPath frame
      IO.println s!"{summary}; wrote {frame.size} bytes to {outPath}"
      return 0
