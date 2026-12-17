import Ix.Claim
import Ix.Cert.MultiStark.OuterCompiledPinned

/-! # A frame for a key-pinning EP1 verifier ELF from a 1-hop envelope (`Scripts/Ep1/MakeEp1Frame.lean`)

```
lake env lean --run Scripts/Ep1/MakeEp1Frame.lean ENVELOPE KEY FRAME [KEYS]
```

`ENVELOPE` is a transparent 1-hop `compiled-trace-v1` `IXSTARK6\0` v3 envelope
(`ix compress --stark --1hop [--balanced]`), either the envelope bytes themselves or the store
object `ix compress` writes and names by its address (`Ixon.Proof.ser`, at
`~/.ix/store/<hex 0..2>/<hex 2..4>/<hex 4..6>/<hex 6..>`, whose `proof` field is the envelope), and
`KEY` the outer key bytes of its profile
(`lake exe ep1-pinned-keys --out DIR` writes `DIR/stark-<profile>.key.bin`). Writes
`FRAME = encodeEp1Frame KEY claims payload`, the standard input of the pinned verifier ELF
(`Scripts/VerifyEp1Elf.lean`; run it with `Scripts/Ep1/Accept.lean`):
- `payload` is the envelope's proof bytes after the 143-byte header, whose length field it must
  match (the check of `Ix.Cli.StarkShrinker.checkPayload`);
- `claims` is the one 18-word claim of the recursive verifier's entry `0` over the header's inner
  key digest and claim digest, `[1, 0] ++ digestWords innerVk ++ digestWords claimDigest`
  (`OuterCompact.outerClaimOkWideWithEntry 0`).

The header offsets are those of `Ix.Cli.StarkShrinker` (`aiurEnvelopeHops`, `…Lowering`,
`…IsZk`, `…Profile`, `pinnedWideEntry`), read here directly so that the script imports the
verifier and nothing of the CLI. Refuses an envelope in another configuration, a header whose
shrinker key digest is not the `KEYS` pin (default `tools/formal-aiur.keys`), and a key whose
BLAKE3 is not the Lean pin of the profile. The ELF checks the proof against these claims only.
Comparing the two header digests with the statement you mean is the caller's job (`ix verify`
derives them from the aggregate root); this tool does not do it. Exit status `0` when the frame
is written, `1` when the inputs are refused, `2` on a usage error. -/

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

/-- The envelope in `input`: the bytes themselves when they start with the `IXSTARK6\0` magic,
else the `proof` field of the stored `Ixon.Proof` they serialize. -/
def frameEnvelope (input : ByteArray) : Except String ByteArray :=
  if input.extract 0 9 == "IXSTARK6\x00".toUTF8 then .ok input
  else match Ixon.Proof.de input with
    | .ok p => .ok p.proof
    | .error e => .error s!"neither an IXSTARK6 envelope nor a stored Ixon.Proof ({e})"

/-- The frame of `input` and `key`, or why they are refused. -/
def makeFrame (keys : String) (input key : ByteArray) : Except String (String × ByteArray) := do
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
  unless CertiFri.P3.Blake3.hash key == pin do
    throw s!"BLAKE3 of the key is not the Lean pin of {profile} (wrong key file?)"
  unless env.size == frameHeaderSize + frameLe env 135 8 do
    throw "the header's payload length differs from the envelope size"
  let payload := env.extract frameHeaderSize env.size
  let innerVk := env.extract 70 102
  let claimDigest := env.extract 102 134
  let claims := OuterCompact.serializeSingleClaimWords
    ([1, 0] ++ OuterCompact.digestWords innerVk ++ OuterCompact.digestWords claimDigest)
  unless OuterCompact.outerClaimOkWideWithEntry 0 claims innerVk claimDigest do
    throw "internal: the claims do not have the recursive verifier's shape"
  return (s!"{profile}: inner key digest {frameHex innerVk}, claim digest {frameHex claimDigest}, \
    proof {payload.size} bytes", frameBytes key claims payload)

def main (args : List String) : IO UInt32 := do
  let (envPath, keyPath, outPath, keysPath) ← match args with
    | [e, k, o] => pure (e, k, o, "tools/formal-aiur.keys")
    | [e, k, o, f] => pure (e, k, o, f)
    | _ =>
      IO.eprintln "usage: lake env lean --run Scripts/Ep1/MakeEp1Frame.lean ENVELOPE KEY FRAME [KEYS]"
      return 2
  let env ← IO.FS.readBinFile envPath
  let key ← IO.FS.readBinFile keyPath
  let keys ← IO.FS.readFile keysPath
  match makeFrame keys env key with
  | .error e =>
    IO.eprintln s!"MakeEp1Frame: {e}"
    return 1
  | .ok (summary, frame) =>
    IO.FS.writeBinFile outPath frame
    IO.println s!"{summary}; wrote {frame.size} bytes to {outPath}"
    return 0
