import Ix.Cert.ProgramBridge.OuterKey
import Ix.Cert.MultiStark.OuterCompiledPinned

/-! # Pins of the key-pinning EP1 verifiers (`Scripts/CheckEp1PinnedKeys.lean`, `lake exe ep1-pinned-keys`)

`Ix.Cert.MultiStark.OuterCompiledPinned` hard-codes, for the `"balanced"` and `"compact"` 1-hop
`compiled-trace-v1` transparent outer keys, the plain BLAKE3 digest of the key bytes
(`pinnedBalancedVkDigest`, `pinnedCompactVkDigest`); the compiled EP1 verifiers reject every frame
whose key hashes elsewhere. `tools/formal-aiur.keys` pins a different digest of the same keys, the
`shrinker_vk_digest` (`Ix.Cert.ProgramBridge.outerShrinkerVkDigest k 0`). This check ties the two:

For each of the two profiles it derives the outer key of the recursive verifier the way
`root-checks shrinker-pins` does (`recursionSpec`, `buildExportedOf`, `outerKeyOfCertOf` at entry
`0`; `outerKeyOfCertOf` fails closed unless the key commits to the root of its fixed traces), and
requires:
1. `outerShrinkerVkDigest key 0`, and the same digest recomputed from `decodeKey (encodeKey key)`
   (what `ix verify` computes from the key bytes), equal the `shrinker stark <profile> 1
   compiled-trace-v1` line of the keys file;
2. `Cryptix.CertiFRI.P3.Blake3.hash (encodeKey key)` and the verifier's own `blake3KeyDigest32` equal the
   Lean pin;
3. the key phase of the pinned verifier accepts the key bytes (`readKeyRaw32`, the profile's
   `KeyParams`, `keyCheck32`, `keyToSystem32`);
4. `OuterCompact.outerKeyCheck false profile vkBytes fixed = true`, where `fixed` is the outer
   system's fixed traces (`FixedTables.fixedTrace` of `outerTables`) in the byte layout of
   `stark_shrinker::fixed_trace_bytes`, which must read back (`fixedTraceOfBytes`) to the same
   traces. This is the hypothesis `outerKeyCheck` of
   `verifyEp1{Balanced,Compact}Pinned_sound_bits_124_ep1`, evaluated on the pinned key.

A rotation of the 1-hop keys therefore fails here until the Lean pins (and with them the Route D
pins of `Scripts/VerifyEp1Elf.lean`, `--derive-pins`) are re-derived. On a mismatch the derived
digest is printed together with its `Digest` literal.

```
lake build ep1-pinned-keys
.lake/build/bin/ep1-pinned-keys [--keys tools/formal-aiur.keys] [--out DIR] [--profile balanced|compact]...
```

`--out DIR` writes `stark-<profile>.key.bin` and `stark-<profile>.fixed.bin`. Exit status `0` when
every check holds, `1` when one fails, `2` on a usage error. -/

set_option autoImplicit false
-- Keep the key derivation out of module initialization.
set_option compiler.extract_closed false

namespace Scripts.CheckEp1PinnedKeys

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.ProgramBridge
open Ix.Cert.MultiStark.OuterCompiled

/-- Lower-case hexadecimal of a byte string. -/
def ep1Hex (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

/-- The 64 hexadecimal digits of a digest, in byte order. -/
def ep1HexDigest (d : Digest) : String := ep1Hex ⟨(encDigest d).toArray⟩

/-- A word as `0x` and eight hexadecimal digits. -/
def ep1HexWord (w : UInt32) : String :=
  let s := String.ofList (Nat.toDigits 16 w.toNat)
  "0x" ++ String.ofList (List.replicate (8 - s.length) '0') ++ s

/-- The `Digest` literal of a digest, as `OuterCompiledPinned` writes the pins. -/
def ep1DigestLiteral (d : Digest) : String :=
  s!"⟨{ep1HexWord d.w0}, {ep1HexWord d.w1}, {ep1HexWord d.w2}, {ep1HexWord d.w3},\n   " ++
    s!"{ep1HexWord d.w4}, {ep1HexWord d.w5}, {ep1HexWord d.w6}, {ep1HexWord d.w7}⟩"

/-- Append `n` as a little-endian `u32`. -/
def ep1PushU32 (b : ByteArray) (n : Nat) : ByteArray :=
  (((b.push (UInt8.ofNat n)).push (UInt8.ofNat (n >>> 8))).push (UInt8.ofNat (n >>> 16))).push
    (UInt8.ofNat (n >>> 24))

/-- Append a word as a little-endian `u64`. -/
def ep1PushU64 (b : ByteArray) (x : UInt64) : ByteArray :=
  (List.range 8).foldl (fun b i => b.push (x >>> (8 * i).toUInt64).toUInt8) b

/-- **Fixed traces as bytes** (`stark_shrinker::fixed_trace_bytes`): the circuit count, then per
circuit its row count, its width (both `0` without a fixed trace) and its rows of canonical values
(`u32` counts, `u64` values, little-endian). `OuterCompact.fixedTraceOfBytes` reads this layout. -/
def ep1FixedTraceBytes (T : FixedKeygen.FixedTrace Goldilocks) : ByteArray := Id.run do
  let mut out := ep1PushU32 ByteArray.empty T.size
  for t in T do
    let width := (t[0]?.map (·.size)).getD 0
    out := ep1PushU32 (ep1PushU32 out t.size) width
    for row in t do
      for v in row do
        out := ep1PushU64 out v.val
  return out

/-- The key phase of the pinned compiled verifier (`verifyCompactWithParams32Strict` before it
reads the claims and the proof). -/
def ep1KeyPhaseOk (want : KeyParams) (vk : ByteArray) : Bool :=
  match readKeyRaw32 vk with
  | none => false
  | some key => keyParamsBeq key.params want && keyCheck32 key && (keyToSystem32 key).isSome

/-- A pinned profile: the outer profile, its Lean pin and the key parameters the pinned verifier
admits. -/
structure PinTarget where
  profile : OuterProfile
  pinName : String
  pin : Digest
  params : KeyParams

/-- The two pinned verifiers. -/
def pinTargets : List PinTarget := [
  ⟨.balanced, "pinnedBalancedVkDigest", pinnedBalancedVkDigest, balancedKeyParams⟩,
  ⟨.compact, "pinnedCompactVkDigest", pinnedCompactVkDigest, compactKeyParams⟩]

/-- The `shrinker stark <profile> 1 compiled-trace-v1` digest of the keys file. -/
def ep1KeysFilePin (text profile : String) : Option String :=
  (text.splitOn "\n").findSome? fun raw =>
    match raw.trimAscii.toString.splitOn " " with
    | ["shrinker", "stark", p, "1", "compiled-trace-v1", digest] =>
      if p == profile then some digest else none
    | _ => none

structure CheckOptions where
  keys : String := "tools/formal-aiur.keys"
  out? : Option String := none
  profiles : List String := []

def parseCheckOptions : List String → CheckOptions → Except String CheckOptions
  | [], o => .ok o
  | "--keys" :: f :: rest, o => parseCheckOptions rest { o with keys := f }
  | "--out" :: d :: rest, o => parseCheckOptions rest { o with out? := some d }
  | "--profile" :: p :: rest, o =>
    if p == "balanced" || p == "compact" then parseCheckOptions rest { o with profiles := o.profiles ++ [p] }
    else .error s!"unknown profile `{p}` (expected balanced or compact)"
  | a :: _, _ => .error s!"unexpected argument `{a}`"

def checkUsage : String :=
  "usage: ep1-pinned-keys [--keys FILE] [--out DIR] [--profile balanced|compact]..."

/-- Run `act`, report its time, and flush. -/
def timedStage {α : Type} (name : String) (act : Unit → α) : IO α := do
  let t ← IO.monoMsNow
  let v ← IO.lazyPure act
  IO.println s!"  {name}: {(← IO.monoMsNow) - t} ms"
  (← IO.getStdout).flush
  return v

/-- Check one pinned profile. Returns `true` when every check holds. -/
def checkPinTarget (keysText : String) (out? : Option String)
    (cert : Σ id : String → Except String Nat, CompiledCertOf recursionSpec.source recursionSpec.entry id)
    (ex : Aiur.Execution.Export Ix.Cert.MultiStark.Fp) (tg : PinTarget) : IO Bool := do
  let name := tg.profile.name
  let fri := tg.profile.fri
  IO.println s!"stark {name} 1 compiled-trace-v1:"
  let keyE ← timedStage "outerKeyOfCertOf" fun _ =>
    outerKeyOfCertOf fri cert.2 ex recursionSpec.entryIndex
  if let .error e := keyE then
    IO.println s!"FAILED stark {name}: outerKeyOfCertOf: {e}"
    return false
  let .ok key := keyE | return false
  let vk := encodeKey key
  let entry := recursionSpec.entryIndex
  -- 1. The keys file.
  let shrinker := ep1HexDigest (outerShrinkerVkDigest key entry)
  let shrinkerOfBytes := (Cryptix.CertiFRI.P3.Wire.decodeKey vk).map fun k => ep1HexDigest (outerShrinkerVkDigest k entry)
  let filePin := ep1KeysFilePin keysText name
  let keysOk := filePin == some shrinker && shrinkerOfBytes == some shrinker
  IO.println s!"  shrinker_vk_digest derived {shrinker}, from the key bytes {shrinkerOfBytes.getD "(undecodable)"}, \
    keys file {filePin.getD "(no line)"}: {if keysOk then "match" else "MISMATCH"}"
  -- 2. The Lean pin.
  let digest := Cryptix.CertiFRI.P3.Blake3.hash vk
  let pinOk := digest == tg.pin && digestBeq (blake3KeyDigest32 vk) tg.pin
  IO.println s!"  key bytes {vk.size}, blake3 {ep1HexDigest digest}; {tg.pinName} {ep1HexDigest tg.pin}: \
    {if pinOk then "match" else "MISMATCH"}"
  unless pinOk do
    IO.println s!"  re-pin: def {tg.pinName} : Digest :=\n  {ep1DigestLiteral digest}"
  -- 3. The key phase of the pinned verifier.
  let phaseOk := ep1KeyPhaseOk tg.params vk
  IO.println s!"  pinned verifier key phase (params, keyCheck32, keyToSystem32): {phaseOk}"
  -- 4. `outerKeyCheck` on the key bytes and the outer system's fixed traces.
  let some sys := key.toSystem
    | IO.println s!"FAILED stark {name}: the key has no system"
      return false
  let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys (outerTables fri (certBytecodeOf cert.2 ex))
  let fixed := ep1FixedTraceBytes T
  let readBack ← timedStage "fixedTraceOfBytes" fun _ =>
    Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed == some T
  IO.println s!"  fixed traces {T.size} circuits, {fixed.size} bytes, blake3 \
    {ep1HexDigest (Cryptix.CertiFRI.P3.Blake3.hash fixed)}; read back: {readBack}"
  let keyCheck ← timedStage "outerKeyCheck" fun _ =>
    Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false name vk fixed
  IO.println s!"  outerKeyCheck false \"{name}\" vkBytes fixed = {keyCheck}"
  if let some dir := out? then
    IO.FS.createDirAll dir
    IO.FS.writeBinFile (System.FilePath.mk dir / s!"stark-{name}.key.bin") vk
    IO.FS.writeBinFile (System.FilePath.mk dir / s!"stark-{name}.fixed.bin") fixed
    IO.println s!"  wrote {dir}/stark-{name}.key.bin and .fixed.bin"
  let ok := keysOk && pinOk && phaseOk && readBack && keyCheck
  unless ok do
    IO.println s!"FAILED stark {name}: keys file {keysOk}, Lean pin {pinOk}, key phase {phaseOk}, \
      fixed traces {readBack}, outerKeyCheck {keyCheck}"
  return ok

def run (args : List String) : IO UInt32 := do
  let optsE := parseCheckOptions args {}
  if let .error e := optsE then
    IO.eprintln e
    IO.eprintln checkUsage
    return 2
  let .ok opts := optsE | return 2
  let keysText ← IO.FS.readFile opts.keys
  let selected := if opts.profiles.isEmpty then pinTargets
    else pinTargets.filter fun t => opts.profiles.contains t.profile.name
  let s := recursionSpec
  let t0 ← IO.monoMsNow
  let cert ← IO.ofExcept (← IO.lazyPure fun _ =>
    buildExportedOf s.source s.entry MultiStark.functionGroups)
  let ex ← IO.ofExcept (← IO.lazyPure fun _ => s.source.exportExecution [s.entry])
  IO.println s!"recursive verifier certificate and execution export: {(← IO.monoMsNow) - t0} ms"
  let mut ok := true
  for tg in selected do
    let r ← checkPinTarget keysText opts.out? cert ex tg
    unless r do ok := false
  if ok then
    IO.println "ep1-pinned-keys: the Lean pins are BLAKE3 of the keys tools/formal-aiur.keys pins, \
      and outerKeyCheck holds on them."
    return 0
  IO.println "ep1-pinned-keys: FAILED. Re-pin Ix/Cert/MultiStark/OuterCompiledPinned.lean, then \
    re-derive the Route D pins and ELF digests (Scripts/VerifyEp1Elf.lean)."
  return 1

end Scripts.CheckEp1PinnedKeys

def main (args : List String) : IO UInt32 := Scripts.CheckEp1PinnedKeys.run args
