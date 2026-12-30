import Lean.Data.Json
import FormalAiurKeys
import FormalTiling2Keys
import Ix.Cli.FormalKeys
import Ix.Cert.ProgramBridge.ShrinkerVk
import Ix.Cert.MultiStark.Ep1Claim
import Ix.Cert.MultiStark.OuterClaimTiling2Pinned

/-! # Runtime Endpoint 1 Claim Pin Gate (`Scripts/CheckEp1ClaimPins.lean`)

Verifies at runtime that the compiled-in claim-binding Endpoint 1 constants in
`Ix.Cert.MultiStark.Ep1Claim` and `Ix.Cert.MultiStark.OuterClaimTiling2Pinned` (together with the
terminal outer VK digests `pinnedTiling2{Compact,Balanced}VkDigest` from
`Ix.Cert.MultiStark.OuterTiling2CompiledPinned`, reused by `OuterClaimTiling2Pinned`) agree with
the committed key and metadata files:
1. `tools/formal-aiur.keys`: parses via `Ix.Cli.FormalKeys.parse` and verifies `ixvm-c` and
   `aggregation-c` verifying-key digests and entry indices (`0`) match
   `Ep1Claim.pinned{IxvmC,AggrC}VkDigest` and `Ep1Claim.pinned{IxvmC,AggrC}Entry`, and that the
   resulting `Aggr.allowedOfDigests` blob matches `Ep1Claim.ep1Allowed` and
   `Ep1Claim.ep1Allowed32`;
2. Embedded `Ix.Cli.FormalKeys.pinnedCompiledFixedAllowedBlob?`: equals `some Ep1Claim.ep1Allowed`
   and `some Ep1Claim.ep1Allowed32`;
3. `tools/ep1-tiling2/outer-meta.json`: verifies `entrypoint` (`"FixedHop::verify_root"`), all
   three `hop_pins` (`vk_digest`, `entry_call_channel`, `entry_fn_index`, and
   `tiling2_claim_shape` / `shard_width` / `request_template`), and the terminal claim template
   (`shard_width`, `request_template`) against `ep1Tiling2Hop{1,2,3}VkDigest`,
   `ep1Tiling2HopPins`, and `ep1Tiling2TerminalSpec`;
4. `tools/ep1-tiling2/manifest.json`: verifies `hops`, `meta_file`, `meta_blake3` (plain BLAKE3
   of the raw `outer-meta.json` bytes), and `entries.stark-{compact,balanced}-lb5.vk_blake3`
   against `pinnedTiling2{Compact,Balanced}VkDigest`;
5. Outer-claim round-trips: verifies `ep1Tiling2OuterClaims32` against
   `OuterCompact.outerClaimOkTiling2Checked` (and `ep1OuterClaims32` against
   `OuterCompact.outerClaimOkWideWithEntry 0`) on empty (`#[]`) and nonempty sample claims, plus
   distinctness and mismatched-statement rejection.

`tools/ep1-tiling2/outer-meta.json` is not embedded in `FormalTiling2Keys.lean`, so this script is
the gate tying `ep1Tiling2HopPins` and `ep1Tiling2TerminalSpec` to the committed JSON file.

```
lake env lean --run Scripts/CheckEp1ClaimPins.lean \
  [--keys tools/formal-aiur.keys] \
  [--meta tools/ep1-tiling2/outer-meta.json] \
  [--manifest tools/ep1-tiling2/manifest.json] \
  [--self-test]
```

`--self-test` executes in-memory positive and negative-control checks without reading `--keys`,
`--meta`, or `--manifest` from disk. Exit status `0` when all checks pass, `1` on a mismatch or
malformed pin/metadata content, and `2` on a usage error or missing/unreadable input file. -/

set_option autoImplicit false

namespace Scripts.CheckEp1ClaimPins

open Cryptix.CertiFRI.P3
open Ix.Cli
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled

/-! ## Hex & Formatting Helpers -/

def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.all isLowerHexChar

def bytesToHex (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

def hexWord (w : UInt32) : String :=
  let s := String.ofList (Nat.toDigits 16 w.toNat)
  "0x" ++ String.ofList (List.replicate (8 - s.length) '0') ++ s

def digestLiteral (d : Digest) : String :=
  s!"⟨{hexWord d.w0}, {hexWord d.w1}, {hexWord d.w2}, {hexWord d.w3},\n   " ++
    s!"{hexWord d.w4}, {hexWord d.w5}, {hexWord d.w6}, {hexWord d.w7}⟩"

def expectedEntrypoint : String := "FixedHop::verify_root"

def expectedMetaFile : String := "outer-meta.json"

def expectedHopDigests : List Digest :=
  [OuterCompiled.ep1Tiling2Hop1VkDigest,
   OuterCompiled.ep1Tiling2Hop2VkDigest,
   OuterCompiled.ep1Tiling2Hop3VkDigest]

def expectedHops : Nat := OuterCompiled.ep1Tiling2HopPins.length + 1

/-! ## Formal Keys & Identity Blob Checks -/

private def checkProgramPin (label program pinName b2mPinName entryName : String)
    (pins : Array FormalKeys.Pin) (expectedDigest : Digest)
    (expectedB2m16 : Cryptix.CertiBlake2b.Digest64) (expectedEntry : Nat) :
    Except String (_root_.Address × Nat) := do
  let some pin := pins.find? (·.program == program)
    | throw s!"{label}: missing `{program}` pin"
  let expectedHex := expectedDigest.toHex
  unless pin.key == expectedHex do
    let repin := match Digest.ofHex? pin.key with
      | some d => s!"\n  re-pin: def {pinName} : Digest :=\n  {digestLiteral d}"
      | none => ""
    throw s!"{label}: `{program}` vk digest mismatch: file has {pin.key}, \
      {pinName} has {expectedHex}{repin}"
  unless Digest.ofHex? pin.key == some expectedDigest do
    throw s!"{label}: `{program}` vk digest {pin.key} does not decode to {pinName}"
  let some b2mHex := pin.keyB2m16
    | throw s!"{label}: `{program}` pin is missing a `vk-b2m16` digest"
  let expectedB2mHex := expectedB2m16.toHex
  unless b2mHex == expectedB2mHex do
    throw s!"{label}: `{program}` vk-b2m16 digest mismatch: file has {b2mHex}, \
      {b2mPinName} has {expectedB2mHex}"
  let some entry := pin.entry
    | throw s!"{label}: `{program}` pin is missing an entry index"
  unless entry == 0 && entry == expectedEntry do
    throw s!"{label}: `{program}` entry index mismatch: file has {entry}, \
      expected 0 ({entryName} = {expectedEntry})"
  let some addr := _root_.Address.fromString b2mHex
    | throw s!"{label}: `{program}` vk-b2m16 digest `{b2mHex}` is not a valid 64-byte Address"
  return (addr, entry)

/-- Validate `ixvm-c`, `aggregation-c`, `vk-b2m16` pins, entry indices `0`, and the 144-byte
`Aggr.allowedOfDigests` blob in `text` against `Ep1Claim`. -/
def checkKeysText (label text : String) : Except String Unit := do
  let pins ← (FormalKeys.parse text).mapError fun e =>
    s!"{label}: failed to parse keys file: {e}"
  let (ixvmAddr, ixvmEntry) ← checkProgramPin label FormalKeys.compiledIxvmProgram
    "pinnedIxvmCVkDigest" "pinnedIxvmCVkB2m16" "pinnedIxvmCEntry" pins
    Ep1Claim.pinnedIxvmCVkDigest Ep1Claim.pinnedIxvmCVkB2m16 Ep1Claim.pinnedIxvmCEntry
  let (aggrAddr, aggrEntry) ← checkProgramPin label FormalKeys.compiledAggrProgram
    "pinnedAggrCVkDigest" "pinnedAggrCVkB2m16" "pinnedAggrCEntry" pins
    Ep1Claim.pinnedAggrCVkDigest Ep1Claim.pinnedAggrCVkB2m16 Ep1Claim.pinnedAggrCEntry
  let allowed := _root_.Aggr.allowedOfDigests ixvmAddr.hash ixvmEntry aggrAddr.hash aggrEntry
  unless allowed.size == 144 do
    throw s!"{label}: allowed blob has size {allowed.size}, expected 144"
  unless allowed == Ep1Claim.ep1Allowed do
    throw s!"{label}: allowed blob mismatch against Ep1Claim.ep1Allowed: \
      file gives {bytesToHex allowed}, Ep1Claim.ep1Allowed is {bytesToHex Ep1Claim.ep1Allowed}"
  unless allowed == Ep1Claim.ep1Allowed32 do
    throw s!"{label}: allowed blob mismatch against Ep1Claim.ep1Allowed32: \
      file gives {bytesToHex allowed}, Ep1Claim.ep1Allowed32 is {bytesToHex Ep1Claim.ep1Allowed32}"
  unless Ep1Claim.ep1Allowed == Ep1Claim.ep1Allowed32 do
    throw "Ep1Claim.ep1Allowed differs from Ep1Claim.ep1Allowed32"

/-- Validate the embedded `Ix.Cli.FormalKeys.pinnedCompiledFixedAllowedBlob?` against
`Ep1Claim.ep1Allowed` and `Ep1Claim.ep1Allowed32`. -/
def checkEmbeddedAllowed : IO (Except String Unit) := do
  try
    match ← FormalKeys.pinnedCompiledFixedAllowedBlob? with
    | none =>
      return .error "FormalKeys.pinnedCompiledFixedAllowedBlob? returned none"
    | some blob =>
      if blob != Ep1Claim.ep1Allowed then
        return .error s!"FormalKeys.pinnedCompiledFixedAllowedBlob? mismatch against \
          Ep1Claim.ep1Allowed: embedded={bytesToHex blob}, \
          ep1Allowed={bytesToHex Ep1Claim.ep1Allowed}"
      else if blob != Ep1Claim.ep1Allowed32 then
        return .error s!"FormalKeys.pinnedCompiledFixedAllowedBlob? mismatch against \
          Ep1Claim.ep1Allowed32: embedded={bytesToHex blob}, \
          ep1Allowed32={bytesToHex Ep1Claim.ep1Allowed32}"
      else
        return .ok ()
  catch e =>
    return .error s!"FormalKeys.pinnedCompiledFixedAllowedBlob? failed: {e}"

/-! ## `outer-meta.json` Parsing & Checks -/

structure ParsedHopPin where
  vkDigestHex : String
  vkDigest : Digest
  pin : OuterCompact.OuterHopPin

structure ParsedMeta where
  entrypoint : String
  spec : OuterCompact.Tiling2ClaimSpec
  hopPins : List ParsedHopPin

def parseRequestTemplate (label : String) (j : Lean.Json) :
    Except String (Array (Array Nat)) := do
  let rows ← j.getArr?.mapError fun e => s!"{label}: {e}"
  rows.mapM fun row => do
    let words ← row.getArr?.mapError fun e => s!"{label}: {e}"
    words.mapM fun w => w.getNat?.mapError fun e => s!"{label}: {e}"

def parseClaimSpec (label : String) (j : Lean.Json) :
    Except String OuterCompact.Tiling2ClaimSpec := do
  let _ ← j.getObj?.mapError fun e => s!"{label}: expected object: {e}"
  let shardWidth ← (j.getObjValAs? Nat "shard_width").mapError fun e =>
    s!"{label}.shard_width: {e}"
  let tmplJ ← (j.getObjVal? "request_template").mapError fun e =>
    s!"{label}.request_template: {e}"
  let requestTemplate ← parseRequestTemplate s!"{label}.request_template" tmplJ
  return { shardWidth, requestTemplate }

def parseHopPin (label : String) (idx : Nat) (j : Lean.Json) : Except String ParsedHopPin := do
  let prefix_ := s!"{label}: hop_pins[{idx}]"
  let _ ← j.getObj?.mapError fun e => s!"{prefix_}: expected object: {e}"
  let hex ← (j.getObjValAs? String "vk_digest").mapError fun e =>
    s!"{prefix_}.vk_digest: {e}"
  unless isLowerHex64 hex do
    throw s!"{prefix_}.vk_digest: expected 64 lowercase hexadecimal digits, got `{hex}`"
  let some vkDigest := Digest.ofHex? hex
    | throw s!"{prefix_}.vk_digest: failed to decode hexadecimal digest `{hex}`"
  let entryCallChannel ← (j.getObjValAs? Nat "entry_call_channel").mapError fun e =>
    s!"{prefix_}.entry_call_channel: {e}"
  let entryFnIndex ← (j.getObjValAs? Nat "entry_fn_index").mapError fun e =>
    s!"{prefix_}.entry_fn_index: {e}"
  let shapeJ ← (j.getObjVal? "tiling2_claim_shape").mapError fun e =>
    s!"{prefix_}.tiling2_claim_shape: {e}"
  let tiling2Spec? ← match shapeJ with
    | Lean.Json.null => pure none
    | shape => some <$> parseClaimSpec s!"{prefix_}.tiling2_claim_shape" shape
  return {
    vkDigestHex := hex
    vkDigest
    pin := {
      vkDigest := Ep1Claim.digestBytes vkDigest
      entryCallChannel
      entryFnIndex
      tiling2Spec?
    }
  }

def parseMetaText (label text : String) : Except String ParsedMeta := do
  let j ← (Lean.Json.parse text).mapError fun e => s!"{label}: invalid JSON: {e}"
  let _ ← j.getObj?.mapError fun e => s!"{label}: expected JSON object: {e}"
  let entrypoint ← (j.getObjValAs? String "entrypoint").mapError fun e =>
    s!"{label}: entrypoint: {e}"
  let spec ← parseClaimSpec label j
  let pinsJ ← (j.getObjVal? "hop_pins").mapError fun e => s!"{label}: hop_pins: {e}"
  let pinsArr ← pinsJ.getArr?.mapError fun e => s!"{label}: hop_pins: {e}"
  let hopPins ← (List.range pinsArr.size).mapM fun i =>
    parseHopPin label i pinsArr[i]!
  return { entrypoint, spec, hopPins }

def checkClaimSpec (label : String)
    (actual expected : OuterCompact.Tiling2ClaimSpec) : Except String Unit := do
  unless actual.shardWidth == expected.shardWidth do
    throw s!"{label}: shard_width mismatch: file has {actual.shardWidth}, \
      expected {expected.shardWidth}"
  unless actual.requestTemplate == expected.requestTemplate do
    throw s!"{label}: request_template mismatch: file has {repr actual.requestTemplate}, \
      expected {repr expected.requestTemplate}"
  unless actual == expected do
    throw s!"{label}: Tiling2ClaimSpec mismatch"

private def checkHopPinAt (label : String) (idx : Nat) (actual : ParsedHopPin)
    (expectedDigest : Digest) (expectedPin : OuterCompact.OuterHopPin) : Except String Unit := do
  let prefix_ := s!"{label}: hop_pins[{idx}]"
  let expectedHex := expectedDigest.toHex
  unless actual.vkDigestHex == expectedHex do
    throw s!"{prefix_}.vk_digest mismatch: file has {actual.vkDigestHex}, \
      expected {expectedHex}\n  re-pin: def ep1Tiling2Hop{idx + 1}VkDigest : Digest :=\n  \
      {digestLiteral actual.vkDigest}"
  unless actual.vkDigest == expectedDigest do
    throw s!"{prefix_}.vk_digest digest value mismatch against ep1Tiling2Hop{idx + 1}VkDigest"
  unless actual.pin.vkDigest == expectedPin.vkDigest do
    throw s!"{prefix_}.vk_digest byte mismatch: file has {bytesToHex actual.pin.vkDigest}, \
      expected {bytesToHex expectedPin.vkDigest}"
  unless actual.pin.entryCallChannel == expectedPin.entryCallChannel do
    throw s!"{prefix_}.entry_call_channel mismatch: file has {actual.pin.entryCallChannel}, \
      expected {expectedPin.entryCallChannel}"
  unless actual.pin.entryFnIndex == expectedPin.entryFnIndex do
    throw s!"{prefix_}.entry_fn_index mismatch: file has {actual.pin.entryFnIndex}, \
      expected {expectedPin.entryFnIndex}"
  match actual.pin.tiling2Spec?, expectedPin.tiling2Spec? with
  | none, none => pure ()
  | some aSpec, some eSpec =>
    checkClaimSpec s!"{prefix_}.tiling2_claim_shape" aSpec eSpec
  | none, some _ =>
    throw s!"{prefix_}.tiling2_claim_shape mismatch: file has null, expected object"
  | some _, none =>
    throw s!"{prefix_}.tiling2_claim_shape mismatch: file has object, expected null"

private def checkHopPinList (label : String) :
    Nat → List ParsedHopPin → List Digest → List OuterCompact.OuterHopPin → Except String Unit
  | _, [], [], [] => pure ()
  | idx, a :: as, d :: ds, e :: es => do
    checkHopPinAt label idx a d e
    checkHopPinList label (idx + 1) as ds es
  | _, _, _, _ =>
    throw s!"{label}: hop_pins length mismatch"

/-- Validate `outer-meta.json` text against `ep1Tiling2Hop{1,2,3}VkDigest`,
`ep1Tiling2HopPins`, and `ep1Tiling2TerminalSpec`. -/
def checkMetaText (label text : String) : Except String ParsedMeta := do
  let pm ← parseMetaText label text
  unless pm.entrypoint == expectedEntrypoint do
    throw s!"{label}: entrypoint mismatch: file has `{pm.entrypoint}`, \
      expected `{expectedEntrypoint}`"
  unless pm.hopPins.length == OuterCompiled.ep1Tiling2HopPins.length do
    throw s!"{label}: hop_pins length mismatch: file has {pm.hopPins.length}, \
      expected {OuterCompiled.ep1Tiling2HopPins.length}"
  unless expectedHopDigests.length == OuterCompiled.ep1Tiling2HopPins.length do
    throw s!"{label}: internal hop-digest pin count mismatch"
  checkHopPinList label 0 pm.hopPins expectedHopDigests OuterCompiled.ep1Tiling2HopPins
  unless pm.hopPins.map (·.pin) == OuterCompiled.ep1Tiling2HopPins do
    throw s!"{label}: parsed hop_pins list differs from ep1Tiling2HopPins"
  checkClaimSpec s!"{label} (terminal)" pm.spec OuterCompiled.ep1Tiling2TerminalSpec
  return pm

/-! ## `manifest.json` Parsing & Checks -/

structure ParsedManifest where
  hops : Nat
  metaFile : String
  metaBlake3 : String
  compactVkBlake3 : String
  balancedVkBlake3 : String

private def getEntryVkBlake3 (label : String) (entries : Lean.Json) (name : String) :
    Except String String := do
  let entry ← (entries.getObjVal? name).mapError fun _ => s!"{label}: missing entries.{name}"
  let hex ← (entry.getObjValAs? String "vk_blake3").mapError fun e =>
    s!"{label}: entries.{name}.vk_blake3: {e}"
  unless isLowerHex64 hex do
    throw s!"{label}: entries.{name}.vk_blake3: expected 64 lowercase hexadecimal digits, got `{hex}`"
  return hex

def parseManifestText (label text : String) : Except String ParsedManifest := do
  let j ← (Lean.Json.parse text).mapError fun e => s!"{label}: invalid JSON: {e}"
  let _ ← j.getObj?.mapError fun e => s!"{label}: expected JSON object: {e}"
  let hops ← (j.getObjValAs? Nat "hops").mapError fun e => s!"{label}: hops: {e}"
  let metaFile ← (j.getObjValAs? String "meta_file").mapError fun e =>
    s!"{label}: meta_file: {e}"
  let metaBlake3 ← (j.getObjValAs? String "meta_blake3").mapError fun e =>
    s!"{label}: meta_blake3: {e}"
  unless isLowerHex64 metaBlake3 do
    throw s!"{label}: meta_blake3: expected 64 lowercase hexadecimal digits, got `{metaBlake3}`"
  let entries ← (j.getObjVal? "entries").mapError fun e => s!"{label}: entries: {e}"
  let compactVkBlake3 ← getEntryVkBlake3 label entries "stark-compact-lb5"
  let balancedVkBlake3 ← getEntryVkBlake3 label entries "stark-balanced-lb5"
  return { hops, metaFile, metaBlake3, compactVkBlake3, balancedVkBlake3 }

/-- Validate `manifest.json` text against `expectedHops`, `metaBytes?` (when supplied), and
`pinnedTiling2{Compact,Balanced}VkDigest`. -/
def checkManifestText (label text : String) (metaBytes? : Option ByteArray)
    (hopPinCount : Nat) : Except String Unit := do
  let m ← parseManifestText label text
  unless m.hops == expectedHops && m.hops == hopPinCount + 1 do
    throw s!"{label}: hops mismatch: file has {m.hops}, expected {expectedHops} \
      (hop_pins.length + 1 = {hopPinCount + 1})"
  unless m.metaFile == expectedMetaFile do
    throw s!"{label}: meta_file mismatch: file has `{m.metaFile}`, expected `{expectedMetaFile}`"
  if let some metaBytes := metaBytes? then
    let actualMetaHex := (Cryptix.CertiFRI.P3.Blake3.hash metaBytes).toHex
    unless m.metaBlake3 == actualMetaHex do
      throw s!"{label}: meta_blake3 mismatch: manifest has {m.metaBlake3}, \
        meta file hashes to {actualMetaHex}"
  let compactExpected := OuterCompiled.pinnedTiling2CompactVkDigest.toHex
  unless m.compactVkBlake3 == compactExpected &&
      Digest.ofHex? m.compactVkBlake3 == some OuterCompiled.pinnedTiling2CompactVkDigest do
    throw s!"{label}: entries.stark-compact-lb5.vk_blake3 mismatch: manifest has \
      {m.compactVkBlake3}, pinnedTiling2CompactVkDigest has {compactExpected}"
  let balancedExpected := OuterCompiled.pinnedTiling2BalancedVkDigest.toHex
  unless m.balancedVkBlake3 == balancedExpected &&
      Digest.ofHex? m.balancedVkBlake3 == some OuterCompiled.pinnedTiling2BalancedVkDigest do
    throw s!"{label}: entries.stark-balanced-lb5.vk_blake3 mismatch: manifest has \
      {m.balancedVkBlake3}, pinnedTiling2BalancedVkDigest has {balancedExpected}"

/-! ## Outer-Claim Round-Trip Checks -/

private def sampleNonemptyClaim : ByteArray :=
  "ep1-claim-pins-sample-claim".toUTF8

private def checkOneClaimSample (spec : OuterCompact.Tiling2ClaimSpec)
    (hopPins : List OuterCompact.OuterHopPin) (name : String) (claimBytes : ByteArray) :
    Except String Unit := do
  let innerVk := Ep1Claim.digestBytes Ep1Claim.pinnedAggrCVkDigest
  let stmt := Cryptix.CertiFRI.P3.blake3 (Ep1Claim.ep1Statement claimBytes)
  let stmt32 := Ep1Claim.digestBytes
    (OuterCompiled.blake3KeyDigest32 (Ep1Claim.ep1Statement32 claimBytes))
  unless stmt32 == stmt do
    throw s!"outer-claim check ({name}): ep1Statement32 digest differs from ep1Statement digest"
  let t2Claims32 := OuterCompiled.ep1Tiling2OuterClaims32 claimBytes
  let t2Claims := OuterCompiled.ep1Tiling2OuterClaims claimBytes
  unless t2Claims32 == t2Claims do
    throw s!"outer-claim check ({name}): ep1Tiling2OuterClaims32 differs from ep1Tiling2OuterClaims"
  unless OuterCompiled.ep1Tiling2OuterClaims? claimBytes == some t2Claims32 do
    throw s!"outer-claim check ({name}): ep1Tiling2OuterClaims? does not return some ep1Tiling2OuterClaims32"
  unless t2Claims32.size == 176 do
    throw s!"outer-claim check ({name}): ep1Tiling2OuterClaims32 size is {t2Claims32.size}, expected 176"
  unless OuterCompact.outerClaimOkTiling2Checked spec true hopPins t2Claims32 innerVk stmt do
    throw s!"outer-claim check ({name}): OuterCompact.outerClaimOkTiling2Checked rejected ep1Tiling2OuterClaims32"
  let wideClaims32 := Ep1Claim.ep1OuterClaims32 claimBytes
  unless wideClaims32 == Ep1Claim.ep1OuterClaims claimBytes do
    throw s!"outer-claim check ({name}): ep1OuterClaims32 differs from ep1OuterClaims"
  unless wideClaims32.size == 160 do
    throw s!"outer-claim check ({name}): ep1OuterClaims32 size is {wideClaims32.size}, expected 160"
  unless OuterCompact.outerClaimOkWideWithEntry Ep1Claim.ep1RecursionEntryIndex
      wideClaims32 innerVk stmt do
    throw s!"outer-claim check ({name}): OuterCompact.outerClaimOkWideWithEntry rejected ep1OuterClaims32"

/-- Verify `ep1Tiling2OuterClaims32` against `OuterCompact.outerClaimOkTiling2Checked` (and
`ep1OuterClaims32` against `OuterCompact.outerClaimOkWideWithEntry 0`) on `#[]` and a nonempty
sample claim, plus distinctness and mismatched-statement rejection. -/
def checkOuterClaims (spec : OuterCompact.Tiling2ClaimSpec)
    (hopPins : List OuterCompact.OuterHopPin) : Except String Unit := do
  let emptyClaim := ByteArray.mk #[]
  checkOneClaimSample spec hopPins "empty" emptyClaim
  checkOneClaimSample spec hopPins "nonempty" sampleNonemptyClaim
  let emptyOuter := OuterCompiled.ep1Tiling2OuterClaims32 emptyClaim
  let nonemptyOuter := OuterCompiled.ep1Tiling2OuterClaims32 sampleNonemptyClaim
  unless emptyOuter != nonemptyOuter do
    throw "outer-claim check: empty and nonempty claims produced identical tiling2 outer claims"
  let innerVk := Ep1Claim.digestBytes Ep1Claim.pinnedAggrCVkDigest
  let nonemptyStmt := Cryptix.CertiFRI.P3.blake3 (Ep1Claim.ep1Statement sampleNonemptyClaim)
  if OuterCompact.outerClaimOkTiling2Checked spec true hopPins emptyOuter innerVk nonemptyStmt then
    throw "outer-claim check: outerClaimOkTiling2Checked accepted empty outer claims for nonempty statement"

/-! ## In-Memory Self-Test -/

private def flipFirstHex (hex : String) : String :=
  match hex.toList with
  | [] => "0"
  | c :: cs => String.ofList ((if c == '0' then '1' else '0') :: cs)

private def replaceProgramLine (text program : String) (replacement? : Option String) :
    Option String :=
  let lines := text.splitOn "\n"
  let hasTarget := lines.any fun raw => raw.trimAscii.toString.startsWith (program ++ " ")
  if !hasTarget then none
  else
    let updated := lines.filterMap fun raw =>
      if raw.trimAscii.toString.startsWith (program ++ " ") then replacement?
      else some raw
    some ("\n".intercalate updated)

private def specFields (spec : OuterCompact.Tiling2ClaimSpec) : List (String × Lean.Json) :=
  [("shard_width", Lean.toJson spec.shardWidth),
   ("request_template", Lean.toJson spec.requestTemplate)]

private def hopPinToJson (hex : String) (pin : OuterCompact.OuterHopPin) : Lean.Json :=
  let shape := match pin.tiling2Spec? with
    | none => Lean.Json.null
    | some s => Lean.Json.mkObj (specFields s)
  Lean.Json.mkObj [
    ("vk_digest", Lean.Json.str hex),
    ("entry_call_channel", Lean.toJson pin.entryCallChannel),
    ("entry_fn_index", Lean.toJson pin.entryFnIndex),
    ("tiling2_claim_shape", shape)
  ]

private def metaToJson (entrypoint : String) (spec : OuterCompact.Tiling2ClaimSpec)
    (hops : List (String × OuterCompact.OuterHopPin)) : Lean.Json :=
  Lean.Json.mkObj <|
    [("entrypoint", Lean.Json.str entrypoint),
     ("hop_pins", Lean.Json.arr (hops.toArray.map fun (h, p) => hopPinToJson h p))] ++
    specFields spec

private def manifestToJson (hops : Nat) (metaFile metaBlake3 compactHex balancedHex : String) :
    Lean.Json :=
  Lean.Json.mkObj [
    ("hops", Lean.toJson hops),
    ("meta_file", Lean.Json.str metaFile),
    ("meta_blake3", Lean.Json.str metaBlake3),
    ("entries", Lean.Json.mkObj [
      ("stark-compact-lb5", Lean.Json.mkObj [
        ("vk_file", Lean.Json.str "outer-stark-compact-lb5.vk"),
        ("vk_blake3", Lean.Json.str compactHex)
      ]),
      ("stark-balanced-lb5", Lean.Json.mkObj [
        ("vk_file", Lean.Json.str "outer-stark-balanced-lb5.vk"),
        ("vk_blake3", Lean.Json.str balancedHex)
      ])
    ])
  ]

private def setAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: setAt xs n v

private def expectRejected {α : Type} (name : String) (res : Except String α) :
    Except String Unit :=
  match res with
  | .error _ => .ok ()
  | .ok _ => .error s!"self-test failed: negative control `{name}` was unexpectedly accepted"

private def expectSome {α : Type} (name : String) (opt : Option α) : Except String α :=
  match opt with
  | some v => .ok v
  | none => .error s!"self-test failed: could not construct mutation `{name}`"

private def replaceStrict (name src old new : String) : Except String String :=
  let out := src.replace old new
  if out == src then
    .error s!"self-test failed: mutation `{name}` did not alter input"
  else
    .ok out

/-- Pure in-memory positive and negative-control suite against the compiled-in constants and
embedded `FormalAiurKeys` / `FormalTiling2Keys` texts. Returns the number of executed checks. -/
def runPureSelfTests : Except String Nat := do
  let keysText := Ix.FormalAiurKeys.text
  let ixvmHex := Ep1Claim.pinnedIxvmCVkDigest.toHex
  let aggrHex := Ep1Claim.pinnedAggrCVkDigest.toHex
  let hopPairs := expectedHopDigests.map (·.toHex) |>.zip OuterCompiled.ep1Tiling2HopPins
  let goodMetaText := (metaToJson expectedEntrypoint OuterCompiled.ep1Tiling2TerminalSpec hopPairs).compress
  let goodMetaBytes := goodMetaText.toUTF8
  let goodMetaHash := (Cryptix.CertiFRI.P3.Blake3.hash goodMetaBytes).toHex
  let compactHex := OuterCompiled.pinnedTiling2CompactVkDigest.toHex
  let balancedHex := OuterCompiled.pinnedTiling2BalancedVkDigest.toHex
  let goodManifestText :=
    (manifestToJson expectedHops expectedMetaFile goodMetaHash compactHex balancedHex).compress
  let mut count := 0

  -- Positive controls against real compiled-in constants and embedded files.
  unless Ep1Claim.ep1RecursionEntryIndex == Ix.Cert.ProgramBridge.recursionEntryIndex do
    throw "self-test failed: ep1RecursionEntryIndex differs from recursionEntryIndex"
  count := count + 1
  checkKeysText "self-test/keys" keysText
  count := count + 1
  let pm ← checkMetaText "self-test/meta" goodMetaText
  count := count + 1
  checkManifestText "self-test/manifest" goodManifestText (some goodMetaBytes) pm.hopPins.length
  count := count + 1
  checkManifestText "self-test/embedded-manifest" Ix.FormalTiling2Keys.text none
    OuterCompiled.ep1Tiling2HopPins.length
  count := count + 1
  checkOuterClaims pm.spec (pm.hopPins.map (·.pin))
  count := count + 1

  -- Keys negative controls.
  let badIxvmHex ← replaceStrict "mutated ixvm-c hex" keysText ixvmHex (flipFirstHex ixvmHex)
  expectRejected "mutated ixvm-c hex" (checkKeysText "neg/ixvm-hex" badIxvmHex)
  count := count + 1

  let badAggrHex ← replaceStrict "mutated aggregation-c hex" keysText aggrHex (flipFirstHex aggrHex)
  expectRejected "mutated aggregation-c hex" (checkKeysText "neg/aggr-hex" badAggrHex)
  count := count + 1

  let badIxvmEntry ← expectSome "mutated ixvm-c entry"
    (replaceProgramLine keysText FormalKeys.compiledIxvmProgram
      (some s!"ixvm-c {String.ofList (List.replicate 64 '0')} {ixvmHex} 1"))
  expectRejected "mutated ixvm-c entry" (checkKeysText "neg/ixvm-entry" badIxvmEntry)
  count := count + 1

  let badAggrEntry ← expectSome "mutated aggregation-c entry"
    (replaceProgramLine keysText FormalKeys.compiledAggrProgram
      (some s!"aggregation-c {String.ofList (List.replicate 64 '0')} {aggrHex} 1"))
  expectRejected "mutated aggregation-c entry" (checkKeysText "neg/aggr-entry" badAggrEntry)
  count := count + 1

  let missingIxvm ← expectSome "missing ixvm-c"
    (replaceProgramLine keysText FormalKeys.compiledIxvmProgram none)
  expectRejected "missing ixvm-c" (checkKeysText "neg/missing-ixvm" missingIxvm)
  count := count + 1

  let missingAggr ← expectSome "missing aggregation-c"
    (replaceProgramLine keysText FormalKeys.compiledAggrProgram none)
  expectRejected "missing aggregation-c" (checkKeysText "neg/missing-aggr" missingAggr)
  count := count + 1

  -- outer-meta.json negative controls.
  let (h0Hex, h0Pin) ← expectSome "hop_pins[0]" hopPairs[0]?
  let (h1Hex, h1Pin) ← expectSome "hop_pins[1]" hopPairs[1]?
  let (h2Hex, h2Pin) ← expectSome "hop_pins[2]" hopPairs[2]?
  let h1Spec ← expectSome "hop_pins[1].tiling2Spec?" h1Pin.tiling2Spec?

  let badHop0Hex := (metaToJson expectedEntrypoint OuterCompiled.ep1Tiling2TerminalSpec
    (setAt hopPairs 0 (flipFirstHex h0Hex, h0Pin))).compress
  expectRejected "mutated hop_pins[0] hex" (checkMetaText "neg/hop0-hex" badHop0Hex)
  count := count + 1

  let badHop1Hex := (metaToJson expectedEntrypoint OuterCompiled.ep1Tiling2TerminalSpec
    (setAt hopPairs 1 (flipFirstHex h1Hex, h1Pin))).compress
  expectRejected "mutated hop_pins[1] hex" (checkMetaText "neg/hop1-hex" badHop1Hex)
  count := count + 1

  let badHop2Hex := (metaToJson expectedEntrypoint OuterCompiled.ep1Tiling2TerminalSpec
    (setAt hopPairs 2 (flipFirstHex h2Hex, h2Pin))).compress
  expectRejected "mutated hop_pins[2] hex" (checkMetaText "neg/hop2-hex" badHop2Hex)
  count := count + 1

  let badTermWidth := (metaToJson expectedEntrypoint
    { OuterCompiled.ep1Tiling2TerminalSpec with
      shardWidth := OuterCompiled.ep1Tiling2TerminalSpec.shardWidth + 1 } hopPairs).compress
  expectRejected "mutated terminal shard_width" (checkMetaText "neg/term-width" badTermWidth)
  count := count + 1

  let badHop1Width := (metaToJson expectedEntrypoint OuterCompiled.ep1Tiling2TerminalSpec
    (setAt hopPairs 1 (h1Hex, { h1Pin with
      tiling2Spec? := some { h1Spec with shardWidth := h1Spec.shardWidth + 1 } }))).compress
  expectRejected "mutated hop_pins[1] shard_width" (checkMetaText "neg/hop1-width" badHop1Width)
  count := count + 1

  let badChannel := (metaToJson expectedEntrypoint OuterCompiled.ep1Tiling2TerminalSpec
    (setAt hopPairs 1 (h1Hex, { h1Pin with entryCallChannel := h1Pin.entryCallChannel + 1 }))).compress
  expectRejected "mutated entry_call_channel" (checkMetaText "neg/channel" badChannel)
  count := count + 1

  let badFnIdx := (metaToJson expectedEntrypoint OuterCompiled.ep1Tiling2TerminalSpec
    (setAt hopPairs 0 (h0Hex, { h0Pin with entryFnIndex := h0Pin.entryFnIndex + 1 }))).compress
  expectRejected "mutated entry_fn_index" (checkMetaText "neg/fn-idx" badFnIdx)
  count := count + 1

  let badHop1ShapeNull := (metaToJson expectedEntrypoint OuterCompiled.ep1Tiling2TerminalSpec
    (setAt hopPairs 1 (h1Hex, { h1Pin with tiling2Spec? := none }))).compress
  expectRejected "mutated hop_pins[1] tiling2_claim_shape null"
    (checkMetaText "neg/hop1-null-shape" badHop1ShapeNull)
  count := count + 1

  let badHop0ShapeSome := (metaToJson expectedEntrypoint OuterCompiled.ep1Tiling2TerminalSpec
    (setAt hopPairs 0 (h0Hex, { h0Pin with tiling2Spec? := some h1Spec }))).compress
  expectRejected "mutated hop_pins[0] tiling2_claim_shape non-null"
    (checkMetaText "neg/hop0-some-shape" badHop0ShapeSome)
  count := count + 1

  let badHop1TmplRows := h1Spec.requestTemplate.map fun row =>
    if row.isEmpty then row else row.set! (row.size - 1) 1
  let badHop1Tmpl := (metaToJson expectedEntrypoint OuterCompiled.ep1Tiling2TerminalSpec
    (setAt hopPairs 1 (h1Hex, { h1Pin with
      tiling2Spec? := some { h1Spec with requestTemplate := badHop1TmplRows } }))).compress
  expectRejected "mutated hop_pins[1] request_template"
    (checkMetaText "neg/hop1-tmpl" badHop1Tmpl)
  count := count + 1

  let badTermTmplRows := OuterCompiled.ep1Tiling2TerminalSpec.requestTemplate.map fun row =>
    if row.isEmpty then row else row.set! (row.size - 1) 1
  let badTermTmpl := (metaToJson expectedEntrypoint
    { OuterCompiled.ep1Tiling2TerminalSpec with requestTemplate := badTermTmplRows } hopPairs).compress
  expectRejected "mutated terminal request_template"
    (checkMetaText "neg/term-tmpl" badTermTmpl)
  count := count + 1

  let badEntrypoint := (metaToJson "FixedHop::verify_pinned"
    OuterCompiled.ep1Tiling2TerminalSpec hopPairs).compress
  expectRejected "mutated entrypoint" (checkMetaText "neg/entrypoint" badEntrypoint)
  count := count + 1

  let shortHops := (metaToJson expectedEntrypoint
    OuterCompiled.ep1Tiling2TerminalSpec (hopPairs.take 2)).compress
  expectRejected "truncated hop_pins" (checkMetaText "neg/short-hops" shortHops)
  count := count + 1

  let reorderedHop12 := (metaToJson expectedEntrypoint OuterCompiled.ep1Tiling2TerminalSpec
    [(h0Hex, h0Pin), (h2Hex, h2Pin), (h1Hex, h1Pin)]).compress
  expectRejected "reordered hop_pins[1,2]" (checkMetaText "neg/reorder-hop12" reorderedHop12)
  count := count + 1

  let reorderedHop01 := (metaToJson expectedEntrypoint OuterCompiled.ep1Tiling2TerminalSpec
    [(h1Hex, h1Pin), (h0Hex, h0Pin), (h2Hex, h2Pin)]).compress
  expectRejected "reordered hop_pins[0,1]" (checkMetaText "neg/reorder-hop01" reorderedHop01)
  count := count + 1

  -- manifest.json negative controls.
  let badCompact := (manifestToJson expectedHops expectedMetaFile goodMetaHash
    (flipFirstHex compactHex) balancedHex).compress
  expectRejected "mutated manifest compact vk_blake3"
    (checkManifestText "neg/compact-vk" badCompact (some goodMetaBytes) 3)
  count := count + 1

  let badBalanced := (manifestToJson expectedHops expectedMetaFile goodMetaHash
    compactHex (flipFirstHex balancedHex)).compress
  expectRejected "mutated manifest balanced vk_blake3"
    (checkManifestText "neg/balanced-vk" badBalanced (some goodMetaBytes) 3)
  count := count + 1

  let badHops := (manifestToJson (expectedHops - 1) expectedMetaFile goodMetaHash
    compactHex balancedHex).compress
  expectRejected "mutated manifest hops"
    (checkManifestText "neg/manifest-hops" badHops (some goodMetaBytes) 3)
  count := count + 1

  let badMetaHash := (manifestToJson expectedHops expectedMetaFile (flipFirstHex goodMetaHash)
    compactHex balancedHex).compress
  expectRejected "mutated manifest meta_blake3"
    (checkManifestText "neg/meta-hash" badMetaHash (some goodMetaBytes) 3)
  count := count + 1

  return count

def runSelfTest : IO UInt32 := do
  match runPureSelfTests with
  | .error e =>
    IO.eprintln s!"ep1-claim-pins --self-test: FAILED: {e}"
    return 1
  | .ok count =>
    match ← checkEmbeddedAllowed with
    | .error e =>
      IO.eprintln s!"ep1-claim-pins --self-test: FAILED: {e}"
      return 1
    | .ok () =>
      IO.println s!"ep1-claim-pins --self-test: OK ({count + 1} checks passed)."
      return 0

/-! ## CLI -/

structure Options where
  keys : String := "tools/formal-aiur.keys"
  metaPath : String := "tools/ep1-tiling2/outer-meta.json"
  manifest : String := "tools/ep1-tiling2/manifest.json"
  selfTest : Bool := false
  help : Bool := false

def parseOptions : List String → Options → Except String Options
  | [], o => .ok o
  | "--keys" :: f :: rest, o => parseOptions rest { o with keys := f }
  | "--keys" :: [], _ => .error "missing argument for `--keys`"
  | "--meta" :: f :: rest, o => parseOptions rest { o with metaPath := f }
  | "--meta" :: [], _ => .error "missing argument for `--meta`"
  | "--manifest" :: f :: rest, o => parseOptions rest { o with manifest := f }
  | "--manifest" :: [], _ => .error "missing argument for `--manifest`"
  | "--self-test" :: rest, o => parseOptions rest { o with selfTest := true }
  | "--help" :: rest, o => parseOptions rest { o with help := true }
  | "-h" :: rest, o => parseOptions rest { o with help := true }
  | a :: _, _ => .error s!"unexpected argument `{a}`"

def usage : String :=
  "usage: check-ep1-claim-pins [--keys FILE] [--meta FILE] [--manifest FILE] [--self-test]"

private def readTextFile (path : String) : IO (Except String String) := do
  try
    return .ok (← IO.FS.readFile path)
  catch e =>
    return .error s!"failed to read `{path}`: {e}"

private def readBinFile (path : String) : IO (Except String ByteArray) := do
  try
    return .ok (← IO.FS.readBinFile path)
  catch e =>
    return .error s!"failed to read `{path}`: {e}"

private def recordCheck (label : String) (res : Except String Unit) : IO Bool := do
  match res with
  | .ok () =>
    IO.println s!"  {label}: match"
    return true
  | .error e =>
    IO.eprintln s!"  {label}: MISMATCH: {e}"
    return false

def run (args : List String) : IO UInt32 := do
  let opts ← match parseOptions args {} with
    | .ok o => pure o
    | .error e =>
      IO.eprintln e
      IO.eprintln usage
      return 2
  if opts.help then
    IO.println usage
    return 0
  if opts.selfTest then
    return (← runSelfTest)
  let keysText ← match ← readTextFile opts.keys with
    | .ok s => pure s
    | .error e =>
      IO.eprintln e
      return 2
  let metaBytes ← match ← readBinFile opts.metaPath with
    | .ok bs => pure bs
    | .error e =>
      IO.eprintln e
      return 2
  let manifestText ← match ← readTextFile opts.manifest with
    | .ok s => pure s
    | .error e =>
      IO.eprintln e
      return 2
  let mut ok := true
  unless Ep1Claim.ep1RecursionEntryIndex == Ix.Cert.ProgramBridge.recursionEntryIndex do
    IO.eprintln s!"  recursionEntryIndex: MISMATCH: ep1RecursionEntryIndex={Ep1Claim.ep1RecursionEntryIndex}, \
      ProgramBridge.recursionEntryIndex={Ix.Cert.ProgramBridge.recursionEntryIndex}"
    ok := false
  if !(← recordCheck s!"keys ({opts.keys})" (checkKeysText opts.keys keysText)) then
    ok := false
  if !(← recordCheck "embedded pinnedCompiledFixedAllowedBlob?" (← checkEmbeddedAllowed)) then
    ok := false
  match String.fromUTF8? metaBytes with
  | none =>
    IO.eprintln s!"  meta ({opts.metaPath}): MISMATCH: file is not valid UTF-8"
    ok := false
    if !(← recordCheck s!"manifest ({opts.manifest})"
        (checkManifestText opts.manifest manifestText (some metaBytes)
          OuterCompiled.ep1Tiling2HopPins.length)) then
      ok := false
  | some metaText =>
    match checkMetaText opts.metaPath metaText with
    | .ok pm =>
      IO.println s!"  meta ({opts.metaPath}): match"
      if !(← recordCheck s!"manifest ({opts.manifest})"
          (checkManifestText opts.manifest manifestText (some metaBytes) pm.hopPins.length)) then
        ok := false
      if !(← recordCheck "outer claims round-trip"
          (checkOuterClaims pm.spec (pm.hopPins.map (·.pin)))) then
        ok := false
    | .error e =>
      IO.eprintln s!"  meta ({opts.metaPath}): MISMATCH: {e}"
      ok := false
      if !(← recordCheck s!"manifest ({opts.manifest})"
          (checkManifestText opts.manifest manifestText (some metaBytes)
            OuterCompiled.ep1Tiling2HopPins.length)) then
        ok := false
  if ok then
    IO.println "ep1-claim-pins: all compiled-in EP1 claim pins and tiling2 metadata match."
    return 0
  IO.eprintln "ep1-claim-pins: FAILED."
  return 1

end Scripts.CheckEp1ClaimPins

def main (args : List String) : IO UInt32 := Scripts.CheckEp1ClaimPins.run args
