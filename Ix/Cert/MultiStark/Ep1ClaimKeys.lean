import Lean.Data.Json
import FormalAiurKeys
import FormalTiling2Keys
import Ix.Cert.MultiStark.Ep1Claim
import Ix.Cert.MultiStark.OuterTiling2CompiledPinned

/-! # Compile-Time Pin Gate for `Ep1Claim` (`Ix.Cert.MultiStark.Ep1ClaimKeys`)

Ties the compiled-in constants of `Ix.Cert.MultiStark.Ep1Claim` (`pinnedIxvmCVkDigest`,
`pinnedIxvmCEntry`, `pinnedAggrCVkDigest`, `pinnedAggrCEntry`, `ep1Allowed`, and the 3 predecessor
hop pins `ep1Tiling2HopPins` + terminal claim template `ep1Tiling2TerminalSpec`) to the committed
files `tools/formal-aiur.keys` (`FormalAiurKeys`), `tools/ep1-tiling2/outer-meta.json`, and
`tools/ep1-tiling2/manifest.json` (`FormalTiling2Keys`) at Lean build time via `#guard`.

Any circuit or 4-hop bundle rotation that changes `ixvm-c`, `aggregation-c`, `outer-meta.json`,
or `manifest.json`'s `meta_blake3` without updating `Ep1Claim.lean` fails here at compile time. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.Ep1ClaimKeys

open Cryptix.CertiFRI.P3
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled

private def embeddedOuterMetaText : String :=
  include_str "../../../tools/ep1-tiling2/outer-meta.json"

private def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Extract `(vkDigestHex, entryIndex)` for `program` from `tools/formal-aiur.keys` text. -/
def parseProgramKeyPin (keysText program : String) : Option (String × Nat) :=
  let lines := (keysText.splitOn "\n").map (·.trimAscii.toString)
    |>.filter fun l => !l.isEmpty && !l.startsWith "#"
  let hits := lines.filterMap fun l =>
    match (l.splitOn " ").filter (!·.isEmpty) with
    | [name, _, vkHex, entryStr] =>
      if name == program then
        entryStr.toNat?.map fun e => (vkHex.toLower, e)
      else none
    | _ => none
  match hits with
  | [p] => some p
  | _ => none

/-- Extract `vk-b2m16 <program> <128-hex>` digest for `program` from `tools/formal-aiur.keys` text. -/
def parseProgramVkB2m16Pin (keysText program : String) : Option String :=
  let lines := (keysText.splitOn "\n").map (·.trimAscii.toString)
    |>.filter fun l => !l.isEmpty && !l.startsWith "#"
  let hits := lines.filterMap fun l =>
    match (l.splitOn " ").filter (!·.isEmpty) with
    | ["vk-b2m16", name, digHex] =>
      if name == program then some digHex.toLower else none
    | _ => none
  match hits with
  | [p] => some p
  | _ => none

/-- Check that `Ep1Claim`'s compiled-in inner key pins (both 32 B BLAKE3 for outer v6 and
64 B `B2M16` for 144 B `ep1Allowed`) match `keysText` (`tools/formal-aiur.keys`). -/
def checkInnerKeyPins (keysText : String) : Bool :=
  match parseProgramKeyPin keysText "ixvm-c",
        parseProgramKeyPin keysText "aggregation-c",
        parseProgramVkB2m16Pin keysText "ixvm-c",
        parseProgramVkB2m16Pin keysText "aggregation-c" with
  | some (ixvmHex, ixvmEntry), some (aggrHex, aggrEntry),
    some ixvmB2mHex, some aggrB2mHex =>
    ixvmHex == pinnedIxvmCVkDigest.toHex &&
    ixvmEntry == pinnedIxvmCEntry &&
    aggrHex == pinnedAggrCVkDigest.toHex &&
    aggrEntry == pinnedAggrCEntry &&
    ixvmB2mHex == pinnedIxvmCVkB2m16.toHex &&
    aggrB2mHex == pinnedAggrCVkB2m16.toHex &&
    ep1Allowed.size == 144 &&
    ep1Allowed == ep1AllowedOf pinnedIxvmCVkB2m16 pinnedIxvmCEntry pinnedAggrCVkB2m16 pinnedAggrCEntry
  | _, _, _, _ => false

private def parseRequestTemplate? (j : Lean.Json) : Option (Array (Array Nat)) := do
  let rows ← j.getArr?.toOption
  rows.mapM fun row => do
    let words ← row.getArr?.toOption
    words.mapM fun w => w.getNat?.toOption

private def parseClaimSpec? (j : Lean.Json) : Option Tiling2ClaimSpec := do
  let _ ← j.getObj?.toOption
  let shardWidth ← (j.getObjValAs? Nat "shard_width").toOption
  let tmplJ ← (j.getObjVal? "request_template").toOption
  let requestTemplate ← parseRequestTemplate? tmplJ
  some { shardWidth, requestTemplate }

private def parseHopPin? (j : Lean.Json) : Option (String × OuterHopPin) := do
  let _ ← j.getObj?.toOption
  let hex ← (j.getObjValAs? String "vk_digest").toOption
  guard (isLowerHex64 hex)
  let vkDigest ← Digest.ofHex? hex
  let entryCallChannel ← (j.getObjValAs? Nat "entry_call_channel").toOption
  let entryFnIndex ← (j.getObjValAs? Nat "entry_fn_index").toOption
  let shapeJ ← (j.getObjVal? "tiling2_claim_shape").toOption
  let tiling2Spec? ← match shapeJ with
    | Lean.Json.null => some none
    | shape => some <$> parseClaimSpec? shape
  some (hex, {
    vkDigest := digestBytes vkDigest
    entryCallChannel
    entryFnIndex
    tiling2Spec?
  })

private def parseOuterMeta? (metaText : String) :
    Option (String × Tiling2ClaimSpec × List (String × OuterHopPin)) := do
  let j ← (Lean.Json.parse metaText).toOption
  let _ ← j.getObj?.toOption
  let entrypoint ← (j.getObjValAs? String "entrypoint").toOption
  let spec ← parseClaimSpec? j
  let pinsJ ← (j.getObjVal? "hop_pins").toOption
  let pinsArr ← pinsJ.getArr?.toOption
  let hopPins ← pinsArr.toList.mapM parseHopPin?
  some (entrypoint, spec, hopPins)

/-- Strictly parse `outer-meta.json` and check `entrypoint`, terminal `shard_width` (20) and
`request_template`, and all three `hop_pins` in exact order (`vk_digest`, `entry_call_channel`,
`entry_fn_index`, and `tiling2_claim_shape` including `shard_width` 12 and `request_template`). -/
def checkOuterMetaPins (metaText : String) : Bool :=
  match parseOuterMeta? metaText with
  | none => false
  | some (entrypoint, spec, hopPins) =>
    let expectedDigests :=
      [pinnedTiling2Hop1VkDigest, pinnedTiling2Hop2VkDigest, pinnedTiling2Hop3VkDigest]
    entrypoint == "FixedHop::verify_root" &&
    spec.shardWidth == 20 &&
    spec == ep1Tiling2TerminalSpec &&
    ep1Tiling2HopPins.length == 3 &&
    hopPins.length == 3 &&
    hopPins.map (·.1) == expectedDigests.map (·.toHex) &&
    hopPins.map (·.2) == ep1Tiling2HopPins &&
    match hopPins with
    | [h0, h1, h2] =>
      h0.2.tiling2Spec? == none &&
      h1.2.tiling2Spec?.map (·.shardWidth) == some 12 &&
      h2.2.tiling2Spec?.map (·.shardWidth) == some 12
    | _ => false

/-- Strictly parse `manifest.json` and check `version == 1`, `hops`, `meta_file`, `meta_blake3`
against `metaText.toUTF8` (`outer-meta.json`), and `entries.*.vk_blake3` against the pinned
4-hop `lean-tiling2-v1` terminal outer VK digests. -/
def checkOuterMetaManifestPin (metaText manifestText : String) : Bool :=
  match (Lean.Json.parse manifestText).toOption with
  | none => false
  | some j =>
    match j.getObj?.toOption,
          (j.getObjValAs? Nat "version").toOption,
          (j.getObjValAs? Nat "hops").toOption,
          (j.getObjValAs? String "meta_file").toOption,
          (j.getObjValAs? String "meta_blake3").toOption,
          (j.getObjVal? "entries").toOption with
    | some _, some ver, some hops, some metaFile, some metaBlake3, some entries =>
      let entryHex (name : String) : Option String := do
        let e ← (entries.getObjVal? name).toOption
        let h ← (e.getObjValAs? String "vk_blake3").toOption
        if isLowerHex64 h then some h else none
      ver == 1 &&
      hops == ep1Tiling2HopPins.length + 1 &&
      metaFile == "outer-meta.json" &&
      isLowerHex64 metaBlake3 &&
      metaBlake3 == (Cryptix.CertiFRI.P3.Blake3.hash metaText.toUTF8).toHex &&
      entryHex "stark-compact-lb5" == some pinnedTiling2CompactVkDigest.toHex &&
      entryHex "stark-balanced-lb5" == some pinnedTiling2BalancedVkDigest.toHex &&
      entryHex "stark-zk-compact-lb5" == some pinnedTiling2ZkCompactVkDigest.toHex &&
      entryHex "stark-zk-balanced-lb5" == some pinnedTiling2ZkBalancedVkDigest.toHex &&
      (entryHex "stark-fast-lb5").isSome &&
      (entryHex "stark-zk-fast-lb5").isSome
    | _, _, _, _, _, _ => false

#guard checkInnerKeyPins Ix.FormalAiurKeys.text
#guard checkOuterMetaPins embeddedOuterMetaText
#guard checkOuterMetaManifestPin embeddedOuterMetaText Ix.FormalTiling2Keys.text

-- Negative control: mutating the `aggregation-c` digest in `keysText` makes `checkInnerKeyPins`
-- return `false`.
#guard !checkInnerKeyPins (Ix.FormalAiurKeys.text.replace pinnedAggrCVkDigest.toHex
  "0000000000000000000000000000000000000000000000000000000000000000")

-- Negative control: mutating the `ixvm-c` digest in `keysText` makes `checkInnerKeyPins`
-- return `false`.
#guard !checkInnerKeyPins (Ix.FormalAiurKeys.text.replace pinnedIxvmCVkDigest.toHex
  "0000000000000000000000000000000000000000000000000000000000000000")

-- Negative control: mutating the `vk-b2m16` `ixvm-c` or `aggregation-c` digest in `keysText`
-- makes `checkInnerKeyPins` return `false`.
#guard !checkInnerKeyPins (Ix.FormalAiurKeys.text.replace pinnedIxvmCVkB2m16.toHex
  (String.ofList (List.replicate 128 '0')))
#guard !checkInnerKeyPins (Ix.FormalAiurKeys.text.replace pinnedAggrCVkB2m16.toHex
  (String.ofList (List.replicate 128 '0')))

-- Negative control: mutating `hop_pins[0]` (`836727cf...`) in `outer-meta.json` fails
-- `checkOuterMetaPins`.
#guard !checkOuterMetaPins (embeddedOuterMetaText.replace pinnedTiling2Hop1VkDigest.toHex
  "0000000000000000000000000000000000000000000000000000000000000000")

-- Negative control: swapping `hop_pins[1]` and `hop_pins[2]` digests (same shape/channel/fn_index)
-- fails `checkOuterMetaPins`.
#guard
  let tmp := "0000000000000000000000000000000000000000000000000000000000000000"
  let h2 := pinnedTiling2Hop2VkDigest.toHex
  let h3 := pinnedTiling2Hop3VkDigest.toHex
  let swapped := ((embeddedOuterMetaText.replace h2 tmp).replace h3 h2).replace tmp h3
  swapped != embeddedOuterMetaText && !checkOuterMetaPins swapped

-- Negative control: altering `entry_call_channel` fails `checkOuterMetaPins`.
#guard
  let mutated := embeddedOuterMetaText.replace
    "\"entry_call_channel\": 17179869185" "\"entry_call_channel\": 17179869186"
  mutated != embeddedOuterMetaText && !checkOuterMetaPins mutated

-- Negative control: altering `entry_fn_index` fails `checkOuterMetaPins`.
#guard
  let mutated := embeddedOuterMetaText.replace "\"entry_fn_index\": 0" "\"entry_fn_index\": 1"
  mutated != embeddedOuterMetaText && !checkOuterMetaPins mutated

-- Negative control: altering `request_template` bus word fails `checkOuterMetaPins`.
#guard
  let mutated := embeddedOuterMetaText.replace "34359738369" "34359738370"
  mutated != embeddedOuterMetaText && !checkOuterMetaPins mutated

-- Negative control: altering terminal `request_template` word fails `checkOuterMetaPins`.
#guard
  let mutated := embeddedOuterMetaText.replace
    "\"request_template\": [\n    [\n      1," "\"request_template\": [\n    [\n      2,"
  mutated != embeddedOuterMetaText && !checkOuterMetaPins mutated

-- Negative control: altering `shard_width` or `entrypoint` fails `checkOuterMetaPins`.
#guard
  let badW12 := embeddedOuterMetaText.replace "\"shard_width\": 12" "\"shard_width\": 13"
  let badW20 := embeddedOuterMetaText.replace "\"shard_width\": 20" "\"shard_width\": 21"
  let badEp := embeddedOuterMetaText.replace
    "\"entrypoint\": \"FixedHop::verify_root\"" "\"entrypoint\": \"FixedHop::verify_other\""
  badW12 != embeddedOuterMetaText && !checkOuterMetaPins badW12 &&
  badW20 != embeddedOuterMetaText && !checkOuterMetaPins badW20 &&
  badEp != embeddedOuterMetaText && !checkOuterMetaPins badEp

-- Negative control: mismatched `meta_blake3`, `version`, or `entries.*.vk_blake3` in
-- `manifest.json` fails `checkOuterMetaManifestPin`.
#guard
  let metaHex := (Cryptix.CertiFRI.P3.Blake3.hash embeddedOuterMetaText.toUTF8).toHex
  let badMeta := Ix.FormalTiling2Keys.text.replace metaHex
    "0000000000000000000000000000000000000000000000000000000000000000"
  let badVer := Ix.FormalTiling2Keys.text.replace "\"version\": 1" "\"version\": 2"
  let badEntry := Ix.FormalTiling2Keys.text.replace pinnedTiling2CompactVkDigest.toHex
    "0000000000000000000000000000000000000000000000000000000000000000"
  badMeta != Ix.FormalTiling2Keys.text &&
  !checkOuterMetaManifestPin embeddedOuterMetaText badMeta &&
  badVer != Ix.FormalTiling2Keys.text &&
  !checkOuterMetaManifestPin embeddedOuterMetaText badVer &&
  badEntry != Ix.FormalTiling2Keys.text &&
  !checkOuterMetaManifestPin embeddedOuterMetaText badEntry

end Ix.Cert.MultiStark.Ep1ClaimKeys
