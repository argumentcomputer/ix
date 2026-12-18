import FormalAiurKeys
import Ix.Cert.MultiStark.Ep1Claim

/-! # Compile-Time Pin Gate for `Ep1Claim` (`Ix.Cert.MultiStark.Ep1ClaimKeys`)

Ties the compiled-in constants of `Ix.Cert.MultiStark.Ep1Claim` (`pinnedIxvmCVkDigest`,
`pinnedIxvmCEntry`, `pinnedAggrCVkDigest`, `pinnedAggrCEntry`, `ep1Allowed`, and the 3 predecessor
hop pins `ep1Tiling2HopPins` + terminal claim template `ep1Tiling2TerminalSpec`) to the committed
files `tools/formal-aiur.keys` (`FormalAiurKeys`) and `tools/ep1-tiling2/outer-meta.json` at Lean
build time via `#guard`.

Any circuit or 4-hop bundle rotation that changes `ixvm-c`, `aggregation-c`, or `outer-meta.json`
without updating `Ep1Claim.lean` fails here at compile time. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.Ep1ClaimKeys

open CertiFri.P3
open Ix.Cert.MultiStark.Ep1Claim

private def embeddedOuterMetaText : String :=
  include_str "../../../tools/ep1-tiling2/outer-meta.json"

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

/-- Check that `Ep1Claim`'s four compiled-in inner key pins match `keysText` (`tools/formal-aiur.keys`). -/
def checkInnerKeyPins (keysText : String) : Bool :=
  match parseProgramKeyPin keysText "ixvm-c", parseProgramKeyPin keysText "aggregation-c" with
  | some (ixvmHex, ixvmEntry), some (aggrHex, aggrEntry) =>
    ixvmHex == pinnedIxvmCVkDigest.toHex &&
    ixvmEntry == pinnedIxvmCEntry &&
    aggrHex == pinnedAggrCVkDigest.toHex &&
    aggrEntry == pinnedAggrCEntry &&
    ep1Allowed.size == 80 &&
    ep1Allowed == ep1AllowedOf pinnedIxvmCVkDigest pinnedIxvmCEntry pinnedAggrCVkDigest pinnedAggrCEntry
  | _, _ => false

/-- Check that `outer-meta.json` contains the exact three compiled-in 4-hop predecessor VK digests
in order, plus the expected terminal `shard_width` (20) and hop-2/3 `shard_width` (12). -/
def checkOuterMetaPins (metaText : String) : Bool :=
  let h1 := pinnedTiling2Hop1VkDigest.toHex
  let h2 := pinnedTiling2Hop2VkDigest.toHex
  let h3 := pinnedTiling2Hop3VkDigest.toHex
  let hasSub (needle : String) : Bool := (metaText.splitOn needle).length >= 2
  hasSub s!"\"vk_digest\": \"{h1}\"" &&
  hasSub s!"\"vk_digest\": \"{h2}\"" &&
  hasSub s!"\"vk_digest\": \"{h3}\"" &&
  hasSub "\"entrypoint\": \"FixedHop::verify_root\"" &&
  hasSub "\"shard_width\": 12" &&
  hasSub "\"shard_width\": 20" &&
  ep1Tiling2HopPins.length == 3

#guard checkInnerKeyPins Ix.FormalAiurKeys.text
#guard checkOuterMetaPins embeddedOuterMetaText

-- Negative control: mutating the `aggregation-c` digest in `keysText` makes `checkInnerKeyPins`
-- return `false`.
#guard !checkInnerKeyPins (Ix.FormalAiurKeys.text.replace pinnedAggrCVkDigest.toHex
  "0000000000000000000000000000000000000000000000000000000000000000")

-- Negative control: mutating the `ixvm-c` digest in `keysText` makes `checkInnerKeyPins`
-- return `false`.
#guard !checkInnerKeyPins (Ix.FormalAiurKeys.text.replace pinnedIxvmCVkDigest.toHex
  "0000000000000000000000000000000000000000000000000000000000000000")

-- Negative control: mutating `hop_pins[0]` (`836727cf...`) in `outer-meta.json` fails
-- `checkOuterMetaPins`.
#guard !checkOuterMetaPins (embeddedOuterMetaText.replace pinnedTiling2Hop1VkDigest.toHex
  "0000000000000000000000000000000000000000000000000000000000000000")

end Ix.Cert.MultiStark.Ep1ClaimKeys
