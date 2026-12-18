import Ix.Cert.MultiStark.Ep1Claim
import Ix.Cert.MultiStark.Ep1ClaimKeys
import Ix.Cert.MultiStark.OuterClaimPinned
import Ix.Cert.MultiStark.OuterClaimTiling2Pinned

/-! # Runnable Pin Gate for Claim-Binding EP1 Verifiers (`Scripts/CheckEp1ClaimPins.lean`)

Runtime counterpart to `Ix.Cert.MultiStark.Ep1ClaimKeys`: reads `tools/formal-aiur.keys` and
`tools/ep1-tiling2/outer-meta.json` from disk (or alternate paths passed via `--keys` / `--meta` for
negative-control CI testing) and verifies that all compiled-in pins of
`Ix.Cert.MultiStark.Ep1Claim` (`pinnedIxvmCVkDigest`, `pinnedIxvmCEntry`, `pinnedAggrCVkDigest`,
`pinnedAggrCEntry`, `ep1Allowed`, and the 3 predecessor hop pins of `ep1Tiling2HopPins`) match
byte-for-byte.

Usage:
```
lake env lean --run Scripts/CheckEp1ClaimPins.lean \
  [--keys tools/formal-aiur.keys] [--meta tools/ep1-tiling2/outer-meta.json]
```

Exit codes: `0` when all checks pass, `1` on any pin mismatch, `2` on usage or I/O error. -/

set_option autoImplicit false

namespace Scripts.CheckEp1ClaimPins

open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.MultiStark.Ep1ClaimKeys

private structure Opts where
  keysPath : System.FilePath := "tools/formal-aiur.keys"
  metaPath : System.FilePath := "tools/ep1-tiling2/outer-meta.json"

private def usage : String :=
  "usage: CheckEp1ClaimPins [--keys PATH] [--meta PATH]\n"

private def parseArgs : List String → Except String Opts
  | args => go args {}
where
  go : List String → Opts → Except String Opts
    | [], o => .ok o
    | ["--keys"], _ => .error "missing argument to --keys"
    | "--keys" :: p :: rest, o => go rest { o with keysPath := p }
    | ["--meta"], _ => .error "missing argument to --meta"
    | "--meta" :: p :: rest, o => go rest { o with metaPath := p }
    | ["-h"], _ | ["--help"], _ => .error usage
    | a :: _, _ => .error s!"unknown argument '{a}'"

private def checkDigest (label expected actual : String) : IO Bool := do
  if expected == actual then
    IO.println s!"OK   {label}: {actual}"
    return true
  else
    IO.eprintln s!"FAIL {label}: expected {expected}, found {actual}"
    return false

private def checkNat (label : String) (expected actual : Nat) : IO Bool := do
  if expected == actual then
    IO.println s!"OK   {label}: {actual}"
    return true
  else
    IO.eprintln s!"FAIL {label}: expected {expected}, found {actual}"
    return false

def run (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln msg
      return 2
  let keysText ← try IO.FS.readFile opts.keysPath catch e =>
    IO.eprintln s!"error reading {opts.keysPath}: {e}"
    return 2
  let metaText ← try IO.FS.readFile opts.metaPath catch e =>
    IO.eprintln s!"error reading {opts.metaPath}: {e}"
    return 2
  let mut ok := true
  match parseProgramKeyPin keysText "ixvm-c" with
  | none =>
    IO.eprintln s!"FAIL ixvm-c: missing or duplicate entry in {opts.keysPath}"
    ok := false
  | some (hex, entry) =>
    ok := (← checkDigest "ixvm-c vk_digest" pinnedIxvmCVkDigest.toHex hex) && ok
    ok := (← checkNat "ixvm-c entry" pinnedIxvmCEntry entry) && ok
  match parseProgramKeyPin keysText "aggregation-c" with
  | none =>
    IO.eprintln s!"FAIL aggregation-c: missing or duplicate entry in {opts.keysPath}"
    ok := false
  | some (hex, entry) =>
    ok := (← checkDigest "aggregation-c vk_digest" pinnedAggrCVkDigest.toHex hex) && ok
    ok := (← checkNat "aggregation-c entry" pinnedAggrCEntry entry) && ok
  if checkInnerKeyPins keysText then
    IO.println s!"OK   ep1Allowed: 80 bytes pinned and consistent"
  else
    IO.eprintln s!"FAIL checkInnerKeyPins failed on {opts.keysPath}"
    ok := false
  if checkOuterMetaPins metaText then
    IO.println s!"OK   outer-meta.json hop pins: hop1={pinnedTiling2Hop1VkDigest.toHex}, hop2={pinnedTiling2Hop2VkDigest.toHex}, hop3={pinnedTiling2Hop3VkDigest.toHex}"
  else
    IO.eprintln s!"FAIL checkOuterMetaPins failed on {opts.metaPath}"
    ok := false
  if ok then
    IO.println "ep1-claim-pins: PASS"
    return 0
  else
    IO.eprintln "ep1-claim-pins: FAIL"
    return 1

end Scripts.CheckEp1ClaimPins

def main (args : List String) : IO UInt32 :=
  Scripts.CheckEp1ClaimPins.run args
