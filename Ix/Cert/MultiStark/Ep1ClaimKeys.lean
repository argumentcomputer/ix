import Lean.Data.Json
import Lean.Elab.Command
import FormalAiurKeys
import FormalTiling2Keys
import Ix.Cli.FormalKeys
import Ix.Cert.ProgramBridge.ShrinkerVk
import Ix.Cert.MultiStark.Ep1Claim
import Ix.Cert.MultiStark.OuterClaimTiling2Pinned

/-! # Compile-Time Endpoint 1 Claim Pin Guards (`Ix.Cert.MultiStark.Ep1ClaimKeys`)

Compile-time consistency checks linking the Mathlib-free, grounded-compile Endpoint 1 constants in
`Ix.Cert.MultiStark.Ep1Claim` and `Ix.Cert.MultiStark.OuterClaimTiling2Pinned` (and the reused
terminal outer VK digests in `Ix.Cert.MultiStark.OuterTiling2CompiledPinned`) to:
- `Ix.Cert.ProgramBridge.recursionEntryIndex` (`ep1RecursionEntryIndex_eq_shrinker`);
- `Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain`
  (`compressWrapDomain_eq_statementDomain`);
- `tools/formal-aiur.keys` embedded at build time via `FormalAiurKeys` (`Ix.FormalAiurKeys.text`),
  parsed with `Ix.Cli.FormalKeys.parse` and cross-checked against
  `Ix.Cli.FormalKeys.pinnedCompiledFixedAllowedBlob?`;
- `tools/ep1-tiling2/manifest.json` embedded at build time via `FormalTiling2Keys`
  (`Ix.FormalTiling2Keys.text`), checking `hops`, `meta_file`, and the `stark-compact-lb5` and
  `stark-balanced-lb5` `vk_blake3` digests.

## Why `outer-meta.json` is checked at runtime
`FormalTiling2Keys.lean` embeds only `tools/ep1-tiling2/manifest.json` (the only file under
`tools/ep1-tiling2/` listed in `lakefile.lean`'s `input_file` `needs` and `flake.nix`'s `leanSrc`);
`tools/ep1-tiling2/outer-meta.json` is not embedded there. A bare `include_str` pointing at
`outer-meta.json` would bypass Lake's rebuild trace and would fail in Nix builds whose `leanSrc`
excludes that file. Accordingly, `ep1Tiling2HopPins`, `ep1Tiling2Hop{1,2,3}VkDigest`, and
`ep1Tiling2TerminalSpec` are validated against `tools/ep1-tiling2/outer-meta.json` — and
`outer-meta.json`'s BLAKE3 digest is validated against `manifest.json`'s `meta_blake3` — at
runtime by `Scripts/CheckEp1ClaimPins.lean`.

This module stays free of `IxVM_A*` and `IxCC*` imports and uses only kernel-checked proofs,
`#guard` checks, and an elaboration-time `run_cmd` check (no `native_decide`, `bv_decide`,
`sorry`, or `axiom`). -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.Ep1ClaimKeys

open CertiFri.P3
open Ix.Cli
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled

/-! ## Kernel-Checked Equalities -/

/-- `Ep1Claim.ep1RecursionEntryIndex` coincides definitionally with
`Ix.Cert.ProgramBridge.recursionEntryIndex` (`0`). -/
theorem ep1RecursionEntryIndex_eq_shrinker :
    Ep1Claim.ep1RecursionEntryIndex = Ix.Cert.ProgramBridge.recursionEntryIndex := rfl

/-- `Ep1Claim.pinnedIxvmCEntry` is `0`. -/
theorem pinnedIxvmCEntry_eq_zero : Ep1Claim.pinnedIxvmCEntry = 0 := rfl

/-- `Ep1Claim.pinnedAggrCEntry` is `0`. -/
theorem pinnedAggrCEntry_eq_zero : Ep1Claim.pinnedAggrCEntry = 0 := rfl

/-- Re-export of `OuterCompiled.compressWrapDomain32_eq_statementDomain`: the literal 20-byte
prefix `compressWrapDomain32` equals `OuterCompact.compressWrapStatementDomain`. -/
theorem compressWrapDomain_eq_statementDomain :
    OuterCompiled.compressWrapDomain32 = OuterCompact.compressWrapStatementDomain :=
  OuterCompiled.compressWrapDomain32_eq_statementDomain

/-- Hex check of `Ep1Claim.pinnedIxvmCVkDigest` against the `ixvm-c` line of
`tools/formal-aiur.keys`. -/
theorem pinnedIxvmCVkDigest_ofHex :
    Digest.ofHex?
      "01c2e01701a71d4749b8f9682d47535cade7684b1428f4a49c5bb84553545370" =
      some Ep1Claim.pinnedIxvmCVkDigest := by
  decide

/-- Hex check of `Ep1Claim.pinnedAggrCVkDigest` against the `aggregation-c` line of
`tools/formal-aiur.keys`. -/
theorem pinnedAggrCVkDigest_ofHex :
    Digest.ofHex?
      "ca239dd4e6eab14bab8d8364ee075b1c10a1a33c16d6ebb4c8677e222f4e7d26" =
      some Ep1Claim.pinnedAggrCVkDigest := by
  decide

/-! ## Embedded `tools/formal-aiur.keys` Guards -/

private def checkEmbeddedFormalKeys : Bool :=
  match FormalKeys.parse Ix.FormalAiurKeys.text with
  | .error _ => false
  | .ok pins =>
    match pins.find? (·.program == FormalKeys.compiledIxvmProgram),
          pins.find? (·.program == FormalKeys.compiledAggrProgram) with
    | some ixvmPin, some aggrPin =>
      let hexAndEntryOk :=
        ixvmPin.key == Ep1Claim.pinnedIxvmCVkDigest.toHex &&
        ixvmPin.entry == some 0 &&
        ixvmPin.entry == some Ep1Claim.pinnedIxvmCEntry &&
        aggrPin.key == Ep1Claim.pinnedAggrCVkDigest.toHex &&
        aggrPin.entry == some 0 &&
        aggrPin.entry == some Ep1Claim.pinnedAggrCEntry
      match ixvmPin.entry, aggrPin.entry,
            Address.fromString ixvmPin.key, Address.fromString aggrPin.key with
      | some ixvmIdx, some aggrIdx, some ixvmAddr, some aggrAddr =>
        let allowed := Aggr.allowedOfDigests ixvmAddr.hash ixvmIdx aggrAddr.hash aggrIdx
        hexAndEntryOk &&
          allowed == Ep1Claim.ep1Allowed &&
          allowed == Ep1Claim.ep1Allowed32 &&
          Ep1Claim.ep1Allowed == Ep1Claim.ep1Allowed32
      | _, _, _, _ => false
    | _, _ => false

#guard checkEmbeddedFormalKeys == true

run_cmd do
  let blob? ← FormalKeys.pinnedCompiledFixedAllowedBlob?
  match blob? with
  | none =>
    throwError "Ix.Cli.FormalKeys.pinnedCompiledFixedAllowedBlob? returned none"
  | some blob =>
    unless blob == Ep1Claim.ep1Allowed do
      throwError "Ix.Cli.FormalKeys.pinnedCompiledFixedAllowedBlob? does not match Ep1Claim.ep1Allowed"
    unless blob == Ep1Claim.ep1Allowed32 do
      throwError "Ix.Cli.FormalKeys.pinnedCompiledFixedAllowedBlob? does not match Ep1Claim.ep1Allowed32"

/-! ## Embedded `tools/ep1-tiling2/manifest.json` and 4-Hop Metadata Guards

`outer-meta.json` is not embedded in `FormalTiling2Keys.lean`; full comparison of
`ep1Tiling2HopPins` and `ep1Tiling2TerminalSpec` against `tools/ep1-tiling2/outer-meta.json`
(and `meta_blake3`) runs in `Scripts/CheckEp1ClaimPins.lean`. -/

private def checkEmbeddedTiling2Manifest : Bool :=
  match Lean.Json.parse Ix.FormalTiling2Keys.text with
  | .error _ => false
  | .ok j =>
    match j.getObjValAs? Nat "hops",
          j.getObjValAs? String "meta_file",
          j.getObjVal? "entries" with
    | .ok hops, .ok metaFile, .ok entries =>
      match entries.getObjVal? "stark-compact-lb5" >>= (·.getObjValAs? String "vk_blake3"),
            entries.getObjVal? "stark-balanced-lb5" >>= (·.getObjValAs? String "vk_blake3") with
      | .ok compactHex, .ok balancedHex =>
        hops == 4 &&
        hops == OuterCompiled.ep1Tiling2HopPins.length + 1 &&
        metaFile == "outer-meta.json" &&
        compactHex == OuterCompiled.pinnedTiling2CompactVkDigest.toHex &&
        balancedHex == OuterCompiled.pinnedTiling2BalancedVkDigest.toHex
      | _, _ => false
    | _, _, _ => false

#guard checkEmbeddedTiling2Manifest == true

#guard OuterCompiled.ep1Tiling2Hop1VkDigest.toHex ==
  "836727cfe1aed549aa927e934cc53056d41e7a448a37be92ca8833a5faefd8f1"

#guard OuterCompiled.ep1Tiling2Hop2VkDigest.toHex ==
  "dc10d7b3bbd221a03d23dc63a9c31baf2d8174e038f6ce6facd6a7bc4a0da9e9"

#guard OuterCompiled.ep1Tiling2Hop3VkDigest.toHex ==
  "7e092b272b9838cdccd149047859534b0b76714d570d735ee8b4b0f7e57787fe"

#guard OuterCompiled.ep1Tiling2HopPins.length == 3

private def checkOuterClaimsEmpty : Bool :=
  let innerVk := Ep1Claim.digestBytes Ep1Claim.pinnedAggrCVkDigest
  let stmt := CertiFri.P3.blake3 (Ep1Claim.ep1Statement ByteArray.empty)
  OuterCompact.outerClaimOkWideWithEntry Ep1Claim.ep1RecursionEntryIndex
      (Ep1Claim.ep1OuterClaims32 ByteArray.empty) innerVk stmt &&
    OuterCompact.outerClaimOkTiling2Checked OuterCompiled.ep1Tiling2TerminalSpec true
      OuterCompiled.ep1Tiling2HopPins (OuterCompiled.ep1Tiling2OuterClaims32 ByteArray.empty)
      innerVk stmt

#guard checkOuterClaimsEmpty == true

/-! ## Axiom Guards -/

/-- info: 'Ix.Cert.MultiStark.Ep1ClaimKeys.ep1RecursionEntryIndex_eq_shrinker' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ep1RecursionEntryIndex_eq_shrinker

/-- info: 'Ix.Cert.MultiStark.Ep1ClaimKeys.pinnedIxvmCEntry_eq_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedIxvmCEntry_eq_zero

/-- info: 'Ix.Cert.MultiStark.Ep1ClaimKeys.pinnedAggrCEntry_eq_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedAggrCEntry_eq_zero

/-- info: 'Ix.Cert.MultiStark.Ep1ClaimKeys.compressWrapDomain_eq_statementDomain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapDomain_eq_statementDomain

/-- info: 'Ix.Cert.MultiStark.Ep1ClaimKeys.pinnedIxvmCVkDigest_ofHex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedIxvmCVkDigest_ofHex

/-- info: 'Ix.Cert.MultiStark.Ep1ClaimKeys.pinnedAggrCVkDigest_ofHex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedAggrCVkDigest_ofHex

end Ix.Cert.MultiStark.Ep1ClaimKeys
