import Lean.Data.Json
import Ix.Address.Pure
import Ix.Diagnostics.Report
import Ix.Cert.MultiStark.OuterTiling2Meta
import Ix.Cli.StarkShrinker
import Ix.Cli.BatchVerifier
import Ix.Cli.Options

/-! # Track W1-D Tests: Typed `IxON` Diagnostics, `ArtifactPin` & Fail-Closed CLI Pins

Verifies:
1. `Ix.Diagnostics.Report`: canonical `E9 0F 00 06` round-trip, generation-time UTF-8-safe
   truncation (`SHOWN_CAP = 4096`, `GOAL_CAP = 65536`) with `abridged := true`, strict
   negative controls (bad header/version, trailing bytes, invalid UTF-8, oversized fields),
   and pure human-text formatting.
2. `Ix.Cert.MultiStark.OuterTiling2Meta`: canonical `E9 12 00 06` `ArtifactPin` round-trip,
   bit-for-bit equality against committed `tools/ep1-tiling2/outer-meta.json`,
   `tools/ep1-tiling2/manifest.json`, and real BLAKE3 digests of all 6 `.vk` files +
   `outer-meta.json`.
3. `Ix.Cli.StarkShrinker`: fail-closed negative tests for missing/`null`/corrupt `hop_pins`
   (`StarkShrinker.lean:438` regression), missing `tiling2_claim_shape`, ragged template rows,
   uppercase hex digests, 9-hop chains, 2-hop non-root entrypoints, `bundledTiling2Pin` without
   runtime JSON parsing, and `parseTiling2PinnedMetaBytes` preferring `IxON` `E9 12 00 06`.
4. `Ix.Cli.BatchVerifier` & `Ix.Cli.Options`: R24 banner synchronization and `--ixon` flag. -/

namespace Tests.Ix.DiagnosticsAndPins

open Ix.Diagnostics
open Ix.Cert.MultiStark.OuterTiling2Meta
open Ix.Cli

private def assertTrue (label : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw (IO.userError s!"[diagnostics-and-pins] FAIL: {label}")

private def hasSub (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def isOkEq [BEq α] (x : Except String α) (want : α) : Bool :=
  match x with
  | .ok v => v == want
  | .error _ => false

private def isErr (x : Except String α) : Bool :=
  !x.isOk

private def checkReportCodec : IO Unit := do
  let r := VerifyReport.mkCapped .accepted 0 "ix verify" "proof.bin"
    (some "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef")
    "ok: verified\n  theorem: none" #[
      Diagnostic.mkCapped .info .ok "proof.bin" "accepted" none,
      Diagnostic.mkCapped .warning .devOnlyNotice "cli" "unicode check: café 🦀" (some "use release")
    ]
  assertTrue "report isWithinCaps" r.isWithinCaps
  assertTrue "report not abridged" (!r.abridged)
  let enc := r.encode
  assertTrue "report E9 0F 00 06 header" (isToolReportHeader enc)
  assertTrue "report decode(encode) == ok" (isOkEq (VerifyReport.decode enc) r)
  assertTrue "report encodeChecked matches encode" (isOkEq r.encodeChecked enc)
  -- Human text formatter over Lean struct (no JSON braces).
  let txt := r.formatText
  assertTrue "formatText has outcome" (hasSub txt "accepted")
  assertTrue "formatText has claim digest" (hasSub txt "0123456789abcdef")
  assertTrue "formatText has warning tag" (hasSub txt "[warning/dev-only-notice]")
  assertTrue "formatText has hint" (hasSub txt "hint: use release")
  assertTrue "formatText has no JSON object brace" (!txt.startsWith "{")
  -- Generation-time truncation: SHOWN_CAP = 4096 and GOAL_CAP = 65536.
  let longShown := String.ofList (List.replicate (SHOWN_CAP + 500) 'x')
  let longGoal := String.ofList (List.replicate (GOAL_CAP + 1024) 'g')
  let rCap := VerifyReport.mkCapped .rejected 1 "ix verify" longShown none longGoal #[
    Diagnostic.mkCapped .error .verifierRejected "subj" longShown (some longShown)
  ]
  assertTrue "capped report isWithinCaps" rCap.isWithinCaps
  assertTrue "capped report sets abridged" rCap.abridged
  assertTrue "capped target == SHOWN_CAP" (rCap.target.toUTF8.size == SHOWN_CAP)
  assertTrue "capped statement == GOAL_CAP" (rCap.statement.toUTF8.size == GOAL_CAP)
  assertTrue "capped diag abridged" (rCap.diagnostics[0]!.abridged)
  assertTrue "capped diag msg == SHOWN_CAP" (rCap.diagnostics[0]!.message.toUTF8.size == SHOWN_CAP)
  assertTrue "capped diag hint == SHOWN_CAP" (rCap.diagnostics[0]!.hint.map (·.toUTF8.size) == some SHOWN_CAP)
  assertTrue "capped report round-trips" (isOkEq (VerifyReport.decode rCap.encode) rCap)
  assertTrue "capped formatText marks [abridged]" (hasSub rCap.formatText "[abridged]")
  -- Uncapped oversized report rejected by encodeChecked.
  let rawOver : VerifyReport := {
    outcome := .rejected, exitCode := 1, tool := "ix verify", target := "x",
    statement := longGoal
  }
  assertTrue "encodeChecked rejects oversized statement" (isErr rawOver.encodeChecked)
  -- 4-byte UTF-8 emoji ('🦀' = F0 9F A6 80) truncation never splits a codepoint.
  let crabs := String.ofList (List.replicate 1030 '🦀')
  let (crabCut, crabAb) := truncateUtf8Bytes crabs (SHOWN_CAP - 1)
  assertTrue "emoji truncated sets abridged" crabAb
  assertTrue "emoji truncated aligned to 4-byte boundary" (crabCut.toUTF8.size == SHOWN_CAP - 4)
  -- Negative decode controls.
  assertTrue "reject trailing byte" (isErr (VerifyReport.decode (enc.push 0x00)))
  assertTrue "reject truncated header" (isErr (VerifyReport.decode ⟨#[0xE9, 0x0F, 0x00]⟩))
  assertTrue "reject wrong tag E9 0E" (isErr (VerifyReport.decode ⟨#[0xE9, 0x0E, 0x00, 0x06]⟩))
  assertTrue "reject wrong version 00 07" (isErr (VerifyReport.decode ⟨#[0xE9, 0x0F, 0x00, 0x07]⟩))
  assertTrue "reject wrong version 01 00" (isErr (VerifyReport.decode ⟨#[0xE9, 0x0F, 0x01, 0x00]⟩))
  assertTrue "reject wrong ToolReportKind byte 4"
    (isErr (VerifyReport.decode (enc.set! 4 1)))
  assertTrue "reject unknown outcome tag"
    (isErr (VerifyReport.decode (enc.set! 5 9)))
  -- Corrupt one byte in `tool` UTF-8 with invalid continuation byte 0xFF.
  let utf8Sample := (VerifyReport.mkCapped .accepted 0 "abcd" "t").encode
  -- Header(4) + kind(1) + outcome(1) + exitCode(1) + len(4) = offset 11 is first byte of `tool`.
  assertTrue "reject invalid UTF-8"
    (isErr (VerifyReport.decode (utf8Sample.set! 11 0xFF)))

private def checkOuterMetaMatchesDisk : IO Unit := do
  -- 1. ArtifactPin E9 12 00 06 codec round-trip + negative controls.
  let encMeta ← IO.ofExcept (encodeTiling2Meta committedOuterMeta)
  assertTrue "meta has E9 12 00 06 header" (isArtifactPinHeader encMeta)
  assertTrue "meta round-trip" (isOkEq (decodeTiling2Meta encMeta) committedOuterMeta)
  assertTrue "meta rejects trailing byte" (isErr (decodeTiling2Meta (encMeta.push 0x00)))
  assertTrue "meta rejects wrong header" (isErr (decodeTiling2Meta ⟨#[0xE9, 0x11, 0x00, 0x06]⟩))
  let digPin := ArtifactPin.digestPin "ixvm-c" (ByteArray.mk (Array.replicate 32 0xAB)) (some 0)
  let encDig ← IO.ofExcept (encodeArtifactPin digPin)
  assertTrue "digestPin round-trip" (isOkEq (decodeArtifactPin encDig) digPin)
  assertTrue "digestPin wrong tag rejected by decodeTiling2Meta" (isErr (decodeTiling2Meta encDig))
  let badDigest := ArtifactPin.digestPin "bad" (ByteArray.mk (Array.replicate 31 0x01)) none
  assertTrue "encodeArtifactPin rejects 31-byte digest" (isErr (encodeArtifactPin badDigest))
  let encMan ← IO.ofExcept (encodeArtifactPin (.tiling2Manifest committedManifest))
  assertTrue "manifest round-trip"
    (isOkEq (decodeArtifactPin encMan) (.tiling2Manifest committedManifest))
  -- 2. Compare committedOuterMeta bit-for-bit against tools/ep1-tiling2/outer-meta.json.
  let metaPath : System.FilePath := "tools/ep1-tiling2/outer-meta.json"
  let metaRaw ← IO.FS.readBinFile metaPath
  let metaHashHex := toString (AddressV05.blake3Pure metaRaw)
  assertTrue s!"outer-meta.json BLAKE3 matches committedManifest ({metaHashHex})"
    (metaHashHex == bytesToHex committedManifest.metaDigest)
  let some metaText := String.fromUTF8? metaRaw
    | throw (IO.userError "outer-meta.json is not valid UTF-8")
  let parsedMeta ← IO.ofExcept (StarkShrinker.parseTiling2PinnedMeta metaText)
  let expectedCheck := StarkShrinker.toOuterTiling2ClaimCheck committedOuterMeta
  assertTrue "committedOuterMeta matches outer-meta.json bit-for-bit"
    (parsedMeta == expectedCheck)
  -- 3. Compare committedManifest & bundledTiling2Pin against tools/ep1-tiling2/manifest.json and .vk files.
  let manText ← IO.FS.readFile "tools/ep1-tiling2/manifest.json"
  let manJson ← IO.ofExcept (Lean.Json.parse manText)
  let jsonHops ← IO.ofExcept (manJson.getObjValAs? Nat "hops")
  assertTrue "manifest hops == 4" (jsonHops == committedManifest.hops && jsonHops == 4)
  let entriesJson ← IO.ofExcept (manJson.getObjVal? "entries")
  for (isZk, profile) in [
      (false, "balanced-lb5"), (false, "compact-lb5"), (false, "fast-lb5"),
      (true, "balanced-lb5"), (true, "compact-lb5"), (true, "fast-lb5")] do
    let key := s!"{if isZk then "stark-zk" else "stark"}-{profile}"
    let bPin ← IO.ofExcept (StarkShrinker.bundledTiling2Pin 4 isZk profile)
    let entry ← IO.ofExcept (entriesJson.getObjVal? key)
    let vkFile ← IO.ofExcept (entry.getObjValAs? String "vk_file")
    let vkHex ← IO.ofExcept (entry.getObjValAs? String "vk_blake3")
    assertTrue s!"manifest {key} vk_file matches" (bPin.vkFile == vkFile)
    assertTrue s!"manifest {key} vk_blake3 matches" (toString bPin.vkDigest == vkHex)
    let vkBytes ← IO.FS.readBinFile ("tools/ep1-tiling2" / vkFile)
    let actualVkHex := toString (AddressV05.blake3Pure vkBytes)
    assertTrue s!"on-disk {vkFile} BLAKE3 matches committed pin" (actualVkHex == vkHex)
  assertTrue "bundledTiling2Pin rejects wrong hops"
    (isErr (StarkShrinker.bundledTiling2Pin 3 false "compact-lb5"))
  assertTrue "bundledTiling2Pin rejects unknown profile"
    (isErr (StarkShrinker.bundledTiling2Pin 4 false "bogus"))

private def checkFailClosedMetaParser : IO Unit := do
  let z := String.ofList (List.replicate 64 '0')
  let zUpper := String.ofList (List.replicate 64 'A')
  -- Valid 1-hop requires explicit empty `"hop_pins": []`.
  let valid1Hop :=
    "{\"entrypoint\":\"MultiStark::verify_multi_stark_proof\",\"shard_width\":4," ++
    "\"request_template\":[[1,0,0,0]],\"hop_pins\":[]}"
  assertTrue "explicit hop_pins: [] succeeds"
    (StarkShrinker.parseTiling2PinnedMeta valid1Hop).isOk
  -- Regression tests for StarkShrinker.lean:438 (`| .error _ => pure []`) and :411.
  let missingHopPins :=
    "{\"entrypoint\":\"MultiStark::verify_multi_stark_proof\",\"shard_width\":4," ++
    "\"request_template\":[[1,0,0,0]]}"
  assertTrue "missing hop_pins MUST fail closed"
    (isErr (StarkShrinker.parseTiling2PinnedMeta missingHopPins))
  let nullHopPins :=
    "{\"entrypoint\":\"MultiStark::verify_multi_stark_proof\",\"shard_width\":4," ++
    "\"request_template\":[[1,0,0,0]],\"hop_pins\":null}"
  assertTrue "null hop_pins MUST fail closed"
    (isErr (StarkShrinker.parseTiling2PinnedMeta nullHopPins))
  let corruptHopPins :=
    "{\"entrypoint\":\"FixedHop::verify_root\",\"shard_width\":4," ++
    "\"request_template\":[[1,0,0,0]],\"hop_pins\":\"bad\"}"
  assertTrue "non-array hop_pins MUST fail closed"
    (isErr (StarkShrinker.parseTiling2PinnedMeta corruptHopPins))
  let missingShape :=
    "{\"entrypoint\":\"FixedHop::verify_root\",\"shard_width\":4," ++
    "\"request_template\":[[1,0,0,0]]," ++
    "\"hop_pins\":[{\"vk_digest\":\"" ++ z ++ "\",\"entry_call_channel\":1,\"entry_fn_index\":0}]}"
  assertTrue "missing tiling2_claim_shape MUST fail closed"
    (isErr (StarkShrinker.parseTiling2PinnedMeta missingShape))
  let upperVk :=
    "{\"entrypoint\":\"FixedHop::verify_root\",\"shard_width\":4," ++
    "\"request_template\":[[1,0,0,0]]," ++
    "\"hop_pins\":[{\"vk_digest\":\"" ++ zUpper ++ "\",\"entry_call_channel\":1,\"entry_fn_index\":0,\"tiling2_claim_shape\":null}]}"
  assertTrue "uppercase vk_digest MUST fail closed"
    (isErr (StarkShrinker.parseTiling2PinnedMeta upperVk))
  let raggedRow :=
    "{\"entrypoint\":\"MultiStark::verify_multi_stark_proof\",\"shard_width\":4," ++
    "\"request_template\":[[1,0,0]],\"hop_pins\":[]}"
  assertTrue "ragged request_template row MUST fail closed"
    (isErr (StarkShrinker.parseTiling2PinnedMeta raggedRow))
  let mkHop (h : String) :=
    "{\"vk_digest\":\"" ++ h ++ "\",\"entry_call_channel\":1,\"entry_fn_index\":0,\"tiling2_claim_shape\":null}"
  let nineHop :=
    "{\"entrypoint\":\"FixedHop::verify_root\",\"shard_width\":4,\"request_template\":[[1,0,0,0]]," ++
    "\"hop_pins\":[" ++ ",".intercalate (List.replicate 8 (mkHop z)) ++ "]}"
  assertTrue "9-hop MUST fail closed"
    (isErr (StarkShrinker.parseTiling2PinnedMeta nineHop))
  let twoHopNonRoot :=
    "{\"entrypoint\":\"MultiStark::verify_multi_stark_proof\",\"shard_width\":4,\"request_template\":[[1,0,0,0]]," ++
    "\"hop_pins\":[" ++ mkHop z ++ "]}"
  assertTrue "2-hop non-root entrypoint MUST fail closed"
    (isErr (StarkShrinker.parseTiling2PinnedMeta twoHopNonRoot))
  -- `parseTiling2PinnedMetaBytes` prefers IxON E9 12 00 06 and fails closed on corrupt header.
  let encMeta ← IO.ofExcept (encodeTiling2Meta committedOuterMeta)
  match StarkShrinker.parseTiling2PinnedMetaBytes encMeta with
  | .ok (chk, some typed) =>
    assertTrue "parseTiling2PinnedMetaBytes returns typed meta" (typed == committedOuterMeta)
    assertTrue "parseTiling2PinnedMetaBytes check matches"
      (chk == StarkShrinker.toOuterTiling2ClaimCheck committedOuterMeta)
  | _ => throw (IO.userError "[diagnostics-and-pins] FAIL: parseTiling2PinnedMetaBytes rejected valid E9 12")
  assertTrue "corrupt E9 12 header does not fall back to JSON"
    (isErr (StarkShrinker.parseTiling2PinnedMetaBytes ⟨#[0xE9, 0x12, 0x00, 0x06, 0xFF]⟩))

private def checkBannersAndFlags : IO Unit := do
  assertTrue "ixonFlag name is ixon" (Options.ixonFlag.longName == "ixon")
  assertTrue "outerLeanNotice cites R24 with open Relativized R hypothesis and without --1hop"
    (hasSub BatchVerifier.outerLeanNotice "multiHopShrink_relativized_pcd" &&
     hasSub BatchVerifier.outerLeanNotice "open Relativized R hypothesis" &&
     hasSub BatchVerifier.outerLeanNotice "ixAggr_oracleGate_pcd_bits_123_rom_charged_closed" &&
     !hasSub BatchVerifier.outerLeanNotice "discharge recursion unconditionally" &&
     !hasSub BatchVerifier.outerLeanNotice "--1hop")
  assertTrue "outerZkNotice cites R24 with open Relativized R hypothesis and without --1hop"
    (hasSub BatchVerifier.outerZkNotice "multiHopShrink_relativized_pcd" &&
     hasSub BatchVerifier.outerZkNotice "open Relativized R hypothesis" &&
     hasSub BatchVerifier.outerZkNotice "ixAggr_oracleGate_pcd_bits_123_rom_charged_closed" &&
     !hasSub BatchVerifier.outerZkNotice "discharge recursion unconditionally" &&
     !hasSub BatchVerifier.outerZkNotice "--1hop")
  assertTrue "outerDevKeysNotice withholds production claims"
    (!hasSub BatchVerifier.outerDevKeysNotice "124" &&
     !hasSub BatchVerifier.outerDevKeysNotice "123.7")

def run : IO UInt32 := do
  checkReportCodec
  checkOuterMetaMatchesDisk
  checkFailClosedMetaParser
  checkBannersAndFlags
  IO.println "[diagnostics-and-pins] all checks passed."
  return 0

end Tests.Ix.DiagnosticsAndPins
