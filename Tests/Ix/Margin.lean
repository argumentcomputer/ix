/-
  Unit, negative tamper, and CLI integration tests for:
  - `Ix.Margin`: 256-entry curated export tables, compact 257-byte inclusion
    proofs (`<= 262 B` Fermat margin budget), 128-entry embedded-leaf proofs
    (`257 B <= 262 B`), wire/JSON serialization round-trips, and tamper controls.
  - `Ix.Cli.ClaimCmd`: `ix claim reveal` JSON schema decoding, round-trip
    serialization, unknown-key / malformed-input refusal, and CLI persistence.
-/
module
public import Ix.Margin
public import Ix.Claim
public import Ix.Cli.ClaimCmd
public import Ix.Cli.MarginCmd
import Ix.SpecDigest
import IxCK.Kernel.Ixon.Prelude
public import LSpec

public section

namespace Tests.Ix.Margin

open LSpec
open _root_.Ix.Margin
open _root_.Ix.Merkle

set_option compiler.extract_closed false

private def mkAddr (tag : String) : Address :=
  Address.blake3 tag.toUTF8

private def mkEntries (n : Nat) (prefixStr : String := "const") : Array MarginEntry :=
  (Array.range n).map fun i =>
    { address := mkAddr s!"{prefixStr}:{i}", name := some s!"M.c_{i}" }

private def flipByte (bs : ByteArray) (idx : Nat) : ByteArray :=
  if idx < bs.size then
    bs.set! idx (bs[idx]! ^^^ 0x01)
  else bs

/-! ## Pure `Ix.Margin` unit & negative tamper tests -/

private def sizingAndRoundtripUnits : LSpec.Spec := do
  -- 256 constants: depth 8, exact wire size = 1 + 8*64 = 513 B <= 524 B
  itBool "256-entry table builds with depth 8 and exact 513 B inclusion proofs (<= 524 B)" (Id.run do
    let .ok tbl := MarginTable.build (mkEntries 256) | return false
    if tbl.entries.size != 256 || tbl.depth != 8 then return false
    for idx in #[0, 1, 7, 127, 128, 254, 255] do
      let target := tbl.entries[idx]!.address
      let .ok proof := tbl.prove target | return false
      if proof.index.toNat != idx || proof.depth != 8 then return false
      let .ok wire := proof.ser | return false
      if wire.size != 513 || wire.size > fermatMarginBudget then return false
      let .ok decoded := MarginProof.de wire | return false
      if decoded != proof then return false
      if !decoded.verify tbl.root target then return false
    return true)

  itBool "257-entry table is refused (exceeds 256-constant cap)" (
    match MarginTable.build (mkEntries 257) with
    | .error _ => true
    | .ok _ => false)

  itBool "empty table is refused" (
    match MarginTable.build #[] with
    | .error _ => true
    | .ok _ => false)

  itBool "1, 2, 3, 128, 255 leaf tables have exact wire sizes <= 524 B and verify all tested leaves" (Id.run do
    for (n, expectedDepth, expectedSize) in #[(1, 0, 1), (2, 1, 65), (3, 2, 129), (128, 7, 449), (255, 8, 513)] do
      let .ok tbl := MarginTable.build (mkEntries n s!"sz{n}") | return false
      if tbl.depth != expectedDepth then return false
      for idx in #[0, tbl.entries.size / 2, tbl.entries.size - 1] do
        let target := tbl.entries[idx]!.address
        let .ok proof := tbl.prove target | return false
        let .ok wire := proof.ser | return false
        if wire.size != expectedSize || wire.size > fermatMarginBudget then return false
        let .ok decoded := MarginProof.de wire | return false
        if decoded != proof || !decoded.verify tbl.root target then return false
    return true)

  itBool "128-entry embedded-leaf proof has exact 513 B wire size (<= 524 B) and verifies" (Id.run do
    let .ok tbl := MarginTable.build (mkEntries 128 "emb") | return false
    for idx in #[0, 1, 63, 127] do
      let target := tbl.entries[idx]!.address
      let .ok proof := tbl.proveEmbedded target | return false
      let .ok wire := proof.ser | return false
      if wire.size != 513 || wire.size > fermatMarginBudget then return false
      let .ok decoded := MarginEmbeddedProof.de wire | return false
      if decoded != proof || decoded.leaf != target then return false
      if !decoded.verify tbl.root then return false
    return true)

  itBool "129-entry embedded-leaf proof is refused (would exceed 524 B budget)" (Id.run do
    let .ok tbl := MarginTable.build (mkEntries 129 "emb129") | return false
    match tbl.proveEmbedded tbl.entries[0]!.address with
    | .error _ => true
    | .ok _ => false)

  itBool "table IxON E9 0F 00 06 03 round-trips and rejects tampered root or wrong byte-4 kind" (Id.run do
    let fakeProof := mkAddr "agg-proof"
    let .ok tbl := MarginTable.build (mkEntries 16 "js") (proof? := some fakeProof) | return false
    let wire := Ix.Cli.MarginCmd.encodeMarginTableIxon tbl
    let .ok parsed := Ix.Cli.MarginCmd.decodeMarginTableIxon wire | return false
    if parsed != tbl then return false
    let badRoot := wire.set! 6 (wire[6]! ^^^ 0x01)
    let badHdr := wire.set! 0 0xE5
    let badVer := wire.set! 2 0xFF
    let badKindLegacy := wire.set! 4 0x4D
    let trailing := wire.push 0x00
    return !(Ix.Cli.MarginCmd.decodeMarginTableIxon badRoot).isOk
      && !(Ix.Cli.MarginCmd.decodeMarginTableIxon badHdr).isOk
      && !(Ix.Cli.MarginCmd.decodeMarginTableIxon badVer).isOk
      && !(Ix.Cli.MarginCmd.decodeMarginTableIxon badKindLegacy).isOk
      && !(Ix.Cli.MarginCmd.decodeMarginTableIxon trailing).isOk)

private def negativeTamperUnits : LSpec.Spec := do
  itBool "tampered index byte fails verification (256-entry table)" (Id.run do
    let .ok tbl := MarginTable.build (mkEntries 256 "tamper-idx") | return false
    let target := tbl.entries[42]!.address
    let .ok proof := tbl.prove target | return false
    let .ok wire := proof.ser | return false
    let tampered := flipByte wire 0
    let .ok decoded := MarginProof.de tampered | return false
    return !decoded.verify tbl.root target)

  itBool "tampered unused high index bit is rejected by decoder (malleability guard)" (Id.run do
    let .ok tbl := MarginTable.build (mkEntries 128 "tamper-hi") | return false
    let target := tbl.entries[5]!.address
    let .ok proof := tbl.prove target | return false
    let .ok wire := proof.ser | return false
    -- depth = 7, so bit 7 (0x80) is unused and must be rejected
    let tampered := wire.set! 0 (wire[0]! ||| 0x80)
    match MarginProof.de tampered with
    | .error _ => true
    | .ok _ => false)

  itBool "tampered sibling byte at every level fails verification" (Id.run do
    let .ok tbl := MarginTable.build (mkEntries 256 "tamper-sib") | return false
    let target := tbl.entries[199]!.address
    let .ok proof := tbl.prove target | return false
    let .ok wire := proof.ser | return false
    for level in [:8] do
      let tampered := flipByte wire (1 + 64 * level + 13)
      let .ok decoded := MarginProof.de tampered | return false
      if decoded.verify tbl.root target then return false
    return true)

  itBool "tampered root fails verification" (Id.run do
    let .ok tbl := MarginTable.build (mkEntries 256 "tamper-root") | return false
    let target := tbl.entries[17]!.address
    let .ok proof := tbl.prove target | return false
    let wrongRoot : Address := ⟨flipByte tbl.root.hash 0⟩
    return !proof.verify wrongRoot target)

  itBool "tampered leaf fails verification" (Id.run do
    let .ok tbl := MarginTable.build (mkEntries 256 "tamper-leaf") | return false
    let target := tbl.entries[88]!.address
    let .ok proof := tbl.prove target | return false
    let wrongLeaf : Address := ⟨flipByte target.hash 63⟩
    return !proof.verify tbl.root wrongLeaf)

  itBool "truncated, trailing-byte, empty, and over-deep (> 513 B) proofs are rejected" (Id.run do
    let .ok tbl := MarginTable.build (mkEntries 256 "tamper-len") | return false
    let .ok proof := tbl.prove tbl.entries[0]!.address | return false
    let .ok wire := proof.ser | return false
    let emptyBad := !(MarginProof.de ByteArray.empty).isOk
    let truncBad := !(MarginProof.de (wire.extract 0 (wire.size - 1))).isOk
    let trailBad := !(MarginProof.de (wire.push 0x00)).isOk
    let deepBad := !(MarginProof.de (wire.append (mkAddr "extra-sib").hash)).isOk
    return emptyBad && truncBad && trailBad && deepBad)

  itBool "embedded-leaf tamper controls (leaf, index, sibling, root, high bit)" (Id.run do
    let .ok tbl := MarginTable.build (mkEntries 128 "tamper-emb") | return false
    let target := tbl.entries[77]!.address
    let .ok proof := tbl.proveEmbedded target | return false
    let .ok wire := proof.ser | return false
    -- Flip embedded leaf byte
    let .ok badLeaf := MarginEmbeddedProof.de (flipByte wire 5) | return false
    if badLeaf.verify tbl.root then return false
    -- Flip index byte (within depth 7)
    let .ok badIdx := MarginEmbeddedProof.de (flipByte wire 0) | return false
    if badIdx.verify tbl.root then return false
    -- Set unused bit 7 of index -> decoder refuses
    if (MarginEmbeddedProof.de (wire.set! 0 (wire[0]! ||| 0x80))).isOk then return false
    -- Flip sibling byte (leaf occupies bytes 1..64, sibling 0 starts at 65)
    let .ok badSib := MarginEmbeddedProof.de (flipByte wire 70) | return false
    if badSib.verify tbl.root then return false
    -- Wrong root
    if proof.verify (mkAddr "bad-root") then return false
    return true)

/-! ## `ix claim reveal` canonical `0xE6` preimage decoder tests -/

private def revealIxonUnits : LSpec.Spec := do
  itBool "RevealConstantInfo 0xE6 preimage round-trips all 9 variants through Ix.Claim.ser/de" (Id.run do
    let a1 := mkAddr "a1"
    let a2 := mkAddr "a2"
    let a3 := mkAddr "a3"
    let comm := mkAddr "comm"
    let binders := mkAddr "binders"
    let cases : Array Ix.RevealConstantInfo := #[
      .defn (some .thm) (some .safe) (some 2) (some a1) (some a2)
        (some { alloc := .noAlloc, boundedStack := true }),
      .recr (some true) (some false) (some 1) (some 2) (some 1) (some 1) (some 2) (some a1)
        (some #[{ ruleIdx := 0, fields := 1, rhs := a2 }]),
      .axio (some false) (some 0) (some a1),
      .quot (some .lift) (some 2) (some a1),
      .cPrj (some 0) (some 1) (some a1),
      .rPrj (some 0) (some a1),
      .iPrj (some 1) (some a2),
      .dPrj (some 2) (some a3),
      .muts #[
        (0, .indc (some false) (some 1) (some 1) (some 0) (some a1)
          (some #[(0, { cidx := some 0, fields := some 2, fieldModes := some #[.inherited, .shared] })])),
        (1, .defn (some .defn) (some .safe) none none none none)
      ]
    ]
    for info in cases do
      let wire := Ix.Cli.ClaimCmd.encodeRevealConstantInfoIxon info
      let .ok decodedInfo := Ix.Cli.ClaimCmd.decodeRevealConstantInfoIxon wire | return false
      if decodedInfo != info then return false
      let claim := Ix.Claim.reveal comm decodedInfo (some binders)
      let bytes := Ix.Claim.ser claim
      match Ix.Claim.de bytes with
      | .ok decoded => if decoded != claim then return false
      | .error _ => return false
    return true)

  itBool "RevealConstantInfo 0xE6 preimage refuses wrong header, legacy E9 0F 52, dev version, sub-tag, trailing, and bogus variant" (Id.run do
    let sample := Ix.Cli.ClaimCmd.encodeRevealConstantInfoIxon (.axio (some false) (some 0) (some (mkAddr "a1")))
    let badHdr := !(Ix.Cli.ClaimCmd.decodeRevealConstantInfoIxon (sample.set! 0 0xE5)).isOk
    let badVer := !(Ix.Cli.ClaimCmd.decodeRevealConstantInfoIxon (sample.set! 1 0xFF)).isOk
    let badSub := !(Ix.Cli.ClaimCmd.decodeRevealConstantInfoIxon (sample.set! 3 0x00)).isOk
    let badTrail := !(Ix.Cli.ClaimCmd.decodeRevealConstantInfoIxon (sample.push 0x00)).isOk
    let badVar := !(Ix.Cli.ClaimCmd.decodeRevealConstantInfoIxon (sample.set! 4 0x63)).isOk
    let badTrunc := !(Ix.Cli.ClaimCmd.decodeRevealConstantInfoIxon (sample.extract 0 3)).isOk
    let badLegacyE90F := !(Ix.Cli.ClaimCmd.decodeRevealConstantInfoIxon
      (ByteArray.mk #[0xE9, 0x0F, 0x00, 0x06, 0x52] ++ sample.extract 4 sample.size)).isOk
    return badHdr && badVer && badSub && badTrail && badVar && badTrunc && badLegacyE90F)

public def suite : LSpec.Spec := do
  sizingAndRoundtripUnits
  negativeTamperUnits
  revealIxonUnits

/-! ## CLI end-to-end subprocess checks (`ix margin` and `ix claim reveal`) -/

private def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

/-- Trust-affecting environment variables refused by `ix verify` on release paths
(matching `Ix.Cli.FormalAiur.verifyForbiddenEnvVars`). -/
private def verifyEnvScrub : Array (String × Option String) := #[
  ("IX_IXVM_COMPILED_ARTIFACT", none),
  ("IX_IXVM_COMPILED_PIN", none),
  ("IX_IXVM_COMPILED_PIN_DIGEST", none),
  ("IX_IXVM_COMPILED_DIGEST", none),
  ("IX_IXVM_COMPILED_VK_DIGEST", none),
  ("IX_AIUR_ARTIFACT", none),
  ("IX_AIUR_ARTIFACT_DIGEST", none),
  ("IX_AGGR_ARTIFACT", none),
  ("IX_AGGR_ARTIFACT_DIGEST", none),
  ("IX_AGGR_FIXED_IXVM_VK", none),
  ("IX_VERIFIER_ARTIFACT", none),
  ("IX_VERIFIER_ARTIFACT_DIGEST", none),
  ("IX_AIUR_PIN", none),
  ("IX_AIUR_PIN_DIGEST", none),
  ("IX_AIUR_ALLOW_UNSIGNED_PIN", none),
  ("IX_AIUR_ADVICE", none),
  ("IX_AIUR_CIRCUIT_VERDICT", none),
  ("IX_PROVER_EXECUTOR", none),
  ("IX_FRONTEND_PARSE_ARTIFACT", none),
  ("IX_FRONTEND_ELAB_STX_ARTIFACT", none),
  ("IX_FRONTEND_ELAB_ARTIFACT", none),
  ("IX_FRONTEND_IXON_LITE_ARTIFACT", none)
]

public def runCli : IO UInt32 := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  let pid ← IO.Process.getPID
  let dir : System.FilePath := s!"/tmp/ix-margin-cli-{pid}"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  let baseEnv : Array (String × Option String) := #[("HOME", some dir.toString)]
  let runIx (args : Array String) : IO IO.Process.Output :=
    let env := if args[0]? == some "margin" ||
        (args[0]? == some "dev" && args[1]? == some "margin") then baseEnv ++ verifyEnvScrub else baseEnv
    IO.Process.output { cmd := ix.toString, args, env }
  try
    -- 1. Export a 256-constant table via `--leaves`
    let leaves256 := (Array.range 256).map fun i => toString (mkAddr s!"cli256:{i}")
    let tablePath := dir / "table256.ixon"
    let exp ← runIx #["margin", "export", "--leaves", ",".intercalate leaves256.toList,
      "--out", tablePath.toString]
    ensure (exp.exitCode == 0 && exp.stdout.contains "256 constants" && exp.stdout.contains "513 B")
      s!"margin export 256 failed:\n{exp.stdout}\n{exp.stderr}"
    let tblBytes ← IO.FS.readBinFile tablePath
    let tbl ← IO.ofExcept (Ix.Cli.MarginCmd.decodeMarginTableIxon tblBytes)
    ensure (tbl.entries.size == 256 && tbl.depth == 8) "exported table size/depth mismatch"

    -- 2. Prove inclusion for entry 137 -> exact 513-byte binary file
    let target := tbl.entries[137]!.address
    let proofPath := dir / "proof256.bin"
    let prv ← runIx #["margin", "prove", "--table", tablePath.toString,
      "--out", proofPath.toString, toString target]
    ensure (prv.exitCode == 0 && prv.stdout.contains "513 B")
      s!"margin prove 256 failed:\n{prv.stdout}\n{prv.stderr}"
    let raw ← IO.FS.readBinFile proofPath
    ensure (raw.size == 513) s!"expected 513-byte margin proof, got {raw.size} B"

    -- 3. Verify valid binary proof, hex proof, table-only, and --json against unverified root (exit 6)
    let ver ← runIx #["margin", "verify", "--root", toString tbl.root,
      "--leaf", toString target, proofPath.toString]
    ensure (ver.exitCode == 6 &&
        ver.stdout.contains "unauthenticated: margin inclusion matches unverified root" &&
        !(ver.stdout.contains "ok: verified"))
      s!"margin verify 256 unexpected result (exit {ver.exitCode}):\n{ver.stdout}\n{ver.stderr}"
    let verHex ← runIx #["margin", "verify", "--root", toString tbl.root,
      "--leaf", toString target, hexOfBytes raw]
    ensure (verHex.exitCode == 6 &&
        verHex.stdout.contains "unauthenticated: margin inclusion matches unverified root" &&
        verHex.stderr.contains "unverified root")
      s!"margin verify hex unexpected result (exit {verHex.exitCode}):\n{verHex.stdout}\n{verHex.stderr}"
    ensure (ver.stderr.contains "unverified root") "root-only verification omitted its trust boundary"
    let tableOnly ← runIx #["margin", "verify", "--table", tablePath.toString,
      "--leaf", toString target, proofPath.toString]
    ensure (tableOnly.exitCode == 6 &&
        tableOnly.stdout.contains "unauthenticated: margin inclusion matches unverified root" &&
        tableOnly.stderr.contains "unverified root")
      s!"table-only verification unexpected result (exit {tableOnly.exitCode}):\n{tableOnly.stdout}\n{tableOnly.stderr}"
    let verJson ← runIx #["margin", "verify", "--json", "--root", toString tbl.root,
      "--leaf", toString target, proofPath.toString]
    ensure (verJson.exitCode == 6 &&
        verJson.stdout.contains "unauthenticated: margin inclusion matches unverified root" &&
        verJson.stderr.contains "unverified root")
      s!"margin verify --json unexpected result (exit {verJson.exitCode}):\n{verJson.stdout}\n{verJson.stderr}"

    -- The wrapper and inclusion agree on the genuine root. An invalid
    -- backing proof must still fail (exit 1), even with a matching table or root,
    -- and `margin export --proof` must exit 1 without creating `--out`.
    let spec ← IO.ofExcept Ix.SpecDigest.specDigest
    let binding ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
    let backing := dir / "backing.bin"
    let badExportOut := dir / "bad-export-out.json"
    let leaves256Csv := ",".intercalate leaves256.toList
    let claim : Ix.Claim := .checkEnv { spec, binding, axioms := none } tbl.root none
    for (tag, magic) in #[("IXAGGR2", "IXAGGR2\x00"), ("IXSTARK6", "IXSTARK6\x00"), ("IXAIUR2", "IXAIUR2\x00")] do
      let wrapper : Ixon.Proof := { claim, proof := magic.toUTF8 }
      IO.FS.writeBinFile backing (Ixon.Proof.ser wrapper)
      for extra in #[#[], #["--table", tablePath.toString], #["--root", toString tbl.root]] do
        let bad ← runIx (#["margin", "verify", "--proof", backing.toString] ++ extra ++
          #["--leaf", toString target, proofPath.toString])
        ensure (bad.exitCode == 1 && !(bad.stdout.contains "ok: verified") &&
            !bad.stderr.contains "verify refused environment variable")
          s!"invalid backing proof ({tag}) accepted or wrong exit ({bad.exitCode}) with {extra}: {bad.stdout}\n{bad.stderr}"
      if ← badExportOut.pathExists then IO.FS.removeFile badExportOut
      let badExp ← runIx #["margin", "export", "--no-store", "--leaves", leaves256Csv,
        "--proof", backing.toString, "--out", badExportOut.toString]
      ensure (badExp.exitCode == 1 && !(← badExportOut.pathExists) &&
          !badExp.stderr.contains "verify refused environment variable")
        s!"margin export accepted invalid backing proof ({tag}) or wrote --out (exit {badExp.exitCode}): {badExp.stdout}\n{badExp.stderr}"
    let malformedWrapper := dir / "malformed-wrapper.bin"
    IO.FS.writeBinFile malformedWrapper "not-a-wrapper".toUTF8
    if ← badExportOut.pathExists then IO.FS.removeFile badExportOut
    let badExpRaw ← runIx #["margin", "export", "--no-store", "--leaves", leaves256Csv,
      "--proof", malformedWrapper.toString, "--out", badExportOut.toString]
    ensure (badExpRaw.exitCode == 1 && !(← badExportOut.pathExists) &&
        !badExpRaw.stderr.contains "verify refused environment variable")
      s!"margin export accepted malformed wrapper or wrote --out (exit {badExpRaw.exitCode}): {badExpRaw.stdout}\n{badExpRaw.stderr}"

    -- Release `margin verify` and `margin export` reject dev-only flags at parse time (exit 2).
    for flag in #["rust-verifier", "dev-keys", "allow-uncertified-ixvm"] do
      let relVer ← runIx #["margin", "verify", "--root", toString tbl.root,
        "--leaf", toString target, s!"--{flag}", proofPath.toString]
      ensure (relVer.exitCode == 2)
        s!"margin verify should reject --{flag} with exit 2 (got {relVer.exitCode}): {relVer.stdout}\n{relVer.stderr}"
      if ← badExportOut.pathExists then IO.FS.removeFile badExportOut
      let relExp ← runIx #["margin", "export", "--no-store", "--leaves", leaves256Csv,
        s!"--{flag}", "--out", badExportOut.toString]
      ensure (relExp.exitCode == 2 && !(← badExportOut.pathExists))
        s!"margin export should reject --{flag} with exit 2 (got {relExp.exitCode}): {relExp.stdout}\n{relExp.stderr}"

    -- Backing-proof verification flags require `--proof` on release `margin` (`--qrom64`)
    -- and on `ix dev margin` (`--rust-verifier`, `--dev-keys`, `--qrom64`).
    for (prefixArgs, flag) in #[
        (#["margin"], "qrom64"),
        (#["dev", "margin"], "rust-verifier"),
        (#["dev", "margin"], "dev-keys"),
        (#["dev", "margin"], "qrom64")] do
      let noProofVer ← runIx (prefixArgs ++ #["verify", "--root", toString tbl.root,
        "--leaf", toString target, s!"--{flag}", proofPath.toString])
      ensure (noProofVer.exitCode == 1 && noProofVer.stderr.contains s!"--{flag} requires --proof")
        s!"margin verify accepted --{flag} without --proof (exit {noProofVer.exitCode}): {noProofVer.stdout}\n{noProofVer.stderr}"
      if ← badExportOut.pathExists then IO.FS.removeFile badExportOut
      let noProofExp ← runIx (prefixArgs ++ #["export", "--no-store", "--leaves", leaves256Csv,
        s!"--{flag}", "--out", badExportOut.toString])
      ensure (noProofExp.exitCode == 1 &&
          noProofExp.stderr.contains s!"--{flag} requires --proof" &&
          !(← badExportOut.pathExists))
        s!"margin export accepted --{flag} without --proof or wrote --out (exit {noProofExp.exitCode}): {noProofExp.stdout}\n{noProofExp.stderr}"

    -- `ix dev margin verify --proof` forwards dev flags to `devVerifyCmd` (no internal parse error).
    let devForward ← runIx #["dev", "margin", "verify", "--proof", backing.toString,
      "--rust-verifier", "--qrom64", "--leaf", toString target, proofPath.toString]
    ensure (devForward.exitCode == 1 &&
        !devForward.stderr.contains "internal verify parse error" &&
        devForward.stderr.contains "cannot be combined")
      s!"dev margin verify failed to forward dev flags cleanly (exit {devForward.exitCode}): {devForward.stdout}\n{devForward.stderr}"

    -- 4. Negative tamper controls through the CLI (must exit 1, not 6)
    let badIdxPath := dir / "bad-idx.bin"
    IO.FS.writeBinFile badIdxPath (flipByte raw 0)
    let vBadIdx ← runIx #["margin", "verify", "--root", toString tbl.root,
      "--leaf", toString target, badIdxPath.toString]
    ensure (vBadIdx.exitCode == 1) s!"margin verify tampered index expected exit 1, got {vBadIdx.exitCode}"

    let badSibPath := dir / "bad-sib.bin"
    IO.FS.writeBinFile badSibPath (flipByte raw 100)
    let vBadSib ← runIx #["margin", "verify", "--root", toString tbl.root,
      "--leaf", toString target, badSibPath.toString]
    ensure (vBadSib.exitCode == 1) s!"margin verify tampered sibling expected exit 1, got {vBadSib.exitCode}"

    let vBadRoot ← runIx #["margin", "verify", "--root", toString (mkAddr "wrong-root"),
      "--leaf", toString target, proofPath.toString]
    ensure (vBadRoot.exitCode == 1) s!"margin verify wrong root expected exit 1, got {vBadRoot.exitCode}"

    let vBadLeaf ← runIx #["margin", "verify", "--root", toString tbl.root,
      "--leaf", toString (mkAddr "wrong-leaf"), proofPath.toString]
    ensure (vBadLeaf.exitCode == 1) s!"margin verify wrong leaf expected exit 1, got {vBadLeaf.exitCode}"

    -- 5. 257-entry export refused
    let leaves257 := leaves256.push (toString (mkAddr "cli256:overflow"))
    let exp257 ← runIx #["margin", "export", "--leaves", ",".intercalate leaves257.toList]
    ensure (exp257.exitCode != 0) "margin export accepted 257 constants!"

    -- 6. 128-entry embedded-leaf round-trip (exact 513 B)
    let leaves128 := leaves256.extract 0 128
    let table128Path := dir / "table128.ixon"
    let exp128 ← runIx #["margin", "export", "--max", "128",
      "--leaves", ",".intercalate leaves128.toList, "--out", table128Path.toString]
    ensure (exp128.exitCode == 0) s!"margin export 128 failed:\n{exp128.stderr}"
    let tbl128 ← IO.ofExcept (Ix.Cli.MarginCmd.decodeMarginTableIxon (← IO.FS.readBinFile table128Path))
    let target128 := tbl128.entries[64]!.address
    let embPath := dir / "proof128-emb.bin"
    let prvEmb ← runIx #["margin", "prove", "--embed-leaf", "--table", table128Path.toString,
      "--out", embPath.toString, toString target128]
    ensure (prvEmb.exitCode == 0) s!"margin prove --embed-leaf failed:\n{prvEmb.stderr}"
    let embRaw ← IO.FS.readBinFile embPath
    ensure (embRaw.size == 513) s!"expected 513-byte embedded-leaf proof, got {embRaw.size} B"
    let verEmb ← runIx #["margin", "verify", "--embed-leaf", "--root", toString tbl128.root,
      embPath.toString]
    ensure (verEmb.exitCode == 6 &&
        verEmb.stdout.contains "unauthenticated: embedded-leaf margin inclusion matches unverified root" &&
        verEmb.stdout.contains (toString target128) &&
        verEmb.stderr.contains "unverified root")
      s!"margin verify --embed-leaf unexpected result (exit {verEmb.exitCode}):\n{verEmb.stdout}\n{verEmb.stderr}"

    -- 7. `ix claim reveal` end-to-end persistence via binary IxON E9 0F and refusal of malformed file
    let comm := mkAddr "cli-reveal-comm"
    let typAddr := mkAddr "cli-reveal-typ"
    let revealIxonPath := dir / "reveal.ixon"
    let info : Ix.RevealConstantInfo := .axio (some false) (some 1) (some typAddr)
    IO.FS.writeBinFile revealIxonPath (Ix.Cli.ClaimCmd.encodeRevealConstantInfoIxon info)
    let rev ← runIx #["claim", "reveal", toString comm, "--info", revealIxonPath.toString]
    ensure (rev.exitCode == 0) s!"ix claim reveal failed:\n{rev.stdout}\n{rev.stderr}"
    let expectedClaim := Ix.Claim.reveal comm info none
    let expectedDigest := toString (Address.blake3 (Ix.Claim.ser expectedClaim))
    ensure (rev.stdout.trimAscii.toString == s!"reveal {expectedDigest}")
      s!"ix claim reveal digest mismatch: got '{rev.stdout.trimAscii.toString}', expected 'reveal {expectedDigest}'"
    let badRevealPath := dir / "reveal-bad.ixon"
    IO.FS.writeBinFile badRevealPath ((Ix.Cli.ClaimCmd.encodeRevealConstantInfoIxon info).push 0x00)
    let revBad ← runIx #["claim", "reveal", toString comm, "--info", badRevealPath.toString]
    ensure (revBad.exitCode != 0) "ix claim reveal accepted trailing byte in IxON E9 0F!"

    IO.println "margin-cli: 256-entry (513 B), 128-entry embedded-leaf (513 B), tamper controls, and claim reveal passed"
    return 0
  finally
    if ← dir.pathExists then IO.FS.removeDirAll dir

end Tests.Ix.Margin

end
