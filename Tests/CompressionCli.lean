module
public import Ix.Cli.CompressCmd
public import Ix.Cli.Compression
public import Ix.Cli.FormalAggregate

public section
namespace Tests.CompressionCli

private def storeFile (home : System.FilePath) (hex : String) : System.FilePath :=
  home / ".ix/store" / (hex.take 2).toString / ((hex.drop 2).take 2).toString /
    ((hex.drop 4).take 2).toString / (hex.drop 6).toString

private def putProof (home : System.FilePath) (bytes : ByteArray) : IO Address := do
  let addr := Address.blake3 bytes
  let file := storeFile home (toString addr)
  IO.FS.createDirAll file.parent.get!
  IO.FS.writeBinFile file bytes
  return addr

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

private def invoke (home : System.FilePath) (args : Array String) : IO IO.Process.Output := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  let isVerify := args[0]? == some "verify" ||
    (args[0]? == some "legacy" && args[1]? == some "verify") ||
    (args[0]? == some "dev" && args[1]? == some "verify")
  let baseEnv : Array (String × Option String) := #[("HOME", some home.toString),
    ("IX_KZG_SRS", none), ("IX_KZG_SRS_CACHE", none),
    ("IX_PARAMS_DIR", some (home / "params").toString)]
  let env := if isVerify then baseEnv ++ verifyEnvScrub else baseEnv
  IO.Process.output { cmd := ix.toString, args, env }

private def normalizeWs (s : String) : String :=
  let flat := (((s.replace "\r" " ").replace "\n" " ").replace "\t" " ")
  " ".intercalate ((flat.splitOn " ").filter (!·.isEmpty))

private def rejects (home : System.FilePath) (args : Array String) (message : String) : IO Unit := do
  let out ← invoke home args
  unless out.exitCode != 0 && (out.stderr.splitOn message).length > 1 do
    throw <| IO.userError s!"expected rejection ({message}): {args}\n{out.stdout}\n{out.stderr}"

/-- Host-only compression CLI checks (option consistency, proof-family
classification and fail-closed rejection). Never invokes
`FormalAggregate.context` or builds Mathlib/formal exporters, so
`host-test-cli` stays strictly Mathlib-free on `ci-host`. -/
public def runHost : IO Unit := do
  for tag in ["IXCMP", "IXBN", "IXACG", "IXAUCH"] do
    unless Ix.Cli.Compression.isCompressed tag.toUTF8 do
      throw <| IO.userError s!"unrecognized compressed proof family: {tag}"
  let home ← IO.FS.createTempDir
  let stagesError := "no released stage manifest is bundled yet"
  let retired := "no longer supported"
  try
    let help ← invoke home #["compress", "--help"]
    let helpNorm := normalizeWs help.stdout
    unless help.exitCode == 0
        && (helpNorm.splitOn "--mode").length > 1
        && (helpNorm.splitOn "--profile").length > 1
        && (helpNorm.splitOn "--hops").length > 1
        && (helpNorm.splitOn "--backend").length > 1
        && (helpNorm.splitOn "--aiur-stages").length == 1
        && (helpNorm.splitOn "--l3-verifier").length == 1
        && (helpNorm.splitOn "~361-405 KiB").length == 1 do
      throw <| IO.userError s!"compress help failed: {help.stdout} {help.stderr}"
    let legacyCompressHelp ← invoke home #["legacy", "compress", "--help"]
    let legacyCompressHelpNorm := normalizeWs legacyCompressHelp.stdout
    unless legacyCompressHelp.exitCode == 0
        && (legacyCompressHelpNorm.splitOn "--root-vk").length > 1
        && (legacyCompressHelpNorm.splitOn "--aiur-stages").length > 1
        && (legacyCompressHelpNorm.splitOn "--bls12-381").length > 1
        && (legacyCompressHelpNorm.splitOn "--bn254").length == 1
        && (legacyCompressHelpNorm.splitOn "not supported in production").length > 1 do
      throw <| IO.userError s!"legacy compress help failed: {legacyCompressHelp.stdout} {legacyCompressHelp.stderr}"
    let setupHelp ← invoke home #["legacy", "setup", "--help"]
    let setupHelpNorm := normalizeWs setupHelp.stdout
    unless setupHelp.exitCode == 0
        && (setupHelpNorm.splitOn "not supported in production").length > 1
        && (setupHelpNorm.splitOn "~113b classical (limited by Cheon on Filecoin setup)").length > 1
        && (setupHelpNorm.splitOn "--bn254").length == 1
        && (setupHelpNorm.splitOn "126").length == 1 do
      throw <| IO.userError s!"legacy setup help failed: {setupHelp.stdout} {setupHelp.stderr}"
    let stagesHelp ← invoke home #["legacy", "run-stages", "--help"]
    let stagesHelpNorm := normalizeWs stagesHelp.stdout
    unless stagesHelp.exitCode == 0
        && (stagesHelpNorm.splitOn "Retired in Ix 1.0").length > 1
        && (stagesHelpNorm.splitOn "ix compress").length > 1 do
      throw <| IO.userError s!"legacy run-stages help failed: {stagesHelp.stdout} {stagesHelp.stderr}"
    let verifyHelp ← invoke home #["verify", "--help"]
    let verifyHelpNorm := normalizeWs verifyHelp.stdout
    unless verifyHelp.exitCode == 0
        && (verifyHelpNorm.splitOn "--backend").length > 1
        && (verifyHelpNorm.splitOn "--aggr-mode").length > 1
        && (verifyHelpNorm.splitOn "--allow-legacy").length == 1
        && (verifyHelpNorm.splitOn "--l3-verifier").length == 1 do
      throw <| IO.userError s!"verify help failed: {verifyHelp.stdout} {verifyHelp.stderr}"
    let legacyVerifyHelp ← invoke home #["legacy", "verify", "--help"]
    let legacyVerifyHelpNorm := normalizeWs legacyVerifyHelp.stdout
    unless legacyVerifyHelp.exitCode == 0
        && (legacyVerifyHelpNorm.splitOn "--l3-verifier").length > 1
        && (legacyVerifyHelpNorm.splitOn "--l3-verifier-digest").length > 1
        && (legacyVerifyHelpNorm.splitOn "not supported in production").length > 1 do
      throw <| IO.userError s!"legacy verify help failed: {legacyVerifyHelp.stdout} {legacyVerifyHelp.stderr}"
    -- Pin the legacy pairing banner text directly
    unless Ix.Cli.AiurCompression.legacyPairingNotice.contains "legacy demonstrations, not supported in production"
        && Ix.Cli.AiurCompression.legacyPairingNotice.contains "ix compress" do
      throw <| IO.userError s!"unexpected legacyPairingNotice: {Ix.Cli.AiurCompression.legacyPairingNotice}"
    -- Pure Protocol v7 + CertiWHIR preflight descriptions and envelope version decoding
    let preV7 ← Ix.Cli.CompressCmd.preflight default { stark := some false }
    unless (preV7.splitOn "Pure v7 CDHZ25 compact").length > 1
        && (preV7.splitOn "mla=4, lfp=8").length > 1
        && (preV7.splitOn "NON-ZK").length > 1 do
      throw <| IO.userError s!"unexpected stark preflight: {preV7}"
    let preV7Balanced ← Ix.Cli.CompressCmd.preflight default
      { stark := some false, profile := .balanced }
    unless (preV7Balanced.splitOn "Pure v7 CDHZ25 balanced").length > 1
        && (preV7Balanced.splitOn "NON-ZK").length > 1 do
      throw <| IO.userError s!"unexpected stark balanced preflight: {preV7Balanced}"
    let preZkCompact ← Ix.Cli.CompressCmd.preflight default { stark := some true, profile := .compact }
    unless (preZkCompact.splitOn "Pure v7 CDHZ25 compact").length > 1
        && (preZkCompact.splitOn "zero-knowledge").length > 1 do
      throw <| IO.userError s!"unexpected stark-zk compact preflight: {preZkCompact}"
    -- Default compiled IxVM-C legacy preflight without --backend ixvm-a fails closed;
    -- under --backend ixvm-a, KZG output without an Aiur stage manifest fails naming the missing manifest.
    let defaultNoStarkRefused ←
      try
        let _ ← Ix.Cli.CompressCmd.preflight default { stark := none }
        pure false
      catch e =>
        let msg := toString e
        pure (decide ((msg.splitOn "ixvm-a").length > 1))
    unless defaultNoStarkRefused do
      throw <| IO.userError "default IxVM-C legacy preflight did not require --backend ixvm-a"
    let zeroHex64 := String.ofList (List.replicate 64 '0')
    let ixvmAParsed ← match Ix.Cli.CompressCmd.legacyCompressBaseCmd.parse ["--backend", "ixvm-a", zeroHex64] with
      | .ok (_, p) => pure p
      | .error _ => throw <| IO.userError "failed to parse legacy compress --backend ixvm-a"
    let kzgRefused ←
      try
        let _ ← Ix.Cli.CompressCmd.preflight ixvmAParsed { stark := none }
        pure false
      catch e => pure (decide (((toString e).splitOn stagesError).length > 1))
    unless kzgRefused do
      throw <| IO.userError "KZG preflight under --backend ixvm-a without --aiur-stages did not name the missing manifest"
    let v1Prefix := Ix.Cli.StarkShrinker.magic ++ ByteArray.mk #[1, 0]
    let v2Prefix := Ix.Cli.StarkShrinker.magic ++ ByteArray.mk #[2, 0]
    let v3Prefix := Ix.Cli.StarkShrinker.magic ++ ByteArray.mk #[3, 0]
    unless Ix.Cli.StarkShrinker.envelopeVersion v1Prefix == some 1
        && Ix.Cli.StarkShrinker.envelopeVersion v2Prefix == some 2
        && Ix.Cli.StarkShrinker.envelopeVersion v3Prefix == some 3
        && Ix.Cli.StarkShrinker.envelopeVersion Ix.Cli.StarkShrinker.magic == none
        && Ix.Cli.StarkShrinker.envelopeVersion "IXCMP".toUTF8 == none do
      throw <| IO.userError "StarkShrinker.envelopeVersion decoding check failed"
    let testHash := Address.blake3 "test".toUTF8
    -- claims the claim policy admits, so that each rejection below is the one tested
    let ctx ← IO.ofExcept Ix.ClaimContext.ofDefaultTable
    let claim := Ix.Claim.checkEnv ctx testHash none
    let native : Ixon.Proof := { claim, proof := "native".toUTF8 }
    let compressed : Ixon.Proof := { claim, proof := "IXCMP".toUTF8 }
    let other : Ixon.Proof :=
      { claim := Ix.Claim.check ctx testHash none, proof := "native".toUTF8 }
    let old ← putProof home (Ixon.Proof.ser native)
    let addr ← putProof home (Ixon.Proof.ser compressed)
    let otherAddr ← putProof home (Ixon.Proof.ser other)
    let partialManifest := home / "partial.json"
    let partialJson := Lean.Json.mkObj [("format", .str "ix-aiur-stages-v1"),
      ("curve", .str "bls12-381"), ("stages", .arr #[Lean.Json.mkObj [
        ("name", .str "wrap"), ("kind", .str "fri")]])]
    IO.FS.writeFile partialManifest partialJson.compress
    -- Legacy pairing compression (`--aiur-stages`) is under `ix legacy compress`, refused on default IxVM-C,
    -- and fails closed as retired under `--backend ixvm-a`.
    rejects home #["legacy", "compress", toString old, "--bls12-381", "--aiur-stages",
      partialManifest.toString, "--aiur-stages-digest",
      toString (Address.blake3 partialJson.compress.toUTF8)] "ixvm-a"
    rejects home #["legacy", "compress", "--backend", "ixvm-a", toString old, "--bls12-381", "--aiur-stages",
      partialManifest.toString, "--aiur-stages-digest",
      toString (Address.blake3 partialJson.compress.toUTF8)] "retired in Ix 1.0"
    rejects home #["compress", toString old, "--mode", "bogus"]
      "invalid --mode"
    rejects home #["compress", toString old, "--profile", "bogus"]
      "invalid --profile"
    rejects home #["compress", toString old, "--hops", "0"]
      "--hops must be between 1 and 8"
    rejects home #["legacy", "compress", "--backend", "ixvm-a", toString old, "--bn254"]
      "Unknown flag"
    rejects home #["legacy", "compress", "--backend", "ixvm-a", toString old, "--curve", "bn254"]
      "BN254 (EP3) was removed in Ix 0.6.0"
    rejects home #["legacy", "setup", "--bn254"]
      "Unknown flag"
    rejects home #["legacy", "setup", "--curve", "bn254"]
      "BN254 (EP3) was removed in Ix 0.6.0"
    rejects home #["legacy", "compress", "--backend", "ixvm-a", toString old, "--root-vk", "vk.bin"]
      "require --aiur-stages"
    let shrunk : Ixon.Proof := { claim, proof := "IXSTARK6\x00".toUTF8 }
    let shrunkAddr ← putProof home (Ixon.Proof.ser shrunk)
    rejects home #["compress", toString shrunkAddr]
      "already compressed or shrunk"
    rejects home #["compress", toString shrunkAddr, "--mode", "stark-zk"]
      "already compressed or shrunk"
    -- ALL retired Protocol v6 envelopes (IXSTARK6, IXAIUR2, IXAGGR2, F8 00 00 06) fail closed!
    let v6RetiredMsg := "Protocol v6"
    rejects home #["verify", toString shrunkAddr] v6RetiredMsg
    let shrunkV2Addr ← putProof home (Ixon.Proof.ser { claim, proof := v2Prefix })
    rejects home #["verify", toString shrunkV2Addr] v6RetiredMsg
    let v6Aiur2Addr ← putProof home (Ixon.Proof.ser { claim, proof := "IXAIUR2\x00payload".toUTF8 })
    rejects home #["verify", toString v6Aiur2Addr] v6RetiredMsg
    rejects home #["compress", toString v6Aiur2Addr] v6RetiredMsg
    let v6Aggr2Addr ← putProof home (Ixon.Proof.ser { claim, proof := "IXAGGR2\x00payload".toUTF8 })
    rejects home #["verify", toString v6Aggr2Addr] v6RetiredMsg
    rejects home #["verify", "--aggregate", "--root-only", toString v6Aggr2Addr] v6RetiredMsg
    rejects home #["compress", toString v6Aggr2Addr] v6RetiredMsg
    let v6F8Addr ← putProof home (Ixon.Proof.ser { claim, proof := ByteArray.mk #[0xF8, 0x00, 0x00, 0x06, 0x00] })
    rejects home #["verify", toString v6F8Addr] v6RetiredMsg
    rejects home #["verify", "--aggregate", "--root-only", toString v6F8Addr] v6RetiredMsg
    rejects home #["compress", toString v6F8Addr] v6RetiredMsg
    let v2CatalogRejected ←
      try
        let _ ← Ix.Cli.FormalAggregate.verifyShrunkProof default shrunkV2Addr
          { claim := Ix.Claim.catalog testHash, proof := v2Prefix } ""
        pure false
      catch e =>
        pure (decide (((toString e).splitOn v6RetiredMsg).length > 1))
    unless v2CatalogRejected do
      throw <| IO.userError "verifyShrunkProof did not reject a retired Protocol v6 IXSTARK6 envelope"
    rejects home #["legacy", "compress", "--backend", "ixvm-a", toString old, "--aiur-chain", "missing-chain.json",
      "--aiur-gl", "gl.ixa", "--dev-srs"] "cannot be combined"
    -- Legacy pairing flags are rejected on `ix legacy verify` without `--backend ixvm-a`
    rejects home #["legacy", "verify", toString old, "--aiur-chain", "missing-chain.json"] "ixvm-a"
    rejects home #["legacy", "verify", "--aggregate", toString old, "--aiur-gl", "missing.ixa"] "ixvm-a"
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString old, "--aiur-chain", "missing-chain.json"]
      "requires --aggregate"
    rejects home #["prove", "env", "missing.ixe", "--ixes", "missing.ixes",
      "--compress", "--mode", "fri"] "invalid --mode"
    unless old != addr && native.claim == compressed.claim do
      throw <| IO.userError "compression must preserve claim identity and change proof identity"
    rejects home #["legacy", "compress", "--backend", "ixvm-a", toString old] stagesError
    rejects home #["legacy", "compress", "--backend", "ixvm-a", toString old, "--dev-srs"] stagesError
    rejects home #["legacy", "compress", "--backend", "ixvm-a", toString old, "--bls12-381"] stagesError
    rejects home #["compress", toString old] "formal aggregate root"
    rejects home #["compress", toString otherAddr] "aggregate CheckEnv proof"
    let fileProof : Ixon.Proof := { other with proof := "file-native".toUTF8 }
    let fileBytes := Ixon.Proof.ser fileProof
    let filePath := home / "aggregate-proof.bin"
    IO.FS.writeBinFile filePath fileBytes
    let (fileAddr, loaded) ← Ix.Cli.Compression.readProofInput filePath.toString
    unless fileAddr == Address.blake3 fileBytes && Ixon.Proof.ser loaded == fileBytes do
      throw <| IO.userError "file input changed the proof or its content address"
    rejects home #["compress", filePath.toString] "aggregate CheckEnv proof"
    let fileHex := toString fileAddr
    let storedFile := home / ".ix/store" / (fileHex.take 2).toString /
      ((fileHex.drop 2).take 2).toString / ((fileHex.drop 4).take 2).toString /
      (fileHex.drop 6).toString
    unless !(← storedFile.pathExists) do
      throw <| IO.userError "file input was imported into the store before validation"
    rejects home #["legacy", "compress", "--backend", "ixvm-a", toString addr] stagesError
    rejects home #["compress", toString addr] "already compressed"
    -- Recursive-KZG proofs (IXCMP, IXBN) have no verifier
    let ixcmpOut ← invoke home #["verify", toString addr]
    unless ixcmpOut.exitCode != 0
        && (ixcmpOut.stderr.splitOn retired).length > 1
        && (ixcmpOut.stderr.splitOn "--aiur-stages").length == 1 do
      throw <| IO.userError s!"IXCMP rejection unexpected:\n{ixcmpOut.stderr}"
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString addr, "--dev-srs"] retired
    let unknownKey := ByteArray.mk #[73, 88, 66, 78, 0, 0, 0, 1] ++
      ByteArray.mk (Array.replicate 32 0)
    let unknownAddr ← putProof home (Ixon.Proof.ser { claim, proof := unknownKey })
    rejects home #["verify", toString unknownAddr] retired
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString unknownAddr, "--dev-srs"] retired

    -- Aiur L3 proof envelope classification (`IXL3BL1\0` active under `ix legacy`;
    -- retired `IXL3BN1\0` rejected fail-closed everywhere), pin enforcement, and
    -- fail-closed verification checks
    unless !Ix.Cli.FormalAggregate.isL3Proof Ix.Cli.FormalAggregate.retiredL3Bn254ProofTag
        && Ix.Cli.FormalAggregate.isRetiredL3Bn254Proof Ix.Cli.FormalAggregate.retiredL3Bn254ProofTag
        && Ix.Cli.FormalAggregate.isL3Proof Ix.Cli.FormalAggregate.l3Bls12381ProofTag
        && !Ix.Cli.FormalAggregate.isRetiredL3Bn254Proof Ix.Cli.FormalAggregate.l3Bls12381ProofTag
        && !Ix.Cli.FormalAggregate.isL3Proof "IXCMP".toUTF8
        && !Ix.Cli.FormalAggregate.isL3Proof "IXAGGR2\x00".toUTF8 do
      throw <| IO.userError "FormalAggregate.isL3Proof tag classification failed"
    let checkOutput := fun summary => Ix.Cli.CompressCmd.readStageEnvelope summary home.toString "bls12-381"
    let summaryFor := fun (bytes : ByteArray) (verified : Bool) =>
      (Lean.Json.mkObj [("checks", Lean.Json.mkObj [("l3_envelope_verified", .bool verified)]),
        ("l3", Lean.Json.mkObj [("envelope_blake3", .str (toString (Address.blake3 bytes)))])]).compress
    let expectError := fun summary (message : String) => do
      match ← (checkOutput summary).toBaseIO with
      | .error e => unless (toString e).contains message do throw e
      | .ok _ => throw (IO.userError s!"expected stage output error: {message}")
    let blsTag := Ix.Cli.FormalAggregate.l3Bls12381ProofTag
    let bnTag := Ix.Cli.FormalAggregate.retiredL3Bn254ProofTag
    let envelopeFile := home / "l3-proof.bin"
    IO.FS.writeBinFile envelopeFile bnTag
    expectError "{}" "without producing an L3 proof"
    expectError (summaryFor bnTag false) "did not verify the L3 envelope"
    expectError (summaryFor blsTag true) "differs from the envelope verified by this run"
    expectError (summaryFor bnTag true) "does not carry the bls12-381 L3 proof tag"
    match ← (Ix.Cli.CompressCmd.readStageEnvelope (summaryFor bnTag true) home.toString "bn254").toBaseIO with
    | .error e =>
      unless (toString e).contains "BN254 (EP3) was removed in Ix 0.6.0" do throw e
    | .ok _ => throw (IO.userError "expected readStageEnvelope to reject bn254")
    IO.FS.writeBinFile envelopeFile blsTag
    let (_, bytes) ← checkOutput (summaryFor blsTag true)
    unless bytes == blsTag do throw (IO.userError "stage envelope bytes changed")

    -- Retired BN254 `IXL3BN1\0` proofs fail closed on every command (including `ix legacy verify`).
    let retiredBnPayload := bnTag ++ ByteArray.mk (Array.replicate 36 0xAB)
    let retiredBnSerialized := Ixon.Proof.ser { claim, proof := retiredBnPayload }
    let retiredBnAddr ← putProof home retiredBnSerialized
    rejects home #["compress", toString retiredBnAddr] "already compressed or shrunk"
    rejects home #["verify", toString retiredBnAddr] "IXL3BN1"
    rejects home #["verify", "--aggregate", toString retiredBnAddr] "IXL3BN1"

    -- BLS12-381 `IXL3BL1\0` proofs are refused by production `ix verify` and gated under `ix legacy verify`.
    let hexOf (c : Char) (n : Nat) := String.ofList (List.replicate n c)
    let blsProofBytes := blsTag ++ ByteArray.mk (Array.replicate 36 0xCD)
    let blsSerialized := Ixon.Proof.ser { claim, proof := blsProofBytes }
    let l3Addr ← putProof home blsSerialized
    let l3File := home / "l3-bls.ixon-proof"
    IO.FS.writeBinFile l3File blsSerialized
    rejects home #["compress", toString l3Addr] "already compressed or shrunk"
    rejects home #["verify", toString l3Addr] "legacy"
    rejects home #["verify", "--aggregate", toString l3Addr] "legacy"
    rejects home #["legacy", "verify", toString l3Addr, "--l3-verifier", "/missing"]
      "ixvm-a"
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString l3Addr, "--l3-verifier", "/missing"]
      "must be supplied together"
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString l3Addr, "--l3-verifier-digest",
      hexOf '0' 64] "must be supplied together"
    let l3BundleJson :=
      "{\"format\":\"ix-l3-verifier-v1\",\"curve\":\"bls12-381\",\"setup\":\"development\"}"
    let l3BundlePath := home / "l3-verifier.json"
    IO.FS.writeFile l3BundlePath l3BundleJson
    let l3BundlePin := toString (Address.blake3 l3BundleJson.toUTF8)
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString retiredBnAddr,
      "--l3-verifier", l3BundlePath.toString, "--l3-verifier-digest", l3BundlePin, "--dev-srs"]
      "IXL3BN1"
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString l3Addr, "--l3-verifier", l3BundlePath.toString,
      "--l3-verifier-digest", l3BundlePin, "--aiur-gl", "/x"]
      "cannot be combined with --aiur-gl"
    rejects home #["legacy", "verify", "--backend", "ixvm-a", l3File.toString, "--l3-verifier", l3BundlePath.toString,
      "--l3-verifier-digest", l3BundlePin, "--dev-srs"] "retired in Ix 1.0"
    IO.println "compression CLI: option and proof rejection checks passed"
  finally
    IO.FS.removeDirAll home

private def compressedFixture : System.FilePath :=
  "Tests/Fixtures/Compression/nat-add-comm.ixon-proof"

private def natAddCommClaimDigest : String :=
  "77257c5dc6b2de881deafbf2f090ce22b762ac6ff206a34c72b32e8db7e6e81a"

private def blsWorkDir : IO System.FilePath := do
  return System.FilePath.mk ((← IO.getEnv "IX_BLS_WORK").getD ".lake/bls-release-input")

/-- Reconstruct the release environment and shard partition, then compare their
aggregate statement with the checked-in claim before spending time proving. -/
public def runBlsReleaseInput : IO Unit := do
  let dir ← blsWorkDir
  IO.FS.createDirAll dir
  let file := dir / "NatAddComm.lean"
  let seeds := dir / "seeds.txt"
  let envFile := dir / "nat.ixe"
  let manifest := dir / "nat2.ixes"
  IO.FS.writeFile file "import Init\n"
  let names := "Nat.add_comm" :: Ix.Kernel.Role.all.map (fun role => role.leanName.toString)
  IO.FS.writeFile seeds (String.intercalate "\n" names ++ "\n")
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  for args in #[#["compile", "--no-build", "--consts-file", seeds.toString, "--out",
      envFile.toString, file.toString], #["shard", "split", envFile.toString, "--shards", "2",
      "--out", manifest.toString]] do
    let res ← IO.Process.output { cmd := ix.toString, args }
    unless res.exitCode == 0 do throw (IO.userError s!"{res.stdout}\n{res.stderr}")
  let env ← IO.ofExcept (Ixon.deEnvAnon (← IO.FS.readBinFile envFile))
  let env ← IO.ofExcept (IxVM.ClaimHarness.withDefaultRoleBinding env)
  let result ← Ix.Cli.FormalAggregate.expected default env manifest.toString
  let claim := result.root.claim
  let digest := toString (Address.blake3 (Ix.Claim.ser claim))
  let fixture ← IO.ofExcept (Ixon.Proof.de (← IO.FS.readBinFile compressedFixture))
  unless fixture.claim == claim && digest == natAddCommClaimDigest do
    throw (IO.userError s!"reconstructed aggregate has unexpected claim {digest}")
  IO.println s!"{manifest} commits to Nat.add_comm claim {digest}"

/-- Release integration test for a real Nat.add_comm aggregate and a separately
pinned Filecoin L3 verifier. The producer and verifier have separate stores. -/
public def runBlsRelease : IO Unit := do
  let rootInput ← match ← IO.getEnv "IX_BLS_ROOT" with
    | some input => pure input
    | none => do
      let report := (← blsWorkDir) / "root.json"
      if ← report.pathExists then
        let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile report))
        let addr ← IO.ofExcept (json.getObjValAs? String "root")
        unless (Address.fromString addr).isSome do throw (IO.userError s!"invalid root address in {report}")
        pure addr
      else pure "936b7f95176dfee4d992bab9c1544b30a6e433125694370e34d1d9f349354819"
  let rawFile ← if (Address.fromString rootInput).isSome then do
      let some home ← IO.getEnv "HOME" | throw (IO.userError "HOME is unset")
      pure (storeFile home rootInput)
    else pure (System.FilePath.mk rootInput)
  unless ← rawFile.pathExists do
    throw <| IO.userError s!"raw aggregate missing at {rawFile}; set IX_BLS_ROOT to its file or store address"
  let (actual, root) ← Ix.Cli.Compression.readProofInput rawFile.toString
  if let some expectedAddr := Address.fromString rootInput then
    unless actual == expectedAddr do throw (IO.userError s!"aggregate store address mismatch: {actual}")
  unless Ix.Cli.FormalCompress.isFormalRoot root.proof do
    throw <| IO.userError "expected the raw IXAGGR2 Nat.add_comm aggregate"
  let expected := natAddCommClaimDigest
  unless toString (Address.blake3 (Ix.Claim.ser root.claim)) == expected do
    throw <| IO.userError "aggregate does not carry the release Nat.add_comm claim"
  let required := fun name => do
    let some value ← IO.getEnv name | throw (IO.userError s!"set {name} for the BLS release test")
    pure value
  let dir ← IO.FS.createTempDir
  try
    let producer := dir / "producer"
    let consumer := dir / "consumer"
    IO.FS.createDirAll consumer
    let addr ← putProof producer (Ixon.Proof.ser root)
    let requireOk := fun (res : IO.Process.Output) => do
      unless res.exitCode == 0 do throw (IO.userError s!"{res.stdout}\n{res.stderr}")
    requireOk (← invoke producer #["verify", "--backend", "ixvm-a", "--aggregate", "--root-only", toString addr])
    IO.println s!"Verified raw aggregate {addr} for claim {expected}"
    let stages ← required "IX_BLS_STAGES"
    let stagesPin ← required "IX_BLS_STAGES_BLAKE3"
    let verifier ← required "IX_BLS_VERIFIER"
    let verifierPin ← required "IX_BLS_VERIFIER_BLAKE3"
    let out := dir / "stages"
    let compressArgs := fun (input : Address) (dest : System.FilePath) =>
      #["legacy", "compress", "--backend", "ixvm-a", toString input, "--bls12-381", "--aiur-stages", stages,
        "--aiur-stages-digest", stagesPin, "--out", dest.toString]
    requireOk (← invoke producer (compressArgs addr out))
    let file := out / "proof.ixon-proof"
    let proof ← IO.ofExcept (Ixon.Proof.de (← IO.FS.readBinFile file))
    unless proof.claim == root.claim &&
        proof.proof.extract 0 8 == Ix.Cli.FormalAggregate.l3Bls12381ProofTag do
      throw <| IO.userError "compress produced the wrong claim or proof family"
    let flags := #["--backend", "ixvm-a", "--l3-verifier", verifier, "--l3-verifier-digest", verifierPin]
    let verified ← invoke consumer (#["legacy", "verify", file.toString] ++ flags)
    requireOk verified
    unless verified.stdout.contains expected && verified.stdout.contains "Filecoin" do
      throw <| IO.userError s!"unexpected release verification result: {verified.stdout}"
    let ctx ← IO.ofExcept Ix.ClaimContext.ofDefaultTable
    let wrongClaim := Ix.Claim.checkEnv ctx (Address.blake3 "different root".toUTF8) none
    let moved ← putProof consumer (Ixon.Proof.ser { proof with claim := wrongClaim })
    rejects consumer (#["legacy", "verify", toString moved] ++ flags) "PLONK verification failed"
    rejects consumer #["legacy", "verify", "--backend", "ixvm-a", file.toString, "--l3-verifier", verifier,
      "--l3-verifier-digest", String.ofList (List.replicate 64 '0')] "differs from pinned"
    let truncated ← putProof producer (Ixon.Proof.ser { root with proof := root.proof.extract 0 8 })
    let invalidOut := dir / "truncated-input"
    let rejected ← invoke producer (compressArgs truncated invalidOut)
    unless rejected.exitCode != 0 && !(← (invalidOut / "proof.ixon-proof").pathExists) do
      throw (IO.userError "compression accepted an aggregate with its proof payload removed")
  finally
    IO.FS.removeDirAll dir

/-- Default entry used by `ci:cli` (`host-test-cli`): runs host-only checks. -/
public def run : IO Unit := runHost

end Tests.CompressionCli
end
