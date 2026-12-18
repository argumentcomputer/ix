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
        && (legacyCompressHelpNorm.splitOn "not supported in production").length > 1 do
      throw <| IO.userError s!"legacy compress help failed: {legacyCompressHelp.stdout} {legacyCompressHelp.stderr}"
    let setupHelp ← invoke home #["legacy", "setup", "--help"]
    let setupHelpNorm := normalizeWs setupHelp.stdout
    unless setupHelp.exitCode == 0
        && (setupHelpNorm.splitOn "not supported in production").length > 1
        && (setupHelpNorm.splitOn "~113b classical (limited by Cheon on Filecoin setup)").length > 1
        && (setupHelpNorm.splitOn "126").length == 1 do
      throw <| IO.userError s!"legacy setup help failed: {setupHelp.stdout} {setupHelp.stderr}"
    let stagesHelp ← invoke home #["legacy", "run-stages", "--help"]
    let stagesHelpNorm := normalizeWs stagesHelp.stdout
    unless stagesHelp.exitCode == 0
        && (stagesHelpNorm.splitOn "IXL3BN1/IXL3BL1").length > 1
        && (stagesHelpNorm.splitOn "ix-l3-verifier-v1").length > 1 do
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
    -- Endpoint 1 STARK preflight descriptions and envelope version decoding
    let preV6 ← Ix.Cli.CompressCmd.preflight default { stark := some false }
    unless (preV6.splitOn "ULTRA_COMPACT_400KB_ZK").length > 1
        && (preV6.splitOn "NON-ZK").length > 1 do
      throw <| IO.userError s!"unexpected stark preflight: {preV6}"
    let preV6Balanced ← Ix.Cli.CompressCmd.preflight default
      { stark := some false, profile := .balanced }
    unless (preV6Balanced.splitOn "COMPACT_400KB_BALANCED").length > 1
        && (preV6Balanced.splitOn "NON-ZK").length > 1 do
      throw <| IO.userError s!"unexpected stark balanced preflight: {preV6Balanced}"
    let preZkCompact ← Ix.Cli.CompressCmd.preflight default { stark := some true, profile := .compact }
    unless (preZkCompact.splitOn "ULTRA_COMPACT_400KB_ZK").length > 1
        && (preZkCompact.splitOn "IN PROGRESS").length > 1
        && (preZkCompact.splitOn "NO zero-knowledge/privacy/hiding claim").length > 1 do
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
    -- and validates stage manifests under `--backend ixvm-a`.
    rejects home #["legacy", "compress", toString old, "--bls12-381", "--aiur-stages",
      partialManifest.toString, "--aiur-stages-digest",
      toString (Address.blake3 partialJson.compress.toUTF8)] "ixvm-a"
    rejects home #["legacy", "compress", "--backend", "ixvm-a", toString old, "--bls12-381", "--aiur-stages",
      partialManifest.toString, "--aiur-stages-digest",
      toString (Address.blake3 partialJson.compress.toUTF8)] "compression requires a final plonk stage"
    rejects home #["compress", toString old, "--mode", "bogus"]
      "invalid --mode"
    rejects home #["compress", toString old, "--profile", "bogus"]
      "invalid --profile"
    rejects home #["compress", toString old, "--hops", "0"]
      "--hops must be between 1 and 8"
    rejects home #["legacy", "compress", "--backend", "ixvm-a", toString old, "--bn254", "--bls12-381"]
      "choose at most one"
    rejects home #["legacy", "compress", "--backend", "ixvm-a", toString old, "--root-vk", "vk.bin"]
      "require --aiur-stages"
    let shrunk : Ixon.Proof := { claim, proof := "IXSTARK6\x00".toUTF8 }
    let shrunkAddr ← putProof home (Ixon.Proof.ser shrunk)
    rejects home #["compress", toString shrunkAddr]
      "already compressed or shrunk"
    rejects home #["compress", toString shrunkAddr, "--mode", "stark-zk"]
      "already compressed or shrunk"
    -- Truncated and v2 IXSTARK6 envelopes fail closed before loading formal artifacts
    rejects home #["verify", toString shrunkAddr]
      "truncated or malformed IXSTARK6 envelope header"
    let shrunkV2Addr ← putProof home (Ixon.Proof.ser { claim, proof := v2Prefix })
    rejects home #["verify", toString shrunkV2Addr] retired
    let v2CatalogRejected ←
      try
        let _ ← Ix.Cli.FormalAggregate.verifyShrunkProof default shrunkV2Addr
          { claim := Ix.Claim.catalog testHash, proof := v2Prefix } ""
        pure false
      catch e =>
        pure (decide (((toString e).splitOn retired).length > 1))
    unless v2CatalogRejected do
      throw <| IO.userError "verifyShrunkProof did not reject a v2 Plonkish envelope"
    -- 1-hop `lean-wide-v1` (lowering tag 1) is rejected without `ix dev verify --dev-keys`.
    let leanWide1Hop : ByteArray :=
      Ix.Cli.StarkShrinker.magic ++ ⟨#[3, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1]⟩
    let leanWide1HopAddr ← putProof home (Ixon.Proof.ser { claim, proof := leanWide1Hop })
    rejects home #["verify", toString leanWide1HopAddr] "ix dev verify --dev-keys"
    rejects home #["dev", "verify", toString leanWide1HopAddr] "ix dev verify --dev-keys"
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

    -- Aiur L3 proof envelope (`IXL3BN1\0` / `IXL3BL1\0`) classification, pin enforcement,
    -- and fail-closed verification checks
    unless Ix.Cli.FormalAggregate.isL3Proof Ix.Cli.FormalAggregate.l3Bn254ProofTag
        && Ix.Cli.FormalAggregate.isL3Proof Ix.Cli.FormalAggregate.l3Bls12381ProofTag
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
    let bnTag := Ix.Cli.FormalAggregate.l3Bn254ProofTag
    let envelopeFile := home / "l3-proof.bin"
    IO.FS.writeBinFile envelopeFile bnTag
    expectError "{}" "without producing an L3 proof"
    expectError (summaryFor bnTag false) "did not verify the L3 envelope"
    expectError (summaryFor blsTag true) "differs from the envelope verified by this run"
    expectError (summaryFor bnTag true) "does not carry the bls12-381 L3 proof tag"
    IO.FS.writeBinFile envelopeFile blsTag
    let (_, bytes) ← checkOutput (summaryFor blsTag true)
    unless bytes == blsTag do throw (IO.userError "stage envelope bytes changed")
    -- Structurally valid minimal BN254 `native::VerifyingKey` (`IXNPVK01`) and
    -- matching KZG setup anchors from the 2-gate SCS +
    -- `Srs::<Bn254>::unsafe_dev_setup(16, b"ffi-l3-dev-test")` fixture in
    -- `crates/ffi/src/aiur_stages.rs`.
    let l3VkSha256 : ByteArray := ByteArray.mk #[
      0x53, 0xd7, 0xdb, 0x9a, 0x41, 0xeb, 0x47, 0xbe,
      0x12, 0x4a, 0x52, 0x47, 0x91, 0x92, 0x3f, 0xd0,
      0x66, 0xd3, 0xee, 0xb5, 0x47, 0x50, 0x43, 0xa9,
      0x59, 0x93, 0x41, 0x68, 0x22, 0xe0, 0x10, 0x5c]
    let l3VkSha256Hex := "53d7db9a41eb47be124a524791923fd066d3eeb5475043a95993416822e0105c"
    let l3VkHex :=
      "49584e50564b303101080000000000000001000072e1b6651b7f42826a3f6b2d" ++
      "83512d51b1ff3c4681246c0b85a4c4572a805ebdc14aad8d940a0a17f8667362" ++
      "5236efaf962f9e9bec224fc1c8e17d332b050000000000000000000000000000" ++
      "0000000000000000000000000000000000020000000000000001000000000000" ++
      "0002000000000000009502d11071ded35f8fa8785d0709a238c61407566e6c78" ++
      "6813bd035a1a976221e112b798c9806e7db0a096b442d4d717648fdc40d27153" ++
      "694aa844edae658a1e1ef628ceef2fd5bd8fc07945dff14c851050648166a6da" ++
      "ac978b66fc5d22e209c8fbad19f071b873b7c12317be303d8096d3cf6cb5ef22" ++
      "458fd5bd8da72749030000000000000000000000000000000000000000000000" ++
      "000000000000000040b0a7c86c5ad3f2c626b534732f4f9d900f5aa2edc1852a" ++
      "15d61c9bab20f8f40336cda0526d352f3f2a14036406c5b9580815c1fc80ab2d" ++
      "f9c07a295f74f97c939596747fe6dca2d86622262eaa34640867cd91ddf8350c" ++
      "d5ef030eddafbc64950100000000000000be32840c6695c5d6750d488c6a98a3" ++
      "554f5b96c04fe15c437b57250a9ec46393010000000000000000000000000000" ++
      "0000000000000000000000000000000000edf692d95cbdde46ddda5ef7d42243" ++
      "6779445c5e66006a42761e1f12efde0018c212f3aeb785e49712e7a9353349aa" ++
      "f1255dfb31b7bf60723a480d9293938e19b5d202dd7e3e96a4d4aad7a8fab937" ++
      "b9e14c07228801484454d6a292c56afe277fdc02c8ab35ef832699b856fb3356" ++
      "58bc611fbcdd913f488ebfd0e0cf17b2af"
    let l3AnchorsHex :=
      "0000000000000000000000000000000000000000000000000000000000000001" ++
      "0000000000000000000000000000000000000000000000000000000000000002" ++
      "1800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed" ++
      "198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c2" ++
      "12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa" ++
      "090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b" ++
      "27fe6ac592a2d6544448018822074ce1b937b9faa8d7aad4a4963e7edd02d2b5" ++
      "2fb217cfe0d0bf8e483f91ddbc1f61bc585633fb56b8992683ef35abc802dc7f" ++
      "09549014233df2d270e38994e3f956a597bbf8323e01aa90f5249a3555813d8a" ++
      "1eebdf3ef4cf6123aa2c61ce95d2a35d4533d4e5238416fdd077d4c2420807b6"
    let l3ProofBytes := Ix.Cli.FormalAggregate.l3Bn254ProofTag ++ l3VkSha256 ++ ByteArray.mk #[1, 2, 3, 4]
    let l3Serialized := Ixon.Proof.ser { claim, proof := l3ProofBytes }
    let l3Addr ← putProof home l3Serialized
    let l3File := home / "l3.ixon-proof"
    IO.FS.writeBinFile l3File l3Serialized
    rejects home #["compress", toString l3Addr] "already compressed or shrunk"
    rejects home #["verify", toString l3Addr] "legacy"
    rejects home #["verify", "--aggregate", toString l3Addr] "legacy"
    rejects home #["legacy", "verify", toString l3Addr, "--l3-verifier", "/missing"]
      "ixvm-a"
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString l3Addr, "--l3-verifier", "/missing"]
      "must be supplied together"
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString l3Addr, "--l3-verifier-digest",
      String.ofList (List.replicate 64 '0')] "must be supplied together"
    let hexOf (c : Char) (n : Nat) := String.ofList (List.replicate n c)
    let mkL3BundleJson (vkSha256Hex vkHex anchorsHex : String) : String :=
      "{\"format\":\"ix-l3-verifier-v1\",\"curve\":\"bn254\",\"setup\":\"development\"," ++
      s!"\"root_vk_blake3\":\"{hexOf '1' 64}\"," ++
      "\"root_statement_prefix\":[1,0,2,3,4,5,6,7,8,9]," ++
      "\"wrap_policy\":{" ++
      s!"\"artifact_blake3\":\"{hexOf '1' 64}\"," ++
      s!"\"key_blake3\":\"{hexOf '2' 64}\"," ++
      s!"\"layout_blake3\":\"{hexOf '3' 64}\"," ++
      "\"claim_prefix\":[1,0]}," ++
      s!"\"terminal_vk_sha256\":\"{vkSha256Hex}\"," ++
      s!"\"terminal_vk_hex\":\"{vkHex}\"," ++
      s!"\"anchors_hex\":\"{anchorsHex}\"" ++ "}"
    let l3BundleJson := mkL3BundleJson l3VkSha256Hex l3VkHex l3AnchorsHex
    let l3BundlePath := home / "l3-verifier.json"
    IO.FS.writeFile l3BundlePath l3BundleJson
    let l3BundlePin := toString (Address.blake3 l3BundleJson.toUTF8)
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString l3Addr, "--l3-verifier", l3BundlePath.toString,
      "--l3-verifier-digest", hexOf '0' 64, "--dev-srs"] "differs from pinned"
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString l3Addr, "--l3-verifier", l3BundlePath.toString,
      "--l3-verifier-digest", l3BundlePin] "development setup"
    rejects home #["legacy", "verify", "--backend", "ixvm-a", l3File.toString, "--l3-verifier", l3BundlePath.toString,
      "--l3-verifier-digest", l3BundlePin] "development setup"
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString l3Addr, "--l3-verifier", l3BundlePath.toString,
      "--l3-verifier-digest", l3BundlePin, "--aiur-gl", "/x"]
      "cannot be combined with --aiur-gl"
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString l3Addr, "--l3-verifier", l3BundlePath.toString,
      "--l3-verifier-digest", l3BundlePin, "--dev-srs"] "L3 bn254 PLONK verification failed"
    -- Eager bundle validation rejects malformed VK magic and mismatched setup anchors
    -- even when `ix legacy verify --backend ixvm-a --dev-srs` is passed.
    let badVkJson := mkL3BundleJson
      "96ca1e8d176b8f0fb41dc5a66bdd553ba480489369abc337a7c5b397d3c8279d"
      (hexOf '4' 128) (hexOf '5' 640)
    let badVkPath := home / "l3-verifier-bad-vk.json"
    IO.FS.writeFile badVkPath badVkJson
    let badVkPin := toString (Address.blake3 badVkJson.toUTF8)
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString l3Addr, "--l3-verifier", badVkPath.toString,
      "--l3-verifier-digest", badVkPin, "--dev-srs"] "L3 BN254 terminal VK decode failed"
    let badAnchorsJson := mkL3BundleJson l3VkSha256Hex l3VkHex
      ("01" ++ (l3AnchorsHex.drop 2).toString)
    let badAnchorsPath := home / "l3-verifier-bad-anchors.json"
    IO.FS.writeFile badAnchorsPath badAnchorsJson
    let badAnchorsPin := toString (Address.blake3 badAnchorsJson.toUTF8)
    rejects home #["legacy", "verify", "--backend", "ixvm-a", toString l3Addr, "--l3-verifier", badAnchorsPath.toString,
      "--l3-verifier-digest", badAnchorsPin, "--dev-srs"] "VK KZG setup anchors differ"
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
    let mut rawVerifyFlags : Array String := #[]
    for (envVar, flag) in #[("IX_AIUR_ARTIFACT", "--aiur-artifact"),
        ("IX_AIUR_ARTIFACT_DIGEST", "--aiur-artifact-digest"),
        ("IX_AGGR_ARTIFACT", "--aggr-artifact"),
        ("IX_AGGR_ARTIFACT_DIGEST", "--aggr-artifact-digest")] do
      if let some val ← IO.getEnv envVar then
        if !val.isEmpty then
          rawVerifyFlags := rawVerifyFlags ++ #[flag, val]
    if let some raw ← IO.getEnv "IX_AGGR_FIXED_IXVM_VK" then
      match raw.trimAscii.toString.toLower with
      | "0" | "false" | "no" => rawVerifyFlags := rawVerifyFlags ++ #["--aggr-mode", "dynamic"]
      | "1" | "true" | "yes" => rawVerifyFlags := rawVerifyFlags ++ #["--aggr-mode", "fixed"]
      | _ => pure ()
    requireOk (← invoke producer (#["verify", "--backend", "ixvm-a", "--aggregate", "--root-only"] ++
      rawVerifyFlags ++ #[toString addr]))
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
