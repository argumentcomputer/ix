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

private def invoke (home : System.FilePath) (args : Array String)
    (setupEnv : Array (String × Option String) := #[]) : IO IO.Process.Output := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  IO.Process.output { cmd := ix.toString, args, env := #[("HOME", some home.toString),
    ("IX_KZG_SRS", none), ("IX_KZG_SRS_CACHE", none),
    ("IX_PARAMS_DIR", some (home / "params").toString),
    ("IX_GROTH16_ARTIFACTS", none)] ++ setupEnv }

private def rejects (home : System.FilePath) (args : Array String) (message : String)
    (setupEnv : Array (String × Option String) := #[]) : IO Unit := do
  let out ← invoke home args setupEnv
  unless out.exitCode != 0 && (out.stderr.splitOn message).length > 1 do
    throw <| IO.userError s!"expected rejection ({message}): {args}\n{out.stdout}\n{out.stderr}"

/-- A recursive KZG proof of `Nat.add_comm`'s aggregate root under the bundled
keys, a serialized `Ixon.Proof` with its claim (see `PROVENANCE.md` beside it). -/
private def compressedFixture : System.FilePath :=
  "Tests/Fixtures/Compression/nat-add-comm.ixon-proof"

/-- The bundled release keys belong to the current formal backends.

- `ix compress` accepts the formal aggregation key: the
  release has a layout (`.ixl`) for it, and a formal statement carries the
  release's statement prefix, the checks it makes before proving. Another
  IxVM backend's statement is refused.
- `ix verify` accepts a compressed proof of a formal aggregate root under the
  bundled keys, and refuses the same proof under another claim.

The IxVM and aggregation artifacts are `IX_AIUR_ARTIFACT` and
`IX_AGGR_ARTIFACT`, or the checkout's cached exports. -/
def releaseAccepts (home : System.FilePath) : IO Unit := do
  let ctx ← Ix.Cli.FormalAggregate.context default
  let layout ← Ix.Cli.Compression.releaseRootLayout ctx.aggr.key
  unless layout.extract 0 8 == "IXROOTL\x00".toUTF8 do
    throw <| IO.userError "the release root layout is not an .ixl file"
  let testHash := Address.blake3 "release".toUTF8
  -- a claim the claim policy admits, so that `ix verify` refuses it in the verifier
  let claimCtx ← IO.ofExcept Ix.ClaimContext.ofDefaultTable
  let claim := Ix.Claim.checkEnv claimCtx testHash none
  Ix.Cli.Compression.checkReleaseStatement (Ix.Claim.ser claim)
    (Ix.Cli.FormalAggregate.statementBytes ctx.toKeys claim)
  let other := { ctx with
    allowed := Aggr.allowedBlob ctx.ixvm.key (ctx.ixvm.index + 1) ctx.aggr.key ctx.aggr.index }
  let refused ←
    try
      Ix.Cli.Compression.checkReleaseStatement (Ix.Claim.ser claim)
        (Ix.Cli.FormalAggregate.statementBytes other.toKeys claim)
      pure false
    catch _ => pure true
  unless refused do
    throw <| IO.userError "the release accepted another backend's statement"
  let bytes ← IO.FS.readBinFile ((← Ix.Cli.FormalAiur.repoRoot) / compressedFixture)
  let fixture ← IO.ofExcept (Ixon.Proof.de bytes)
  unless Ix.Cli.Compression.isCompressed fixture.proof do
    throw <| IO.userError s!"{compressedFixture} is not a compressed proof"
  let addr ← putProof home bytes
  let out ← invoke home #["verify", toString addr]
  unless out.exitCode == 0 && (out.stdout.splitOn "Aztec Ignition").length > 1 do
    throw <| IO.userError s!"the bundled compressed proof did not verify:\n{out.stdout}\n{out.stderr}"
  let moved ← putProof home (Ixon.Proof.ser { fixture with claim := claim })
  let out ← invoke home #["verify", toString moved]
  unless out.exitCode != 0 && (out.stderr.splitOn "refused:").length == 1 do
    throw <| IO.userError s!"the bundled compressed proof verified another claim, or the claim \
      policy refused it before the verifier ran:\n{out.stdout}\n{out.stderr}"
  IO.println "compression CLI: the release keys accept the formal backends"

/-- Host-only compression CLI checks (BN254 curve, setup, and proof rejection).
Never invokes `FormalAggregate.context` or builds Mathlib/formal exporters, so
`host-test-cli` stays strictly Mathlib-free on `ci-host`. -/
public def runHost : IO Unit := do
  unless (← Ix.Cli.Compression.curve) == "bn254" do
    throw <| IO.userError "unexpected compression curve"
  for tag in ["IXCMP", "IXBN", "IXACG", "IXAUCH"] do
    unless Ix.Cli.Compression.isCompressed tag.toUTF8 do
      throw <| IO.userError s!"unrecognized compressed proof family: {tag}"
  let home ← IO.FS.createTempDir
  let setupError := "no BN254 Ignition SRS is installed; run `ix compress setup`"
  try
    let help ← invoke home #["compress", "--help"]
    unless help.exitCode == 0 && (help.stdout.splitOn "--root-vk").length > 1
        && (help.stdout.splitOn "COMPACT_400KB_BALANCED").length > 1
        && (help.stdout.splitOn "ULTRA_COMPACT_400KB_ZK").length > 1
        && (help.stdout.splitOn "IXL3BN1/IXL3BL1").length > 1
        && (help.stdout.splitOn "--l3-verifier").length > 1 do
      throw <| IO.userError s!"compress help failed: {help.stdout} {help.stderr}"
    let stagesHelp ← invoke home #["compress", "run-stages", "--help"]
    unless stagesHelp.exitCode == 0
        && (stagesHelp.stdout.splitOn "IXL3BN1/IXL3BL1").length > 1
        && (stagesHelp.stdout.splitOn "ix-l3-verifier-v1").length > 1 do
      throw <| IO.userError s!"compress run-stages help failed: {stagesHelp.stdout} {stagesHelp.stderr}"
    let verifyHelp ← invoke home #["verify", "--help"]
    unless verifyHelp.exitCode == 0
        && (verifyHelp.stdout.splitOn "--l3-verifier").length > 1
        && (verifyHelp.stdout.splitOn "--l3-verifier-blake3").length > 1 do
      throw <| IO.userError s!"verify help failed: {verifyHelp.stdout} {verifyHelp.stderr}"
    -- Endpoint 1 Plonkish STARK preflight descriptions and envelope version decoding
    let preV6 ← Ix.Cli.CompressCmd.preflight default { finalProof := 3 }
    unless (preV6.splitOn "COMPACT_400KB_BALANCED").length > 1
        && (preV6.splitOn "NON-ZK").length > 1 do
      throw <| IO.userError s!"unexpected --stark-128 preflight: {preV6}"
    let preZkCompact ← Ix.Cli.CompressCmd.preflight default { finalProof := 4, compact := true }
    unless (preZkCompact.splitOn "ULTRA_COMPACT_400KB_ZK").length > 1
        && (preZkCompact.splitOn "zero-knowledge").length > 1 do
      throw <| IO.userError s!"unexpected --stark-128-zk --compact preflight: {preZkCompact}"
    let preCompactRoot ← Ix.Cli.CompressCmd.preflight default
      { finalProof := 3, blake3Air := true, compactRoot := true }
    unless (preCompactRoot.splitOn "Blake3Air").length > 1
        && (preCompactRoot.splitOn "lb=2, q=108, qpow=28, mla=3").length > 1 do
      throw <| IO.userError s!"unexpected --stark-128 --blake3-air --compact-root preflight: {preCompactRoot}"
    -- The setup banner states what development final keys are.
    let devPlonk := (Ix.Cli.CompressCmd.finalSetupNote { finalProof := 1, devFinalSrs := true }).getD ""
    let devGroth := (Ix.Cli.CompressCmd.finalSetupNote { finalProof := 2, devFinalSrs := true }).getD ""
    unless (devPlonk.splitOn "known-trapdoor development SRS").length > 1
        && (devPlonk.splitOn "never deploy").length > 1
        && (devGroth.splitOn "NOT production-secure").length > 1
        && (Ix.Cli.CompressCmd.finalSetupNote { finalProof := 1 }).isNone do
      throw <| IO.userError s!"--dev-final-srs banner note changed: {devPlonk} / {devGroth}"
    let v1Prefix := Ix.Cli.StarkShrinker.magic ++ ByteArray.mk #[1, 0]
    let v2Prefix := Ix.Cli.StarkShrinker.magic ++ ByteArray.mk #[2, 0]
    let v3Prefix := Ix.Cli.StarkShrinker.magic ++ ByteArray.mk #[3, 0]
    let v4Prefix := Ix.Cli.StarkShrinker.magic ++ ByteArray.mk #[4, 0]
    unless Ix.Cli.StarkShrinker.envelopeVersion v1Prefix == some 1
        && Ix.Cli.StarkShrinker.envelopeVersion v2Prefix == some 2
        && Ix.Cli.StarkShrinker.envelopeVersion v3Prefix == some 3
        && Ix.Cli.StarkShrinker.envelopeVersion v4Prefix == some 4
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
    rejects home #["compress", toString old, "--bls12-381", "--aiur-stages",
      partialManifest.toString, "--aiur-stages-blake3",
      toString (Address.blake3 partialJson.compress.toUTF8)] "compression requires a final plonk stage"
    rejects home #["compress", toString old, "--groth16", "--plonk"]
      "choose at most one"
    rejects home #["compress", toString old, "--stark-128", "--stark-128-zk"]
      "choose at most one"
    rejects home #["compress", toString old, "--stark-128", "--groth16"]
      "choose at most one"
    rejects home #["compress", toString old, "--bn254", "--bls12-381"]
      "choose at most one"
    rejects home #["compress", toString old, "--stark-128", "--bls12-381"]
      "not used with --stark-128 / --stark-128-zk"
    rejects home #["compress", toString old, "--stark-128", "--dev-kzg-srs"]
      "not used with --stark-128 / --stark-128-zk"
    rejects home #["compress", toString old, "--compact"]
      "--compact requires --stark-128 or --stark-128-zk"
    let shrunk : Ixon.Proof := { claim, proof := "IXSTARK6\x00".toUTF8 }
    let shrunkAddr ← putProof home (Ixon.Proof.ser shrunk)
    rejects home #["compress", toString shrunkAddr, "--stark-128"]
      "already compressed or shrunk"
    rejects home #["compress", toString shrunkAddr, "--stark-128-zk"]
      "already compressed or shrunk"
    -- Truncated and unknown-version IXSTARK6 envelopes fail closed before loading formal artifacts
    rejects home #["verify", toString shrunkAddr]
      "truncated or malformed IXSTARK6 envelope header"
    let shrunkV4 : Ixon.Proof := { claim, proof := v4Prefix }
    let shrunkV4Addr ← putProof home (Ixon.Proof.ser shrunkV4)
    rejects home #["verify", toString shrunkV4Addr]
      "unsupported IXSTARK6 envelope version 4"
    -- Plonkish v2 and v3 envelopes paired with a Catalog claim are rejected fail-closed
    let v2CatalogRejected ←
      try
        let _ ← Ix.Cli.FormalAggregate.verifyShrunkProof default shrunkV4Addr
          { claim := Ix.Claim.catalog testHash, proof := v2Prefix } ""
        pure false
      catch e =>
        pure (decide (((toString e).splitOn "Plonkish v2 shrunk STARK proof").length > 1))
    unless v2CatalogRejected do
      throw <| IO.userError "verifyShrunkProof did not reject v2 Plonkish envelope for a Catalog claim"
    let v3CatalogRejected ←
      try
        let _ ← Ix.Cli.FormalAggregate.verifyShrunkProof default shrunkV4Addr
          { claim := Ix.Claim.catalog testHash, proof := v3Prefix } ""
        pure false
      catch e =>
        pure (decide (((toString e).splitOn "Plonkish v3 (Blake3Air) shrunk STARK proof").length > 1))
    unless v3CatalogRejected do
      throw <| IO.userError "verifyShrunkProof did not reject v3 (Blake3Air) Plonkish envelope for a Catalog claim"
    rejects home #["compress", toString old, "--aiur-chain", "missing-chain.json",
      "--aiur-gl", "gl.ixa", "--dev-kzg-srs"] "cannot be combined"
    rejects home #["verify", toString old, "--aiur-chain", "missing-chain.json"]
      "requires --aggregate"
    rejects home #["prove", "--ixe", "missing.ixe", "--ixes", "missing.ixes",
      "--compress", "fri"] "unknown compression output"
    rejects home #["compress", toString old, "--dev-final-srs"]
      "--dev-final-srs requires a final proof system"
    for finalFlag in #["--plonk", "--groth16"] do
      rejects home #["compress", toString old, finalFlag, "--dev-kzg-srs"]
        "development inner KZG requires --dev-final-srs with a final proof"
    unless old != addr && native.claim == compressed.claim do
      throw <| IO.userError "compression must preserve claim identity and change proof identity"
    rejects home #["compress", toString old] setupError
    rejects home #["compress", toString old, "--dev-kzg-srs", "--out", (home / "run").toString]
      "formal aggregate root"
    rejects home #["compress", toString otherAddr, "--dev-kzg-srs", "--out", (home / "run").toString]
      "aggregate CheckEnv proof"
    unless !(← (home / "run").pathExists) do
      throw <| IO.userError "unsupported input created output"
    let fileProof : Ixon.Proof := { other with proof := "file-native".toUTF8 }
    let fileBytes := Ixon.Proof.ser fileProof
    let filePath := home / "aggregate-proof.bin"
    IO.FS.writeBinFile filePath fileBytes
    let (fileAddr, loaded) ← Ix.Cli.Compression.readProofInput filePath.toString
    unless fileAddr == Address.blake3 fileBytes && Ixon.Proof.ser loaded == fileBytes do
      throw <| IO.userError "file input changed the proof or its content address"
    rejects home #["compress", filePath.toString, "--dev-kzg-srs", "--out", (home / "file-run").toString]
      "aggregate CheckEnv proof"
    let fileHex := toString fileAddr
    let storedFile := home / ".ix/store" / (fileHex.take 2).toString /
      ((fileHex.drop 2).take 2).toString / ((fileHex.drop 4).take 2).toString /
      (fileHex.drop 6).toString
    unless !(← storedFile.pathExists) && !(← (home / "file-run").pathExists) do
      throw <| IO.userError "file input was imported into the store or created output before validation"
    rejects home #["compress", toString addr, "--dev-kzg-srs"] "already compressed"
    let missingSrs := #[("IX_KZG_SRS", some (home / "missing-srs.bin").toString)]
    rejects home #["compress", toString addr] setupError missingSrs
    rejects home #["compress", toString addr, "--dev-kzg-srs"] "already compressed" missingSrs
    rejects home #["compress", toString addr, "--groth16", "--dev-final-srs"] setupError missingSrs
    for finalFlag in #["--plonk", "--groth16"] do
      rejects home #["compress", toString addr, finalFlag, "--dev-kzg-srs", "--dev-final-srs"]
        "already compressed" missingSrs
      rejects home #["compress", filePath.toString, finalFlag, "--dev-kzg-srs", "--dev-final-srs"]
        "aggregate CheckEnv proof" missingSrs
    rejects home #["prove", "--ixe", "missing.ixe", "--ixes", "missing.ixes",
      "--compress", "groth16", "--dev-final-srs"] setupError missingSrs
    rejects home #["verify", toString addr] "unsupported compressed proof version"
    rejects home #["verify", toString addr, "--dev-srs"] "unsupported compressed proof version"
    rejects home #["verify", toString addr, "--verifier-bundle", "/missing", "--dev-srs"]
      "must be supplied together"
    rejects home #["verify", toString addr, "--verifier-bundle", "/missing",
      "--verifier-bundle-blake3", String.ofList (List.replicate 64 '0')]
      "requires --dev-srs"

    let unknownKey := ByteArray.mk #[73, 88, 66, 78, 0, 0, 0, 1] ++
      ByteArray.mk (Array.replicate 32 0)
    let unknownAddr ← putProof home (Ixon.Proof.ser { claim, proof := unknownKey })
    rejects home #["verify", toString unknownAddr] "other than the"
    rejects home #["verify", toString unknownAddr, "--dev-srs"] "other than the"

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
    rejects home #["compress", toString l3Addr, "--dev-kzg-srs"] "already compressed or shrunk"
    rejects home #["verify", toString l3Addr] "--l3-verifier"
    rejects home #["verify", "--aggregate", toString l3Addr] "--l3-verifier"
    rejects home #["verify", toString l3Addr, "--l3-verifier", "/missing"]
      "must be supplied together"
    rejects home #["verify", toString l3Addr, "--l3-verifier-blake3",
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
    rejects home #["verify", toString l3Addr, "--l3-verifier", l3BundlePath.toString,
      "--l3-verifier-blake3", hexOf '0' 64, "--dev-srs"] "differs from pinned"
    rejects home #["verify", toString l3Addr, "--l3-verifier", l3BundlePath.toString,
      "--l3-verifier-blake3", l3BundlePin] "development setup"
    rejects home #["verify", l3File.toString, "--l3-verifier", l3BundlePath.toString,
      "--l3-verifier-blake3", l3BundlePin] "development setup"
    rejects home #["verify", toString l3Addr, "--l3-verifier", l3BundlePath.toString,
      "--l3-verifier-blake3", l3BundlePin, "--verifier-bundle", "/x"]
      "cannot be combined with --verifier-bundle"
    rejects home #["verify", toString l3Addr, "--l3-verifier", l3BundlePath.toString,
      "--l3-verifier-blake3", l3BundlePin, "--dev-srs"] "L3 bn254 PLONK verification failed"
    -- Eager bundle validation rejects malformed VK magic and mismatched setup anchors
    -- even when `--dev-srs` is passed.
    let badVkJson := mkL3BundleJson
      "96ca1e8d176b8f0fb41dc5a66bdd553ba480489369abc337a7c5b397d3c8279d"
      (hexOf '4' 128) (hexOf '5' 640)
    let badVkPath := home / "l3-verifier-bad-vk.json"
    IO.FS.writeFile badVkPath badVkJson
    let badVkPin := toString (Address.blake3 badVkJson.toUTF8)
    rejects home #["verify", toString l3Addr, "--l3-verifier", badVkPath.toString,
      "--l3-verifier-blake3", badVkPin, "--dev-srs"] "L3 BN254 terminal VK decode failed"
    let badAnchorsJson := mkL3BundleJson l3VkSha256Hex l3VkHex
      ("01" ++ (l3AnchorsHex.drop 2).toString)
    let badAnchorsPath := home / "l3-verifier-bad-anchors.json"
    IO.FS.writeFile badAnchorsPath badAnchorsJson
    let badAnchorsPin := toString (Address.blake3 badAnchorsJson.toUTF8)
    rejects home #["verify", toString l3Addr, "--l3-verifier", badAnchorsPath.toString,
      "--l3-verifier-blake3", badAnchorsPin, "--dev-srs"] "VK KZG setup anchors differ"
    IO.println "compression CLI: BN254 setup and proof rejection checks passed"
  finally
    IO.FS.removeDirAll home

/-- Formal-artifact release-key acceptance check (`releaseAccepts`). Requires
`IX_AIUR_ARTIFACT` / `IX_AGGR_ARTIFACT` (or formal `.ixa` exports) and belongs
in formal CI (`ci:binding-proof` / `formal-check`), never on Mathlib-free
`host-test-cli`. -/
public def runRelease : IO Unit := do
  let home ← IO.FS.createTempDir
  try
    releaseAccepts home
  finally
    IO.FS.removeDirAll home

private def natAddCommClaimDigest : String :=
  "7276777b46265570e99e572d223026bcab0647c82ed340b7790c6033433e7763"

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
      envFile.toString, file.toString], #["shard", envFile.toString, "--shards", "2",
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
    requireOk (← invoke producer #["verify", "--aggregate", toString addr])
    IO.println s!"Verified raw aggregate {addr} for claim {expected}"
    let stages ← required "IX_BLS_STAGES"
    let stagesPin ← required "IX_BLS_STAGES_BLAKE3"
    let verifier ← required "IX_BLS_VERIFIER"
    let verifierPin ← required "IX_BLS_VERIFIER_BLAKE3"
    let out := dir / "stages"
    let compressArgs := fun (input : Address) (dest : System.FilePath) =>
      #["compress", toString input, "--bls12-381", "--aiur-stages", stages,
        "--aiur-stages-blake3", stagesPin, "--out", dest.toString]
    requireOk (← invoke producer (compressArgs addr out))
    let file := out / "proof.ixon-proof"
    let proof ← IO.ofExcept (Ixon.Proof.de (← IO.FS.readBinFile file))
    unless proof.claim == root.claim &&
        proof.proof.extract 0 8 == Ix.Cli.FormalAggregate.l3Bls12381ProofTag do
      throw <| IO.userError "compress produced the wrong claim or proof family"
    let flags := #["--l3-verifier", verifier, "--l3-verifier-blake3", verifierPin]
    let verified ← invoke consumer (#["verify", file.toString] ++ flags)
    requireOk verified
    unless verified.stdout.contains expected && verified.stdout.contains "Filecoin" do
      throw <| IO.userError s!"unexpected release verification result: {verified.stdout}"
    let ctx ← IO.ofExcept Ix.ClaimContext.ofDefaultTable
    let wrongClaim := Ix.Claim.checkEnv ctx (Address.blake3 "different root".toUTF8) none
    let moved ← putProof consumer (Ixon.Proof.ser { proof with claim := wrongClaim })
    rejects consumer (#["verify", toString moved] ++ flags) "PLONK verification failed"
    rejects consumer #["verify", file.toString, "--l3-verifier", verifier,
      "--l3-verifier-blake3", String.ofList (List.replicate 64 '0')] "differs from pinned"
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
