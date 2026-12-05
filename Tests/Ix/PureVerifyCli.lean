import Ix.Cli.FormalAiur
import Ix.Cli.FormalAggregate
import Ix.Cli.VerifyCmd
import Ix.Cli.PureStarkVerifierKernel
import Ix.Cert.MultiStark.Verifier
import Ix.IxVM.RecordSections
import IxCK.Kernel.Ixon.Prelude

/-! # Pure-Lean Protocol `v6` Verifier & `.ixe` Loading CLI Tests (`Tests.Ix.PureVerifyCli`)

Verifies the Phase 5 zero-FFI verifier cutover:
1. `Ix.Cli.PureStarkVerifierKernel` installs the pure-Lean certified batch verifier
   (`Ix.Cert.MultiStark.verifyBatchBytesTensorCapped`) with zero `rs_formal_system_verify` calls.
2. `PureStarkVerifier.{stripIxvmMagic, ixvmClaimsBytes, aggrClaimsBytes, verifyProtocolV6}`:
   - Exact claim wire parity with `Ix.Cert.MultiStark.decodeClaims`.
   - Production 128-bit security floor rejection on below-floor toy fixtures.
   - Positive + proof/claims/VK tamper controls on committed Protocol `v6` fixtures.
3. Pure-Lean `Ixon.deEnvVerifiedLazy` loading on `ix verify --ixe`:
   - Accepts valid canonical `.ixe` + `.ixes` partition.
   - Rejects 1-bit payload/merkle-root tamper and trailing-byte tampering.
4. `runLive`: full end-to-end live Protocol `v6` STARK proof generation (`ix prove`) and
   100% pure-Lean `ix verify --ixvm-vk <vk> --aiur-artifact <absent>` (proving zero `.ixa`
   loading and zero `rs_formal_system_verify` FFI), plus 5 negative tamper controls
   (proof bit-flip, trailing byte, bad magic, tampered VK, wrong claim).
-/

namespace Tests.Ix.PureVerifyCli

open Ix.Cli Ix.Cli.FormalAiur Ix.Cli.PureStarkVerifier

private def flipByte (bs : ByteArray) (i : Nat) : ByteArray :=
  if h : i < bs.size then
    bs.set i (bs[i]'h ^^^ 0x01) h
  else bs

private def mentions (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def parseVerify (args : List String) : IO Cli.Parsed := do
  match verifyCmd.parse args with
  | .ok (_, parsed) => return parsed
  | .error _ => throw (IO.userError s!"pure-verify-cli: failed to parse verify args {args}")

private def u32le (n : Nat) : ByteArray :=
  ⟨#[UInt8.ofNat (n % 256), UInt8.ofNat ((n >>> 8) % 256),
     UInt8.ofNat ((n >>> 16) % 256), UInt8.ofNat ((n >>> 24) % 256)]⟩

/-- Minimal valid single-shard `.ixes` manifest covering `blocks`. -/
private def buildSingleShardIxes (blocks : Array Address) : ByteArray := Id.run do
  let mut bs : ByteArray := "IXES\x00\x00\x00\x00".toUTF8
  bs := bs ++ ⟨Array.replicate 16 0⟩       -- total_cross_ingress (u128)
  bs := bs ++ u32le 1                       -- n = 1 shard
  bs := bs ++ u32le 0                       -- shardId = 0
  bs := bs ++ ⟨Array.replicate 24 0⟩       -- heartbeats + own_size + cross_ingress
  bs := bs.push 0                           -- no assumption_root
  bs := bs ++ u32le blocks.size             -- block count
  for b in blocks do bs := bs ++ b.hash     -- 32-byte block address
  bs := bs ++ u32le 0                       -- 0 foreign_blocks
  return bs

/-- Minimal valid 1-constant `.ixe` environment carrying the default role binding. -/
private def buildTinyEnv : Except String (Ixon.Env × Address) := do
  let ty : Ixon.Expr := .leanAll (.sort 0) (.leanAll (.var 0) (.var 1))
  let value : Ixon.Expr := .leanLam (.sort 0) (.leanLam (.var 0) (.var 0))
  let c : Ixon.Constant := ⟨.defn ⟨.defn, .safe, {}, 0, ty, value⟩, #[], #[], #[.zero], #[]⟩
  let c ← IxVM.RecordSections.withSection {} c
  let addr := Address.blake3 (Ixon.ser c)
  let nm := Ix.Name.fromLeanName `tiny_id
  let anon := Ix.Name.mkAnon
  let strBytes := "tiny_id".toUTF8
  let env := ({} : Ixon.Env).storeConst addr c
  let (env, _) := env.storeBlob strBytes
  let env := { env with
    anonHints := env.anonHints.insert addr (.regular 0)
    names := env.names.insert anon.getHash anon |>.insert nm.getHash nm
    named := env.named.insert nm { addr, constMeta := .empty } }
  let bytes ← Ix.Kernel.Reader.defaultTableBytes
  let address ← Ix.Kernel.Reader.defaultTableAddress
  pure ({ env with roleBinding := some { address, bytes } }, addr)

/-- Run positive roundtrip + exhaustive negative tamper controls for pure-Lean Endpoint 1
(`--stark-128`, `IXSTARK6` v1 / Plonkish v2 `B3_All` / Plonkish v3 `Blake3Air` / Aiur v3
`compact-v1`) directly via `CertiFri.Stark.Profile.verifyBytesPinned` across all 3 shipped
8-ary EP1 profiles (`balanced`, `fast`, `compact`) plus v1 (`DEFAULT_PARAMS`). -/
def verifyEp1Fixtures : IO Unit := do
  let base : System.FilePath := "Tests/Fixtures/Ep1"
  let loadDir (name : String) : IO (ByteArray × ByteArray × ByteArray × ByteArray × ByteArray × ByteArray × ByteArray) := do
    let d := base / name
    unless ← (d / "envelope.bin").pathExists do
      throw (IO.userError s!"pure-verify-cli(ep1): missing committed fixture {d / "envelope.bin"}")
    let vk ← IO.FS.readBinFile (d / "outer_vk.bin")
    let vkUnpinned ← IO.FS.readBinFile (d / "outer_vk_unpinned.bin")
    let clm ← IO.FS.readBinFile (d / "claims.bin")
    let env ← IO.FS.readBinFile (d / "envelope.bin")
    let svk ← IO.FS.readBinFile (d / "shrinker_vk_digest.bin")
    let ivk ← IO.FS.readBinFile (d / "inner_vk_digest.bin")
    let cd ← IO.FS.readBinFile (d / "claim_digest.bin")
    pure (vk, vkUnpinned, clm, env, svk, ivk, cd)

  -- 1. Plonkish EP1 fixtures across all three shipped profiles: balanced (v2), fast (v2), compact (v3 Blake3Air)
  for (name, blake3Air) in #[("balanced", false), ("fast", false), ("compact", true)] do
    let (vk, vkUnpinned, clm, env, svk, ivk, cd) ← loadDir name
    let banner ← PureStarkVerifier.verifyEp1Plonkish vk clm env svk ivk cd blake3Air true 1 1
    unless mentions banner "Pure-Lean CertiFri.Stark.Profile.verifyBytesPinned" &&
        mentions banner "stage_1_pinning=1" do
      throw (IO.userError s!"pure-verify-cli(ep1): {name}: unexpected banner:\n{banner}")
    -- Negative: 1-bit flip in middle of compact-v1 payload
    let mid := 141 + (env.size - 141) / 2
    if (← (PureStarkVerifier.verifyEp1Plonkish vk clm (flipByte env mid) svk ivk cd blake3Air true 1 1).toBaseIO).isOk then
      throw (IO.userError s!"pure-verify-cli(ep1): {name}: accepted 1-bit tampered proof mid-payload")
    -- Negative: 1-bit flip in pinned ShardPins trailer (last byte)
    if (← (PureStarkVerifier.verifyEp1Plonkish vk clm (flipByte env (env.size - 1)) svk ivk cd blake3Air true 1 1).toBaseIO).isOk then
      throw (IO.userError s!"pure-verify-cli(ep1): {name}: accepted 1-bit tampered pinned trailer")
    -- Negative: trailing byte appended to envelope
    if (← (PureStarkVerifier.verifyEp1Plonkish vk clm (env.push 0) svk ivk cd blake3Air true 1 1).toBaseIO).isOk then
      throw (IO.userError s!"pure-verify-cli(ep1): {name}: accepted envelope with trailing byte")
    -- Negative: header mode byte flipped (`--stark-128` -> `--stark-128-zk`)
    let zkHeader := env.set! 15 2
    if (← (PureStarkVerifier.verifyEp1Plonkish vk clm zkHeader svk ivk cd blake3Air true 1 1).toBaseIO).isOk then
      throw (IO.userError s!"pure-verify-cli(ep1): {name}: accepted mode=2 (ZK) envelope in transparent pure-Lean verifier")
    -- Negative: header FRI num_queries tampered
    if (← (PureStarkVerifier.verifyEp1Plonkish vk clm (flipByte env 27) svk ivk cd blake3Air true 1 1).toBaseIO).isOk then
      throw (IO.userError s!"pure-verify-cli(ep1): {name}: accepted tampered FRI num_queries header")
    -- Negative: header / expected digest mismatches (shrinker VK, inner VK, claim)
    if (← (PureStarkVerifier.verifyEp1Plonkish vk clm env (flipByte svk 0) ivk cd blake3Air true 1 1).toBaseIO).isOk then
      throw (IO.userError s!"pure-verify-cli(ep1): {name}: accepted wrong shrinker VK digest")
    if (← (PureStarkVerifier.verifyEp1Plonkish vk clm env svk (flipByte ivk 0) cd blake3Air true 1 1).toBaseIO).isOk then
      throw (IO.userError s!"pure-verify-cli(ep1): {name}: accepted wrong inner VK digest")
    if (← (PureStarkVerifier.verifyEp1Plonkish vk clm env svk ivk (flipByte cd 0) blake3Air true 1 1).toBaseIO).isOk then
      throw (IO.userError s!"pure-verify-cli(ep1): {name}: accepted wrong claim digest")
    -- Negative: wrong blake3Air backend expectation
    if (← (PureStarkVerifier.verifyEp1Plonkish vk clm env svk ivk cd (!blake3Air) true 1 1).toBaseIO).isOk then
      throw (IO.userError s!"pure-verify-cli(ep1): {name}: accepted mismatched blake3Air backend")
    -- Negative: 1-bit flip in expected claims bytes
    if (← (PureStarkVerifier.verifyEp1Plonkish vk (flipByte clm (clm.size - 1)) env svk ivk cd blake3Air true 1 1).toBaseIO).isOk then
      throw (IO.userError s!"pure-verify-cli(ep1): {name}: accepted 1-bit tampered claims")
    -- Negative: 1-bit flip in outer VK bytes
    if (← (PureStarkVerifier.verifyEp1Plonkish (flipByte vk 6) clm env svk ivk cd blake3Air true 1 1).toBaseIO).isOk then
      throw (IO.userError s!"pure-verify-cli(ep1): {name}: accepted 1-bit tampered outer VK")
    -- Negative: unpinned outer VK (`stage_1_pinning = 0`) MUST be rejected!
    match ← (PureStarkVerifier.verifyEp1Plonkish vkUnpinned clm env svk ivk cd blake3Air true 1 1).toBaseIO with
    | .ok _ => throw (IO.userError s!"pure-verify-cli(ep1): {name}: accepted stage_1_pinning=0 outer VK")
    | .error e =>
      unless mentions (toString e) "stage_1_pinning=0" do
        throw (IO.userError s!"pure-verify-cli(ep1): {name}: unexpected stage_1_pinning=0 error: {e}")

  -- 2. Aiur v3 3-circuit `fast` fixture (preprocessed table + 5 unused active bitmap padding bits)
  let (vk, vkUnpinned, clm, env, svk, ivk, cd) ← loadDir "fast_aiur_v3"
  let bannerV3 ← PureStarkVerifier.verifyEp1AiurV3 vk clm env svk ivk cd 1 2 0 true 3
  unless mentions bannerV3 "Pure-Lean CertiFri.Stark.Profile.verifyBytesPinned" &&
      mentions bannerV3 "3/3 circuits active" do
    throw (IO.userError s!"pure-verify-cli(ep1): fast_aiur_v3: unexpected banner:\n{bannerV3}")
  -- Negative: 1-bit proof & pinned trailer flips, trailing byte, header/claim/VK tamper, stage_1_pinning=0
  if (← (PureStarkVerifier.verifyEp1AiurV3 vk clm (flipByte env (143 + (env.size - 143) / 2)) svk ivk cd 1 2 0 true 3).toBaseIO).isOk then
    throw (IO.userError "pure-verify-cli(ep1): fast_aiur_v3: accepted 1-bit tampered proof")
  if (← (PureStarkVerifier.verifyEp1AiurV3 vk clm (flipByte env (env.size - 1)) svk ivk cd 1 2 0 true 3).toBaseIO).isOk then
    throw (IO.userError "pure-verify-cli(ep1): fast_aiur_v3: accepted 1-bit tampered pinned trailer")
  if (← (PureStarkVerifier.verifyEp1AiurV3 vk clm (env.push 0) svk ivk cd 1 2 0 true 3).toBaseIO).isOk then
    throw (IO.userError "pure-verify-cli(ep1): fast_aiur_v3: accepted trailing byte")
  if (← (PureStarkVerifier.verifyEp1AiurV3 vk (flipByte clm (clm.size - 1)) env svk ivk cd 1 2 0 true 3).toBaseIO).isOk then
    throw (IO.userError "pure-verify-cli(ep1): fast_aiur_v3: accepted tampered claims")
  if (← (PureStarkVerifier.verifyEp1AiurV3 (flipByte vk 6) clm env svk ivk cd 1 2 0 true 3).toBaseIO).isOk then
    throw (IO.userError "pure-verify-cli(ep1): fast_aiur_v3: accepted tampered outer VK")
  if (← (PureStarkVerifier.verifyEp1AiurV3 vk clm env (flipByte svk 0) ivk cd 1 2 0 true 3).toBaseIO).isOk then
    throw (IO.userError "pure-verify-cli(ep1): fast_aiur_v3: accepted wrong shrinker VK digest")
  if (← (PureStarkVerifier.verifyEp1AiurV3 vk clm env svk ivk cd 1 2 1 true 3).toBaseIO).isOk then
    throw (IO.userError "pure-verify-cli(ep1): fast_aiur_v3: accepted wrong key policy")
  match ← (PureStarkVerifier.verifyEp1AiurV3 vkUnpinned clm env svk ivk cd 1 2 0 true 3).toBaseIO with
  | .ok _ => throw (IO.userError "pure-verify-cli(ep1): fast_aiur_v3: accepted stage_1_pinning=0 outer VK")
  | .error e =>
    unless mentions (toString e) "stage_1_pinning=0" do
      throw (IO.userError s!"pure-verify-cli(ep1): fast_aiur_v3: unexpected stage_1_pinning=0 error: {e}")
  -- Negative: noncanonical active bitmap padding bit (`env[143 + 1] |= 0x80` for 3 circuits)
  let badPad := env.set! 144 (env.get! 144 ||| 0x80)
  match ← (PureStarkVerifier.verifyEp1AiurV3 vk clm badPad svk ivk cd 1 2 0 true 3).toBaseIO with
  | .ok _ => throw (IO.userError "pure-verify-cli(ep1): fast_aiur_v3: accepted noncanonical active bitmap padding")
  | .error e =>
    unless mentions (toString e) "padding" do
      throw (IO.userError s!"pure-verify-cli(ep1): fast_aiur_v3: unexpected padding error: {e}")
  -- Negative: unpinned compact-v1 payload (without ShardPins trailer) re-headered into v3 envelope
  let unpinnedCompact ← IO.FS.readBinFile (base / "fast_aiur_v3" / "unpinned_compact.bin")
  let mut unpinnedEnv := env.extract 0 135
  let uLen := unpinnedCompact.size.toUInt64
  for i in [0:8] do
    unpinnedEnv := unpinnedEnv.push ((uLen >>> (8 * i).toUInt64) &&& 0xFF).toUInt8
  unpinnedEnv := unpinnedEnv ++ unpinnedCompact
  if (← (PureStarkVerifier.verifyEp1AiurV3 vk clm unpinnedEnv svk ivk cd 1 2 0 true 3).toBaseIO).isOk then
    throw (IO.userError "pure-verify-cli(ep1): fast_aiur_v3: accepted unpinned compact-v1 payload")

  -- 3. Standalone Aiur v1 (`DEFAULT_PARAMS`, raw pinned BatchProof)
  let (vk, vkUnpinned, clm, env, svk, ivk, cd) ← loadDir "v1_default"
  let bannerV1 ← PureStarkVerifier.verifyEp1AiurV1 vk clm env svk ivk cd
  unless mentions bannerV1 "Pure-Lean CertiFri.Stark.Profile.verifyBytesPinned" do
    throw (IO.userError s!"pure-verify-cli(ep1): v1_default: unexpected banner:\n{bannerV1}")
  if (← (PureStarkVerifier.verifyEp1AiurV1 vk clm (flipByte env (env.size - 1)) svk ivk cd).toBaseIO).isOk then
    throw (IO.userError "pure-verify-cli(ep1): v1_default: accepted 1-bit tampered proof")
  if (← (PureStarkVerifier.verifyEp1AiurV1 vk clm (env.push 0) svk ivk cd).toBaseIO).isOk then
    throw (IO.userError "pure-verify-cli(ep1): v1_default: accepted trailing byte")
  if (← (PureStarkVerifier.verifyEp1AiurV1 vk (flipByte clm (clm.size - 1)) env svk ivk cd).toBaseIO).isOk then
    throw (IO.userError "pure-verify-cli(ep1): v1_default: accepted tampered claims")
  if (← (PureStarkVerifier.verifyEp1AiurV1 (flipByte vk 6) clm env svk ivk cd).toBaseIO).isOk then
    throw (IO.userError "pure-verify-cli(ep1): v1_default: accepted tampered outer VK")
  match ← (PureStarkVerifier.verifyEp1AiurV1 vkUnpinned clm env svk ivk cd).toBaseIO with
  | .ok _ => throw (IO.userError "pure-verify-cli(ep1): v1_default: accepted stage_1_pinning=0 outer VK")
  | .error e =>
    unless mentions (toString e) "stage_1_pinning=0" do
      throw (IO.userError s!"pure-verify-cli(ep1): v1_default: unexpected stage_1_pinning=0 error: {e}")

  IO.println "pure-verify-cli(ep1): PASSED (real Rust-generated pinned --stark-128 balanced, fast, compact, fast_aiur_v3, v1_default verified via pure-Lean CertiFri.Stark.Profile.verifyBytesPinned; all tamper & stage_1_pinning=0 controls rejected)"

/-- Fast deterministic unit & negative-control suite (runs in `IxTests` `.primary` tier). -/
def run : IO UInt32 := do
  try
    -- 1. Pure-Lean verifier backend is installed via PureStarkVerifierKernel
    unless ← PureStarkVerifier.isInstalled do
      throw (IO.userError "pure-verify-cli: PureStarkVerifier backend not installed")

    -- 2. Envelope prefix stripping (`IXAIUR2\0`)
    let payload := "abc123".toUTF8
    match stripIxvmMagic (ixvmMagic ++ payload) with
    | .ok rest =>
      unless rest == payload do
        throw (IO.userError "pure-verify-cli: stripIxvmMagic payload mismatch")
    | .error e => throw (IO.userError s!"pure-verify-cli: stripIxvmMagic failed: {e}")
    for bad in #["IXAGGR2\x00abc".toUTF8, "IXAIUR2".toUTF8, ByteArray.empty] do
      if (stripIxvmMagic bad).isOk then
        throw (IO.userError "pure-verify-cli: stripIxvmMagic accepted malformed prefix")

    -- 3. Claim serialization parity with `Ix.Cert.MultiStark.decodeClaims`
    let spec ← IO.ofExcept Ix.SpecDigest.specDigest
    let defaultTable ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
    let sampleClaim : Ix.Claim :=
      .check { spec, binding := defaultTable, axioms := none }
        (Address.blake3 "pure-verify-cli-sample".toUTF8) none
    let ixvmBytes := ixvmClaimsBytes 0 sampleClaim
    match Ix.Cert.MultiStark.decodeClaims ixvmBytes with
    | .ok cs =>
      unless cs.size == 1 && cs[0]!.size == 10 && cs[0]![0]!.toNat == Aiur.functionChannel.n && cs[0]![1]!.toNat == 0 do
        throw (IO.userError s!"pure-verify-cli: unexpected decoded IxVM claims shape: {cs.size}")
    | .error e => throw (IO.userError s!"pure-verify-cli: decodeClaims(ixvm) failed: {e}")

    let allowed := Aggr.allowedOfDigests (Address.blake3 "ixvm".toUTF8).hash 0
      (Address.blake3 "aggr".toUTF8).hash 0
    let aggrBytes := aggrClaimsBytes allowed 0 (Ix.Claim.ser sampleClaim)
    match Ix.Cert.MultiStark.decodeClaims aggrBytes with
    | .ok cs =>
      unless cs.size == 1 && cs[0]!.size == 18 && cs[0]![0]!.toNat == Aiur.functionChannel.n && cs[0]![1]!.toNat == 0 do
        throw (IO.userError s!"pure-verify-cli: unexpected decoded Aggr claims shape: {cs.size}")
    | .error e => throw (IO.userError s!"pure-verify-cli: decodeClaims(aggr) failed: {e}")

    -- 4. Production `verifyProtocolV6` (`StarkKey.validateV6` + `verifyBatchBytesTensorCapped`)
    --    on committed production-floor Protocol `v6` fixtures + tamper, below-floor,
    --    nonzero-cpow, and inactive-prep controls
    for (label, dir) in #[
        ("grouped_prep_1shard", ("Tests/Fixtures/MultiStark" : System.FilePath)),
        ("single_no_prep", "Tests/Fixtures/MultiStark/single_no_prep"),
        ("memseg_two_shard", "Tests/Fixtures/MultiStark/memseg_two_shard"),
        ("prep_first", "Tests/Fixtures/MultiStark/prep_first")] do
      unless ← (dir / "system.bin").pathExists do
        throw (IO.userError s!"pure-verify-cli: missing committed fixture {dir / "system.bin"}")
      let sysBytes ← IO.FS.readBinFile (dir / "system.bin")
      let clmBytes ← IO.FS.readBinFile (dir / "claims.bin")
      let prfBytes ← IO.FS.readBinFile (dir / "proof.bin")
      -- Positive: full production pure-Lean verifier accepts!
      verifyProtocolV6 sysBytes clmBytes prfBytes
      -- Negative: 1-bit proof tamper rejected
      if (← (verifyProtocolV6 sysBytes clmBytes (flipByte prfBytes (prfBytes.size - 1))).toBaseIO).isOk then
        throw (IO.userError s!"pure-verify-cli: {label}: accepted 1-bit tampered proof")
      -- Negative: trailing byte on proof rejected
      if (← (verifyProtocolV6 sysBytes clmBytes (prfBytes.push 0)).toBaseIO).isOk then
        throw (IO.userError s!"pure-verify-cli: {label}: accepted proof with trailing byte")
      -- Negative: 1-bit claims tamper rejected
      if (← (verifyProtocolV6 sysBytes (flipByte clmBytes (clmBytes.size - 1)) prfBytes).toBaseIO).isOk then
        throw (IO.userError s!"pure-verify-cli: {label}: accepted 1-bit tampered claims")
      -- Negative: 1-bit VK tamper rejected by `StarkKey.validateV6`
      match ← (verifyProtocolV6 (flipByte sysBytes 6) clmBytes prfBytes).toBaseIO with
      | .ok () => throw (IO.userError s!"pure-verify-cli: {label}: accepted 1-bit tampered VK")
      | .error e =>
        unless mentions (toString e) "verifying key validation failed" do
          throw (IO.userError s!"pure-verify-cli: {label}: unexpected tampered-VK error: {e}")
    -- Below-floor fixture (`single_no_prep/below_floor`) is rejected by `StarkKey.validateV6`
    let belowFloorDir : System.FilePath := "Tests/Fixtures/MultiStark/single_no_prep/below_floor"
    unless ← (belowFloorDir / "system.bin").pathExists do
      throw (IO.userError s!"pure-verify-cli: missing committed fixture {belowFloorDir / "system.bin"}")
    let lowSys ← IO.FS.readBinFile (belowFloorDir / "system.bin")
    let lowClm ← IO.FS.readBinFile (belowFloorDir / "claims.bin")
    let lowPrf ← IO.FS.readBinFile (belowFloorDir / "proof.bin")
    match ← (verifyProtocolV6 lowSys lowClm lowPrf).toBaseIO with
    | .ok () => throw (IO.userError "pure-verify-cli: below_floor unexpectedly accepted")
    | .error e =>
      unless mentions (toString e) "verifying key validation failed" do
        throw (IO.userError s!"pure-verify-cli: below_floor: unexpected error: {e}")
    -- Non-zero commit PoW witness when commit_pow_bits == 0 is rejected
    let npDir : System.FilePath := "Tests/Fixtures/MultiStark/single_no_prep"
    let nonzeroCpowPath := npDir / "nonzero_cpow" / "proof.bin"
    unless ← nonzeroCpowPath.pathExists do
      throw (IO.userError s!"pure-verify-cli: missing committed fixture {nonzeroCpowPath}")
    let npSys ← IO.FS.readBinFile (npDir / "system.bin")
    let npClm ← IO.FS.readBinFile (npDir / "claims.bin")
    let badCpowPrf ← IO.FS.readBinFile nonzeroCpowPath
    if (← (verifyProtocolV6 npSys npClm badCpowPrf).toBaseIO).isOk then
      throw (IO.userError "pure-verify-cli: nonzero_cpow unexpectedly accepted")
    -- Inactive preprocessed circuit fixture (`two_shard`) is rejected by production `verifyProtocolV6`
    let twoShardDir : System.FilePath := "Tests/Fixtures/MultiStark/two_shard"
    unless ← (twoShardDir / "system.bin").pathExists do
      throw (IO.userError s!"pure-verify-cli: missing committed fixture {twoShardDir / "system.bin"}")
    let sysBytes ← IO.FS.readBinFile (twoShardDir / "system.bin")
    let clmBytes ← IO.FS.readBinFile (twoShardDir / "claims.bin")
    let prfBytes ← IO.FS.readBinFile (twoShardDir / "proof.bin")
    if (← (verifyProtocolV6 sysBytes clmBytes prfBytes).toBaseIO).isOk then
      throw (IO.userError "pure-verify-cli: two_shard (inactive preprocessed circuit) unexpectedly accepted")

    -- 5. Pure-Lean `.ixe` loading (`Ixon.deEnvVerifiedLazy`) via `ix verify --ixe --ixes`
    let (env, constAddr) ← IO.ofExcept buildTinyEnv
    let ixeBytes ← IO.ofExcept (Ixon.serEnv env)
    IO.FS.withTempDir fun dir => do
      let ixePath := dir / "tiny.ixe"
      let ixesPath := dir / "tiny.ixes"
      IO.FS.writeBinFile ixePath ixeBytes
      -- Build a valid single-shard `.ixes` manifest covering `constAddr`
      let ixesBytes := buildSingleShardIxes #[constAddr]
      IO.FS.writeBinFile ixesPath ixesBytes
      -- Positive: valid `.ixe` + `.ixes` partition audit succeeds
      let pOk ← parseVerify ["--ixe", ixePath.toString, "--ixes", ixesPath.toString]
      let rcOk ← FormalAiur.verify pOk
      unless rcOk == 0 do
        throw (IO.userError s!"pure-verify-cli: valid --ixe/--ixes partition audit exited {rcOk}")
      -- Negative 1: 1-bit flip inside `.ixe` (caught by `Ixon.deEnvVerifiedLazy` merkle/serde check)
      let badBitPath := dir / "bad-bit.ixe"
      IO.FS.writeBinFile badBitPath (flipByte ixeBytes (ixeBytes.size - 1))
      let pBadBit ← parseVerify ["--ixe", badBitPath.toString, "--ixes", ixesPath.toString]
      match ← (FormalAiur.verify pBadBit).toBaseIO with
      | .ok 0 => throw (IO.userError "pure-verify-cli: accepted 1-bit corrupted .ixe")
      | _ => pure ()
      -- Negative 2: trailing byte on `.ixe` (caught by `Ixon.deEnvVerifiedLazy` exact EOF check)
      let trailingPath := dir / "trailing.ixe"
      IO.FS.writeBinFile trailingPath (ixeBytes.push 0)
      let pTrail ← parseVerify ["--ixe", trailingPath.toString, "--ixes", ixesPath.toString]
      match ← (FormalAiur.verify pTrail).toBaseIO with
      | .ok 0 => throw (IO.userError "pure-verify-cli: accepted .ixe with trailing byte")
      | _ => pure ()
      -- Negative 3: `--ixvm-vk` with unpinned/garbage VK fails closed before touching `.ixa`
      let badVkPath := dir / "bad.vk"
      IO.FS.writeBinFile badVkPath "not-a-valid-v6-vk".toUTF8
      let pBadVk ← parseVerify ["--ixvm-vk", badVkPath.toString]
      match ← (FormalAiur.loadPinnedVk pBadVk .ixvm).toBaseIO with
      | .ok _ => throw (IO.userError "pure-verify-cli: loadPinnedVk accepted unpinned bad VK")
      | .error e =>
        unless mentions (toString e) "verifying key is not the pinned one" do
          throw (IO.userError s!"pure-verify-cli: unexpected bad-VK error: {e}")

    IO.println "pure-verify-cli: passed (backend installed, claim parity, security floor, deEnvVerifiedLazy tamper controls, pinned-VK check)"
    verifyEp1Fixtures
    return 0
  catch e =>
    IO.eprintln s!"pure-verify-cli: {e}"
    return 1

/-- End-to-end live Protocol `v6` test: proves a real IxVM `Check` claim via `ix prove`,
then verifies it with 100% pure-Lean `ix verify --ixvm-vk <vk> --aiur-artifact <absent>`
(proving zero `.ixa` loading and zero `rs_formal_system_verify` FFI), plus 5 tamper controls:
1-bit proof flip, trailing proof byte, bad `IXAIUR2\0` magic, tampered `.vk`, and wrong claim. -/
def runLive : IO UInt32 := do
  try
    let ixExe : System.FilePath := ".lake" / "build" / "bin" / "ix"
    unless ← ixExe.pathExists do
      throw (IO.userError s!"{ixExe} missing: run `lake build ix` first")
    let ix ← IO.FS.realPath ixExe
    let (env, _constAddr) ← IO.ofExcept buildTinyEnv
    let ixeBytes ← IO.ofExcept (Ixon.serEnv env)
    IO.FS.withTempDir fun dir => do
      let home := dir / "home"
      IO.FS.createDirAll home
      let ixePath := dir / "tiny.ixe"
      IO.FS.writeBinFile ixePath ixeBytes
      let runIx (args : Array String) : IO (UInt32 × String) := do
        let out ← IO.Process.output {
          cmd := ix.toString
          args
          env := #[("HOME", some home.toString)]
        }
        pure (out.exitCode, out.stdout ++ out.stderr)
      -- 1. Generate a real production Protocol v6 IxVM proof
      let (proveCode, proveOut) ← runIx #["prove", "--ixe", ixePath.toString, "tiny_id"]
      unless proveCode == 0 do
        throw (IO.userError s!"pure-verify-live: ix prove failed ({proveCode}):\n{proveOut}")
      let lines := (proveOut.splitOn "\n").map (·.trimAscii.toString)
      let isHex64 (s : String) : Bool :=
        s.length == 64 && s.all fun ch => ch.isDigit || ('a' ≤ ch && ch ≤ 'f')
      let some vkLine := lines.find? (·.startsWith "verifying-key ")
        | throw (IO.userError s!"pure-verify-live: no verifying-key line in prove output:\n{proveOut}")
      let vkHex := (vkLine.drop "verifying-key ".length).trimAscii.toString
      let some proofHex := lines.reverse.find? isHex64
        | throw (IO.userError s!"pure-verify-live: no proof address in prove output:\n{proveOut}")
      let some proofAddr := Address.fromString proofHex
        | throw (IO.userError s!"pure-verify-live: invalid proof address {proofHex}")
      let some vkAddr := Address.fromString vkHex
        | throw (IO.userError s!"pure-verify-live: invalid vk address {vkHex}")
      -- Locate the persisted `.vk` and proof wrapper bytes under our hermetic HOME
      let storeFile (a : Address) : System.FilePath :=
        let h := toString a
        let s := h.toSlice
        home / ".ix" / "store" / (s.take 2).toString / (s.drop 2 |>.take 2).toString /
          (s.drop 4 |>.take 2).toString / (s.drop 6).toString
      let vkBytes ← IO.FS.readBinFile (storeFile vkAddr)
      let wrapperBytes ← IO.FS.readBinFile (storeFile proofAddr)
      let wrapper ← IO.ofExcept (Ixon.Proof.de wrapperBytes)
      let vkFile := dir / "ixvm.vk"
      IO.FS.writeBinFile vkFile vkBytes
      -- Pass a nonexistent `--aiur-artifact` alongside `--ixvm-vk` to PROVE zero `.ixa` loading!
      let absentIxa := (dir / "absent.ixa").toString

      -- 2. Positive: 100% pure-Lean `ix verify --ixvm-vk <vk> --aiur-artifact <absent>`
      let (vCode, vOut) ← runIx #["verify", "--ixvm-vk", vkFile.toString,
        "--aiur-artifact", absentIxa, proofHex]
      unless vCode == 0 && mentions vOut s!"ok: proof {proofHex} verifies claim" do
        throw (IO.userError s!"pure-verify-live: pure-Lean ix verify failed ({vCode}):\n{vOut}")

      -- Helper to write a mutated proof wrapper into the hermetic store
      let writeMutated (w : Ixon.Proof) : IO String := do
        let bs := Ixon.Proof.ser w
        let a := Address.blake3 bs
        let p := storeFile a
        if let some parent := p.parent then IO.FS.createDirAll parent
        IO.FS.writeBinFile p bs
        pure (toString a)

      -- 3. Negative control A: 1-bit flip in proof payload
      let mutBitHex ← writeMutated { wrapper with proof := flipByte wrapper.proof (wrapper.proof.size - 1) }
      let (cA, oA) ← runIx #["verify", "--ixvm-vk", vkFile.toString, "--aiur-artifact", absentIxa, mutBitHex]
      if cA == 0 then
        throw (IO.userError s!"pure-verify-live: accepted 1-bit tampered proof!\n{oA}")

      -- 4. Negative control B: trailing byte appended to proof payload
      let mutTrailHex ← writeMutated { wrapper with proof := wrapper.proof.push 0 }
      let (cB, oB) ← runIx #["verify", "--ixvm-vk", vkFile.toString, "--aiur-artifact", absentIxa, mutTrailHex]
      if cB == 0 then
        throw (IO.userError s!"pure-verify-live: accepted proof with trailing byte!\n{oB}")

      -- 5. Negative control C: corrupted IXAIUR2 magic prefix
      let mutMagicHex ← writeMutated { wrapper with proof := flipByte wrapper.proof 0 }
      let (cC, oC) ← runIx #["verify", "--ixvm-vk", vkFile.toString, "--aiur-artifact", absentIxa, mutMagicHex]
      if cC == 0 then
        throw (IO.userError s!"pure-verify-live: accepted proof with bad magic!\n{oC}")

      -- 6. Negative control D: 1-bit tampered `.vk` file
      let badVkFile := dir / "bad-ixvm.vk"
      IO.FS.writeBinFile badVkFile (flipByte vkBytes 6)
      let (cD, oD) ← runIx #["verify", "--ixvm-vk", badVkFile.toString, "--aiur-artifact", absentIxa, proofHex]
      if cD == 0 then
        throw (IO.userError s!"pure-verify-live: accepted 1-bit tampered VK!\n{oD}")

      -- 7. Negative control E: valid proof bytes paired with a forged claim
      let spec ← IO.ofExcept Ix.SpecDigest.specDigest
      let defaultTable ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
      let forgedClaim : Ix.Claim :=
        .check { spec, binding := defaultTable, axioms := none }
          (Address.blake3 "forged-target".toUTF8) none
      let mutClaimHex ← writeMutated { wrapper with claim := forgedClaim }
      let (cE, oE) ← runIx #["verify", "--ixvm-vk", vkFile.toString, "--aiur-artifact", absentIxa, mutClaimHex]
      if cE == 0 then
        throw (IO.userError s!"pure-verify-live: accepted proof with forged claim!\n{oE}")

      IO.println s!"pure-verify-live: PASSED (real Protocol v6 IxVM proof {proofHex} verified purely in Lean via --ixvm-vk {vkHex} with absent .ixa; 5/5 tamper controls rejected)"
      return 0
  catch e =>
    IO.eprintln s!"pure-verify-live: {e}"
    return 1

end Tests.Ix.PureVerifyCli
