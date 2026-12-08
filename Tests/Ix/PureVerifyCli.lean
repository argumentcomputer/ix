import Ix.Cli.FormalAiur
import Ix.Cli.FormalAggregate
import Ix.Cli.VerifyCmd
import Ix.Cli.PureStarkVerifierKernel
import Ix.Cert.MultiStark.Verifier
import Ix.Cert.MultiStark.OuterCompact
import Ix.Cert.ProgramBridge.OuterTiling2Key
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
4. `runLive` proves a real IxVM claim, checks it through default verification,
   `--rust-verifier`, and `--ixvm-vk <vk> --aiur-artifact <absent>`, then exercises five tamper controls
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

/-- Run Endpoint 1 pinned-preset (`Finding 18A/20`) admission, codec, and tamper controls for
`PureStarkVerifier.verifyEp1AiurV3`, `Ep1PureVerifier`, `StarkKey.validateV6PinnedEp1`, and
standalone `PinnedVerifier.verifyBytesPinnedProduction`.
- Verifies that the committed synthetic pinned `fast_aiur_v3` fixture (`COMPACT_400KB_FAST`,
  `Preset.pinned .fast = false`) is REJECTED by `verifyEp1AiurV3`, `verifyAiurV3Envelope`, and
  `verifyCompactV1PinnedDirect`.
- Verifies that `balanced_unpinned/outer_vk.bin` is rejected unpinned (`stage_1_pinning = 0`) and
  passes `StarkKey.validateV6PinnedEp1` + `PinnedVerifier.keyAdmissionOkRuntime` (with `L = 8`
  `Admissible.pinningOk`) once pinned, while tampered VKs, `mainWidth = 0`,
  `preprocessedHeight > 2^(32 - lb)`, `Stage2`-in-`zeros`, and `zetaBound > ROUND_BUDGET` keys are
  rejected across standalone `verifyBytesPinnedProduction`, `verifyCompactV1PinnedDirect`, and
  `verifyEp1AiurV3`.
- Verifies `parseAiurV3Transparent` and `decodeCompactV1PinnedToBatchBytes` reject trailing bytes,
  `mode = 2` (ZK), noncanonical active bitmap padding, and unpinned payloads. -/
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

  -- 1. Wave 17 Finding 18A / 20: synthetic pinned `fast_aiur_v3` (`q=62, qpow=24`,
  -- `Preset.pinned .fast = false`) MUST be REJECTED by all pinned EP1 entrypoints!
  let (vk, vkUnpinned, clm, env, svk, ivk, cd) ← loadDir "fast_aiur_v3"
  match ← (PureStarkVerifier.verifyEp1AiurV3 vk clm env svk ivk cd 1 2 0 true 3).toBaseIO with
  | .ok _ => throw (IO.userError "pure-verify-cli(ep1): fast_aiur_v3: accepted pinned ep1Fast (Finding 18A/20 regression)")
  | .error e =>
    unless mentions (toString e) "ep1Fast" do
      throw (IO.userError s!"pure-verify-cli(ep1): fast_aiur_v3: unexpected pinned-fast error: {e}")
  if (Ix.Cert.MultiStark.Ep1PureVerifier.verifyAiurV3Envelope vk clm env svk ivk cd 1 2 0).isOk then
    throw (IO.userError "pure-verify-cli(ep1): Ep1PureVerifier.verifyAiurV3Envelope accepted pinned ep1Fast")
  let fastCompactPayload := env.extract 143 env.size
  if Ix.Cert.MultiStark.Ep1PureVerifier.verifyCompactV1PinnedDirect vk clm fastCompactPayload then
    throw (IO.userError "pure-verify-cli(ep1): Ep1PureVerifier.verifyCompactV1PinnedDirect accepted pinned ep1Fast")
  -- Unpinned VK (`stage_1_pinning = 0`) rejected with clear error
  match ← (PureStarkVerifier.verifyEp1AiurV3 vkUnpinned clm env svk ivk cd 1 2 0 true 3).toBaseIO with
  | .ok _ => throw (IO.userError "pure-verify-cli(ep1): fast_aiur_v3: accepted stage_1_pinning=0 outer VK")
  | .error e =>
    unless mentions (toString e) "stage_1_pinning=0" do
      throw (IO.userError s!"pure-verify-cli(ep1): fast_aiur_v3: unexpected stage_1_pinning=0 error: {e}")
  -- Codec/header negative controls on `parseAiurV3Transparent` & `decodeCompactV1PinnedToBatchBytes`
  if (Ix.Cert.MultiStark.Ep1PureVerifier.parseAiurV3Transparent (env.push 0)).isOk then
    throw (IO.userError "pure-verify-cli(ep1): parseAiurV3Transparent accepted trailing byte")
  if (Ix.Cert.MultiStark.Ep1PureVerifier.parseAiurV3Transparent (env.set! 15 2)).isOk then
    throw (IO.userError "pure-verify-cli(ep1): parseAiurV3Transparent accepted mode=2 (ZK) envelope")
  match CertiFri.P3.Wire.decodeKey vk with
  | none => throw (IO.userError "pure-verify-cli(ep1): fast_aiur_v3 VK failed raw decodeKey")
  | some fastKey =>
    let badPadPayload := fastCompactPayload.set! 1 (fastCompactPayload.get! 1 ||| 0x80)
    match Ix.Cert.MultiStark.Ep1PureVerifier.decodeCompactV1PinnedToBatchBytes fastKey clm badPadPayload with
    | .ok _ => throw (IO.userError "pure-verify-cli(ep1): decodeCompactV1PinnedToBatchBytes accepted noncanonical active bitmap padding")
    | .error e =>
      unless mentions e "padding" do
        throw (IO.userError s!"pure-verify-cli(ep1): unexpected padding error: {e}")
    let unpinnedCompact ← IO.FS.readBinFile (base / "fast_aiur_v3" / "unpinned_compact.bin")
    if (Ix.Cert.MultiStark.Ep1PureVerifier.decodeCompactV1PinnedToBatchBytes fastKey clm unpinnedCompact).isOk then
      throw (IO.userError "pure-verify-cli(ep1): decodeCompactV1PinnedToBatchBytes accepted unpinned compact-v1 payload")

  -- 2. Real 3-circuit `balanced` (`L = 8`) outer VK from `balanced_unpinned`:
  -- rejected unpinned (`stage_1_pinning = 0`), accepted by `validateV6PinnedEp1` &
  -- `PinnedVerifier.keyAdmissionOkRuntime` once pinned (`byte 52 = 1`), rejected if tampered.
  let balVkUnpinned ← IO.FS.readBinFile (base / "balanced_unpinned" / "outer_vk.bin")
  if (Ix.Cert.MultiStark.StarkKey.validateV6PinnedEp1 balVkUnpinned).isOk then
    throw (IO.userError "pure-verify-cli(ep1): validateV6PinnedEp1 accepted unpinned balanced VK")
  let balVkPinned := balVkUnpinned.set! 52 1
  if let .error e := Ix.Cert.MultiStark.StarkKey.validateV6PinnedEp1 balVkPinned then
    throw (IO.userError s!"pure-verify-cli(ep1): validateV6PinnedEp1 rejected valid pinned balanced (L=8) VK: {e}")
  match CertiFri.P3.Wire.decodeKey balVkPinned with
  | none => throw (IO.userError "pure-verify-cli(ep1): decodeKey failed on pinned balanced VK")
  | some balKey =>
    unless Ix.Cert.MultiStark.PinnedVerifier.keyAdmissionOkRuntime balKey false do
      throw (IO.userError "pure-verify-cli(ep1): keyAdmissionOkRuntime rejected valid pinned balanced (L=8) VK")
    unless (Ix.Cert.MultiStark.PinnedVerifier.runtimeProfile balKey).listSize == 8 do
      throw (IO.userError "pure-verify-cli(ep1): runtimeProfile did not derive L=8 for balanced VK")
  if (Ix.Cert.MultiStark.StarkKey.validateV6PinnedEp1 (flipByte balVkPinned 6)).isOk then
    throw (IO.userError "pure-verify-cli(ep1): validateV6PinnedEp1 accepted tampered balanced VK")

  -- 3. Wave 17 Finding 20 standalone verifier negative controls:
  -- `mainWidth = 0`, `preprocessedHeight = 2^31` (binary) / `2^29` (EP1), `Stage2`-in-zeros,
  -- and `zetaBound > ROUND_BUDGET` keys are rejected by standalone `verifyBytesPinnedProduction`,
  -- `Ep1PureVerifier.verifyCompactV1PinnedDirect`, and `PureStarkVerifier.verifyEp1AiurV3`.
  let ep1BadMain0 := Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Ep1Vk {
    mainWidth := 0, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[], zeros := #[], lookups := #[]
  } 58 28 1
  let ep1BadPrep29 := Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Ep1Vk {
    mainWidth := 1, preprocessedWidth := 1, preprocessedHeight := 2 ^ 29,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[], zeros := #[], lookups := #[]
  } 58 28 1
  let mut zetaNodes : Array Ix.Cert.MultiStark.StarkKey.GraphNode := #[.var .main .current 0]
  for i in [0:28] do
    zetaNodes := zetaNodes.push (.mul i i) -- node 28: deg 2^28
  zetaNodes := zetaNodes.push (.mul 28 28) -- node 29: 2 * 2^28
  zetaNodes := zetaNodes.push (.mul 29 29) -- node 30: 4 * 2^28
  zetaNodes := zetaNodes.push (.mul 30 30) -- node 31: 8 * 2^28
  zetaNodes := zetaNodes.push (.mul 31 30) -- node 32: 12 * 2^28
  zetaNodes := zetaNodes.push (.mul 32 29) -- node 33: 14 * 2^28
  zetaNodes := zetaNodes.push (.mul 33 28) -- node 34: 15 * 2^28 (8 * zetaBound = 1.729e19 > ROUND_BUDGET)
  let ep1BadZeta := Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Ep1Vk {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := zetaNodes, zeros := #[], lookups := #[]
  } 58 28 1
  let ep1BadStage2Zero := Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Ep1Vk {
    mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.var .stage2 .current 0], zeros := #[0], lookups := #[]
  } 58 28 1
  for (lbl, badVk) in #[("mainWidth=0", ep1BadMain0), ("prepHeight=2^29", ep1BadPrep29),
      ("Stage2-in-zeros", ep1BadStage2Zero), ("zetaBound>ROUND_BUDGET", ep1BadZeta)] do
    if (Ix.Cert.MultiStark.StarkKey.validateV6PinnedEp1 badVk).isOk then
      throw (IO.userError s!"pure-verify-cli(ep1): validateV6PinnedEp1 accepted {lbl}")
    if Ix.Cert.MultiStark.Ep1PureVerifier.verifyCompactV1PinnedDirect badVk clm fastCompactPayload then
      throw (IO.userError s!"pure-verify-cli(ep1): verifyCompactV1PinnedDirect accepted {lbl}")
    if (← (PureStarkVerifier.verifyEp1AiurV3 badVk clm env svk ivk cd 1 2 0 true 1).toBaseIO).isOk then
      throw (IO.userError s!"pure-verify-cli(ep1): verifyEp1AiurV3 accepted {lbl}")
    if Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedProduction badVk clm fastCompactPayload then
      throw (IO.userError s!"pure-verify-cli(ep1): standalone verifyBytesPinnedProduction accepted {lbl}")

  IO.println "pure-verify-cli(ep1): PASSED (pinned ep1Fast rejected; balanced L=8 admitted; all key-admission, codec, and stage_1_pinning=0 controls verified)"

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
    let ixvmBytes := PureStarkVerifier.ixvmClaimsBytes 0 sampleClaim
    match Ix.Cert.MultiStark.decodeClaims ixvmBytes with
    | .ok cs =>
      unless cs.size == 1 && cs[0]!.size == 10 && (cs[0]!)[0]!.toNat == Aiur.functionChannel.n && (cs[0]!)[1]!.toNat == 0 do
        throw (IO.userError s!"pure-verify-cli: unexpected decoded IxVM claims shape: {cs.size}")
    | .error e => throw (IO.userError s!"pure-verify-cli: decodeClaims(ixvm) failed: {e}")

    let allowed := Aggr.allowedOfDigests (Address.blake3 "ixvm".toUTF8).hash 0
      (Address.blake3 "aggr".toUTF8).hash 0
    let aggrBytes := aggrClaimsBytes allowed 0 (Ix.Claim.ser sampleClaim)
    match Ix.Cert.MultiStark.decodeClaims aggrBytes with
    | .ok cs =>
      unless cs.size == 1 && cs[0]!.size == 18 && (cs[0]!)[0]!.toNat == Aiur.functionChannel.n && (cs[0]!)[1]!.toNat == 0 do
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

    -- 6. P1 #4 / #17 P1 #10: `OuterCompact` claim-binding & multi-hop negative security controls
    let serClaims (rows : Array (Array Nat)) : ByteArray := Id.run do
      let u64le (n : Nat) : ByteArray :=
        ⟨(List.range 8).toArray.map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)⟩
      let mut out := u64le rows.size
      for r in rows do
        out := out ++ u64le r.size
        for w in r do out := out ++ u64le w
      return out
    let innerVk32 : ByteArray := ⟨(List.range 32).toArray.map UInt8.ofNat⟩
    let stmt32 : ByteArray := ⟨(List.range 32).toArray.map fun i => UInt8.ofNat (100 + i)⟩
    let expected16 := Ix.Cert.MultiStark.OuterCompact.digestWords innerVk32 ++
      Ix.Cert.MultiStark.OuterCompact.digestWords stmt32
    -- Wide single-claim: channel 1 accepted, wrong channel 2 rejected, shifted tiling2 offset rejected!
    let wideGood := serClaims #[#[1, 7] ++ expected16.toArray]
    unless Ix.Cert.MultiStark.OuterCompact.outerClaimOk wideGood innerVk32 stmt32 do
      throw (IO.userError "pure-verify-cli: OuterCompact.outerClaimOk rejected valid wide claim")
    -- P1-3: Entry-index-pinned wide check strictly pins c[1] == expectedEntry and c.size == 18!
    unless Ix.Cert.MultiStark.OuterCompact.outerClaimOkWideWithEntry 7 wideGood innerVk32 stmt32 do
      throw (IO.userError "pure-verify-cli: outerClaimOkWideWithEntry rejected valid wide claim")
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOkWideWithEntry 8 wideGood innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: outerClaimOkWideWithEntry accepted wrong entry index!")
    let wideLen19 := serClaims #[#[1, 7] ++ expected16.toArray ++ #[0]]
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOkWideWithEntry 7 wideLen19 innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: outerClaimOkWideWithEntry accepted 19-word claim!")
    let cwArgs16 := Ix.Cert.MultiStark.OuterCompact.compressWrapStatementArgs innerVk32 stmt32
    let wideCwGood := serClaims #[#[1, 9] ++ cwArgs16.toArray]
    unless Ix.Cert.MultiStark.OuterCompact.outerClaimOkWideCompressWrapWithEntry 9 wideCwGood innerVk32 stmt32 do
      throw (IO.userError "pure-verify-cli: outerClaimOkWideCompressWrapWithEntry rejected valid CompressWrap claim")
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOkWideCompressWrapWithEntry 10 wideCwGood innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: outerClaimOkWideCompressWrapWithEntry accepted wrong entry index!")
    let wideCwLen19 := serClaims #[#[1, 9] ++ cwArgs16.toArray ++ #[0]]
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOkWideCompressWrapWithEntry 9 wideCwLen19 innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: outerClaimOkWideCompressWrapWithEntry accepted 19-word CompressWrap claim!")
    -- P1-3: `FormalAggregate.parseWideOuterEntryFromBanner` positive & negative controls
    match Ix.Cli.FormalAggregate.parseWideOuterEntryFromBanner "line1\n  Outer Ent : chan=1 fn=7\nline2" with
    | .ok 7 => pure ()
    | other => throw (IO.userError s!"pure-verify-cli: parseWideOuterEntryFromBanner failed: {reprStr other}")
    for badBanner in #[
        "no outer ent line",
        "  Outer Ent : chan=2 fn=7",
        "  Outer Ent : chan=1 fn=7\n  Outer Ent : chan=1 fn=7",
        "  Outer Ent : chan=1 fn=notanat"] do
      if (Ix.Cli.FormalAggregate.parseWideOuterEntryFromBanner badBanner).isOk then
        throw (IO.userError s!"pure-verify-cli: parseWideOuterEntryFromBanner accepted malformed banner: {badBanner}")
    let wideBadChan := serClaims #[#[2, 7] ++ expected16.toArray]
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOk wideBadChan innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: OuterCompact.outerClaimOk accepted wrong wide call channel")
    let shiftedSingle := serClaims #[#[99] ++ expected16.toArray ++ #[0]]
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOk shiftedSingle innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: OuterCompact.outerClaimOk blindly accepted shifted single-claim tiling2 offset!")
    -- Chunked 3-claim W=8:
    let specChunked : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec := {
      shardWidth := 8
      requestTemplate := #[
        #[100, 7, 0, 0, 0, 0, 0, 0],
        #[101, 7, 0, 0, 0, 0, 0, 0],
        #[102, 7, 0, 0, 0, 0, 0, 0]
      ]
    }
    let some chunkRows1Hop := Ix.Cert.MultiStark.OuterCompact.tiling2EncodeClaims specChunked expected16
      | throw (IO.userError "pure-verify-cli: tiling2EncodeClaims failed for 1-hop chunked spec")
    let chunkedGood := serClaims chunkRows1Hop
    unless Ix.Cert.MultiStark.OuterCompact.outerClaimOk chunkedGood innerVk32 stmt32 do
      throw (IO.userError "pure-verify-cli: outerClaimOk rejected valid 1-hop chunked tiling2 claim")
    unless Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked specChunked false [] chunkedGood innerVk32 stmt32 do
      throw (IO.userError "pure-verify-cli: outerClaimOkTiling2Checked rejected valid 1-hop chunked claim")
    -- Nonzero slot 16 (previously unconstrained!) MUST be rejected by BOTH!
    let badSlot16Rows := chunkRows1Hop.set! 2 ((chunkRows1Hop[2]!).set! 6 42)
    let badSlot16 := serClaims badSlot16Rows
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOk badSlot16 innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: outerClaimOk accepted nonzero slot 16!")
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked specChunked false [] badSlot16 innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: outerClaimOkTiling2Checked accepted nonzero slot 16!")
    -- Wrong bus_code or wrong root_key MUST be rejected by `outerClaimOkTiling2Checked`!
    let badBusRows := chunkRows1Hop.set! 0 ((chunkRows1Hop[0]!).set! 0 999)
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked specChunked false [] (serClaims badBusRows) innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: outerClaimOkTiling2Checked accepted wrong bus_code!")
    let badRootKeyRows := chunkRows1Hop.map fun r => r.set! 1 8
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked specChunked false [] (serClaims badRootKeyRows) innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: outerClaimOkTiling2Checked accepted wrong root_key!")
    -- Duplicate bus_code MUST be rejected by `outerClaimOk`!
    let dupBusRows := chunkRows1Hop.set! 1 ((chunkRows1Hop[1]!).set! 0 100)
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOk (serClaims dupBusRows) innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: outerClaimOk accepted duplicate chunk bus_code!")
    -- 4-hop multi-hop `chainHopStatements` with `statementRoot = true`:
    let hopPins : List Ix.Cert.MultiStark.OuterCompact.OuterHopPin := [
      { vkDigest := ⟨Array.replicate 32 0x11⟩, entryCallChannel := 1, entryFnIndex := 0 },
      { vkDigest := ⟨Array.replicate 32 0x22⟩, entryCallChannel := 1, entryFnIndex := 0 },
      { vkDigest := ⟨Array.replicate 32 0x33⟩, entryCallChannel := 1, entryFnIndex := 0 }
    ]
    let some args4Hop := Ix.Cert.MultiStark.OuterCompact.tiling2ExpectedArgs true hopPins innerVk32 stmt32
      | throw (IO.userError "pure-verify-cli: tiling2ExpectedArgs failed for 4-hop statementRoot=true")
    let some rows4Hop := Ix.Cert.MultiStark.OuterCompact.tiling2EncodeClaims specChunked args4Hop
      | throw (IO.userError "pure-verify-cli: tiling2EncodeClaims failed for 4-hop")
    let claims4Hop := serClaims rows4Hop
    unless Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked specChunked true hopPins claims4Hop innerVk32 stmt32 do
      throw (IO.userError "pure-verify-cli: outerClaimOkTiling2Checked rejected valid 4-hop chained claim")
    -- Non-statement-root with hops >= 2 MUST be rejected!
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked specChunked false hopPins claims4Hop innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: outerClaimOkTiling2Checked accepted statementRoot=false for 4-hop!")
    -- Tampered root statement or intermediate hop pin MUST be rejected!
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked specChunked true hopPins claims4Hop innerVk32 (flipByte stmt32 0) then
      throw (IO.userError "pure-verify-cli: outerClaimOkTiling2Checked accepted tampered root stmt on 4-hop!")
    let badHopPins := hopPins.set 1 { vkDigest := ⟨Array.replicate 32 0x99⟩, entryCallChannel := 1, entryFnIndex := 0 }
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked specChunked true badHopPins claims4Hop innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: outerClaimOkTiling2Checked accepted tampered intermediate hop pin!")

    -- 4-hop `LeanTiling2V1` intermediate hops (`tiling2Spec? = some _`, chunked W=12 + unchunked W=20):
    let specW12 : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec := {
      shardWidth := 12
      requestTemplate := #[
        #[100, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        #[101, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      ]
    }
    let specW20 : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec := {
      shardWidth := 20
      requestTemplate := #[
        #[200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      ]
    }
    let hopPinsT2 : List Ix.Cert.MultiStark.OuterCompact.OuterHopPin := [
      { vkDigest := ⟨Array.replicate 32 0x11⟩, entryCallChannel := 100, entryFnIndex := 1, tiling2Spec? := some specW12 },
      { vkDigest := ⟨Array.replicate 32 0x22⟩, entryCallChannel := 200, entryFnIndex := 0, tiling2Spec? := some specW20 },
      { vkDigest := ⟨Array.replicate 32 0x33⟩, entryCallChannel := 1, entryFnIndex := 30 }
    ]
    let some args4HopT2 := Ix.Cert.MultiStark.OuterCompact.tiling2ExpectedArgs true hopPinsT2 innerVk32 stmt32
      | throw (IO.userError "pure-verify-cli: tiling2ExpectedArgs failed for 4-hop intermediate tiling2 hops")
    if args4HopT2 == args4Hop then
      throw (IO.userError "pure-verify-cli: intermediate tiling2 hop chaining collided with wide chaining!")
    let some rows4HopT2 := Ix.Cert.MultiStark.OuterCompact.tiling2EncodeClaims specW12 args4HopT2
      | throw (IO.userError "pure-verify-cli: tiling2EncodeClaims failed for 4-hop intermediate tiling2")
    let claims4HopT2 := serClaims rows4HopT2
    unless Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked specW12 true hopPinsT2 claims4HopT2 innerVk32 stmt32 do
      throw (IO.userError "pure-verify-cli: outerClaimOkTiling2Checked rejected valid 4-hop intermediate tiling2 claim")
    -- Cross-hop spec tamper (wide vs tiling2) and invalid `tiling2Spec?` MUST fail closed:
    if Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked specW12 true hopPins claims4HopT2 innerVk32 stmt32 then
      throw (IO.userError "pure-verify-cli: outerClaimOkTiling2Checked accepted wide hopPins for tiling2 claim!")
    let badEmptySpec : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec := { shardWidth := 12, requestTemplate := #[] }
    let badWidthSpec : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec := { shardWidth := 3, requestTemplate := #[#[100, 1, 0]] }
    let badCanonSpec : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec := {
      shardWidth := 20
      requestTemplate := #[Array.replicate 20 CertiFri.P3.Goldilocks.order]
    }
    let badT2PinCases : List Ix.Cert.MultiStark.OuterCompact.OuterHopPin := [
      { vkDigest := ⟨Array.replicate 32 0x11⟩, entryCallChannel := 100, entryFnIndex := 1, tiling2Spec? := some badEmptySpec },
      { vkDigest := ⟨Array.replicate 32 0x11⟩, entryCallChannel := 100, entryFnIndex := 1, tiling2Spec? := some badWidthSpec },
      { vkDigest := ⟨Array.replicate 32 0x11⟩, entryCallChannel := 999, entryFnIndex := 1, tiling2Spec? := some specW12 },
      { vkDigest := ⟨Array.replicate 32 0x11⟩, entryCallChannel := CertiFri.P3.Goldilocks.order, entryFnIndex := CertiFri.P3.Goldilocks.order, tiling2Spec? := some badCanonSpec },
      { vkDigest := ⟨Array.replicate 32 0x11⟩, entryCallChannel := CertiFri.P3.Goldilocks.order, entryFnIndex := 0 }
    ]
    for badPin in badT2PinCases do
      if (Ix.Cert.MultiStark.OuterCompact.chainHopStatementsChecked [badPin] innerVk32 stmt32).isSome then
        throw (IO.userError "pure-verify-cli: chainHopStatementsChecked accepted invalid OuterHopPin!")
      if Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked specW12 true [badPin] claims4HopT2 innerVk32 stmt32 then
        throw (IO.userError "pure-verify-cli: outerClaimOkTiling2Checked accepted invalid OuterHopPin!")

    -- Byte-exact Rust <-> Lean `OuterTiling2Key.outerTiling2ShrinkerVkDigest` parity check
    -- against `compute_aiur_shrinker_vk_digest_with_hops` (`aiur_shrinker.rs`) for both
    -- legacy all-wide 4-hop pins and intermediate `LeanTiling2V1` (`W=12` + `W=20` + wide) pins:
    let mkDigest (b : UInt8) : CertiFri.P3.Digest :=
      let w : UInt32 := b.toUInt32 ||| (b.toUInt32 <<< 8) ||| (b.toUInt32 <<< 16) ||| (b.toUInt32 <<< 24)
      ⟨w, w, w, w, w, w, w, w⟩
    let parityKey : CertiFri.P3.Wire.Key := {
      vkDigest := mkDigest 0x55
      params := {
        logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3,
        numQueries := 58, commitPowBits := 0, queryPowBits := 28, stage1Pinning := false
      }
      circuits := #[]
      preprocessedCommit := some #[mkDigest 0x66]
      preprocessedIndices := #[]
    }
    let keyPinsWide : List Ix.Cert.ProgramBridge.HopPin := [
      { vkDigest := mkDigest 0x11, entryCallChannel := 1, entryFnIndex := 10 },
      { vkDigest := mkDigest 0x22, entryCallChannel := 1, entryFnIndex := 20 },
      { vkDigest := mkDigest 0x33, entryCallChannel := 1, entryFnIndex := 30 }
    ]
    let keyPinsT2 : List Ix.Cert.ProgramBridge.HopPin := [
      { vkDigest := mkDigest 0x11, entryCallChannel := 100, entryFnIndex := 1, tiling2Spec? := some specW12 },
      { vkDigest := mkDigest 0x22, entryCallChannel := 200, entryFnIndex := 0, tiling2Spec? := some specW20 },
      { vkDigest := mkDigest 0x33, entryCallChannel := 1, entryFnIndex := 30 }
    ]
    let leanWideHex := (Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkDigest parityKey 100 1 4 keyPinsWide).toHex
    let leanT2Hex := (Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkDigest parityKey 100 1 4 keyPinsT2).toHex
    let rustWideHex := "e2e821b90e7eb7da18a675b2664189e11bb9bf6ab1ef7387e7977be7b035af23"
    let rustT2Hex := "eff4e6a4c884ca609416314e9b3d6b12a49be422d25f704794bc02ff2e14d4d7"
    unless leanWideHex == rustWideHex do
      throw (IO.userError s!"pure-verify-cli: outerTiling2ShrinkerVkDigest wide mismatch: lean={leanWideHex} rust={rustWideHex}")
    unless leanT2Hex == rustT2Hex do
      throw (IO.userError s!"pure-verify-cli: outerTiling2ShrinkerVkDigest tiling2 mismatch: lean={leanT2Hex} rust={rustT2Hex}")
    -- Bound outermost entrypoint + Tiling2ClaimShape Rust↔Lean parity vectors (Wave 13 P0)
    let outerBindingCw : Ix.Cert.ProgramBridge.OuterTiling2Binding := {
      entrypoint := "CompressWrap::verify_root"
      claimSpec := specW12
    }
    let outerBindingMs : Ix.Cert.ProgramBridge.OuterTiling2Binding := {
      entrypoint := "MultiStark::verify_multi_stark_proof"
      claimSpec := specW12
    }
    let specW12TamperedRow1 : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec := {
      shardWidth := 12
      requestTemplate := #[
        #[100, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        #[199, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      ]
    }
    let specW8 : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec := {
      shardWidth := 8
      requestTemplate := #[
        #[100, 1, 0, 0, 0, 0, 0, 0],
        #[101, 1, 0, 0, 0, 0, 0, 0],
        #[102, 1, 0, 0, 0, 0, 0, 0]
      ]
    }
    let parityZkKey : CertiFri.P3.Wire.ZkKey := {
      key := parityKey
      randomizerWidth := 1
      minLogDegree := 9
    }
    let boundVectors : List (String × String × String) := [
      ("bound-wide",
        (Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkDigest parityKey 100 1 4 keyPinsWide (some outerBindingCw)).toHex,
        "0177e0a4aaf5b5783600d3a84aa01c1b38c0219a9afc97471261b7acf33ab41f"),
      ("bound-t2",
        (Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkDigest parityKey 100 1 4 keyPinsT2 (some outerBindingCw)).toHex,
        "389f66db994aa1f83c75d2be39edadbf86c0934b430a37c4cd6460f80031ae27"),
      ("bound-zk",
        (Ix.Cert.ProgramBridge.outerZkTiling2ShrinkerVkDigest parityZkKey 100 1 4 keyPinsT2 (some outerBindingCw)).toHex,
        "4886b5a7e8a930eb2799abe166b677abc8ea523afec39e2d13249c37d1e4804d"),
      ("bound-tampered-row1",
        (Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkDigest parityKey 100 1 4 keyPinsWide
          (some { entrypoint := "CompressWrap::verify_root", claimSpec := specW12TamperedRow1 })).toHex,
        "2d93ea4a4e078b69170b44c16573b7910055d6d421156148c395e03653134e39"),
      ("bound-tampered-w8",
        (Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkDigest parityKey 100 1 4 keyPinsWide
          (some { entrypoint := "CompressWrap::verify_root", claimSpec := specW8 })).toHex,
        "e16c56542014e639c602dfd56ca3457cfbc6a39be5378a6cdfce59c1a0f2ac33"),
      ("bound-1hop-cw",
        (Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkDigest parityKey 100 1 1 [] (some outerBindingCw)).toHex,
        "d9e2d6c0928adf2318204bb2f433513b8a7ae25cbc30101cd0ebdf81ae358692"),
      ("bound-1hop-ms",
        (Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkDigest parityKey 100 1 1 [] (some outerBindingMs)).toHex,
        "c20b241f69f7c4561426535d33bdbb48132fc471238a7d8037a88a7e3f6f0200")
    ]
    for (lbl, leanHex, rustHex) in boundVectors do
      unless leanHex == rustHex do
        throw (IO.userError s!"pure-verify-cli: outerTiling2ShrinkerVkDigest {lbl} mismatch: lean={leanHex} rust={rustHex}")

    -- 7. Wave 17 Findings 30 & 32: `StarkKey.runSelfTests` (exact `Admissible.constraintsPlainOk`)
    --    and live `maxLogDeg? = some 30` rejection across all 5 unpinned verifier entrypoints on
    --    `Tests/Fixtures/MultiStark/unpinned_two_shard/one_shard.bin` (`lb = 2`, `unpinnedMaxLogDegree = 29`).
    if let .error e := Ix.Cert.MultiStark.StarkKey.runSelfTests then
      throw (IO.userError s!"pure-verify-cli(f30): StarkKey.runSelfTests failed: {e}")
    let unpinDir : System.FilePath := "Tests/Fixtures/MultiStark/unpinned_two_shard"
    let unpinSys ← IO.FS.readBinFile (unpinDir / "system.bin")
    let unpinClm ← IO.FS.readBinFile (unpinDir / "claims.bin")
    let unpinPrf ← IO.FS.readBinFile (unpinDir / "one_shard.bin")
    unless Ix.Cert.MultiStark.verifyBatchBytesWithFloor unpinSys unpinClm unpinPrf none false false do
      throw (IO.userError "pure-verify-cli(f32): verifyBatchBytesWithFloor rejected valid 1-shard unpinned fixture at none")
    unless Ix.Cert.MultiStark.verifyBatchBytesWithFloor unpinSys unpinClm unpinPrf (some 29) false false do
      throw (IO.userError "pure-verify-cli(f32): verifyBatchBytesWithFloor rejected valid 1-shard unpinned fixture at some 29")
    if Ix.Cert.MultiStark.verifyBatchBytesWithFloor unpinSys unpinClm unpinPrf (some 30) false false then
      throw (IO.userError "pure-verify-cli(f32): verifyBatchBytesWithFloor accepted maxLogDeg? = some 30 at lb = 2")
    if Ix.Cert.MultiStark.verifyBatchBytesUnpinned unpinSys unpinClm unpinPrf (some 30) then
      throw (IO.userError "pure-verify-cli(f32): verifyBatchBytesUnpinned accepted maxLogDeg? = some 30 at lb = 2")
    if Ix.Cert.MultiStark.verifyBatchBytes unpinSys unpinClm unpinPrf (some 30) then
      throw (IO.userError "pure-verify-cli(f32): verifyBatchBytes accepted maxLogDeg? = some 30 at lb = 2")
    if Ix.Cert.MultiStark.verifyBatchBytesTensorCappedUnpinned unpinSys unpinClm unpinPrf (some 30) then
      throw (IO.userError "pure-verify-cli(f32): verifyBatchBytesTensorCappedUnpinned accepted maxLogDeg? = some 30 at lb = 2")
    if Ix.Cert.MultiStark.verifyBatchBytesTensorCapped unpinSys unpinClm unpinPrf (some 30) then
      throw (IO.userError "pure-verify-cli(f32): verifyBatchBytesTensorCapped accepted maxLogDeg? = some 30 at lb = 2")
    unless Ix.Cert.MultiStark.verifyBatchBytesTensorCapped unpinSys unpinClm unpinPrf (some 29) do
      throw (IO.userError "pure-verify-cli(f32): verifyBatchBytesTensorCapped rejected valid 1-shard unpinned fixture at some 29")

    IO.println "pure-verify-cli: passed (backend installed, claim parity, security floor, deEnvVerifiedLazy tamper controls, pinned-VK check, OuterCompact claim-binding controls, F30/F32 controls)"
    verifyEp1Fixtures
    return 0
  catch e =>
    IO.eprintln s!"pure-verify-cli: {e}"
    return 1

/-- End-to-end live Protocol `v6` test: proves a real IxVM `Check` claim via `ix prove`,
then checks the same proof on the default, Rust and explicit-key verification paths.
The explicit-key path runs with `--aiur-artifact <absent>` and five tamper controls:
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

      let acceptance := s!"ok: proof {proofHex} verifies claim"
      let (defaultCode, defaultOut) ← runIx #["verify", proofHex]
      unless defaultCode == 0 && mentions defaultOut acceptance &&
          !mentions defaultOut BatchVerifier.rustOnlyNotice do
        throw (IO.userError s!"pure-verify-live: default ix verify failed ({defaultCode}):\n{defaultOut}")
      let (rustCode, rustOut) ← runIx #["verify", "--rust-verifier", proofHex]
      unless rustCode == 0 && mentions rustOut acceptance && mentions rustOut BatchVerifier.rustOnlyNotice do
        throw (IO.userError s!"pure-verify-live: Rust ix verify failed ({rustCode}):\n{rustOut}")

      let (mixedCode, mixedOut) ← runIx #["verify", "--rust-verifier", "--ixvm-vk", vkFile.toString, proofHex]
      unless mixedCode != 0 && mentions mixedOut "cannot be combined" do
        throw (IO.userError s!"pure-verify-live: conflicting verifier flags returned {mixedCode}:\n{mixedOut}")

      -- The explicit-key path must verify without loading an artifact.
      let (vCode, vOut) ← runIx #["verify", "--ixvm-vk", vkFile.toString,
        "--aiur-artifact", absentIxa, proofHex]
      unless vCode == 0 && mentions vOut acceptance && mentions vOut BatchVerifier.productionNotice do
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
      let (defaultBadCode, defaultBadOut) ← runIx #["verify", mutBitHex]
      if defaultBadCode == 0 then
        throw (IO.userError s!"pure-verify-live: default ix verify accepted the tampered proof\n{defaultBadOut}")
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

      -- 8. Cross-backend diagnostic: passing default IxVM-C VK under `--ixvm-a` fails closed
      --    naming `omit --ixvm-a`, and isolated `--ixvm-a` smoke proof verifies with `--ixvm-a`
      --    while failing closed naming `pass --ixvm-a` when verified on default IxVM-C.
      let (cCrossA, oCrossA) ← runIx #["verify", "--ixvm-a", "--ixvm-vk", vkFile.toString,
        "--aiur-artifact", absentIxa, proofHex]
      if cCrossA == 0 || !mentions oCrossA "omit --ixvm-a" then
        throw (IO.userError s!"pure-verify-live: expected IxVM-C VK under --ixvm-a to fail naming `omit --ixvm-a` (exit {cCrossA}):\n{oCrossA}")

      let (proveACode, proveAOut) ← runIx #["prove", "--ixvm-a", "--ixe", ixePath.toString, "tiny_id"]
      unless proveACode == 0 do
        throw (IO.userError s!"pure-verify-live: ix prove --ixvm-a failed ({proveACode}):\n{proveAOut}")
      let linesA := (proveAOut.splitOn "\n").map (·.trimAscii.toString)
      let some vkALine := linesA.find? (·.startsWith "verifying-key ")
        | throw (IO.userError s!"pure-verify-live: no verifying-key line in --ixvm-a prove output:\n{proveAOut}")
      let vkAHex := (vkALine.drop "verifying-key ".length).trimAscii.toString
      let some proofAHex := linesA.reverse.find? isHex64
        | throw (IO.userError s!"pure-verify-live: no proof address in --ixvm-a prove output:\n{proveAOut}")
      let some vkAAddr := Address.fromString vkAHex
        | throw (IO.userError s!"pure-verify-live: invalid --ixvm-a vk address {vkAHex}")
      let vkAFile := dir / "ixvm-a.vk"
      IO.FS.writeBinFile vkAFile (← IO.FS.readBinFile (storeFile vkAAddr))
      let (vACode, vAOut) ← runIx #["verify", "--ixvm-a", "--ixvm-vk", vkAFile.toString,
        "--aiur-artifact", absentIxa, proofAHex]
      unless vACode == 0 && mentions vAOut s!"ok: proof {proofAHex} verifies claim" &&
          mentions vAOut BatchVerifier.productionNotice do
        throw (IO.userError s!"pure-verify-live: pure-Lean --ixvm-a verify failed ({vACode}):\n{vAOut}")
      let (cCrossC, oCrossC) ← runIx #["verify", "--ixvm-vk", vkAFile.toString,
        "--aiur-artifact", absentIxa, proofAHex]
      if cCrossC == 0 || !mentions oCrossC "pass --ixvm-a" then
        throw (IO.userError s!"pure-verify-live: expected IxVM-A VK without --ixvm-a to fail naming `pass --ixvm-a` (exit {cCrossC}):\n{oCrossC}")

      IO.println s!"pure-verify-live: proof {proofHex} verified on default IxVM-C, Rust, --ixvm-vk, and --ixvm-a smoke paths. Tamper and cross-backend controls passed."
      return 0
  catch e =>
    IO.eprintln s!"pure-verify-live: {e}"
    return 1

end Tests.Ix.PureVerifyCli

-- Wave 17 Finding 30 executable `#guard` controls on `StarkKey.validateV6` and
-- `StarkKey.validateExternalDynamicVkV6` (non-`module` file so BLAKE3 IR executes cleanly).
private def f30PublicInZerosCircuit : Ix.Cert.MultiStark.StarkKey.SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.var .main .current 0, .publicInput 6, .sub 0 1],
    zeros := #[2], lookups := #[] }

private def f30UnusedPublicBeforeZeroCircuit : Ix.Cert.MultiStark.StarkKey.SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.publicInput 0, .var .main .current 0],
    zeros := #[1], lookups := #[] }

private def f30UnusedStage2BeforeZeroCircuit : Ix.Cert.MultiStark.StarkKey.SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    nodes := #[.var .stage2 .current 0, .var .main .current 0],
    zeros := #[1], lookups := #[] }

private def f30PlainZeroTrailingPublicCircuit : Ix.Cert.MultiStark.StarkKey.SysCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
    nodes := #[.var .main .current 0, .publicInput 0],
    zeros := #[0], lookups := #[] }

#guard (Ix.Cert.MultiStark.StarkKey.validateV6
  (Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Vk f30PublicInZerosCircuit)).isOk == false
#guard (Ix.Cert.MultiStark.StarkKey.validateExternalDynamicVkV6
  (Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Vk f30PublicInZerosCircuit)).isOk == false
#guard (Ix.Cert.MultiStark.StarkKey.validateV6
  (Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Vk f30UnusedPublicBeforeZeroCircuit)).isOk == false
#guard (Ix.Cert.MultiStark.StarkKey.validateExternalDynamicVkV6
  (Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Vk f30UnusedPublicBeforeZeroCircuit)).isOk == false
#guard (Ix.Cert.MultiStark.StarkKey.validateV6
  (Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Vk f30UnusedStage2BeforeZeroCircuit)).isOk == false
#guard (Ix.Cert.MultiStark.StarkKey.validateExternalDynamicVkV6
  (Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Vk f30UnusedStage2BeforeZeroCircuit)).isOk == false
#guard (Ix.Cert.MultiStark.StarkKey.validateV6
  (Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Vk f30PlainZeroTrailingPublicCircuit)).isOk == true
#guard (Ix.Cert.MultiStark.StarkKey.validateExternalDynamicVkV6
  (Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Vk f30PlainZeroTrailingPublicCircuit)).isOk == true
