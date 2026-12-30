module
public import Cli
public import Ix.Ledger.VerifiedExit
public import Ix.Diagnostics.Report
public import Ix.Cli.Compression
public import Ix.Cli.FormalAiur
public import Ix.Cli.FormalAggregate
public import Ix.Cli.WhirD2
public import Ix.Cli.CatalogAggregate
public import Ix.Cli.ClaimPolicy
public import Ix.Cli.Options

/-! # `ix verify`: Formal STARK Proof Verification CLI (`Ix.Cli.VerifyCmd`)

Production `ix verify` verifies fully-bound Pure Protocol `v7` / `v7-zk` STARK proofs
(`F9 00` / `F9 02` / `IXV7VM0` / `IXV7LF0` / `IXV7AG0`, `Fp^5` + `BLAKE2b-512` 128-bit PQ
QROM, contractive `mla=4, lfp=8` + `FixedIxvmKeyV7`, `--aggregate --ixc` catalogs, and
`--partition-only`) under fail-closed `ClaimPolicy` admission and Lean + pure-Lean
verification (`Mode.lean`).

Bound Option D2 `CertiWHIR` (`WHIR-in-WHIR`, `WhirEnvelopeHeaderV2`, `envelopeVersion = 2`,
`F9 04 00 06` `< 512,000 B` Transparent / `F9 05 00 06` `< 560,000 B` ZOOK MSB ZK) envelopes
are verified **purely in Lean (zero FFI)** by `Ix.Cert.Whir.BoundVerifier` against the compiled
`Cryptix.CertiWHIR.WhirVerTables` production schedules and pinned `aggregation-v7{,-a,-c}-vk64`
digests. Legacy standalone `v1` (`envelopeVersion = 1`) PCS-only `CertiWHIR` envelopes carry no
Hop-4 STARK-verifier circuit binding and remain **rejected fail-closed (`rc=1`)** by release
`ix verify` (diagnostic PCS-only checks remain strictly under `ix dev verify --diagnostic-pcs-only`).

Legacy Protocol `v6` (`Fp^3` + BLAKE3: `IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`)
was retired in Ix 0.6.0 and is rejected fail-closed everywhere.

Bypass flags (`--rust-verifier`, `--dev-keys`, `--allow-uncertified-ixvm`,
`--diagnostic-pcs-only`) and prover-chosen or unpinned-key flags (`--dynamic-claim`,
`--dynamic-vk`, `--linked-entry`, `--allow-dynamic-circuit`, `--allow-linked-circuit`,
`--allow-elab-claim`, `--elab-proof`, `--outer-vk*`, `--outer-meta*`) are confined strictly
to `ix dev verify` (`devVerifyCmd`).

All legacy BLS12-381 pairing verification (`--l3-verifier`, `--aiur-gl`, `--aiur-chain`,
`--dev-srs`) is confined strictly to `ix legacy verify` (`legacyVerifyCmd`). Legacy BN254
(`EP3`, `IXL3BN1\0`) was removed in Ix 0.6.0 and is rejected fail-closed everywhere.

**`F9 02 [0x00, 0x06]` (`CertiFRI v7-128-zk`) dispatch note:** `ix verify` recognizes the
4-byte `F9 02 [0x00, 0x06]` header via `FormalAggregate.isV7ZkEnvelopeHeader` /
`Ix.Cert.V7.V7Header.decode` and verifies it purely in Lean when `vcfg.hooks.pureV7Stark?`
is wired (`PureStarkVerifier.verifyV7Envelope`, the default in production `ix verify`),
failing closed only when invoked without a pure-Lean `v7` verifier hook.

**Gen-0↔Gen-1 `verify-exe` verification hook note:** Standalone certified ELF64 (`Mode 0x03` /
`Mode 0x04` `.ix.cert` and unified `E9 09 [0x00, 0x06]` trailers) verification lives in the
separate `IxCC` package (`ixcc verify-exe`, `IxCC/IxCC/Verifiers/ExeArgVerify.lean`, and
`IxCC/IxCCTests/Verifiers/Gen1DdcTests.lean`). Because root `Ix` does not `require` `IxCC`,
no Gen-0↔Gen-1 `verify-exe` flag is exposed on `ix verify` yet; invoke `ixcc verify-exe`
directly until Wave 5B/5F wires unified `E9 09` dispatch. -/

public section

namespace Ix.Cli.VerifyCmd

open Ix.Cli.Options Ix.Diagnostics Ix.Ledger.VerifiedExit

/-- Emit a typed `VerifyReport`: canonical `IxON` (`E9 0F 00 06`) raw bytes to stdout when
`ixonMode = true`, otherwise pure human-readable text via `VerifyReport.formatText`. -/
def emitVerifyReport (ixonMode : Bool) (report : VerifyReport) : IO UInt32 := do
  let capped := report.normalize
  if ixonMode then
    let stdout ← IO.getStdout
    stdout.write capped.encode
    stdout.flush
  else
    let text := capped.formatText
    if capped.exitCode == 0 then
      IO.println text
    else
      IO.eprintln text
  return capped.exitCode.toUInt32

private def emitVerifyError (ixonMode : Bool) (tool target : String)
    (code : DiagnosticCode) (exitCode : UInt32) (msg : String)
    (hint? : Option String := none) : IO UInt32 := do
  let nz := (VerifiedExitCode.nonZero exitCode).toUInt32
  let outcome : VerifyOutcome := if nz == exitUsage then .usageError else .rejected
  let report := VerifyReport.mkCapped outcome nz.toUInt8 tool target none "" #[
    Diagnostic.mkCapped .error code target msg hint?
  ]
  if ixonMode then
    emitVerifyReport true report
  else
    IO.eprintln s!"verify: {msg}"
    return nz

private def readBytesInput (input : String) : IO ByteArray := do
  if let some addr := Address.fromString input then
    let bytes ← Compression.readProofBytesAt addr
    let actual := Address.blake3 bytes
    if actual != addr then
      throw <| IO.userError s!"store object {addr} hashes to {actual}"
    return bytes
  Compression.readProofFile input

private def parseAccHexDigit (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (UInt8.ofNat (10 + c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (UInt8.ofNat (10 + c.toNat - 'A'.toNat))
  else none

private def parseAccHex64? (s : String) : Option ByteArray :=
  let cs := s.toList
  if cs.length != 128 then none
  else
    let rec go : List Char → List UInt8 → Option (List UInt8)
      | [], acc => some acc.reverse
      | hi :: lo :: rest, acc => do
        let h ← parseAccHexDigit hi
        let l ← parseAccHexDigit lo
        go rest ((h * 16 + l) :: acc)
      | _, _ => none
    (go cs []).map fun bs => ByteArray.mk bs.toArray

private def readDigest64Flag (flagName path : String) : IO ByteArray := do
  let bs ← IO.FS.readBinFile ⟨path⟩
  if bs.size != 64 then
    throw <| IO.userError s!"--{flagName} {path} must be exactly 64 bytes, got {bs.size}"
  return bs

private def resolveAccPolicy (p : Cli.Parsed) (v7b : PureStarkVerifier.V7Backend) :
    IO PureStarkVerifier.AccCliPolicy := do
  let mut pol : PureStarkVerifier.AccCliPolicy := {}
  if p.hasFlag "acc-require-zk" then
    pol := { pol with requireZk := true }
  if let some maskFlag := p.flag? "acc-syscall-mask" then
    let maskNat := maskFlag.as! Nat
    if maskNat ≥ 0xFFFFFFFFFFFFFFFF then
      throw <| IO.userError "--acc-syscall-mask refuses unconstrained u64::MAX wildcard"
    pol := { pol with allowedSyscallMask := UInt64.ofNat maskNat }
  if let some stackFlag := p.flag? "acc-max-stack" then
    let stackNat := stackFlag.as! Nat
    if stackNat == 0 || stackNat ≥ 0xFFFFFFFFFFFFFFFF then
      throw <| IO.userError "--acc-max-stack must be a bounded non-zero byte ceiling (< u64::MAX)"
    pol := { pol with maxStackBytes := UInt64.ofNat stackNat }
  if let some vkFlag := p.flag? "acc-vk" then
    let spec := vkFlag.as! String
    if let some prog := Ix.Cert.Whir.PinnedAggrV7Program.ofProgramName? spec then
      pol := { pol with expectedPinnedVk := prog.vkDigest64.toBytes }
    else if let some hex64 := parseAccHex64? spec then
      pol := { pol with expectedPinnedVk := hex64 }
    else
      let raw ← IO.FS.readBinFile ⟨spec⟩
      if raw.size == 64 then
        pol := { pol with expectedPinnedVk := raw }
      else
        let auth64 ← IO.ofExcept (v7b.vkAuthDigest64OfKeyBytes raw)
        pol := { pol with expectedPinnedVk := auth64 }
  else if let some aggrVkFlag := p.flag? "aggr-vk" then
    let raw ← readBytesInput (aggrVkFlag.as! String)
    let auth64 ← IO.ofExcept (v7b.vkAuthDigest64OfKeyBytes raw)
    pol := { pol with expectedPinnedVk := auth64 }
  else if let some backendFlag := p.flag? "backend" then
    match backendFlag.as! String with
    | "ixvm-c" =>
      pol := { pol with expectedPinnedVk := Ix.Cert.Whir.PinnedAggrV7Program.hop25Tiling2V7C.vkDigest64.toBytes }
    | "ixvm-a" =>
      pol := { pol with expectedPinnedVk := Ix.Cert.Whir.PinnedAggrV7Program.hop25Tiling2V7A.vkDigest64.toBytes }
    | _ => pure ()
  if let some srcFlag := p.flag? "acc-source-root" then
    pol := { pol with expectedSourceRoot? := some (← readDigest64Flag "acc-source-root" (srcFlag.as! String)) }
  if let some claimFlag := p.flag? "acc-claim" then
    pol := { pol with expectedNoteRoot? := some (← readDigest64Flag "acc-claim" (claimFlag.as! String)) }
  if let some profFlag := p.flag? "acc-profile" then
    let v := profFlag.as! Nat
    if v ≥ 2 ^ 32 then
      throw <| IO.userError "--acc-profile must fit in UInt32"
    pol := { pol with expectedCompilerProfile? := some (UInt32.ofNat v) }
  if let some abiFlag := p.flag? "acc-abi" then
    let v := abiFlag.as! Nat
    if v ≥ 2 ^ 32 then
      throw <| IO.userError "--acc-abi must fit in UInt32"
    pol := { pol with expectedAbiTag? := some (UInt32.ofNat v) }
  return pol

private def hasAnyAccFlag (p : Cli.Parsed) : Bool :=
  #["acc-binary", "acc-vk", "acc-require-zk", "acc-syscall-mask", "acc-max-stack",
    "acc-source-root", "acc-claim", "acc-profile", "acc-abi"].any p.hasFlag

private def verifyL3Inputs (p : Cli.Parsed) (vcfg : BatchVerifier.Config := {}) : IO UInt32 := do
  try
    unless p.hasFlag "l3-verifier" && p.hasFlag "l3-verifier-digest" do
      throw <| IO.userError "--l3-verifier and --l3-verifier-digest must be supplied together"
    for flag in #["aiur-gl", "aiur-gl-digest", "aiur-chain", "aiur-chain-digest",
        "aiur-kzg-key", "aiur-kzg-key-digest",
        "ixc", "shard", "record", "binding-proof", "dynamic-claim"] do
      if p.hasFlag flag then
        throw <| IO.userError s!"--l3-verifier cannot be combined with --{flag}"
    let inputs := p.variableArgsAs! String
    if inputs.isEmpty then
      throw <| IO.userError "expected an L3 proof file or store address"
    let bundlePath := p.flag! "l3-verifier" |>.as! String
    let bundlePin := p.flag! "l3-verifier-digest" |>.as! String
    let allowDev := p.hasFlag "dev-srs"
    let (expected, tableEnvs) ← FormalAggregate.expectedClaimForVerify p
    let mut devSrsUsed := false
    for input in inputs do
      let (addr, wrapper) ← Compression.readProofInput input
      unless expected.all (· == wrapper.claim) do
        throw <| IO.userError "L3 proof does not match the requested environment/manifest"
      let statement ← ClaimPolicy.admit p wrapper.claim (envs := pure tableEnvs)
        (route := .compressed (devSrs := allowDev)) (vcfg := vcfg)
      let .checkEnv .. := wrapper.claim
        | throw <| IO.userError s!"L3 proof {addr} must bundle a CheckEnv claim"
      if FormalAggregate.isRetiredL3Bn254Proof wrapper.proof then
        throw <| IO.userError s!"proof {addr} uses retired BN254 L3 wire format (IXL3BN1), \
          which was removed in Ix 0.6.0; re-compress with `ix compress` (Endpoint 1 STARK)"
      unless FormalAggregate.isL3Proof wrapper.proof do
        throw <| IO.userError s!"proof {addr} is not a BLS12-381 Aiur L3 proof envelope (expected IXL3BL1)"
      let claimBytes := Ix.Claim.ser wrapper.claim
      let info ← FormalAggregate.verifyL3Bundle wrapper.proof claimBytes bundlePath bundlePin allowDev
      let [curve, setup] := info.splitOn "\t"
        | throw <| IO.userError s!"unexpected L3 verifier response: {info}"
      if curve == "bn254" then
        throw <| IO.userError "BN254 (EP3) L3 verification was removed in Ix 0.6.0"
      match setup with
      | "development" =>
        unless allowDev do
          throw <| IO.userError "development L3 proof accepted without --dev-srs"
        devSrsUsed := true
        IO.println s!"development-only: algebraic checks passed for L3 {curve} PLONK proof {addr}, claim {Address.blake3 claimBytes} under known-trapdoor development SRS (not production-secure)"
      | "ignition" =>
        throw <| IO.userError "Aztec Ignition (BN254/EP3) L3 verification was removed in Ix 0.6.0"
      | "filecoin" =>
        IO.println s!"ok: L3 {curve} PLONK proof {addr} verifies claim {Address.blake3 claimBytes} under the Filecoin powers of tau"
      | other =>
        throw <| IO.userError s!"unsupported L3 verification setup: {other}"
      IO.println BatchVerifier.legacyRustOnlyNotice
      IO.println AiurCompression.legacyPairingNotice
      IO.println statement
    return if devSrsUsed then exitPartial else exitOk
  catch error =>
    IO.eprintln s!"legacy verify: {error}"
    return exitError

/-- Policy-check and verify dynamic-linking claims (`DynamicLinkStatement` `0xE8 0x0D`,
Mode-3a `LinkedClaim` validators `12`/`13`, or `EvalAssumedClaim` validators `10`/`11`)
paired with `IXAGGR2` aggregate proof(s) or Endpoint 1 `IXSTARK6\0` v3 shrunk STARK
envelope(s). -/
def verifyDynamicInputs (p : Cli.Parsed) (vcfg : BatchVerifier.Config := {})
    (devMode : Bool := false) : IO UInt32 := do
  try
    for flag in #["ixe", "ixes", "shard", "ixc", "record", "structural-above",
        "l3-verifier", "l3-verifier-digest", "binding-proof"] do
      if p.hasFlag flag then
        throw <| IO.userError s!"--dynamic-claim cannot be combined with --{flag}"
    if AiurCompression.selected p then
      throw <| IO.userError "--dynamic-claim cannot be combined with legacy Aiur pairing compression flags"
    let claimInput := p.flag! "dynamic-claim" |>.as! String
    let claimBytes ← readBytesInput claimInput
    let rawEntryInputs := (p.flag? "linked-entry").map (·.as! (Array String)) |>.getD #[]
    let linkedEntries? : Option (Array Ix.DynamicLink.LinkedCircuitEntry) ←
      if rawEntryInputs.isEmpty then
        pure none
      else do
        let mut entries : Array Ix.DynamicLink.LinkedCircuitEntry := #[]
        for entryInput in rawEntryInputs do
          let ebytes ← readBytesInput entryInput
          let entry ← IO.ofExcept (Ix.DynamicLink.deLinkedCircuitEntry ebytes)
          entries := entries.push entry
        pure (some entries)
    let pol ← IO.ofExcept (ClaimPolicy.ofParsedChecked p)
    let rawVkInputs := (p.flag? "dynamic-vk").map (·.as! (Array String)) |>.getD #[]
    let mut validatedVks : Array Address := #[]
    let pureAggr := FormalAiur.productionSelected p .aggregation
    for vkInput in rawVkInputs do
      let vkBytes ← readBytesInput vkInput
      let vkAddr ← ClaimPolicy.validateExternalVkBytesForMode vkBytes pureAggr
      IO.ofExcept (ClaimPolicy.checkExternalVkDynamicArities vkBytes vkAddr pol.allowedDynamicCircuits)
      validatedVks := validatedVks.push vkAddr
    let inputs := p.variableArgsAs! String
    if inputs.isEmpty then
      throw <| IO.userError "expected an IXAGGR2 aggregate proof or IXSTARK6 shrunk STARK proof file or store address for --dynamic-claim"
    let _ ← ClaimPolicy.admitDynamicBytes p claimBytes linkedEntries?
      (validatedVkDigests := some validatedVks) (vcfg := vcfg)
    let vctx ← FormalAggregate.verifyContext p vcfg
    let uncertifiedNote? : Option String :=
      if vctx.compiledIxvm && vctx.uncertified then
        some "  note: compiled IxVM artifact is uncertified or unpinned (--allow-uncertified-ixvm / --dev-keys); no compiled-IxVM soundness theorem covers this proof"
      else none
    let claimDigest := Address.blake3 claimBytes
    let mut partialDiag := false
    for input in inputs do
      let proofBytes ← readBytesInput input
      if FormalAggregate.isV7ZkEnvelopeHeader proofBytes && vcfg.hooks.pureV7Stark?.isNone then
        FormalAggregate.rejectUnwiredV7ZkEnvelope s!"v7-128-zk proof {input}" proofBytes
      FormalAggregate.rejectRetiredV6Proof s!"dynamic proof {input}" proofBytes
      let isWhir := StarkShrinker.isCertiWhir proofBytes
      let isWhirV2 := Ix.Cert.Whir.isWhirV2EnvelopePrefix proofBytes
      let diagPcsOnly := devMode && p.hasFlag "diagnostic-pcs-only"
      if isWhir && !isWhirV2 && !diagPcsOnly then
        FormalAggregate.rejectUnboundCertiWhirProof s!"dynamic proof {input}" proofBytes
      let isShrunk := StarkShrinker.isShrunk proofBytes
      let isZk :=
        if isWhir then StarkShrinker.isCertiWhirZk proofBytes
        else if FormalAggregate.isV7ZkEnvelopeHeader proofBytes then true
        else isShrunk && (StarkShrinker.aiurEnvelopeIsZk proofBytes == some true)
      let statement ← ClaimPolicy.admitDynamicBytes p claimBytes linkedEntries?
        (validatedVkDigests := some validatedVks)
        (route := vctx.route (isShrunk || isWhir) isZk) (vcfg := vcfg)
      if isWhirV2 then
        let aggrProg :=
          if vctx.fixedIxvmVk then
            if vctx.compiledIxvm then FormalKeys.compiledAggrProgram else FormalKeys.ixvmAFixedAggrProgram
          else FormalKeys.aggrV7Program
        let claimsBytes := PureStarkVerifier.aggrClaimsBytes vctx.allowed vctx.aggr.index claimBytes
        let hdr ← WhirD2.verifyBoundWhirV2WithKey vctx.aggr.key aggrProg claimsBytes
          proofBytes vctx.vcfg.hooks.pureV7Stark?
        IO.println (WhirD2.formatVerifiedBanner input hdr proofBytes.size claimDigest)
        if let some note := uncertifiedNote? then
          IO.println note
        IO.println statement
      else if isWhir then
        let stmtWithNote := match uncertifiedNote? with
          | some note => s!"{note}\n{statement}"
          | none => statement
        let rc ← FormalAggregate.verifyCertiWhirRawProofWith input proofBytes claimBytes
          stmtWithNote vctx (diagnosticPcsOnly := diagPcsOnly)
        if rc == exitPartial then partialDiag := true
        else if rc != 0 then return rc
      else if isShrunk then
        let stmtWithNote := match uncertifiedNote? with
          | some note => s!"{note}\n{statement}"
          | none => statement
        let _ ← FormalAggregate.verifyShrunkRawProofWith p input proofBytes claimBytes
          stmtWithNote (some vctx)
      else
        FormalAiur.checkDevKeysIxvmGuard p
        for flag in #["outer-vk", "outer-vk-digest", "outer-meta", "outer-meta-digest"] do
          if p.hasFlag flag then
            throw <| IO.userError s!"--{flag} applies only to lean-tiling2-v1 IXSTARK6 v3 envelopes"
        let raw ← FormalAggregate.rawProof .aggr proofBytes
        FormalAggregate.verifyAggrRaw vctx s!"aggregate proof {input}" claimBytes raw
        IO.println s!"ok: aggregate proof {input} verifies dynamic claim {claimDigest}"
        if let some note := uncertifiedNote? then
          IO.println note
        IO.println statement
    return if partialDiag then exitPartial else exitOk
  catch error =>
    IO.eprintln s!"verify: {error}"
    return exitError

/-- Verify standalone frontend `ElabClaim` proofs (`Ix.Claim.elab`, `0xF8 0x02`) under
fail-closed `ClaimPolicy` (`--allow-elab-claim`, rejecting `fullCompiler = true`). -/
private def verifyStandaloneElabInputs (p : Cli.Parsed) (vcfg : BatchVerifier.Config := {}) :
    IO UInt32 := do
  try
    let inputs := p.variableArgsAs! String
    if inputs.isEmpty then
      throw <| IO.userError "expected an ElabClaim proof file or 64-hex store address"
    for input in inputs do
      let (addr, wrapper) ← Compression.readProofInput input
      let .elab _ := wrapper.claim
        | throw <| IO.userError s!"proof {addr} states {wrapper.claim}, not an ElabClaim"
      let (program, certified) ← FormalAiur.verifyElabProofWrapper p wrapper vcfg
      let route := ClaimPolicy.Route.compiledFrontend certified program
      let statement ← ClaimPolicy.admit p wrapper.claim (route := route) (vcfg := vcfg)
      let claimDigest := Address.blake3 (Ix.Claim.ser wrapper.claim)
      IO.println s!"ok: frontend proof {addr} ({program}) verifies elab claim {claimDigest}"
      IO.println statement
    return exitOk
  catch error =>
    IO.eprintln s!"verify: {error}"
    return exitError

/-- Verify a paired `--elab-proof <proof>` alongside target typing proof(s) and check
strict end-to-end linkage (`P0-2.5`):
- `elabClaim.outputAddr == checkEnv.root` or `check.const`,
- `assumptions = none` (rejects self-assuming `A ⊢ A` and conditional claims),
- `ctx.bindingAssumed = false`, `ctx.literalClass = false`,
- `ctx.axioms = none` (approved standard three axioms only),
- `ctx.spec` matches this build's specification digest, and
- `ctx.binding` matches the expected role table (default role table, or the binding
  digest of `--binding-proof`). -/
private def verifyPairedElabProof (p : Cli.Parsed) (elabInput : String)
    (vcfg : BatchVerifier.Config := {}) : IO (Ixon.ElabClaim × String × String) := do
  let (elabAddr, elabWrapper) ← Compression.readProofInput elabInput
  let .elab ec := elabWrapper.claim
    | throw <| IO.userError s!"--elab-proof {elabInput} states {elabWrapper.claim}, not an ElabClaim"
  if ec.fullCompiler then
    throw <| IO.userError s!"--elab-proof {elabInput} carries host-only FLAG_FULL_COMPILER (0x10)"
  let inputs := p.variableArgsAs! String
  if inputs.isEmpty then
    throw <| IO.userError "--elab-proof requires at least one typing proof (`checkEnv` or `check`) to link against"
  let expectedSpec ← IO.ofExcept Ix.SpecDigest.specDigest
  let expectedBinding : Address ←
    match (p.flag? "binding-proof").map (·.as! String) with
    | some bpInput =>
      let (bpAddr, bpWrapper) ← Compression.readProofInput bpInput
      match bpWrapper.claim with
      | .binding bpSpec bpBinding =>
        unless bpSpec == expectedSpec do
          throw <| IO.userError s!"--elab-proof: --binding-proof {bpAddr} names spec {bpSpec}, expected {expectedSpec}"
        pure bpBinding
      | other =>
        throw <| IO.userError s!"--elab-proof: --binding-proof {bpAddr} states {other}, not a binding claim"
    | none =>
      IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
  let checkStrictPairedCtx (targetAddr : Address) (ctx : Ix.ClaimContext)
      (assumptions : Option Address) : IO Unit := do
    if let some asm := assumptions then
      throw <| IO.userError s!"--elab-proof {elabAddr} refuses conditional typing claim {targetAddr} with non-empty assumptions {asm} (self-assuming claims are forbidden)"
    if ctx.bindingAssumed then
      throw <| IO.userError s!"--elab-proof {elabAddr} refuses typing claim {targetAddr} with bindingAssumed = true"
    if ctx.literalClass then
      throw <| IO.userError s!"--elab-proof {elabAddr} refuses typing claim {targetAddr} with literalClass = true"
    if let some ax := ctx.axioms then
      throw <| IO.userError s!"--elab-proof {elabAddr} refuses typing claim {targetAddr} with non-standard axioms {ax} (standard three axioms only)"
    unless ctx.spec == expectedSpec do
      throw <| IO.userError s!"--elab-proof {elabAddr} target claim {targetAddr} spec {ctx.spec} != expected {expectedSpec}"
    unless ctx.binding == expectedBinding do
      throw <| IO.userError s!"--elab-proof {elabAddr} target claim {targetAddr} role-table binding {ctx.binding} != expected {expectedBinding}"
  for input in inputs do
    let (targetAddr, targetWrapper) ← Compression.readProofInput input
    match targetWrapper.claim with
    | .checkEnv ctx root assumptions =>
      checkStrictPairedCtx targetAddr ctx assumptions
      unless ec.kind == .ixonEnv do
        throw <| IO.userError s!"--elab-proof {elabAddr} has kind {repr ec.kind}, expected ixonEnv to link with checkEnv proof {targetAddr}"
      unless ec.outputAddr == root do
        throw <| IO.userError s!"--elab-proof {elabAddr} outputAddr {ec.outputAddr} does not match checkEnv root {root} in proof {targetAddr}"
    | .check ctx constAddr assumptions =>
      checkStrictPairedCtx targetAddr ctx assumptions
      unless ec.kind == .singleConst do
        throw <| IO.userError s!"--elab-proof {elabAddr} has kind {repr ec.kind}, expected singleConst to link with check proof {targetAddr}"
      unless ec.outputAddr == constAddr do
        throw <| IO.userError s!"--elab-proof {elabAddr} outputAddr {ec.outputAddr} does not match check const {constAddr} in proof {targetAddr}"
    | other =>
      throw <| IO.userError s!"--elab-proof cannot link against non-typing claim {other} in proof {targetAddr}"
  let (program, certified) ← FormalAiur.verifyElabProofWrapper p elabWrapper vcfg
  let route := ClaimPolicy.Route.compiledFrontend certified program
  let stmt ← ClaimPolicy.admit p elabWrapper.claim (route := route) (vcfg := vcfg)
  return (ec, program, stmt)

/-- Flags prohibited on release `ix verify` and confined strictly to `ix dev verify`. -/
def devOnlyVerifyFlags : Array String := #[
  "rust-verifier", "dev-keys", "allow-uncertified-ixvm",
  "diagnostic-pcs-only",
  "dynamic-claim", "dynamic-vk", "linked-entry",
  "allow-dynamic-circuit", "allow-linked-circuit",
  "allow-elab-claim", "elab-proof",
  "outer-vk", "outer-vk-digest", "outer-meta", "outer-meta-digest"
]

private def runVerifyCore (p : Cli.Parsed) (legacyMode : Bool) (devMode : Bool := false)
    (hooks : BatchVerifier.Hooks := {}) : IO UInt32 := do
  let ixonMode := p.hasFlag "ixon"
  let toolName :=
    if devMode then "ix dev verify"
    else if legacyMode then "ix legacy verify"
    else "ix verify"
  let targetLabel :=
    match (p.variableArgsAs! String).toList with
    | [] => ""
    | [one] => one
    | many => s!"{many.length} inputs"
  if !devMode then
    for flag in devOnlyVerifyFlags do
      if p.hasFlag flag then
        return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage
          s!"--{flag} is not available on release `ix verify`; use `ix dev verify`"
  try
    FormalAiur.rejectIxvmACompiledConflict p
    FormalAiur.rejectVerifyEnvVars p
  catch err =>
    return ← emitVerifyError ixonMode toolName targetLabel .envOverrideRejected exitUsage (toString err)
  if let .error err := ClaimPolicy.ofParsedChecked p then
    return ← emitVerifyError ixonMode toolName targetLabel .policyRefused exitUsage err
  if p.hasFlag "partition-only" then
    if !(p.variableArgsAs! String).isEmpty || !p.hasFlag "ixe" || !p.hasFlag "ixes" ||
        (["aggregate", "binding-proof", "dynamic-claim", "l3-verifier", "qrom64",
          "require-theorem", "ixc", "rust-verifier"].any p.hasFlag) || AiurCompression.selected p then
      return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage
        "--partition-only requires --ixe and --ixes without any proof or verifier mode"
  let vcfg := BatchVerifier.Config.select p hooks
  if p.hasFlag BatchVerifier.qrom64Flag && p.hasFlag BatchVerifier.rustFlag then
    return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage
      s!"--{BatchVerifier.qrom64Flag} cannot be combined with --{BatchVerifier.rustFlag} \
      (--{BatchVerifier.qrom64Flag} requires Lean verifier 64.0-bit QROM log-degree caps)"
  if p.hasFlag BatchVerifier.qrom64Flag &&
      (p.hasFlag "l3-verifier" || p.hasFlag "l3-verifier-digest" || AiurCompression.selected p) then
    return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage
      s!"--{BatchVerifier.qrom64Flag} cannot be combined with legacy pairing \
      flags (pairing endpoints have 0-bit post-quantum security)"
  if p.hasFlag BatchVerifier.qrom64Flag then
    for flag in #["dev-keys", "allow-uncertified-ixvm", "dev-srs"] do
      if p.hasFlag flag then
        return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage
          s!"--{BatchVerifier.qrom64Flag} cannot be combined with --{flag} \
          (--{BatchVerifier.qrom64Flag} requires certified production keys and parameters)"
  if p.hasFlag BatchVerifier.rustFlag && (p.hasFlag "ixvm-vk" || p.hasFlag "aggr-vk") then
    return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage
      "--rust-verifier cannot be combined with --ixvm-vk or \
      --aggr-vk (the pure-Lean production path runs no Rust verifier)"
  if FormalAiur.compiledIxvmSelected p then
    for flag in #["l3-verifier", "l3-verifier-digest", "aiur-gl", "aiur-chain"] do
      if p.hasFlag flag then
        return ← emitVerifyError ixonMode toolName targetLabel .legacyRouteRefused exitUsage
          s!"legacy pairing flag --{flag} cannot be combined with the default \
          compiled IxVM (IxVM-C) backend; use `ix legacy verify --backend ixvm-a`"
    if AiurCompression.selected p then
      return ← emitVerifyError ixonMode toolName targetLabel .legacyRouteRefused exitUsage
        "legacy Aiur pairing compression flags cannot be combined with the \
        default compiled IxVM (IxVM-C) backend; use `ix legacy verify --backend ixvm-a`"
  if p.hasFlag "dev-keys" then
    let hasOuterFlags :=
      p.hasFlag "outer-vk" || p.hasFlag "outer-vk-digest" ||
      p.hasFlag "outer-meta" || p.hasFlag "outer-meta-digest"
    let mut hasShrunkInput := false
    for input in p.variableArgsAs! String do
      if let .ok (_, wrapper) ← (Compression.readProofInput input).toBaseIO then
        if StarkShrinker.isShrunk wrapper.proof then hasShrunkInput := true
      else if let .ok raw ← (readBytesInput input).toBaseIO then
        if StarkShrinker.isShrunk raw then hasShrunkInput := true
    let isShrunkOrOuter := hasOuterFlags || hasShrunkInput
    if isShrunkOrOuter then
      IO.eprintln StarkShrinker.devKeysWarning
    if (← FormalAiur.devKeysForIxvm p) && FormalAiur.compiledIxvmSelected p then
      IO.eprintln "WARNING: --dev-keys: compiled IxVM (IxVM-C) artifact and verifying key pins \
        are not enforced against tools/formal-aiur.keys; not production-secure"
  let routeExit (id : AcceptPathId) (rc : UInt32) : UInt32 :=
    (VerifiedExitCode.runPending id (rc == exitOk) rc).toUInt32
  let finishCode (id : AcceptPathId) (rc : UInt32) (msg : String := "") : IO UInt32 := do
    let rc := routeExit id rc
    if ixonMode then
      let (outcome, diagCode, sev) :=
        if rc == exitOk then (.accepted, .ok, .info)
        else if rc == exitPartial then (.partialOk, .devOnlyNotice, .warning)
        else if rc == exitUsage then (.usageError, .usage, .error)
        else (.rejected, .verifierRejected, .error)
      let diagMsg :=
        if !msg.isEmpty then msg
        else if rc == exitOk then "verification succeeded"
        else if rc == exitPartial then "partial/development verification succeeded"
        else s!"verification failed with exit code {rc}"
      let report := VerifyReport.mkCapped outcome rc.toUInt8 toolName targetLabel none "" #[
        Diagnostic.mkCapped sev diagCode targetLabel diagMsg none
      ]
      emitVerifyReport true report
    else
      return rc
  -- Reject `--acc-*` flags when combined with incompatible STARK/aggregate/partition modes (`P2-2`).
  if hasAnyAccFlag p && (p.hasFlag "dynamic-claim" || p.hasFlag "aggregate" || p.hasFlag "partition-only") then
    return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage
      "--acc-* flags cannot be combined with --aggregate, --partition-only, or --dynamic-claim"
  if p.hasFlag "dynamic-claim" then
    return ← finishCode .R40 (← verifyDynamicInputs p vcfg devMode)
  -- Detect WHIR ACC self-contained `ELF64 || 0xCC-sled || E9 24` binaries as well as detached
  -- `.ix.cert` (`E9 24 00 06`) and `.ixffi` (`E9 25 00 06`) trailers, verifying purely in Lean
  -- via `Ix.Cert.Whir.AccTrailer` / `BoundVerifier` under explicit pinned-VK & bounded policy.
  if !p.hasFlag "aggregate" && !p.hasFlag "partition-only" then
    let accInputs := p.variableArgsAs! String
    let accBinFlag? := (p.flag? "acc-binary").map (·.as! String)
    let mut anyAcc := false
    let mut allAcc := !accInputs.isEmpty
    let mut anyElf := false
    let mut allElf := !accInputs.isEmpty
    for input in accInputs do
      if let .ok rawBytes ← (readBytesInput input).toBaseIO then
        let isTrailer := PureStarkVerifier.isIxCertWhirAccHeader rawBytes ||
          PureStarkVerifier.isIxFfiWhirAccHeader rawBytes
        let isElf := PureStarkVerifier.isElf64Header rawBytes
        if isTrailer then anyAcc := true else allAcc := false
        if isElf then anyElf := true else allElf := false
      else
        allAcc := false
        allElf := false
    if anyAcc || anyElf || hasAnyAccFlag p then
      let some v7b := vcfg.hooks.pureV7Stark?
        | return ← emitVerifyError ixonMode toolName targetLabel .verifierRejected exitError
            "pure-Lean Option D2 WHIR ACC verifier backend is not configured"
      let accPol ← try resolveAccPolicy p v7b
        catch err =>
          return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage (toString err)
      -- Mode 1: Direct self-contained `ELF64 || 0xCC-sled || E9 24` binary via
      -- `ix verify --acc-binary <app.elf>` (no positional trailer) or `ix verify <app.elf>`.
      if accInputs.isEmpty then
        let some elfPath := accBinFlag?
          | return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage
              "WHIR ACC flags require either `--acc-binary <app.elf>` (self-contained ELF64 || E9 24) or `--acc-binary <core-or-ffi> <trailer>`"
        let elfBytes ← try IO.FS.readBinFile ⟨elfPath⟩
          catch err =>
            return ← emitVerifyError ixonMode toolName elfPath .usage exitUsage
              s!"failed to read --acc-binary {elfPath}: {err}"
        match v7b.verifyIxCertAccElfBytes elfBytes accPol with
        | .error err =>
          return ← emitVerifyError ixonMode toolName elfPath .verifierRejected exitError err
        | .ok hdr =>
          let pathId : AcceptPathId := if hdr.zk then .R30 else .R27
          if !ixonMode then
            let modeLabel := if hdr.zk then "F9 05 ZK" else "F9 04 transparent"
            IO.println s!"ok: ELF64 .ix.cert WHIR ACC (E9 24) {elfPath} verified ({elfBytes.size} B, {modeLabel}, preset={hdr.preset.name}, m={hdr.logN}, seccomp={accPol.requireSeccomp})"
          return ← finishCode pathId exitOk "ELF64 WHIR ACC verification succeeded"
      if anyElf then
        if !allElf || accBinFlag?.isSome then
          return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage
            "pass self-contained ELF64 || E9 24 binaries directly (without mixing trailers or extra --acc-binary)"
        let mut lastPathId : AcceptPathId := .R27
        for elfPath in accInputs do
          let elfBytes ← try IO.FS.readBinFile ⟨elfPath⟩
            catch err =>
              return ← emitVerifyError ixonMode toolName elfPath .usage exitUsage
                s!"failed to read ELF64 WHIR ACC binary {elfPath}: {err}"
          match v7b.verifyIxCertAccElfBytes elfBytes accPol with
          | .error err =>
            return ← emitVerifyError ixonMode toolName elfPath .verifierRejected exitError err
          | .ok hdr =>
            lastPathId := if hdr.zk then .R30 else .R27
            if !ixonMode then
              let modeLabel := if hdr.zk then "F9 05 ZK" else "F9 04 transparent"
              IO.println s!"ok: ELF64 .ix.cert WHIR ACC (E9 24) {elfPath} verified ({elfBytes.size} B, {modeLabel}, preset={hdr.preset.name}, m={hdr.logN}, seccomp={accPol.requireSeccomp})"
        return ← finishCode lastPathId exitOk "ELF64 WHIR ACC verification succeeded"
      -- Mode 2: Detached `.ix.cert` (`E9 24`) or `.ixffi` (`E9 25`) trailer + `--acc-binary`.
      if !allAcc then
        return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage
          "cannot mix WHIR ACC trailers (E9 24 / E9 25) with non-ACC proof inputs in one `ix verify` call"
      let some binPath := accBinFlag?
        | return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage
            "detached WHIR ACC trailer verification requires `--acc-binary <elf-core-or-ffi-blob>` to bind B2M16 core digest"
      let binBytes ← try IO.FS.readBinFile ⟨binPath⟩
        catch err =>
          return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage
            s!"failed to read --acc-binary {binPath}: {err}"
      let mut lastPathId : AcceptPathId := .R27
      for input in accInputs do
        let rawBytes ← try readBytesInput input
          catch err =>
            return ← emitVerifyError ixonMode toolName targetLabel .verifierRejected exitError (toString err)
        let isFfi := PureStarkVerifier.isIxFfiWhirAccHeader rawBytes
        let res :=
          if isFfi then v7b.verifyIxFfiAccBytes rawBytes binBytes accPol
          else v7b.verifyIxCertAccBytes rawBytes binBytes accPol
        match res with
        | .error err =>
          return ← emitVerifyError ixonMode toolName input .verifierRejected exitError err
        | .ok hdr =>
          lastPathId := if hdr.zk then .R30 else .R27
          if !ixonMode then
            let kindLabel := if isFfi then ".ixffi WHIR ACC (E9 25)" else ".ix.cert WHIR ACC (E9 24)"
            let modeLabel := if hdr.zk then "F9 05 ZK" else "F9 04 transparent"
            IO.println s!"ok: {kindLabel} {input} verified against {binPath} ({binBytes.size} B, {modeLabel}, preset={hdr.preset.name}, m={hdr.logN})"
      return ← finishCode lastPathId exitOk "WHIR ACC trailer verification succeeded"
  -- Detect standalone ElabClaim proofs (when `--elab-proof` is absent) and dispatch directly to
  -- the certified frontend verifier path before loading any IxVM artifact or key.
  let elabProofFlag? := (p.flag? "elab-proof").map (·.as! String)
  if elabProofFlag?.isNone && !p.hasFlag "aggregate" && !p.hasFlag "partition-only" then
    let inputs := p.variableArgsAs! String
    if !inputs.isEmpty then
      let mut anyElab := false
      let mut allElab := true
      for input in inputs do
        if let .ok (_, wrapper) ← (Compression.readProofInput input).toBaseIO then
          match wrapper.claim with
          | .elab _ => anyElab := true
          | _ => allElab := false
        else
          allElab := false
      if anyElab then
        if !devMode then
          return ← emitVerifyError ixonMode toolName targetLabel .policyRefused exitUsage
            "ElabClaim proofs are not accepted on release `ix verify`; use `ix dev verify --allow-elab-claim`"
        if !allElab then
          return ← emitVerifyError ixonMode toolName targetLabel .usage exitUsage
            "cannot mix ElabClaim proofs and non-ElabClaim proofs in one command (use --elab-proof <elab.proof> <typing.proof> to pair them)"
        return ← finishCode .R24 (← verifyStandaloneElabInputs p vcfg)
  let pairedElab? : Option (Ixon.ElabClaim × String × String) ← match elabProofFlag? with
    | none => pure none
    | some ep =>
      try
        pure (some (← verifyPairedElabProof p ep vcfg))
      catch error =>
        return ← emitVerifyError ixonMode toolName targetLabel .verifierRejected exitError (toString error)
  let reportPairedElab (id : AcceptPathId) (code : UInt32) : IO UInt32 := do
    if code == exitOk && !ixonMode then
      if let some (ec, program, stmt) := pairedElab? then
        IO.println s!"ok: paired elab proof ({program}) links source {ec.sourceAddr} -> output {ec.outputAddr}"
        IO.println stmt
    finishCode id code
  if p.hasFlag "l3-verifier" || p.hasFlag "l3-verifier-digest" then
    unless legacyMode do
      return ← emitVerifyError ixonMode toolName targetLabel .legacyRouteRefused exitError
        "legacy pairing proofs require `ix legacy verify`"
    return ← finishCode .R43 (← verifyL3Inputs p vcfg)
  if AiurCompression.selected p then
    unless legacyMode do
      return ← emitVerifyError ixonMode toolName targetLabel .legacyRouteRefused exitError
        "legacy pairing proofs require `ix legacy verify`"
    unless p.hasFlag "aggregate" do
      throw (IO.userError "Aiur compression verification requires --aggregate")
    if p.hasFlag "ixc" then
      throw (IO.userError "Aiur compression currently accepts CheckEnv proofs, not --ixc catalog proofs")
    let _ ← AiurCompression.options p
  if p.hasFlag "aggregate" then
    if let some ixc := (p.flag? "ixc").map (·.as! String) then
      return ← reportPairedElab .R42 (← CatalogAggregate.verifyCatalog p ixc vcfg devMode)
    return ← reportPairedElab .R35 (← FormalAggregate.verify p legacyMode vcfg devMode)
  let diagPcsOnly := devMode && p.hasFlag "diagnostic-pcs-only"
  for input in p.variableArgsAs! String do
    if let .ok (addr, wrapper) ← (Compression.readProofInput input).toBaseIO then
      if FormalAggregate.isV7ZkEnvelopeHeader wrapper.proof && vcfg.hooks.pureV7Stark?.isNone then
        try
          FormalAggregate.rejectUnwiredV7ZkEnvelope s!"v7-128-zk proof {addr}" wrapper.proof
        catch err =>
          return ← emitVerifyError ixonMode toolName targetLabel .verifierRejected exitError (toString err)
      if FormalAggregate.isRetiredV6Proof wrapper.proof then
        return ← emitVerifyError ixonMode toolName targetLabel .legacyRouteRefused exitError
          (FormalAggregate.retiredV6ErrorMessage s!"proof {addr}")
      if StarkShrinker.isCertiWhir wrapper.proof &&
          !Ix.Cert.Whir.isWhirV2EnvelopePrefix wrapper.proof && !diagPcsOnly then
        return ← emitVerifyError ixonMode toolName targetLabel .verifierRejected exitError
          (FormalAggregate.certiWhirUnboundErrorMessage s!"proof {addr}")
      if FormalAggregate.isRetiredL3Bn254Proof wrapper.proof then
        return ← emitVerifyError ixonMode toolName targetLabel .legacyRouteRefused exitError
          s!"proof {addr} uses retired BN254 L3 wire format (IXL3BN1), which was removed in \
          Ix 0.6.0; re-prove with Pure Protocol v7 (F9 00 / F9 02)"
      if FormalAggregate.isL3Proof wrapper.proof then
        return ← emitVerifyError ixonMode toolName targetLabel .legacyRouteRefused exitError
          s!"L3 compressed proof {addr} is a legacy BLS12-381 pairing proof; verify via \
          `ix legacy verify --backend ixvm-a --l3-verifier <bundle> --l3-verifier-digest <pin>`"
    else if let .ok rawBytes ← (readBytesInput input).toBaseIO then
      if FormalAggregate.isV7ZkEnvelopeHeader rawBytes && vcfg.hooks.pureV7Stark?.isNone then
        try
          FormalAggregate.rejectUnwiredV7ZkEnvelope s!"v7-128-zk proof {input}" rawBytes
        catch err =>
          return ← emitVerifyError ixonMode toolName targetLabel .verifierRejected exitError (toString err)
      if FormalAggregate.isRetiredV6Proof rawBytes then
        return ← emitVerifyError ixonMode toolName targetLabel .legacyRouteRefused exitError
          (FormalAggregate.retiredV6ErrorMessage s!"proof {input}")
      if StarkShrinker.isCertiWhir rawBytes &&
          !Ix.Cert.Whir.isWhirV2EnvelopePrefix rawBytes && !diagPcsOnly then
        return ← emitVerifyError ixonMode toolName targetLabel .verifierRejected exitError
          (FormalAggregate.certiWhirUnboundErrorMessage s!"proof {input}")
      if FormalAggregate.isRetiredL3Bn254Proof rawBytes then
        return ← emitVerifyError ixonMode toolName targetLabel .legacyRouteRefused exitError
          s!"proof {input} uses retired BN254 L3 wire format (IXL3BN1), which was removed in \
          Ix 0.6.0; re-prove with Pure Protocol v7 (F9 00 / F9 02)"
      if FormalAggregate.isL3Proof rawBytes then
        return ← emitVerifyError ixonMode toolName targetLabel .legacyRouteRefused exitError
          s!"L3 compressed proof {input} is a legacy BLS12-381 pairing proof; verify via \
          `ix legacy verify --backend ixvm-a --l3-verifier <bundle> --l3-verifier-digest <pin>`"
  let vctxRef ← IO.mkRef (none : Option FormalAggregate.VerifyContext)
  let getVerifyCtx : IO FormalAggregate.VerifyContext := do
    match ← vctxRef.get with
    | some c => pure c
    | none =>
      let c ← FormalAggregate.verifyContext p vcfg
      vctxRef.set (some c)
      pure c
  let shrunkRoute (wrapper : Ixon.Proof) : IO ClaimPolicy.Route := do
    let vctx ← getVerifyCtx
    let isZk :=
      if StarkShrinker.isCertiWhir wrapper.proof then StarkShrinker.isCertiWhirZk wrapper.proof
      else (StarkShrinker.aiurEnvelopeIsZk wrapper.proof).getD false
    pure (vctx.route true (zk := isZk) (devKeysOuter := p.hasFlag "dev-keys"))
  let verifyShrunk (addr : Address) (wrapper : Ixon.Proof) (stmt : String) : IO UInt32 := do
    let vctx ← getVerifyCtx
    if Ix.Cert.Whir.isWhirV2EnvelopePrefix wrapper.proof then
      match wrapper.claim with
      | .checkEnv .. | .catalog _ => pure ()
      | _ => throw (IO.userError s!"Option D2 CertiWHIR v2 proof {addr} does not bundle a CheckEnv or Catalog claim")
      let aggrProg :=
        if vctx.fixedIxvmVk then
          if vctx.compiledIxvm then FormalKeys.compiledAggrProgram else FormalKeys.ixvmAFixedAggrProgram
        else FormalKeys.aggrV7Program
      let claimsBytes :=
        PureStarkVerifier.aggrClaimsBytes vctx.allowed vctx.aggr.index (Ix.Claim.ser wrapper.claim)
      let hdr ← WhirD2.verifyBoundWhirV2WithKey vctx.aggr.key aggrProg claimsBytes
        wrapper.proof vctx.vcfg.hooks.pureV7Stark?
      IO.println (WhirD2.formatVerifiedBanner (toString addr) hdr wrapper.proof.size
        (Address.blake3 (Ix.Claim.ser wrapper.claim)))
      IO.println stmt
      let pathId := if hdr.zk then AcceptPathId.R30 else AcceptPathId.R27
      return routeExit pathId exitOk
    else if StarkShrinker.isCertiWhir wrapper.proof then
      FormalAggregate.verifyCertiWhirProofWith addr wrapper stmt vctx
        (diagnosticPcsOnly := diagPcsOnly)
    else
      FormalAggregate.verifyShrunkProofWith p addr wrapper stmt (some vctx)
  reportPairedElab .R01 (← FormalAiur.verify p verifyShrunk (shrunkRoute? := some shrunkRoute)
    (vcfg := vcfg))

def runVerifyCmdWith (hooks : BatchVerifier.Hooks) (p : Cli.Parsed) : IO UInt32 :=
  runVerifyCore p false false hooks

def runDevVerifyCmdWith (hooks : BatchVerifier.Hooks) (p : Cli.Parsed) : IO UInt32 := do
  IO.eprintln "[DEV — NOT A RELEASE VERIFIER] ix dev verify: non-release developer verifier; bypasses or unpinned keys carry no release soundness theorem."
  runVerifyCore p false true hooks

def runLegacyVerifyCmdWith (hooks : BatchVerifier.Hooks) (p : Cli.Parsed) : IO UInt32 := do
  IO.eprintln AiurCompression.legacyPairingNotice
  runVerifyCore p true false hooks

def runVerifyCmd (p : Cli.Parsed) : IO UInt32 :=
  runVerifyCmdWith {} p

def runDevVerifyCmd (p : Cli.Parsed) : IO UInt32 :=
  runDevVerifyCmdWith {} p

def runLegacyVerifyCmd (p : Cli.Parsed) : IO UInt32 :=
  runLegacyVerifyCmdWith {} p

private def verifySpecificFlags : Array Cli.Flag := #[
  ixonFlag,
  strFlag "ixvm-vk" "Pure-Lean zero-FFI verification using raw Pure Protocol v7 IxVM verifying key (layout 8; file or 64-hex store address).",
  strFlag "aggr-vk" "Pure-Lean zero-FFI verification using raw Pure Protocol v7 aggregation verifying key (layout 8; file or 64-hex store address).",
  boolFlag "qrom64" "Enforce Lean QRO model key shape, <=4096 shards, row budget, and <=2^23 trace caps on direct batches.",
  boolFlag "partition-only" "Check shard coverage and print reconstructed claim digests off circuit (requires --ixe and --ixes; no proof verified).",
  boolFlag "root-only" "With `--aggregate`: explicitly verify an aggregate root proof without binding it to a local `--ixe` environment (names no verified constant set).",
  strFlag "ixe" "Path to a serialized `.ixe` environment.",
  strFlag "ixes" "Shard partition manifest for `--ixe`.",
  strFlag "binding-proof" "Proof of the `binding` claim (`ix prove binding`) verified alongside typing proofs.",
  natFlag "shard" "0-based shard index K (with `--ixe` and `--ixes`).",
  boolFlag "aggregate" "Interpret proofs as aggregate roots (or catalog roots with `--ixc`).",
  strFlag "ixc" "With `--aggregate`: `.ixc` catalog directory whose root claim to verify.",
  natFlag "structural-above" "With `--aggregate --ixes`: structural join threshold (default 0; must match proving).",
  boolFlag "record" "With `--ixe --ixes`: record verified shard proofs into the shard-proof index.",
  strFlag "acc-binary" "Path to self-contained ELF64 || E9 24 WHIR ACC executable, detached ELF64 core, or .ixffi binary blob.",
  strFlag "acc-vk" "Pinned Option 1A inner VK program name (default hop25-tiling2-v7-a), 128-hex digest, or 64-byte/VK file for WHIR ACC verification.",
  boolFlag "acc-require-zk" "Require F9 05 ZOOK MSB ZK proof mode on WHIR ACC trailers.",
  natFlag "acc-syscall-mask" "Bounded post-seccomp allowed syscall bitmask for .ix.cert WHIR ACC (default 0x3F; refuses u64::MAX).",
  natFlag "acc-max-stack" "Bounded maximum stack ceiling in bytes for .ix.cert WHIR ACC (default 16 MiB; refuses 0 or u64::MAX).",
  strFlag "acc-source-root" "Optional 64-byte expected sourceRootB2M16 file for .ix.cert WHIR ACC.",
  strFlag "acc-claim" "Optional 64-byte expected PT_NOTE provenance claim digest file for ELF64 .ix.cert WHIR ACC.",
  natFlag "acc-profile" "Optional expected UInt32 compilerProfileTag for .ix.cert WHIR ACC.",
  natFlag "acc-abi" "Optional expected UInt32 abiTag for .ix.cert WHIR ACC."
]

private def devVerifySpecificFlags : Array Cli.Flag := #[
  boolFlag "rust-verifier" "DEV ONLY: use the Rust verifier alone (no Lean soundness theorem; incompatible with --ixvm-vk/--aggr-vk/--qrom64).",
  boolFlag "diagnostic-pcs-only" "DEV ONLY: run standalone CertiWHIR (F9 04 / F9 05) PCS proximity check only (NOT a claim validity proof in 0.6.0; exits 4).",
  strFlag "dynamic-claim" "DEV ONLY: path or 64-hex store address of raw dynamic claim bytes (DynamicLinkStatement / LinkedClaim / EvalAssumedClaim).",
  strArrayFlag "linked-entry" "DEV ONLY: path or 64-hex store address of canonical LinkedCircuitEntry preimage for Mode-3a LinkedClaim.",
  strArrayFlag "dynamic-vk" "DEV ONLY: path or 64-hex store address of raw Pure Protocol v7 external VK backing --allow-dynamic-circuit / --allow-linked-circuit.",
  boolFlag "allow-elab-claim" "DEV ONLY: accept standalone elaboration claims (`ElabClaim`, `0xE8 0x0B`; states frontend parsing/elaboration rather than kernel typing).",
  strFlag "elab-proof" "DEV ONLY: proof of the `ElabClaim` (`ix prove elab`) verified alongside a `checkEnv`/`check` proof to bind source text to the verified output root."
]

private def legacyVerifyExtraFlags : Array Cli.Flag := #[
  strFlag "l3-verifier" "Trusted BLS12-381 Aiur L3 verifier bundle JSON (`ix-l3-verifier-v1`); requires `--l3-verifier-digest`.",
  strFlag "l3-verifier-digest" "Independent BLAKE3 digest pin for `--l3-verifier`.",
  strFlag "aiur-chain" "Retired legacy KZG chain manifest.",
  strFlag "aiur-chain-digest" "Independent BLAKE3 digest pin for `--aiur-chain`.",
  strFlag "aiur-gl" "Retired legacy CompressGL compiler artifact.",
  strFlag "aiur-gl-digest" "Independent BLAKE3 digest pin for `--aiur-gl`.",
  strFlag "aiur-kzg-key" "Retired legacy CompressGL KZG verifier key.",
  strFlag "aiur-kzg-key-digest" "Independent BLAKE3 digest pin for `--aiur-kzg-key`.",
  natFlag "aiur-max-log-height" "Retired legacy CompressGL max log height (default 24).",
  natFlag "aiur-quotient-degree" "Retired legacy CompressGL quotient degree (default 2).",
  boolFlag "dev-srs" "Accept known-trapdoor development KZG/PLONK proofs (not production-secure; exits 4)."
]

end Ix.Cli.VerifyCmd

open Ix.Cli.VerifyCmd Ix.Cli.Options in
def verifyCmdWith (hooks : Ix.Cli.BatchVerifier.Hooks) : Cli.Cmd :=
  let handler := runVerifyCmdWith hooks
  withFlags `[Cli|
    verify VIA handler;
    "Verify formal Pure Protocol v7 STARK and bound Option D2 CertiWHIR v2 proof(s) against their bundled claims under fail-closed ClaimPolicy and pure-Lean verification (direct IXV7VM0/IXV7LF0/F9 00/F9 02, aggregate IXV7AG0/F9 00/F9 02, bound Option D2 CertiWHIR v2 F9 04/F9 05, catalog --aggregate --ixc, or --partition-only; legacy Protocol v6 and standalone v1 CertiWHIR PCS stubs rejected fail-closed). Bypass, prover-chosen-key, and PCS-only diagnostic flags live under `ix dev verify`."

    ARGS:
      ...proofs : String; "64-hex store addresses (or files) of proofs to verify. Omit only with --partition-only --ixe --ixes."
  ] (verifySpecificFlags ++ ixvmBackendFlags ++ frontendArtifactFlags ++ aggrBackendFlags ++ verifierArtifactFlags ++
     claimPolicyBaseFlags ++ claimPolicyVerifyExtraFlags)

open Ix.Cli.VerifyCmd Ix.Cli.Options in
def verifyCmd : Cli.Cmd := verifyCmdWith {}

open Ix.Cli.VerifyCmd Ix.Cli.Options in
def devVerifyCmdWith (hooks : Ix.Cli.BatchVerifier.Hooks) : Cli.Cmd :=
  let handler := runDevVerifyCmdWith hooks
  withFlags `[Cli|
    verify VIA handler;
    "DEV ONLY (NOT A RELEASE VERIFIER): verify STARK proofs with developer bypass flags (--rust-verifier, --dev-keys, --allow-uncertified-ixvm) or prover-chosen/custom keys (--dynamic-claim, --outer-vk/--outer-meta)."

    ARGS:
      ...proofs : String; "64-hex store addresses (or files) of proofs to verify. Omit only with --partition-only --ixe --ixes."
  ] (verifySpecificFlags ++ devVerifySpecificFlags ++ ixvmBackendFlags ++ ixvmDevFlags ++
     frontendArtifactFlags ++ aggrBackendFlags ++ verifierArtifactFlags ++
     outerVerifyFlags ++ claimPolicyBaseFlags ++ claimPolicyVerifyExtraFlags ++ claimPolicyDevDynamicFlags)

open Ix.Cli.VerifyCmd Ix.Cli.Options in
def devVerifyCmd : Cli.Cmd := devVerifyCmdWith {}

open Ix.Cli.VerifyCmd Ix.Cli.Options in
def legacyVerifyCmdWith (hooks : Ix.Cli.BatchVerifier.Hooks) : Cli.Cmd :=
  let handler := runLegacyVerifyCmdWith hooks
  withFlags `[Cli|
    verify VIA handler;
    "Verify legacy BLS12-381 pairing proofs (--l3-verifier, --aiur-gl, --aiur-chain; BN254/EP3 removed in Ix 0.6.0; not supported in production — see docs/legacy-pairing.md)."

    ARGS:
      ...proofs : String; "64-hex store addresses or proof-wrapper file paths to verify."
  ] (legacyVerifyExtraFlags ++ verifySpecificFlags ++ ixvmBackendFlags ++ frontendArtifactFlags ++ aggrBackendFlags ++
     verifierArtifactFlags ++ claimPolicyBaseFlags ++ claimPolicyVerifyExtraFlags)

open Ix.Cli.VerifyCmd Ix.Cli.Options in
def legacyVerifyCmd : Cli.Cmd := legacyVerifyCmdWith {}

end
