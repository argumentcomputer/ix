module

public import Ix.Cert.MultiStark.StarkKey
public import Ix.Cert.V7.Envelope
public import Ix.Cert.V7.WhirEnvelope
public import Ix.Cert.Whir.EnvelopeV2
public import Ix.Cert.V7.KeyValidate
public import Ix.MultiStark.Wire
public import Ix.Aiur.Protocol
public import Ix.Aggr.Protocol
public import Ix.Claim
public import Ix.IxVM.ClaimHarness

/-! # Pure-Lean Protocol `v6` & `v7` STARK Verifier Bridge (`Ix.Cli.PureStarkVerifier`)

The pure-Lean production path of `ix verify`, selected by `--ixvm-vk` / `--aggr-vk`
(`Ix.Cli.BatchVerifier.checkProduction`): zero-FFI verification built on
`Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned` (Protocol `v6`) and
`MultiStark.V7.PureVerifierV7` (Protocol `v7` `F9 00` and hiding `v7-zk` `F9 02`).

1. **Inner binary `v6` (`IXAIUR2` / `IXAGGR2`, also `--dynamic-claim`, `--aggregate --ixc`):**
   verifying-key validation (`Ix.Cert.MultiStark.StarkKey.validateV6`), then
   `Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedProduction` (`stage_1_pinning = 1`).
   `ix verify` accepts on this path only when the Lean verifier of the default path accepts too.
2. **Transparent Endpoint 1, pinned outer form** (`verifyEp1AiurV3`,
   `Ix.Cert.MultiStark.Ep1PureVerifier.verifyAiurV3Envelope`): an `IXSTARK6\0` v3 envelope whose
   outer proof is a stage-1 pinned batch. The shipped shrinker writes the unpinned one-shard form
   instead, which `ix verify` checks with the Rust verifier and CertiFRI's strict compact
   verifiers (`OuterCompact.outerAcceptsStrict`); no `ix verify` path calls this function (see
   `Ep1PureVerifier`). The Plonkish and standalone v1 forms were removed with those shrinkers.
   Hiding `--mode stark-zk` (`v6-zk`) is not read here.
3. **Protocol `v7` (`F9 00`) & `v7-zk` (`F9 02`) pure-Lean bridge** (`V7Backend`,
   `verifyProtocolV7Envelope`, `verifyProtocolV7ZkEnvelope`): fail-closed 141-byte `Ix.Cert.V7.V7Header`
   validation paired with a zero-FFI `Cryptix.CertiFRI` `v7`/`v7-zk` verification backend.
-/

public section

namespace Ix.Cli.PureStarkVerifier

/-- Verified transparent Endpoint 1 (`--mode stark`) header summary returned by pure-Lean
`Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned` verification. -/
structure Ep1VerifiedSummary where
  logBlowup : Nat
  capHeight : Nat
  logFinalPolyLen : Nat
  maxLogArity : Nat
  numQueries : Nat
  commitPowBits : Nat
  queryPowBits : Nat
  activeCircuits : Nat
  shrinkerVkDigest : ByteArray
  innerVkDigest : ByteArray
  claimDigest : ByteArray
  proofBytes : Nat
  deriving BEq

/-- Executable pure-Lean Protocol `v6` Multi-STARK & transparent Endpoint 1 verifier backend
(`Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned`, constructed by `Ix.Cli.PureStarkVerifierKernel`
and threaded via `Ix.Cli.IxProdBundle`; zero mutable `IO.Ref` state). -/
structure Backend where
  verifyBatchBytes : ByteArray → ByteArray → ByteArray → Bool
  verifyEp1AiurV3 :
    ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray →
    Nat → Nat → Nat → Except String Ep1VerifiedSummary

/-- Explicit fail-closed CLI admission policy for `.ix.cert` (`E9 24`) & `.ixffi` (`E9 25`)
WHIR ACC verification. Defaults pin `hop25-tiling2-v7-a-vk64`, `seccompEnabled = true`,
unique `PT_NOTE`, certified ConIx syscall mask `0x3F`, and `16 MiB` stack ceiling. -/
structure AccCliPolicy where
  requireZk                : Bool := false
  requireSeccomp           : Bool := true
  requireUniquePtNote      : Bool := true
  allowedSyscallMask       : UInt64 := 0x0000_0000_0000_003F
  maxStackBytes            : UInt64 := 16777216
  expectedPinnedVk         : ByteArray :=
    Ix.Cert.Whir.PinnedAggrV7Program.hop25Tiling2V7A.vkDigest64.toBytes
  expectedSourceRoot?      : Option ByteArray := none
  expectedNoteRoot?        : Option ByteArray := none
  expectedCompilerProfile? : Option UInt32 := none
  expectedAbiTag?          : Option UInt32 := none
  expectedFfiExport?       : Option ByteArray := none
  expectedAbiSignature?    : Option ByteArray := none
  expectedSandboxManifest? : Option ByteArray := none

/-- Executable pure-Lean Protocol `v7` (`F9 00`), `v7-zk` (`F9 02`), and `CertiWHIR`
(`F9 04` / `F9 05`) verifier backend (implemented by `Ix.Cert.MultiStark.V7PureVerifier` on
`Cryptix.CertiFRI` + `Cryptix.CertiWHIR`; zero mutable state, zero FFI). In Ix 0.6.0,
`verifyWhirEnvelope` fails closed unconditionally while `verifyWhirPcsDiagnostic` performs
non-release PCS-only proximity checks. -/
structure V7Backend where
  verifyV7Bytes : ByteArray → ByteArray → ByteArray → Bool
  verifyV7ZkBytes : ByteArray → ByteArray → ByteArray → Bool
  verifyV7Envelope : Bool → ByteArray → ByteArray → ByteArray → Except String Unit
  verifyWhirEnvelope : ByteArray → ByteArray → ByteArray → Except String Ix.Cert.V7.WhirEnvelopeHeader
  verifyWhirPcsDiagnostic : ByteArray → ByteArray → ByteArray → Except String Ix.Cert.V7.WhirEnvelopeHeader :=
    verifyWhirEnvelope
  verifyWhirV2Envelope : ByteArray → ByteArray → ByteArray → Except String Ix.Cert.Whir.WhirEnvelopeHeaderV2 :=
    fun _ _ _ => .error "pure-Lean Option D2 CertiWHIR v2 verifier backend is not configured"
  vkAuthDigest64OfKeyBytes : ByteArray → Except String ByteArray :=
    fun _ => .error "pure-Lean Option 1A v7VkAuthDigest64OfKeyBytes backend is not configured"
  hop25NarrowClaimsBytes : UInt64 → ByteArray → Except String ByteArray :=
    fun _ _ => .error "pure-Lean Hop 2.5 hop25NarrowClaimsBytes backend is not configured"
  verifyIxCertAccElfBytes : ByteArray → AccCliPolicy → Except String Ix.Cert.Whir.WhirEnvelopeHeaderV2 :=
    fun _ _ => .error "pure-Lean WHIR ACC ELF64 .ix.cert (E9 24) verifier backend is not configured"
  verifyIxCertAccBytes : ByteArray → ByteArray → AccCliPolicy → Except String Ix.Cert.Whir.WhirEnvelopeHeaderV2 :=
    fun _ _ _ => .error "pure-Lean WHIR ACC .ix.cert (E9 24) verifier backend is not configured"
  verifyIxFfiAccBytes : ByteArray → ByteArray → AccCliPolicy → Except String Ix.Cert.Whir.WhirEnvelopeHeaderV2 :=
    fun _ _ _ => .error "pure-Lean WHIR ACC .ixffi (E9 25) verifier backend is not configured"

/-- True iff `bytes` begins with an ELF64 little-endian magic header (`0x7F 'E' 'L' 'F'`, class=2, data=1). -/
def isElf64Header (bytes : ByteArray) : Bool :=
  bytes.size ≥ 64 &&
  bytes.get! 0 == 0x7F && bytes.get! 1 == 0x45 &&
  bytes.get! 2 == 0x4C && bytes.get! 3 == 0x46 &&
  bytes.get! 4 == 2 && bytes.get! 5 == 1

/-- True iff `bytes` begins with the 4-byte `.ix.cert` WHIR ACC header `[0xE9, 0x24, 0x00, 0x06]`. -/
def isIxCertWhirAccHeader (bytes : ByteArray) : Bool :=
  bytes.size ≥ 4 &&
  bytes.get! 0 == 0xE9 && bytes.get! 1 == 0x24 &&
  bytes.get! 2 == 0x00 && bytes.get! 3 == 0x06

/-- True iff `bytes` begins with the 4-byte `.ixffi` WHIR ACC header `[0xE9, 0x25, 0x00, 0x06]`. -/
def isIxFfiWhirAccHeader (bytes : ByteArray) : Bool :=
  bytes.size ≥ 4 &&
  bytes.get! 0 == 0xE9 && bytes.get! 1 == 0x25 &&
  bytes.get! 2 == 0x00 && bytes.get! 3 == 0x06

/-- 8-byte prefix carried by direct IxVM (`IXAIUR2\0`) proofs. -/
def ixvmMagic : ByteArray := "IXAIUR2\x00".toUTF8

/-- Strip the mandatory `IXAIUR2\0` envelope prefix from an IxVM proof payload. -/
def stripIxvmMagic (proof : ByteArray) : Except String ByteArray :=
  if proof.size >= ixvmMagic.size && proof.extract 0 ixvmMagic.size == ixvmMagic then
    .ok (proof.extract ixvmMagic.size proof.size)
  else
    .error "not a formal Aiur proof"

/-- Canonical serialized batch claims (`Vec<Vec<Val>>`) for a direct `IxVM::verify_claim`
proof of `claim` under entry function index `ixvmEntry`. -/
def ixvmClaimsBytes (ixvmEntry : Nat) (claim : Ix.Claim) : ByteArray :=
  let digest := Address.blake3 (Ix.Claim.ser claim)
  let claimVec := Aiur.buildClaim ixvmEntry (IxVM.ClaimHarness.packedDigestKey digest) #[]
  MultiStark.serializeClaims #[claimVec]

/-- Canonical serialized batch claims (`Vec<Vec<Val>>`) for a `MultiStark::ix_aggr`
proof of raw output statement bytes `outClaimBytes` under `allowed` and `aggrEntry`. -/
def aggrClaimsBytes (allowed : ByteArray) (aggrEntry : Nat) (outClaimBytes : ByteArray) :
    ByteArray :=
  let claimVec := Aiur.buildClaim aggrEntry (Aggr.pubInput allowed outClaimBytes) #[]
  MultiStark.serializeClaims #[claimVec]

/-- Pure-Lean Protocol `v6` STARK batch verification: validates `vkBytes` with
`Ix.Cert.MultiStark.StarkKey.validateV6` and verifies `(vkBytes, claimsBytes, rawProofBytes)`
via the supplied `backend?` (failing closed when `none`). -/
def verifyProtocolV6 (vkBytes claimsBytes rawProofBytes : ByteArray)
    (backend? : Option Backend := none) : IO Unit := do
  if let .error err := Ix.Cert.MultiStark.StarkKey.validateV6 vkBytes then
    throw (IO.userError s!"Protocol v6 verifying key validation failed: {err}")
  let some backend := backend?
    | throw (IO.userError "pure-Lean Protocol v6 STARK verifier backend is not provided \
        (thread Ix.Cli.PureStarkVerifierKernel.backend)")
  unless backend.verifyBatchBytes vkBytes claimsBytes rawProofBytes do
    throw (IO.userError "Protocol v6 STARK batch proof verification failed")

/-- Pure-Lean Protocol `v7` (`F9 00`) envelope verification: validates the 141-byte
`Ix.Cert.V7.V7Header` (`CDHZ25` floor, transparent `F9 00`, `saltBytes = 0`), binds
`hdr.shrinkerVkDigest64`, `hdr.claimDigest64`, and `hdr.params` strictly to `(vkBytes, claimsBytes)`,
and verifies the STARK batch body via `backend?` (failing closed when `none`). -/
def verifyProtocolV7Envelope (vkBytes claimsBytes envelope : ByteArray)
    (backend? : Option V7Backend := none) : IO Ix.Cert.V7.V7Header := do
  let hdr ← IO.ofExcept <|
    (Ix.Cert.V7.V7Header.decode envelope).mapError fun e =>
      s!"Protocol v7 envelope header validation failed: {reprStr e}"
  if hdr.zk then
    throw (IO.userError "Protocol v7 verifier expected transparent F9 00 envelope, got F9 02")
  if hdr.params.maxLogArity == 1 then
    throw (IO.userError "legacy non-contractive binary folding (mla=1) was retired in Ix 0.6.0; \
      Pure Protocol v7 requires mla=4, lfp=8 (or mla=3, lfp=8)")
  let some backend := backend?
    | throw (IO.userError "pure-Lean Protocol v7 STARK verifier backend is not provided")
  IO.ofExcept (backend.verifyV7Envelope false vkBytes claimsBytes envelope)
  return hdr

/-- Pure-Lean Protocol `v7-zk` (`F9 02`) envelope verification: validates the 141-byte
`Ix.Cert.V7.V7Header` (`CDHZ25` floor, hiding `F9 02`, `fixedOuterShape = true`, `saltBytes = 64`),
binds `hdr.shrinkerVkDigest64`, `hdr.claimDigest64`, and `hdr.params` strictly to
`(vkBytes, claimsBytes)`, and verifies the STARK batch body via `backend?` (failing closed when
`none`). -/
def verifyProtocolV7ZkEnvelope (vkBytes claimsBytes envelope : ByteArray)
    (backend? : Option V7Backend := none) : IO Ix.Cert.V7.V7Header := do
  let hdr ← IO.ofExcept <|
    (Ix.Cert.V7.V7Header.decode envelope).mapError fun e =>
      s!"Protocol v7-zk envelope header validation failed: {reprStr e}"
  if !hdr.zk then
    throw (IO.userError "Protocol v7-zk verifier expected hiding F9 02 envelope, got F9 00")
  if hdr.params.maxLogArity == 1 then
    throw (IO.userError "legacy non-contractive binary folding (mla=1) was retired in Ix 0.6.0; \
      Pure Protocol v7 requires mla=4, lfp=8 (or mla=3, lfp=8)")
  let some backend := backend?
    | throw (IO.userError "pure-Lean Protocol v7-zk STARK verifier backend is not provided")
  IO.ofExcept (backend.verifyV7Envelope true vkBytes claimsBytes envelope)
  return hdr

/-- Pure-Lean verification of a raw (post-`IXV7VM0\0` / post-`IXV7AG0\0`) transparent
Protocol `v7` `V7BatchProof` against dense layout-8 `vkBytes` and serialized `claimsBytes`. -/
def verifyProtocolV7Raw (vkBytes claimsBytes rawProofBytes : ByteArray)
    (backend? : Option V7Backend := none) : IO Unit := do
  IO.ofExcept (Ix.Cert.V7.KeyValidate.validateV7KeyHeader vkBytes (allowZk := false))
  let some backend := backend?
    | throw (IO.userError "pure-Lean Protocol v7 STARK verifier backend is not provided")
  unless backend.verifyV7Bytes vkBytes claimsBytes rawProofBytes do
    throw (IO.userError "Protocol v7 raw STARK batch proof verification failed")

/-- Production claim-validity verifier bridge for `CertiWHIR` (`F9 04` / `F9 05`) envelopes:
**FAILS CLOSED unconditionally in Ix 0.6.0** because `F9 04` / `F9 05` is a standalone PCS
proximity envelope without Hop-4 `aggregation-v7` STARK-verifier AIR/GKR circuit binding
(planned for Ix 0.7 Gauss). -/
def verifyCertiWhirEnvelope (_expectedInnerVkDigest64 _claimsBytes _envelope : ByteArray)
    (_backend? : Option V7Backend := none) : IO Ix.Cert.V7.WhirEnvelopeHeader :=
  throw (IO.userError "CertiWHIR (F9 04 / F9 05) is a standalone PCS proximity envelope without \
    Hop-4 aggregation-v7 STARK-verifier AIR/GKR circuit binding in Ix 0.6.0 (planned for 0.7 Gauss) \
    and is rejected fail-closed as a claim validity proof; verify a fully-bound Pure Protocol v7 \
    STARK proof (F9 00 / F9 02 / IXV7VM0 / IXV7LF0 / IXV7AG0), or use `ix dev verify \
    --diagnostic-pcs-only` / `ix-prover whir-check` for PCS-only diagnostics")

/-- **DIAGNOSTIC PCS-ONLY (NOT A CLAIM VALIDITY VERIFIER IN 0.6.0):** Pure-Lean zero-FFI
PCS proximity check of a `< 500 KiB` `CertiWHIR` (`F9 04` / `F9 05`) envelope against
`expectedInnerVkDigest64` and `claimsBytes`. NEVER invoke on release `ix verify`. -/
def verifyCertiWhirPcsDiagnostic (expectedInnerVkDigest64 claimsBytes envelope : ByteArray)
    (backend? : Option V7Backend := none) : IO Ix.Cert.V7.WhirEnvelopeHeader := do
  let some backend := backend?
    | throw (IO.userError "pure-Lean CertiWHIR PCS diagnostic backend is not provided")
  IO.ofExcept (backend.verifyWhirPcsDiagnostic expectedInnerVkDigest64 claimsBytes envelope)

/-- Pure-Lean zero-FFI Option D2 (`WHIR-in-WHIR`, `< 512,000 B`) bound `WhirEnvelopeHeaderV2`
(`F9 04` / `F9 05`, `envelopeVersion = 2`) verifier bridge routing through
`backend.verifyWhirV2Envelope` (backed by `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`).
Fails closed when `backend?` is absent, on any `v1` stub, oversized (`>= 512,000 B`), unpinned VK,
claim mismatch, malformed inner framing, or pending W3 `Hop4Air` backend. -/
def verifyCertiWhirV2Envelope (expectedInnerVkDigest64 claimsBytes envelope : ByteArray)
    (backend? : Option V7Backend := none) : IO Ix.Cert.Whir.WhirEnvelopeHeaderV2 := do
  let some backend := backend?
    | throw (IO.userError "pure-Lean Option D2 CertiWHIR v2 verifier backend is not provided")
  IO.ofExcept (backend.verifyWhirV2Envelope expectedInnerVkDigest64 claimsBytes envelope)

/-- Verify a direct `IXAIUR2` IxVM `Ixon.Proof` wrapper purely in Lean. -/
def verifyIxvmProof (vkBytes : ByteArray) (ixvmEntry : Nat) (wrapper : Ixon.Proof)
    (backend? : Option Backend := none) : IO Unit := do
  let raw ← IO.ofExcept (stripIxvmMagic wrapper.proof)
  let claimsBytes := ixvmClaimsBytes ixvmEntry wrapper.claim
  verifyProtocolV6 vkBytes claimsBytes raw backend?

/-- Verify a raw (unprefixed) `MultiStark::ix_aggr` Protocol `v6` batch proof against
`outClaimBytes` purely in Lean. -/
def verifyAggrRawProof (vkBytes allowed : ByteArray) (aggrEntry : Nat)
    (outClaimBytes rawProofBytes : ByteArray) (backend? : Option Backend := none) : IO Unit := do
  let claimsBytes := aggrClaimsBytes allowed aggrEntry outClaimBytes
  verifyProtocolV6 vkBytes claimsBytes rawProofBytes backend?

private def hexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef"
  let hi := (b.toNat >>> 4) % 16
  let lo := b.toNat % 16
  String.ofList [digits.toList[hi]!, digits.toList[lo]!]

private def bytesToHex (bs : ByteArray) : String :=
  Id.run do
    let mut s := ""
    for i in [0:bs.size] do
      s := s ++ hexByte (bs.get! i)
    return s

private def requireBackend (backend? : Option Backend) : IO Backend := do
  let some backend := backend?
    | throw (IO.userError "pure-Lean Protocol v6 STARK verifier backend is not provided \
        (thread Ix.Cli.PureStarkVerifierKernel.backend)")
  return backend

private def formatMs (elapsedNs : Nat) : String :=
  let hundredths := elapsedNs / 10000
  let whole := hundredths / 100
  let frac := hundredths % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{whole}.{fracStr}"

/-- Pure-Lean verification of a transparent `--mode stark` Aiur `IXSTARK6\0` v3 envelope
directly via `Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned` (zero Rust STARK verification).
Returns the formatted honest trust & verifier metadata banner. -/
def verifyEp1AiurV3
    (outerVkBytes expectedClaimsBytes envelope : ByteArray)
    (expectedShrinkerVkDigest expectedInnerVkDigest expectedClaimDigest : ByteArray)
    (expectedHops expectedLowering expectedKeyPolicy : Nat)
    (pinVerified : Bool) (totalCircuits : Nat)
    (backend? : Option Backend := none) : IO String := do
  if let .error err := Ix.Cert.MultiStark.StarkKey.validateV6PinnedEp1 outerVkBytes then
    throw (IO.userError s!"Endpoint 1 Protocol v6 outer verifying key validation failed: {err}")
  let backend ← requireBackend backend?
  let t0 ← IO.monoNanosNow
  let summary ← IO.ofExcept <|
    backend.verifyEp1AiurV3 outerVkBytes expectedClaimsBytes envelope
      expectedShrinkerVkDigest expectedInnerVkDigest expectedClaimDigest
      expectedHops expectedLowering expectedKeyPolicy
  let dtNs := (← IO.monoNanosNow) - t0
  let loweringName := match expectedLowering with
    | 1 => "lean-wide-v1"
    | 2 => "compiled-trace-v1"
    | _ => s!"lowering-{expectedLowering}"
  let keyLabel :=
    if expectedKeyPolicy == 0 && pinVerified then "Pinned VK : "
    else if expectedKeyPolicy == 0 then "Unchecked : UNVERIFIED pin (--dev-keys / no pin checked) "
    else "Dev VK    : UNPINNED development key (--dev-keys) "
  return s!"Endpoint 1 Native Fp^3 Aiur STARK Shrinker (--mode stark / Protocol v6, {expectedHops}-hop, {loweringName}, compact-v1)\n\
    \x20 Verifier  : Pure-Lean Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned (zero Rust STARK FFI, stage_1_pinning=1)\n\
    \x20 Circuits  : Lean-compiled Aiur ({summary.activeCircuits}/{totalCircuits} circuits active)\n\
    \x20 Field/PCS : Fp^3 = Fp[X]/(X^3 - X - 1) | BLAKE3 derive_key | FriBatching::Tensor\n\
    \x20 FRI params: lb={summary.logBlowup}, q={summary.numQueries}, mla={summary.maxLogArity}, lfp={summary.logFinalPolyLen}, cap={summary.capHeight}, cpow={summary.commitPowBits}, qpow={summary.queryPowBits}\n\
    \x20 Trust     : Transparent (zero trusted setup) | 32-byte BLAKE3 (~85b quantum collision resistance); no bit level stated: the pinned Endpoint 1 theorems of CertiFRI assume hypotheses this profile does not meet\n\
    \x20 Privacy   : NON-ZK (transparent witness — no hiding PCS or leaf salting)\n\
    \x20 {keyLabel}{bytesToHex summary.shrinkerVkDigest}\n\
    \x20 Inner VK  : {bytesToHex summary.innerVkDigest}\n\
    \x20 Claim     : {bytesToHex summary.claimDigest}\n\
    \x20 Proof     : {envelope.size} bytes ({summary.proofBytes} B payload) | verified in {formatMs dtNs} ms"

end Ix.Cli.PureStarkVerifier
end
