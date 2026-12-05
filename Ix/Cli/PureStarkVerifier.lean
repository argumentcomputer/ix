module

public import Ix.Cert.MultiStark.StarkKey
public import Ix.MultiStark.Wire
public import Ix.Aiur.Protocol
public import Ix.Aggr.Protocol
public import Ix.Claim
public import Ix.IxVM.ClaimHarness

/-! # Pure-Lean Protocol `v6` STARK Verifier Bridge (`Ix.Cli.PureStarkVerifier`)

Routes all transparent Protocol `v6` Multi-STARK batch proof verification (`IXAIUR2`, `IXAGGR2`,
`--dynamic-claim`, `--aggregate`, `--aggregate --ixc`, AND transparent Endpoint 1 `--stark-128`
`IXSTARK6` v1/v2/v3 envelopes) through 100% pure-Lean, zero-FFI verification built directly on
`CertiFri.Stark.Profile.verifyBytesPinned`:

1. **Inner binary `v6` (`IXAIUR2` / `IXAGGR2`):**
   - Verifying-key validation (`Ix.Cert.MultiStark.StarkKey.validateV6`) +
     `Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedProduction` (`stage_1_pinning = 1`).
2. **Transparent Endpoint 1 (`--stark-128`, `IXSTARK6` v1 / v2 Plonkish / v3 Plonkish / v3 Aiur):**
   - `Ix.Cert.MultiStark.Ep1PureVerifier.verify{Plonkish,AiurV3,AiurV1}Envelope`: parses & validates
     the `IXSTARK6\0` header, decodes `compact-v1` pinned payloads into canonical
     `CertiFri.P3.Wire.PinnedBatch` bytes, and invokes `CertiFri.Stark.Profile.verifyBytesPinned`
     directly with zero Rust FFI for STARK proof verification.
   - Hiding `--stark-128-zk` (`v6-zk`, `mode_tag = 2`) is out of Release 0.5 formal scope and
     remains honestly routed to the Rust ZK verifier.
-/

public section

namespace Ix.Cli.PureStarkVerifier

/-- Verified transparent Endpoint 1 (`--stark-128`) header summary returned by pure-Lean
`CertiFri.Stark.Profile.verifyBytesPinned` verification. -/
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
(`CertiFri.Stark.Profile.verifyBytesPinned`, installed by `Ix.Cli.PureStarkVerifierKernel`). -/
structure Backend where
  verifyBatchBytes : ByteArray → ByteArray → ByteArray → Bool
  verifyEp1Plonkish :
    ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray →
    Bool → Bool → Nat → Except String Ep1VerifiedSummary
  verifyEp1AiurV3 :
    ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray →
    Nat → Nat → Nat → Except String Ep1VerifiedSummary
  verifyEp1AiurV1 :
    ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray →
    Except String Ep1VerifiedSummary

/-- Installed pure-Lean batch verifier backend (`none` fails closed until
`Ix.Cli.PureStarkVerifierKernel.install` runs). -/
initialize backendRef : IO.Ref (Option Backend) ← IO.mkRef none

/-- Install the pure-Lean Protocol `v6` batch verifier backend. -/
def install (b : Backend) : IO Unit := backendRef.set (some b)

/-- Whether a pure-Lean Protocol `v6` batch verifier backend is installed. -/
def isInstalled : IO Bool := return (← backendRef.get).isSome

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
via the installed `Ix.Cert.MultiStark.verifyBatchBytesTensorCapped` backend. -/
def verifyProtocolV6 (vkBytes claimsBytes rawProofBytes : ByteArray) : IO Unit := do
  if let .error err := Ix.Cert.MultiStark.StarkKey.validateV6 vkBytes then
    throw (IO.userError s!"Protocol v6 verifying key validation failed: {err}")
  let some backend ← backendRef.get
    | throw (IO.userError "pure-Lean Protocol v6 STARK verifier backend is not installed \
        (import Ix.Cli.PureStarkVerifierKernel)")
  unless backend.verifyBatchBytes vkBytes claimsBytes rawProofBytes do
    throw (IO.userError "Protocol v6 STARK batch proof verification failed")

/-- Verify a direct `IXAIUR2` IxVM `Ixon.Proof` wrapper purely in Lean. -/
def verifyIxvmProof (vkBytes : ByteArray) (ixvmEntry : Nat) (wrapper : Ixon.Proof) : IO Unit := do
  let raw ← IO.ofExcept (stripIxvmMagic wrapper.proof)
  let claimsBytes := ixvmClaimsBytes ixvmEntry wrapper.claim
  verifyProtocolV6 vkBytes claimsBytes raw

/-- Verify a raw (unprefixed) `MultiStark::ix_aggr` Protocol `v6` batch proof against
`outClaimBytes` purely in Lean. -/
def verifyAggrRawProof (vkBytes allowed : ByteArray) (aggrEntry : Nat)
    (outClaimBytes rawProofBytes : ByteArray) : IO Unit := do
  let claimsBytes := aggrClaimsBytes allowed aggrEntry outClaimBytes
  verifyProtocolV6 vkBytes claimsBytes rawProofBytes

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

private def requireBackend : IO Backend := do
  let some backend ← backendRef.get
    | throw (IO.userError "pure-Lean Protocol v6 STARK verifier backend is not installed \
        (import Ix.Cli.PureStarkVerifierKernel)")
  return backend

private def formatMs (elapsedNs : Nat) : String :=
  let hundredths := elapsedNs / 10000
  let whole := hundredths / 100
  let frac := hundredths % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{whole}.{fracStr}"

/-- Pure-Lean verification of a transparent `--stark-128` Plonkish `IXSTARK6\0` v2/v3 envelope
directly via `CertiFri.Stark.Profile.verifyBytesPinned` (zero Rust STARK verification).
Returns the formatted honest trust & verifier metadata banner. -/
def verifyEp1Plonkish
    (outerVkBytes expectedClaimsBytes envelope : ByteArray)
    (expectedShrinkerVkDigest expectedInnerVkDigest expectedClaimDigest : ByteArray)
    (expectedBlake3Air expectedCompactEncoding : Bool)
    (expectedHops outerCircuits : Nat) : IO String := do
  let backend ← requireBackend
  let t0 ← IO.monoNanosNow
  let summary ← IO.ofExcept <|
    backend.verifyEp1Plonkish outerVkBytes expectedClaimsBytes envelope
      expectedShrinkerVkDigest expectedInnerVkDigest expectedClaimDigest
      expectedBlake3Air expectedCompactEncoding expectedHops
  let dtNs := (← IO.monoNanosNow) - t0
  let codec := if expectedCompactEncoding then "compact-v1" else "bincode"
  let hashKind := if expectedBlake3Air then "blake3-air" else "b3-all"
  return s!"Endpoint 1 Compact Plonkish Native Fp^3 STARK Shrinker (--stark-128 / Protocol v6)\n\
    \x20 Verifier  : Pure-Lean CertiFri.Stark.Profile.verifyBytesPinned (zero Rust STARK FFI, stage_1_pinning=1)\n\
    \x20 Field/PCS : Fp^3 = Fp[X]/(X^3 - X - 1) | BLAKE3 derive_key | FriBatching::Tensor | {outerCircuits} outer circuit(s)\n\
    \x20 FRI params: lb={summary.logBlowup}, q={summary.numQueries}, mla={summary.maxLogArity}, lfp={summary.logFinalPolyLen}, cap={summary.capHeight}, cpow={summary.commitPowBits}, qpow={summary.queryPowBits}\n\
    \x20 Trust     : Transparent (zero trusted setup) | 32-byte BLAKE3: >=127.71b classical ROM, >=64b QROM (~85b collision)\n\
    \x20 Privacy   : NON-ZK (transparent witness — no hiding PCS or leaf salting)\n\
    \x20 Outer VK  : {bytesToHex summary.shrinkerVkDigest} (derived by the verifier)\n\
    \x20 Inner VK  : {bytesToHex summary.innerVkDigest}\n\
    \x20 Claim     : {bytesToHex summary.claimDigest}\n\
    \x20 Proof     : {envelope.size} bytes ({summary.proofBytes} B payload, codec={codec}, hash={hashKind}, hops={expectedHops}) | verified in {formatMs dtNs} ms"

/-- Pure-Lean verification of a transparent `--stark-128` Aiur `IXSTARK6\0` v3 envelope
directly via `CertiFri.Stark.Profile.verifyBytesPinned` (zero Rust STARK verification).
Returns the formatted honest trust & verifier metadata banner. -/
def verifyEp1AiurV3
    (outerVkBytes expectedClaimsBytes envelope : ByteArray)
    (expectedShrinkerVkDigest expectedInnerVkDigest expectedClaimDigest : ByteArray)
    (expectedHops expectedLowering expectedKeyPolicy : Nat)
    (pinVerified : Bool) (totalCircuits : Nat) : IO String := do
  let backend ← requireBackend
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
  return s!"Endpoint 1 Native Fp^3 Aiur STARK Shrinker (--stark-128 / Protocol v6, {expectedHops}-hop, {loweringName}, compact-v1)\n\
    \x20 Verifier  : Pure-Lean CertiFri.Stark.Profile.verifyBytesPinned (zero Rust STARK FFI, stage_1_pinning=1)\n\
    \x20 Circuits  : Lean-compiled Aiur ({summary.activeCircuits}/{totalCircuits} circuits active)\n\
    \x20 Field/PCS : Fp^3 = Fp[X]/(X^3 - X - 1) | BLAKE3 derive_key | FriBatching::Tensor\n\
    \x20 FRI params: lb={summary.logBlowup}, q={summary.numQueries}, mla={summary.maxLogArity}, lfp={summary.logFinalPolyLen}, cap={summary.capHeight}, cpow={summary.commitPowBits}, qpow={summary.queryPowBits}\n\
    \x20 Trust     : Transparent (zero trusted setup) | 32-byte BLAKE3: >=127.71b classical ROM, >=64b QROM (~85b collision)\n\
    \x20 Privacy   : NON-ZK (transparent witness — no hiding PCS or leaf salting)\n\
    \x20 {keyLabel}{bytesToHex summary.shrinkerVkDigest}\n\
    \x20 Inner VK  : {bytesToHex summary.innerVkDigest}\n\
    \x20 Claim     : {bytesToHex summary.claimDigest}\n\
    \x20 Proof     : {envelope.size} bytes ({summary.proofBytes} B payload) | verified in {formatMs dtNs} ms"

/-- Pure-Lean verification of a transparent `--stark-128` standalone Aiur `IXSTARK6\0` v1 envelope
directly via `CertiFri.Stark.Profile.verifyBytesPinned` (zero Rust STARK verification).
Returns the formatted honest trust & verifier metadata banner. -/
def verifyEp1AiurV1
    (outerVkBytes expectedClaimsBytes envelope : ByteArray)
    (expectedShrinkerVkDigest expectedInnerVkDigest expectedClaimDigest : ByteArray) : IO String := do
  let backend ← requireBackend
  let t0 ← IO.monoNanosNow
  let summary ← IO.ofExcept <|
    backend.verifyEp1AiurV1 outerVkBytes expectedClaimsBytes envelope
      expectedShrinkerVkDigest expectedInnerVkDigest expectedClaimDigest
  let dtNs := (← IO.monoNanosNow) - t0
  return s!"Endpoint 1 Native Fp^3 STARK Shrinker (--stark-128 / Protocol v6, v1)\n\
    \x20 Verifier  : Pure-Lean CertiFri.Stark.Profile.verifyBytesPinned (zero Rust STARK FFI, stage_1_pinning=1)\n\
    \x20 Field/PCS : Fp^3 = Fp[X]/(X^3 - X - 1) | BLAKE3 derive_key | FriBatching::Tensor\n\
    \x20 FRI params: lb={summary.logBlowup}, q={summary.numQueries}, cpow={summary.commitPowBits}, qpow={summary.queryPowBits}\n\
    \x20 Trust     : Transparent (zero trusted setup) | 32-byte BLAKE3: >=127.71b classical ROM, >=64b QROM (~85b collision)\n\
    \x20 Privacy   : NON-ZK (transparent witness — no hiding PCS or leaf salting)\n\
    \x20 Outer VK  : {bytesToHex summary.shrinkerVkDigest} (derived by the verifier from the pinned package)\n\
    \x20 Inner VK  : {bytesToHex summary.innerVkDigest}\n\
    \x20 Claim     : {bytesToHex summary.claimDigest}\n\
    \x20 Proof     : {envelope.size} bytes ({summary.proofBytes} B STARK payload) | verified in {formatMs dtNs} ms"

end Ix.Cli.PureStarkVerifier
end
