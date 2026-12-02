module

public import Ix.Cert.MultiStark.StarkKey
public import Ix.MultiStark.Wire
public import Ix.Aiur.Protocol
public import Ix.Aggr.Protocol
public import Ix.Claim
public import Ix.IxVM.ClaimHarness

/-! # Pure-Lean Protocol `v6` STARK Verifier Bridge (`Ix.Cli.PureStarkVerifier`)

Routes all Protocol `v6` Multi-STARK batch proof verification (`IXAIUR2`, `IXAGGR2`,
`--dynamic-claim`, `--aggregate`, and `--aggregate --ixc`) through 100% pure-Lean,
zero-FFI verification:

1. **Verifying-key validation (`Ix.Cert.MultiStark.StarkKey.validateV6`):**
   enforces structural v6 wire format, canonical `ConstSmall`/`ConstBig` encodings,
   topological DAG order, `Stage2` isolation, derived `maxConstraintDegree` and blowup
   budget, full Aiur 128-bit security floor (`Aiur.meetsSecurityFloor`), canonical
   `vk_digest` under `BLAKE3_derive_key("multi-stark/v6/vk")`, preprocessed width/height
   and ranked indices, and exact EOF.
2. **Certified batch proof verification (`Ix.Cert.MultiStark.verifyBatchBytesTensorCapped`):**
   installed at startup by `Ix.Cli.PureStarkVerifierKernel` (outside the `module` system,
   Mathlib-free, same pattern as `Ix.Cli.TableAdmissionKernel` and `Ix.FormalCompiler`),
   enforcing exact EOF canonical `BatchProof` decoding, `MEMSEG` closure pairs, active
   preprocessed parity, Tier-2 tensor challenge cap `kCol + kOpen ≤ 32`, AIR/LogUp/FRI
   verification, and exact claim equality (`foundClaims == expectedClaims`).

Zero `rs_formal_system_verify` Rust FFI calls are made on this path.
-/

public section

namespace Ix.Cli.PureStarkVerifier

/-- Executable pure-Lean Protocol `v6` Multi-STARK batch verifier backend
(`Ix.Cert.MultiStark.verifyBatchBytesTensorCapped`). -/
structure Backend where
  verifyBatchBytes : ByteArray → ByteArray → ByteArray → Bool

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

end Ix.Cli.PureStarkVerifier
end
