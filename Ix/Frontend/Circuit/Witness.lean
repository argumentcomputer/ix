/-
  Ix.Frontend.Circuit.Witness: Canonical `VerifyParams` channel-0 / channel-4
  witness builder for the four certified frontend circuits
  (`verifyParsePure`, `verifyElabStxPure`, `verifyElabPure`,
  `verifyElabIxonLitePure`).

  All four circuits compile under `--params-entry --entry-name IxVM::verify_claim`:
  - Public arguments: 8 little-endian `u32` words of `claim.commit = blake3(claim.ser)`.
  - Channel 0: serialized `ElabClaim` bytes keyed by those 8 `u32` words.
  - Channel 4: authenticated input blob bytes keyed by their 32-byte BLAKE3 digest
    (`claim.sourceAddr` for `verifyParsePure` / `verifyElabPure` / `verifyElabIxonLitePure`,
    or `claim.syntaxAddr` for compositional `verifyElabStxPure`).
-/
module

public import Ix.Frontend
public import Ix.Frontend.Circuit.Wire
public import Ix.Frontend.Circuit.IxonLite
public import Ix.ElabClaimTypes
public import Ix.Ixon.ElabClaim
public import Ix.Aiur.Invocation

public section

set_option autoImplicit false

namespace Ix.Frontend.Circuit.Witness

open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Elab
open Ix.Frontend.Circuit.Wire
open Ix.Frontend.Circuit.IxonLite

/-- Pack a 32-byte `Address` into 8 little-endian `u32` words as `Nat`s (matching `IxVM::verify_claim`). -/
def addrTo8Words (a : Address) : Array Nat :=
  let d := digestWordsOfAddress a
  #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

/-- Expand a 32-byte `Address` into 32 byte-valued `Nat`s (channel-4 blob key). -/
def addrTo32Nats (a : Address) : Array Nat :=
  a.hash.data.map UInt8.toNat

/-- Expand raw bytes into byte-valued `Nat`s. -/
def bytesToNats (ba : ByteArray) : Array Nat :=
  ba.data.map UInt8.toNat

/-- Build and encode the `IXAIURI\0` invocation (`VerifyParams` channel 0 + channel 4)
    for `(kind, claim, blobBytes)`. Fails closed if `claim` is incompatible with `kind`
    or if `blake3(blobBytes)` does not match the blob digest committed in `claim`. -/
def buildInvocation (kind : FrontendCircuitKind) (claim : Ixon.ElabClaim) (blobBytes : ByteArray) :
    Except String (Ix.AiurInvocation.Invocation × ByteArray) := do
  let expectedBlobAddr ← expectedBlobAddrFor kind claim
  let actualBlobAddr := Address.blake3Pure blobBytes
  unless actualBlobAddr == expectedBlobAddr do
    throw s!"frontend witness blob digest mismatch: expected {expectedBlobAddr}, got {actualBlobAddr}"
  let claimBytes := claim.ser
  let claimDigest := claim.commit
  let args := addrTo8Words claimDigest
  let inv : Ix.AiurInvocation.Invocation := {
    entry := "IxVM::verify_claim"
    args := args
    streams := #[
      { channel := 0, key := args, values := bytesToNats claimBytes },
      { channel := 4, key := addrTo32Nats expectedBlobAddr, values := bytesToNats blobBytes }
    ]
  }
  let encoded ← inv.encode
  return (inv, encoded)

/-- Result of constructing a circuit-certified elaboration claim and its `VerifyParams`
    witness directly from UTF-8 `.ix` source text. -/
structure BuiltWitness where
  claim : Ixon.ElabClaim
  circuitKind : FrontendCircuitKind
  invocation : Ix.AiurInvocation.Invocation
  invocationBytes : ByteArray
  blobBytes : ByteArray
  ixonEnv? : Option Ixon.Env := none

/-- Construct a circuit-certified `ElabClaim`, its matching `FrontendCircuitKind`,
    its `VerifyParams` channel-0/channel-4 witness invocation, and (for `.ixonEnv` /
    `.singleConst`) the validated host `Ixon.Env` directly from UTF-8 `.ix` source text. -/
def buildFromSource (source : String) (outputKind : Ixon.ElabOutputKind := .ixonEnv)
    (seedPrelude : Bool := true) (withSyntax : Bool := false) (withExports : Bool := false)
    (compositionalStx : Bool := false) : Except String BuiltWitness := do
  let srcBytes := source.toUTF8
  let sourceAddr := Address.blake3Pure srcBytes
  let srcList := Sym.ofString source
  unless Sym.validateUtf8 srcList do
    throw "source text failed strict RFC 3629 UTF-8 validation"
  let (stx, _) ← parseModuleBytesWithEnv srcList defaultParserEnv
  let stxByteList := encodeSyntaxAcc stx .nil
  let stxBytes := byteListToByteArray stxByteList
  let syntaxAddr := Address.blake3Pure stxBytes
  if compositionalStx then
    unless outputKind == .alphaEnv do
      throw "compositional syntax-to-elab witness (frontend-elab-stx) requires kind=alphaEnv"
    let elabEnv ← elabModuleSyntaxCorePure stx IxElabEnv.empty seedPrelude
    let outputAddr := hashAlphaEnvHost elabEnv
    let exportsAddr? := if withExports then some (hashExportsHost elabEnv) else none
    let claim : Ixon.ElabClaim := {
      kind := .alphaEnv
      seedPrelude
      fullCompiler := false
      sourceAddr := zeroAddress
      outputAddr
      importsAddr := none
      syntaxAddr := some syntaxAddr
      exportsAddr := exportsAddr?
    }
    let (inv, encoded) ← buildInvocation .elabStx claim stxBytes
    return {
      claim
      circuitKind := .elabStx
      invocation := inv
      invocationBytes := encoded
      blobBytes := stxBytes
      ixonEnv? := none
    }
  match outputKind with
  | .parseOnly =>
    if seedPrelude || withSyntax || withExports then
      throw "parseOnly claim forbids seedPrelude, withSyntax, and withExports"
    let claim : Ixon.ElabClaim := {
      kind := .parseOnly
      seedPrelude := false
      fullCompiler := false
      sourceAddr
      outputAddr := syntaxAddr
    }
    let (inv, encoded) ← buildInvocation .parse claim srcBytes
    return {
      claim
      circuitKind := .parse
      invocation := inv
      invocationBytes := encoded
      blobBytes := srcBytes
      ixonEnv? := none
    }
  | .alphaEnv =>
    let elabEnv ← elabModuleSyntaxCorePure stx IxElabEnv.empty seedPrelude
    let outputAddr := hashAlphaEnvHost elabEnv
    let exportsAddr? := if withExports then some (hashExportsHost elabEnv) else none
    let claim : Ixon.ElabClaim := {
      kind := .alphaEnv
      seedPrelude
      fullCompiler := false
      sourceAddr
      outputAddr
      syntaxAddr := if withSyntax then some syntaxAddr else none
      exportsAddr := exportsAddr?
    }
    let (inv, encoded) ← buildInvocation .elab claim srcBytes
    return {
      claim
      circuitKind := .elab
      invocation := inv
      invocationBytes := encoded
      blobBytes := srcBytes
      ixonEnv? := none
    }
  | .ixonEnv =>
    let elabEnv ← elabModuleSyntaxCorePure stx IxElabEnv.empty seedPrelude
    let liteEnv ← compileClosedEnvLite elabEnv
    let some rootDig := canonicalMerkleRoot liteEnv.claimable
      | throw "E12-lite produced no claimable constants"
    let outputAddr := addressOfDigestWords rootDig
    let ixonEnv ← ixonLiteEnvToIxonEnv liteEnv (some elabEnv)
    let exportsAddr? := if withExports then some (hashExportsHost elabEnv) else none
    let claim : Ixon.ElabClaim := {
      kind := .ixonEnv
      seedPrelude
      fullCompiler := false
      sourceAddr
      outputAddr
      syntaxAddr := if withSyntax then some syntaxAddr else none
      exportsAddr := exportsAddr?
    }
    let (inv, encoded) ← buildInvocation .elabIxonLite claim srcBytes
    return {
      claim
      circuitKind := .elabIxonLite
      invocation := inv
      invocationBytes := encoded
      blobBytes := srcBytes
      ixonEnv? := some ixonEnv
    }
  | .singleConst =>
    if withExports then
      throw "singleConst claim forbids withExports"
    let elabEnv ← elabModuleSyntaxCorePure stx IxElabEnv.empty seedPrelude
    let liteEnv ← compileClosedEnvLite elabEnv
    let some (_, targetDig) := resolveSingleConstTarget stx liteEnv
      | throw "E12-lite could not resolve final top-level declaration for singleConst claim"
    let outputAddr := addressOfDigestWords targetDig
    let ixonEnv ← ixonLiteEnvToIxonEnv liteEnv (some elabEnv)
    let claim : Ixon.ElabClaim := {
      kind := .singleConst
      seedPrelude
      fullCompiler := false
      sourceAddr
      outputAddr
      syntaxAddr := if withSyntax then some syntaxAddr else none
    }
    let (inv, encoded) ← buildInvocation .elabIxonLite claim srcBytes
    return {
      claim
      circuitKind := .elabIxonLite
      invocation := inv
      invocationBytes := encoded
      blobBytes := srcBytes
      ixonEnv? := some ixonEnv
    }

end Ix.Frontend.Circuit.Witness

end
