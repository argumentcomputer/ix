import Ix.Cert.ProgramBridge.ShrinkerVk
import Ix.Cli.StarkShrinker
import Ix.Cert.MultiStark.BatchLogDeg23Core
import Ix.Cert.MultiStark.ConsumerChecks
import Ix.Cert.MultiStark.ConsumerKeyCheck
import Ix.Cert.MultiStark.OuterZkCompact
import Ix.Cert.MultiStark.OuterCompact
import Ix.Cert.MultiStark.OuterClaimPinned
import Ix.Cert.MultiStark.OuterClaimTiling2Pinned
import Ix.Cert.MultiStark.FixedIxvmKeyCheck
import Ix.Cli.BatchVerifier
import Ix.Cli.BatchVerifierOnce
import Ix.Cli.FormalAiur

/-! # The Lean batch verifier, for the command line

`Ix.Cli.BatchVerifier` decides acceptance of batch proofs in `ix verify` with the Lean checks it
receives at startup, because `Ix.Cert.MultiStark` is outside the module system. This file hands
it the byte-limited decode-once equivalent of `Ix.Cert.MultiStark.Pinned.ixVerifyAccepts` (acceptance by
`Ix.Cert.MultiStark.verifyBatchBytes` of a key that passes every key hypothesis of the
field-balance statements, `ixVerifyAccepts_spec`) and
`Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyCheck` (CertiFRI's bundled key checker on the
fixed traces of the key's program, the per-key bounds and the consumer's claim length,
`consumerKeyCheck_spec`, `programKeyCheck_spec`, `Pinned.ixVerify_hypotheses`) and
`Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict`, `outerKeyChecks`, and
`outerKeyChecksPinnedVk` (CertiFRI's strict verifiers of compact outer proofs with
`rejectInactivePreprocessed := true`, its live-`fixed` outer key checker, and its pinned-VK
structural outer key checker for `fixed.isEmpty` `LeanTiling2V1` envelopes,
`OuterCompact.outerVerify_strict_sound` / `outerVerify_zk_strict_sound_pinnedVk`), plus both
1-hop wide/`CompressWrap` entry-bound claims (`outerClaimOkWideCompatWithEntry`) and full `1..=8`-hop checked
`LeanTiling2V1` claim checking (`OuterCompact.outerClaimOkTiling2Checked`). -/

namespace Ix.Cli.BatchVerifierLean

/-- Derive the one-hop shrinker digest from the checked key decoder
and the pinned recursive entry index, independently of the Rust report. -/
def deriveWideKey (zk : Bool) (key : ByteArray) : Option (ByteArray × Nat) := do
  let entry := Ix.Cert.ProgramBridge.recursionEntryIndex
  let digest ← if zk then do
      let k ← CertiFri.P3.Wire.decodeZkKey key
      pure (Ix.Cert.ProgramBridge.outerZkShrinkerVkDigest k entry)
    else do
      let k ← CertiFri.P3.Wire.decodeKey key
      pure (Ix.Cert.ProgramBridge.outerShrinkerVkDigest k entry)
  return (⟨(CertiFri.P3.Wire.encDigest digest).toArray⟩, entry)

private def toOuterTiling2Spec (s : Ix.Cli.BatchVerifier.OuterTiling2ClaimSpec) :
    Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec :=
  { shardWidth := s.shardWidth, requestTemplate := s.requestTemplate }

private def toOuterHopPin (hp : Ix.Cli.BatchVerifier.OuterHopPin) :
    Ix.Cert.MultiStark.OuterCompact.OuterHopPin :=
  { vkDigest := hp.vkDigest
    entryCallChannel := hp.entryCallChannel
    entryFnIndex := hp.entryFnIndex
    tiling2Spec? := hp.tiling2Spec?.map toOuterTiling2Spec }

/-- Checked `LeanTiling2V1` outer claim adapter forwarding directly to
`Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked` (supporting `1..=8` hops). -/
def outerClaimOkTiling2CheckedAdapter
    (tilingMeta : Ix.Cli.BatchVerifier.OuterTiling2ClaimCheck)
    (claims innerVk stmt : ByteArray) : Bool :=
  Ix.Cert.MultiStark.OuterCompact.outerClaimOkTiling2Checked
    (toOuterTiling2Spec tilingMeta.spec)
    tilingMeta.statementRoot
    (tilingMeta.hopPins.map toOuterHopPin)
    claims innerVk stmt

/-- Entry-index-pinned single-claim wide outer claim check installed for `ix verify` on
`compiled-trace-v1` / `lean-wide-v1`: enforces strictly 18 words, call channel `1`, exact
entry function index `c[1] == expectedEntry`, and words `2..17` matching either direct
`MultiStark::verify_multi_stark_proof` (`OuterCompact.outerClaimOkWideWithEntry`) or
`CompressWrap::verify_root` (`OuterCompact.outerClaimOkWideCompressWrapWithEntry`). -/
def outerClaimOkWideCompatWithEntry (expectedEntry : Nat) (claims innerVk stmt : ByteArray) :
    Bool :=
  Ix.Cert.MultiStark.OuterCompact.outerClaimOkWideWithEntry expectedEntry claims innerVk stmt ||
    Ix.Cert.MultiStark.OuterCompact.outerClaimOkWideCompressWrapWithEntry expectedEntry
      claims innerVk stmt

/-- Direct 2-hop entry-index-pinned wide outer claim check against a wide `OuterHopPin`
(`tiling2Spec? = none`): chains `(innerVk, stmt)` through
`OuterCompact.chainHopStatementsChecked [hop1Pin]` and checks `outerClaimOkWideCompatWithEntry`
for `expectedEntry` on the chained Hop-1 statement. -/
def outerClaimOkWide2HopWithEntry (expectedEntry : Nat)
    (hop1Pin : Ix.Cli.BatchVerifier.OuterHopPin) (claims innerVk stmt : ByteArray) : Bool :=
  innerVk.size == 32 && stmt.size == 32 &&
    hop1Pin.vkDigest.size == 32 && hop1Pin.tiling2Spec?.isNone &&
    match Ix.Cert.MultiStark.OuterCompact.chainHopStatementsChecked
        [toOuterHopPin hop1Pin] innerVk stmt with
    | none => false
    | some (hop1Vk, hop1Stmt) =>
      outerClaimOkWideCompatWithEntry expectedEntry claims hop1Vk hop1Stmt

/-- Linear-time length-prefixed frame encoder matching `OuterCompiled.encodeEp1Frame` /
`OuterCompiled.decodeEp1Frame` (avoiding byte-by-byte copies). -/
private def fastEp1Frame (vk claim proof : ByteArray) : ByteArray :=
  let b := Ix.Cert.MultiStark.OuterCompiled.pushU32
    (ByteArray.emptyWithCapacity (12 + vk.size + claim.size + proof.size)) vk.size ++ vk
  let b := Ix.Cert.MultiStark.OuterCompiled.pushU32 b claim.size ++ claim
  Ix.Cert.MultiStark.OuterCompiled.pushU32 b proof.size ++ proof

private def verifyEp1ClaimFrame (verify : ByteArray → Bool)
    (vkBytes rawClaimBytes proofBytes : ByteArray) : Bool :=
  vkBytes.size < 0x100000000 && rawClaimBytes.size < 0x100000000 &&
    proofBytes.size < 0x100000000 &&
    verify (fastEp1Frame vkBytes rawClaimBytes proofBytes)

/-- Claim-binding, key-pinning 1-hop `compiled-trace-v1` transparent Endpoint 1 verifier
dispatching `"compact"` and `"balanced"` to `OuterCompiled.verifyEp1Claim*PinnedSpec`. -/
def verifyEp1Claim1Hop (profile : String) (vkBytes rawClaimBytes proofBytes : ByteArray) : Bool :=
  match profile with
  | "compact" =>
    verifyEp1ClaimFrame Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinnedSpec
      vkBytes rawClaimBytes proofBytes
  | "balanced" =>
    verifyEp1ClaimFrame Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinnedSpec
      vkBytes rawClaimBytes proofBytes
  | _ => false

/-- Claim-binding, key-pinning 4-hop `lean-tiling2-v1` transparent Endpoint 1 verifier
dispatching `"compact-lb5"` and `"balanced-lb5"` to
`OuterCompiled.verifyEp1ClaimTiling2*PinnedSpec`. -/
def verifyEp1ClaimTiling2 (profile : String) (vkBytes rawClaimBytes proofBytes : ByteArray) :
    Bool :=
  match profile with
  | "compact-lb5" =>
    verifyEp1ClaimFrame Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinnedSpec
      vkBytes rawClaimBytes proofBytes
  | "balanced-lb5" =>
    verifyEp1ClaimFrame Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinnedSpec
      vkBytes rawClaimBytes proofBytes
  | _ => false

/-- Hand the Lean checks to the command line. -/
def install : IO Unit := do
  Ix.Cli.StarkShrinker.wideKeyDerivationRef.set (some deriveWideKey)
  Ix.Cli.BatchVerifier.install fun key claims proof =>
    Ix.Cert.MultiStark.Pinned.ixVerifyOnce key claims proof
  Ix.Cli.BatchVerifier.installQrom64
    Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23
  Ix.Cli.BatchVerifier.installFixed Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyCheck
  Ix.Cli.BatchVerifier.installFixedKeyOnly Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyOnlyCheck
  Ix.Cli.BatchVerifier.installOuter Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict
  Ix.Cli.BatchVerifier.installOuterKey Ix.Cert.MultiStark.OuterCompact.outerKeyChecks
  Ix.Cli.BatchVerifier.installOuterPinnedKey Ix.Cert.MultiStark.OuterCompact.outerKeyChecksPinnedVk
  Ix.Cli.BatchVerifier.installOuterClaimWide outerClaimOkWideCompatWithEntry
  Ix.Cli.BatchVerifier.installOuterClaimTiling2 outerClaimOkTiling2CheckedAdapter
  Ix.Cli.FormalAiur.installFixedIxvmKeyAdmissible
    Ix.Cert.MultiStark.FixedIxvmKeyCheck.fixedIxvmKeyAdmissible
  Ix.Cli.BatchVerifier.installOuterClaim1HopVerifier verifyEp1Claim1Hop
  Ix.Cli.BatchVerifier.installOuterClaimTiling2Verifier verifyEp1ClaimTiling2

end Ix.Cli.BatchVerifierLean
