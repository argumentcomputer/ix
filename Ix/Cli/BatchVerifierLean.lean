import Ix.Cert.MultiStark.BatchLogDeg23
import Ix.Cert.MultiStark.ConsumerChecks
import Ix.Cert.MultiStark.ConsumerKeyCheck
import Ix.Cert.MultiStark.OuterZkCompact
import Ix.Cert.MultiStark.OuterCompact
import Ix.Cli.BatchVerifier

/-! # The Lean batch verifier, for the command line

`Ix.Cli.BatchVerifier` decides acceptance of batch proofs in `ix verify` with the Lean checks it
receives at startup, because `Ix.Cert.MultiStark` is outside the module system. This file hands
it `Ix.Cert.MultiStark.Pinned.ixVerifyAccepts` (acceptance by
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
1-hop wide/`CompressWrap` claim checking (`outerClaimOkCompat`) and full `1..=8`-hop checked
`LeanTiling2V1` claim checking (`OuterCompact.outerClaimOkTiling2Checked`). -/

namespace Ix.Cli.BatchVerifierLean

/-- Single-claim wide `CompressWrap::verify_root` / `FixedHop::verify_root` outer claim check:
one claim of 18 or 19 words with call channel word `0` equal to `1` (`Aiur.functionChannel.n`)
and public arguments (words `2` to `17`) matching
`OuterCompact.compressWrapStatementArgs innerVk stmt`. -/
def outerClaimOkWideCompressWrap (claims innerVk stmt : ByteArray) : Bool :=
  innerVk.size == 32 && stmt.size == 32 &&
    match CertiFri.P3.Wire.decodeClaims claims with
    | some #[c] =>
      (c.size == 18 || c.size == 19) &&
        ((c.getD 0 (CertiFri.P3.Goldilocks.ofNat 0)).val.toNat == 1) &&
        ((c.extract 2 18).toList.map fun x => x.val.toNat) ==
          Ix.Cert.MultiStark.OuterCompact.compressWrapStatementArgs innerVk stmt
    | _ => false

/-- 1-hop chunked `LeanTiling2V1` fallback claim check for `CompressWrap::verify_root` /
`FixedHop::verify_root` (`2 ≤ cs.size ≤ 4`): checks uniform width, nonzero distinct chunk
`bus_code`s, consistent `root_key`, exact 16-word `compressWrapStatementArgs innerVk stmt`
prefix, and exact zero padding on all trailing slots. -/
def outerClaimOkTiling2CompressWrap (claims innerVk stmt : ByteArray) : Bool :=
  innerVk.size == 32 && stmt.size == 32 &&
    let expected := Ix.Cert.MultiStark.OuterCompact.compressWrapStatementArgs innerVk stmt
    match CertiFri.P3.Wire.decodeClaims claims with
    | some cs =>
      match Ix.Cert.MultiStark.OuterCompact.tiling2ChunkedPayloadWords cs with
      | some words =>
        decide (16 ≤ words.length) && words.take 16 == expected &&
          (words.drop 16).all (· == 0)
      | none => false
    | none => false

/-- 3-argument outer claim check installed for `ix verify` when pinned `LeanTiling2V1` metadata
is not passed: accepts BOTH direct `OuterCompact.outerClaimOk`
(`MultiStark::verify_multi_stark_proof` / `FixedHop::verify_pinned`, wide or chunked) AND
`CompressWrap::verify_root` / `FixedHop::verify_root` (`compressWrapStatementArgs`, wide or
chunked). For 2-hop wide `--dev-keys` envelopes, `FormalAggregate.verifyShrunkRawProofWith`
independently chains `(expectedInnerVk, expectedClaim)` through the derived wide Hop-1 pin via
`FormalAggregate.chainWideHop1Statement` before passing the resulting Hop-1 `(vkDigest,
claimsDigest)` here. For pinned `LeanTiling2V1` claim-shape/entrypoint binding and `2..=8`-hop
statement chaining, `BatchVerifier.checkOuter` dispatches directly to
`outerClaimOkTiling2CheckedAdapter` (`OuterCompact.outerClaimOkTiling2Checked`). -/
def outerClaimOkCompat (claims innerVk stmt : ByteArray) : Bool :=
  Ix.Cert.MultiStark.OuterCompact.outerClaimOk claims innerVk stmt ||
    outerClaimOkWideCompressWrap claims innerVk stmt ||
    outerClaimOkTiling2CompressWrap claims innerVk stmt

private def toOuterTiling2Spec (s : Ix.Cli.BatchVerifier.OuterTiling2ClaimSpec) :
    Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec :=
  { shardWidth := s.shardWidth, requestTemplate := s.requestTemplate }

private def toOuterHopPin (hp : Ix.Cli.BatchVerifier.OuterHopPin) :
    Ix.Cert.MultiStark.OuterCompact.OuterHopPin :=
  { vkDigest := hp.vkDigest
    entryCallChannel := hp.entryCallChannel
    entryFnIndex := hp.entryFnIndex
    tiling2Spec? := hp.tiling2Spec?.map toOuterTiling2Spec }

/-- Direct 2-hop wide outer claim check against a wide `OuterHopPin` (`tiling2Spec? = none`):
chains `(innerVk, stmt)` through `OuterCompact.chainHopStatementsChecked [hop1Pin]` and verifies
that `claims` is a single 18/19-word wide claim matching either direct
`MultiStark::verify_multi_stark_proof` (`outerClaimOkWide`) or `CompressWrap::verify_root`
(`outerClaimOkWideCompressWrap`) on the chained Hop-1 statement. Fails closed on any malformed
hop pin or tampered claim/hop digest. -/
def outerClaimOkWide2Hop (hop1Pin : Ix.Cli.BatchVerifier.OuterHopPin)
    (claims innerVk stmt : ByteArray) : Bool :=
  innerVk.size == 32 && stmt.size == 32 &&
    hop1Pin.vkDigest.size == 32 && hop1Pin.tiling2Spec?.isNone &&
    match Ix.Cert.MultiStark.OuterCompact.chainHopStatementsChecked
        [toOuterHopPin hop1Pin] innerVk stmt with
    | none => false
    | some (hop1Vk, hop1Stmt) =>
      Ix.Cert.MultiStark.OuterCompact.outerClaimOkWide claims hop1Vk hop1Stmt ||
        outerClaimOkWideCompressWrap claims hop1Vk hop1Stmt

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

/-- Hand the Lean checks to the command line. -/
def install : IO Unit := do
  Ix.Cli.BatchVerifier.install fun key claims proof =>
    Ix.Cert.MultiStark.Pinned.ixVerifyAccepts key claims proof
  Ix.Cli.BatchVerifier.installQrom64
    Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23
  Ix.Cli.BatchVerifier.installFixed Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyCheck
  Ix.Cli.BatchVerifier.installOuter Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict
  Ix.Cli.BatchVerifier.installOuterQrom64
    Ix.Cert.MultiStark.BatchLogDeg23.outerAcceptsStrictQrom64
  Ix.Cli.BatchVerifier.installOuterKey Ix.Cert.MultiStark.OuterCompact.outerKeyChecks
  Ix.Cli.BatchVerifier.installOuterPinnedKey Ix.Cert.MultiStark.OuterCompact.outerKeyChecksPinnedVk
  Ix.Cli.BatchVerifier.installOuterClaim outerClaimOkCompat
  Ix.Cli.BatchVerifier.installOuterClaimWide outerClaimOkWideCompatWithEntry
  Ix.Cli.BatchVerifier.installOuterClaimTiling2 outerClaimOkTiling2CheckedAdapter

end Ix.Cli.BatchVerifierLean
