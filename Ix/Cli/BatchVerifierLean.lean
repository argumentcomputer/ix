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
`Ix.Cert.MultiStark.OuterCompact.outerAccepts` and `outerKeyChecks` (CertiFRI's verifiers of
compact outer proofs and its bundled checker of outer keys, `OuterCompact.outerVerify_hypotheses`). -/

namespace Ix.Cli.BatchVerifierLean

/-- Hand the Lean checks to the command line. -/
def install : IO Unit := do
  Ix.Cli.BatchVerifier.install fun key claims proof =>
    Ix.Cert.MultiStark.Pinned.ixVerifyAccepts key claims proof
  Ix.Cli.BatchVerifier.installFixed Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyCheck
  Ix.Cli.BatchVerifier.installOuter Ix.Cert.MultiStark.OuterCompact.outerAccepts
  Ix.Cli.BatchVerifier.installOuterKey Ix.Cert.MultiStark.OuterCompact.outerKeyChecks
  Ix.Cli.BatchVerifier.installOuterPinnedKey Ix.Cert.MultiStark.OuterCompact.outerKeyChecksPinnedVk
  Ix.Cli.BatchVerifier.installOuterClaim Ix.Cert.MultiStark.OuterCompact.outerClaimOk

end Ix.Cli.BatchVerifierLean
