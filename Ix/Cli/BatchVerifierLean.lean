import Ix.Cert.MultiStark.ConsumerChecks
import Ix.Cli.BatchVerifier

/-! # The Lean batch verifier, for the command line

`Ix.Cli.BatchVerifier` decides acceptance of batch proofs in `ix verify` with the Lean verifier
it receives at startup, because `Ix.Cert.MultiStark` is outside the module system. This file
hands it `Ix.Cert.MultiStark.Pinned.ixVerifyAccepts`: acceptance by
`Ix.Cert.MultiStark.verifyBatchBytes` of a key that passes every key hypothesis of the
field-balance statements of `Ix.Cert.MultiStark.PinnedSoundness` (`ixVerifyAccepts_spec`). -/

namespace Ix.Cli.BatchVerifierLean

/-- Hand `Ix.Cert.MultiStark.Pinned.ixVerifyAccepts` to the command line. -/
def install : IO Unit :=
  Ix.Cli.BatchVerifier.install fun key claims proof =>
    Ix.Cert.MultiStark.Pinned.ixVerifyAccepts key claims proof

end Ix.Cli.BatchVerifierLean
