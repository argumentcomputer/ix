import Ix.Cert.MultiStark.Verifier
import Ix.Cli.BatchVerifier

/-! # The Lean batch verifier, for the command line

`Ix.Cli.BatchVerifier` decides acceptance of batch proofs in `ix verify` with the Lean verifier
it receives at startup, because `Ix.Cert.MultiStark.Verifier` is outside the module system. This
file hands it `Ix.Cert.MultiStark.verifyBatchBytes`, the verifier of the soundness statements of
`Ix.Cert.MultiStark.PinnedSoundness`. -/

namespace Ix.Cli.BatchVerifierLean

/-- Hand `Ix.Cert.MultiStark.verifyBatchBytes` to the command line. -/
def install : IO Unit :=
  Ix.Cli.BatchVerifier.install fun key claims proof =>
    Ix.Cert.MultiStark.verifyBatchBytes key claims proof

end Ix.Cli.BatchVerifierLean
