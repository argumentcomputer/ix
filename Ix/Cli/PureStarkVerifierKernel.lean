import Ix.Cert.MultiStark.Verifier
import Ix.Cli.PureStarkVerifier

/-! # Pure-Lean Protocol `v6` STARK Verifier Kernel Installer (`Ix.Cli.PureStarkVerifierKernel`)

Joins the Mathlib-free certified Protocol `v6` batch verifier
(`Ix.Cert.MultiStark.verifyBatchBytesTensorCapped`, outside the `module` system)
with the CLI bridge (`Ix.Cli.PureStarkVerifier`), following the exact pattern of
`Ix.Cli.TableAdmissionKernel` and `Ix.FormalCompiler`.

Importing this module automatically registers the pure-Lean verifier via `initialize`;
`Main.lean` also invokes `Ix.Cli.PureStarkVerifierKernel.install` explicitly at startup.
-/

namespace Ix.Cli.PureStarkVerifierKernel

/-- Production pure-Lean Protocol `v6` batch verifier backend enforcing the 128-bit
security floor, active-preprocessed parity, and Tier-2 tensor challenge cap (`kCol + kOpen ≤ 32`). -/
def backend : Ix.Cli.PureStarkVerifier.Backend where
  verifyBatchBytes vkBytes claimsBytes proofBytes :=
    Ix.Cert.MultiStark.verifyBatchBytesTensorCapped vkBytes claimsBytes proofBytes none

/-- Register the pure-Lean Protocol `v6` verifier backend with the CLI. -/
def install : IO Unit := Ix.Cli.PureStarkVerifier.install backend

initialize Ix.Cli.PureStarkVerifier.install backend

end Ix.Cli.PureStarkVerifierKernel
