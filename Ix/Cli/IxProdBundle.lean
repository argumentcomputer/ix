import Ix.Ledger.VerifiedExit
import Ix.Cli.BatchVerifier
import Ix.Cli.BatchVerifierLean
import Ix.Cli.TableAdmissionKernel
import Ix.Cli.PureStarkVerifierKernel

/-! # Production Immutable Verifier Bundle (`Ix.Cli.IxProdBundle`)

Non-`module` assembly imported **ONLY** by `Main.lean` (never by `IxckMain.lean` or
`CompileMain.lean`, preserving `Scripts/CheckTcbDisjointness.lean` and minimal Nix closures).

Binds `PureStarkVerifierKernel`, `BatchVerifierLean`, and `TableAdmissionKernel` into:
- `prodBundle : Ix.Ledger.VerifiedExit.VerifierBundle` (pure core-type bundle);
- `prodHooks : Ix.Cli.BatchVerifier.Hooks` (complete immutable CLI verifier hooks with zero
  mutable `IO.Ref` globals). -/

namespace Ix.Cli.IxProdBundle

/-- Immutable production `VerifierBundle` over `PureStarkVerifierKernel`, `BatchVerifierLean`,
and `TableAdmissionKernel`. -/
def prodBundle : Ix.Ledger.VerifiedExit.VerifierBundle where
  verifyPureStark := Ix.Cli.PureStarkVerifierKernel.verifyBatchBytesFull
  verifyBatch := fun key claims proof => Ix.Cert.MultiStark.Pinned.ixVerifyOnce key claims proof
  admitRoleTable := Ix.Cli.TableAdmissionKernel.admitRoleTableBytes

/-- Complete immutable CLI verifier hooks (zero mutable `IO.Ref` state). -/
def prodHooks : Ix.Cli.BatchVerifier.Hooks :=
  { Ix.Cli.BatchVerifierLean.hooks with
    bundle := prodBundle
    tableChecker? := some Ix.Cli.TableAdmissionKernel.checker
    pureStark? := some Ix.Cli.PureStarkVerifierKernel.backend
    pureV7Stark? := some Ix.Cli.PureStarkVerifierKernel.v7Backend }

end Ix.Cli.IxProdBundle
