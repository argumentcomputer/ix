import IxCK.Kernel.Audit.ClosureManifest
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVMCertChain

/-! # The definitional closure of compiled IxVM-C, pinned (`K3` / `F1-05`)

Pins the kernel-level definitional closure of the public compiled IxVM-C subject and
soundness statements:
* `IxCCAiur.IxVM.verify` (the single-source pure Lean IxVM verifier),
* `IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion` (the public kernel-admissibility conclusion),
* `IxCC.AiurBackend.IxVMCertChain.ixvmC_sound` (end-to-end compiled soundness),
* `IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_of_compileAndReplayParCertified`
  (end-to-end soundness via the proved `ArtifactValid` compile path),
* `IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse`
  (end-to-end compiled soundness with `InlineFuse` active).

A change to any definition, inductive, constructor, recursor, or statement type reachable
from these declarations changes the SHA-256 digest and fails the build of this module.

Updating it (only with a reviewed change to the statements' meaning): build this module
with `IXVM_C_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/ixvm-c-closure-manifest.txt`, then
update `pinnedDigest` below with the reported SHA-256 digest and commit both. -/

namespace IxCC.AiurBackend.ClosureManifest

/-- The public IxVM-C subject and soundness roots whose definitional closure is pinned. -/
def roots : Array Lean.Name := #[
  ``IxCCAiur.IxVM.verify,
  ``IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_of_compileAndReplayParCertified,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse]

/-- The committed text of the manifest, relative to the repository root. -/
def manifestPath : System.FilePath := "Tests/Fixtures/ixvm-c-closure-manifest.txt"

/-- The SHA-256 digest of the manifest's text (its lines, each followed by a newline).
Regenerate with `IXVM_C_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/ixvm-c-closure-manifest.txt`. -/
def pinnedDigest : String := "6251e979e78202f27679fd1b02554da9aab189aa6f89abd2d3457edfcd03ae93"

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IXVM_C_CLOSURE_MANIFEST_WRITE"

#check_closure_manifest

end IxCC.AiurBackend.ClosureManifest
