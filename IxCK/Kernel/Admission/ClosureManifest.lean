import IxCK.Kernel.Audit.ClosureManifest
import IxCK.Kernel.Admission.Theorems
import IxCK.Kernel.Admission.TierTheorems
import IxCK.Kernel.Admission.UserAxioms
import IxCK.Kernel.Admission.UniformFidelity
import IxCK.Kernel.Admission.UniformTierProof
import IxCK.Kernel.Admission.BlockFidelity

/-! # The definitional closure of the certified Ixon entry, pinned

Pins the kernel-level definitional closure of the public certified admission statements:
* `Ix.Kernel.Admission.checkBytes_has_model`
* `Ix.Kernel.Admission.checkBytes_consts`
* `Ix.Kernel.Admission.checkBytesTiered_has_model`
* `Ix.Kernel.Admission.checkBytesUnder_strict_of_nil`
* `Ix.Kernel.Admission.checkUniformWith_strongModel`
* `Ix.Kernel.Admission.checkUniformWith_input`
* `Ix.Kernel.Admission.checkUniformWith_inductive`
* `Ix.Kernel.Admission.checkUniformWith_consts`
* `Ix.Kernel.Admission.checkUniformWith_no_False_theorem`
* `Ix.Kernel.Admission.checkUniformTieredUsing_ok`
* `Ix.Kernel.Admission.checkUniformTiered_ok`
* `Ix.Kernel.Admission.checkUniformUnder_strict_of_nil`
* `Ix.Kernel.Admission.checkUniformTieredUsingUnder_strict_of_nil`
* `Ix.Kernel.Admission.checkUniformTieredUsing_inductive`
* `Ix.Kernel.Admission.checkUniformWith_fidelity`
* `Ix.Kernel.Admission.checkUniformTieredUsing_fidelity`

A change to any definition, inductive, constructor, recursor, or statement type reachable
from these theorems changes the SHA-256 digest and fails the build of this module.

Updating it (only with a reviewed change to the statements' meaning): build this module
with `IXC_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/check-bytes-closure-manifest.txt`, then
update `pinnedDigest` below with the reported SHA-256 digest and commit both. -/

namespace Ix.Kernel.Admission.ClosureManifest

/-- The public admission theorem roots whose definitional closure is pinned. -/
def roots : Array Lean.Name := #[
  ``Ix.Kernel.Admission.checkBytes_has_model,
  ``Ix.Kernel.Admission.checkBytes_consts,
  ``Ix.Kernel.Admission.checkBytesTiered_has_model,
  ``Ix.Kernel.Admission.checkBytesUnder_strict_of_nil,
  ``Ix.Kernel.Admission.checkUniformWith_strongModel,
  ``Ix.Kernel.Admission.checkUniformWith_input,
  ``Ix.Kernel.Admission.checkUniformWith_inductive,
  ``Ix.Kernel.Admission.checkUniformWith_consts,
  ``Ix.Kernel.Admission.checkUniformWith_no_False_theorem,
  ``Ix.Kernel.Admission.checkUniformTieredUsing_ok,
  ``Ix.Kernel.Admission.checkUniformTiered_ok,
  ``Ix.Kernel.Admission.checkUniformUnder_strict_of_nil,
  ``Ix.Kernel.Admission.checkUniformTieredUsingUnder_strict_of_nil,
  ``Ix.Kernel.Admission.checkUniformTieredUsing_inductive,
  ``Ix.Kernel.Admission.checkUniformWith_fidelity,
  ``Ix.Kernel.Admission.checkUniformTieredUsing_fidelity]

/-- The committed text of the manifest, relative to the repository root. -/
def manifestPath : System.FilePath := "Tests/Fixtures/check-bytes-closure-manifest.txt"

/-- The SHA-256 digest of the manifest's text (its lines, each followed by a newline).
Regenerate with `IXC_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/check-bytes-closure-manifest.txt`. -/
def pinnedDigest : String := "78634a71e2640f1093ea89d1d100d3170c369e3b580aa33f1fc5869069639e0c"

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IXC_CLOSURE_MANIFEST_WRITE"

#check_closure_manifest

end Ix.Kernel.Admission.ClosureManifest
