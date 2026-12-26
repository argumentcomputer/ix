import IxCK.Kernel.Admission
import IxCK.Kernel.Audit.Imports
import IxCK.Kernel.Audit.Runtime

/-!
# Shared audit policy constants (`Audit/Policy`)

Pure module allowlists, denylists, elaboration-time import rulings, runtime
rulings, and entry-point operation arrays shared by `IxCK.Kernel.Audit.Roots`
and `IxCK.Kernel.Admission.Audit`.

Split out of `IxCK/Kernel/Audit/Roots.lean` so `IxCK.Kernel.Admission.Audit`
can run its byte-stage import and runtime checks without waiting on
`Audit.Roots`'s full proof-tree and theorem-axiom fences.
-/

namespace Ix.Kernel.Audit

/-- The certified entry points (`IxCK/Kernel/Admission.lean`). -/
def publicOperations : Array Lean.Name :=
  #[``Ix.Kernel.Admission.checkBytes, ``Ix.Kernel.Admission.checkBytesWith,
    ``Ix.Kernel.Admission.checkConstantsWith, ``Ix.Kernel.Admission.checkConstants]

/-- The verified fold, the kernel of the entry. -/
def kernelOperations : Array Lean.Name := #[``Ix.Kernel.Cached.checkDecls]

/-- The Ixon reader of the entry. -/
def readerOperations : Array Lean.Name :=
  #[``Ix.Kernel.Reader.readRecords, ``Ix.Kernel.Admission.readStream]

/-- The certified entry's module, whose import closure is audited. -/
def publicModules : Array Lean.Name := #[`IxCK.Kernel.Admission]

/-- Module prefixes the kernel-side modules may use. -/
def kernelImportAllowlist : Array Lean.Name :=
  #[`Init, `Std, `IxCK.Kernel, `IxCK.Address.Core, `IxCK.Ixon.Types]

/-- The modules under `Ix.Kernel` that the kernel-side modules may not use:
the certified entry, which runs the kernel and the byte stage beside it, and
the audits. -/
def kernelImportDenylist : Array Lean.Name := #[`IxCK.Kernel.Admission, `IxCK.Kernel.Audit]

/-- Module prefixes the certified import closure may use. -/
def importAllowlist : Array Lean.Name :=
  kernelImportAllowlist ++ #[`IxCK.Ixon.Codec, `IxCK.Ixon.Wire, `IxCK.Ixon.WireCheck,
    `IxCK.Ixon.Bounded.Constant, `IxCK.Ixon.Bounded.Universe, `IxCK.Ixon.Canonical, `IxCK.Kernel.Admission]

/-- The modules under `importAllowlist`'s prefixes that the certified import
closure may not use: the entry's theorems and audit. -/
def importDenylist : Array Lean.Name :=
  #[`IxCK.Kernel.Admission.Theorems, `IxCK.Kernel.Admission.Bytes.Theorems, `IxCK.Kernel.Admission.Audit,
    `IxCK.Kernel.Admission.UserAxioms, `IxCK.Kernel.Audit]

/-- The proofs of the public theorems may additionally use the Ixon codec's
proof modules (`Ix.Ixon.Verify`, `Ix.Ixon.Bounded.Size`, with their Lean
proof tooling) and the theorem module itself. -/
def proofImportAllowlist : Array Lean.Name :=
  importAllowlist ++ #[`IxCK.Ixon.Bounded.Size, `IxCK.Ixon.Verify, `IxCK.Kernel.Admission.Theorems, `Lean]

/-- The kernel's elaboration-time imports (`IxCK/Kernel/BasisGen.lean`). -/
def elaborationImports : ElaborationImports where
  importers := #[`IxCK.Kernel.BasisGen]
  allowed := #[`Init, `Std, `Lean, `IxCK.Kernel]

/-- Modules whose execution replacements are inherited Lean runtime. -/
def runtimeAllowlist : Array Lean.Name := #[`Init, `Std]

/-- The ruled exceptions to the runtime audit (`docs/kernel.md`, "Trust
surface"). -/
def runtimeRulings : RuntimeRulings where
  computedFieldTypes := #[`Ix.Kernel.Level, `Ix.Kernel.Expr, `Ix.Kernel.Name, `Ix.Kernel.Key]
  csimpModules := #[`IxCK.Kernel, `IxCK.Ixon.Codec]
  primitives := #[``withPtrEq, ``withPtrEqUnsafe, ``withPtrEqDecEq, ``withPtrAddr,
    ``withPtrAddrUnsafe, ``ptrEq, ``ptrAddrUnsafe, ``isExclusiveUnsafe]
  implementations := #[(`Ix.Kernel.withExclusive, `Ix.Kernel.withExclusiveUnsafe)]
  elaborationModules := #[`IxCK.Kernel.BasisGen]

/-- Assumed execution substitutions for authenticated root entries: **empty**
(`#[]`). -/
def assumedSubstitutions : Array AssumedSubstitution := #[]

end Ix.Kernel.Audit
