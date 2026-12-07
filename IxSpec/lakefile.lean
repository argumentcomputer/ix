import Lake
open Lake DSL

/-! # IxSpec — Minimal navigable specification & main theorems for IxCK (and IxCC)

A standalone, zero-dependency Lean 4.34.1 project containing:
* the exact runtime and semantic definitions from `IxCK` required to state its
  main theorems (without the ~430 proof-only modules of the full repository);
* the main theorem statements (`IxSpec.IxCK.*`), with `sorry` bodies, ready for
  fast editor navigation (Go-to-Definition, hover types, instant rebuilds).
-/

package «ix-spec» where
  version := v!"0.5.0"

/-- Core pure Ixon types, codecs, wire checks, and address representation. -/
@[default_target]
lean_lib IxCK.Ixon where
  roots := #[`IxCK.Address.Core, `IxCK.Ixon.Types, `IxCK.Ixon.Codec, `IxCK.Ixon.Canonical,
             `IxCK.Ixon.Bounded.Size, `IxCK.Ixon.ModeRead, `IxCK.Ixon.Verify.Canonical]
  globs := #[.one `IxCK.Address.Core, .submodules `IxCK.Ixon]

/-- Minimal executable + semantic definitions of the certified IxCK kernel. -/
@[default_target]
lean_lib IxCK.Kernel where
  roots := #[`IxCK.Kernel.Admission, `IxCK.Kernel.Admission.Tier, `IxCK.Kernel.Denotes,
             `IxCK.Kernel.Rules.Rel]
  globs := #[.submodules `IxCK.Kernel]
  leanOptions := #[⟨`linter.deprecated, false⟩]

/-- Resource-mode model (`ModeSafe`, `runR`) and mode checker (`IxCK.Resource.check`). -/
@[default_target]
lean_lib IxCK.Resource where
  roots := #[`IxCK.Resource.Statement, `IxCK.Resource.Check]
  globs := #[.submodules `IxCK.Resource]

/-- Top-level navigable main theorem statements (bodies are `sorry`). -/
@[default_target]
lean_lib IxSpec where
  roots := #[`IxSpec]
  globs := #[.andSubmodules `IxSpec]
  leanOptions := #[⟨`linter.deprecated, false⟩]
