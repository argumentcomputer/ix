import Lake
open Lake DSL

/-! # IxSpec

The specification of three results: the proof checker IxCK is sound, the
compiler IxCC does not change what a program means, and so the IxVM (IxCK
compiled by IxCC) is sound and consistent. Real definitions, theorem statements
with proofs omitted, and a guided tour. No dependencies.
-/

package «ix-spec» where
  version := v!"0.5.0"

/-- IxCK, the checker: its byte format, the checker itself, and what a model is. -/
@[default_target]
lean_lib IxCK where
  globs := #[.submodules `IxCK]
  leanOptions := #[⟨`linter.deprecated, false⟩, ⟨`warn.sorry, false⟩]

/-- IxCC, the compiler: its source language, its evaluator, and its checks against the kernel. -/
@[default_target]
lean_lib IxCC where
  globs := #[.submodules `IxCC, .submodules `IxCCCorrect]
  leanOptions := #[⟨`linter.deprecated, false⟩]

/-- The IxVM source program: IxCK as a program that IxCC compiles. -/
@[default_target]
lean_lib IxCCAiur where
  globs := #[.submodules `IxCCAiur, .submodules `Aiur]
  leanOptions := #[⟨`warn.sorry, false⟩]

/-- BLAKE3 in plain Lean. -/
@[default_target]
lean_lib Blake3 where
  globs := #[.andSubmodules `Blake3]

/-- The theorem statements. Proofs are omitted, so `sorry` warnings are off. -/
@[default_target]
lean_lib IxSpec where
  roots := #[`IxSpec]
  globs := #[.andSubmodules `IxSpec]
  leanOptions := #[⟨`linter.deprecated, false⟩, ⟨`warn.sorry, false⟩]

/-- The guided tour: explanations, the main theorems as `#check` links, and worked examples. -/
@[default_target]
lean_lib Tour where
  roots := #[`Tour]
