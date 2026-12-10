import Lake
open Lake DSL

/-! # IxSpec

The specification of four results: the proof checker IxCK is sound, the
circuit compiler Aiur is sound, the compiler IxCC → Aiur does not change what
a program means, and so the IxVM (IxCK compiled by IxCC) is sound and
consistent. Real definitions, theorem statements with proofs omitted, and a
guided tour. No dependencies.
-/

package «ix-spec» where
  version := v!"0.5.0"

/-- IxCK, the checker: its byte format, the checker itself, and what a model is. -/
@[default_target]
lean_lib IxCK where
  globs := #[.submodules `IxCK]
  leanOptions := #[⟨`linter.deprecated, false⟩, ⟨`warn.sorry, false⟩]

/-- IxCC, the compiler: its source language, Fir IR, evaluator, and checks against the kernel. -/
@[default_target]
lean_lib IxCC where
  globs := #[.submodules `IxCC, .submodules `IxCCCorrect]
  leanOptions := #[⟨`linter.deprecated, false⟩, ⟨`linter.unusedVariables, false⟩, ⟨`warn.sorry, false⟩]

/-- Aiur, the circuit language: AST, source semantics, circuit compiler, depth pass, and grouping. -/
@[default_target]
lean_lib Aiur where
  globs := #[.submodules `Aiur]
  leanOptions := #[⟨`linter.deprecated, false⟩, ⟨`linter.unusedVariables, false⟩, ⟨`linter.defProp, false⟩, ⟨`linter.unusedSimpArgs, false⟩, ⟨`warn.sorry, false⟩]

/-- The IxCC → Aiur backend and IxVM source program. -/
@[default_target]
lean_lib IxCCAiur where
  globs := #[.submodules `IxCCAiur]
  leanOptions := #[⟨`linter.deprecated, false⟩, ⟨`warn.sorry, false⟩]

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
