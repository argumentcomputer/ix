import Lake
open Lake DSL

/-! # The certified kernel as its own package

`ix-ck` builds the certified Ixon checker with no dependencies beyond the
Lean toolchain: the kernel `IxCK.Kernel` (the checker derived from
con-leche, and Ix's boundary beside it: the certified entry
`Ix.Kernel.Admission` with its theorems, the Ixon reader, pins and prelude,
record store, projection writer, audits), `IxCK.Address.Core`, the pure
Ixon types, codecs and their proofs under `IxCK.Ixon`, and the certified
fixtures under `IxCK.Fixtures`. Module names live under the `IxCK`
root so the root package's `Ix` library never shadows them, and the source
root is the repository (`srcDir := ".."`), so this package directory is the
`IxCK` module directory, as `Ix/` is for the root package; declaration
namespaces (`Ix.Kernel.*`, `Ixon.*`) are unchanged. Data
import closures use Lean core and the kernel only (`Lean` only at elaboration
time, in the kernel's ruled generators); proofs additionally use Lean/Std
proof tooling.
The root `ix` package depends on this package for its host consumers; this
package is what the certified gate builds (`lake -d IxCK build --wfail`),
so a kernel module that imports anything outside the kernel fails here even
if it would build inside the root workspace, and it is what
`Models/SetTheory` depends on, so the model's workspace holds Mathlib and the
kernel only. See `docs/kernel.md`. -/

/-- Opt-in C compiler flags mirrored from the root `lakefile.lean`
(`-Kprofile`, `-Knative`, `-Klto`, `-KpgoGen`, `-KpgoUse`). Default builds
pass none of these and stay portable. -/
def optLeancArgs : Array String :=
  (if (get_config? profile).isSome then #["-fno-omit-frame-pointer"] else #[]) ++
  (if (get_config? native).isSome then #["-O3", "-march=native"] else #[]) ++
  (if (get_config? lto).isSome then #["-flto=thin"] else #[]) ++
  (match get_config? pgoGen with
   | some dir => if dir.isEmpty then #["-fprofile-generate"] else #[s!"-fprofile-generate={dir}"]
   | none => #[]) ++
  (match get_config? pgoUse with
   | some path => if path.isEmpty then #["-fprofile-use"] else #[s!"-fprofile-use={path}"]
   | none => #[])

/-- Opt-in linker flags paired with `optLeancArgs` (needed when building
precompiled plugins such as `ClosureManifest` under `-Klto` or PGO). -/
def optLinkArgs : Array String :=
  (if (get_config? lto).isSome then #["-flto=thin"] else #[]) ++
  (if (get_config? lld).isSome then #["-fuse-ld=lld"] else #[]) ++
  (match get_config? pgoGen with
   | some dir => if dir.isEmpty then #["-fprofile-generate"] else #[s!"-fprofile-generate={dir}"]
   | none => #[]) ++
  (match get_config? pgoUse with
   | some path => if path.isEmpty then #["-fprofile-use"] else #[s!"-fprofile-use={path}"]
   | none => #[])

package «ix-ck» where
  version := v!"0.5.0"
  /- `Package.buildDir` is relative to the package directory, so this resolves
  to `<repo>/.lake/kernel` from this package, the root workspace,
  `Models/SetTheory` and `Benchmarks/Compile` alike: one artifact set, which
  `flake.nix` also adds to `LEAN_PATH`. `lake -d IxCK clean` deletes it
  for every workspace. -/
  buildDir := "../.lake/kernel"
  moreLeancArgs := optLeancArgs
  moreLinkArgs := optLinkArgs

/-- `IxCK.Kernel` and every module under `IxCK/Kernel/`, with
`linter.deprecated` off for the con-leche-derived sources written for Lean
4.33.0. The glob, not the root's import closure, is what makes the standalone
build cover every kernel module and audit. -/
@[default_target]
lean_lib IxCK.Kernel where
  srcDir := ".."
  roots := #[`IxCK.Kernel]
  globs := #[.andSubmodules `IxCK.Kernel]
  leanOptions := #[⟨`linter.deprecated, false⟩]

/-- The pure-Lean definitional closure manifest engine, precompiled as a native
Lake plugin so `#check_closure_manifest` executes its FIPS 180-4 SHA-256 and
canonical expression serializer in native code rather than the bytecode
interpreter. Imports `Lean` and `Std` only; outside the certified checker's
import closure. Declared after `IxCK.Kernel` so Lake binds the module to this
plugin target while `IxCK.Kernel`'s glob still covers every kernel module. -/
@[default_target]
lean_lib IxCK.Kernel.Audit.ClosureManifest where
  srcDir := ".."
  roots := #[`IxCK.Kernel.Audit.ClosureManifest]
  precompileModules := true

/-- Precompile the kernel axiom, import, and runtime audit engines as native
Lake plugins so `#guard_kernel_axioms`, `#guard_module_axioms`, `checkImportsWith`,
and `checkRuntimeWith` execute natively across `IxCK.Kernel.Audit.*`, `Ix.Cert.*`,
and downstream audit modules instead of running in the bytecode interpreter.
All three import `Lean`/`Std` only and stay strictly outside the certified
checker's import closure. -/
@[default_target]
lean_lib IxCK.Kernel.Audit.AxiomsCache where
  srcDir := ".."
  roots := #[`IxCK.Kernel.Audit.AxiomsCache]
  precompileModules := true

@[default_target]
lean_lib IxCK.Kernel.Audit.Axioms where
  srcDir := ".."
  roots := #[`IxCK.Kernel.Audit.Axioms]
  precompileModules := true

@[default_target]
lean_lib IxCK.Kernel.Audit.Imports where
  srcDir := ".."
  roots := #[`IxCK.Kernel.Audit.Imports]
  precompileModules := true

@[default_target]
lean_lib IxCK.Kernel.Audit.Runtime where
  srcDir := ".."
  roots := #[`IxCK.Kernel.Audit.Runtime]
  precompileModules := true

/-- The pure Ixon types, codecs and their proofs, which the certified entry
decodes with, and the address key. A separate library so the kernel's
`linter.deprecated` option does not reach the codec. -/
@[default_target]
lean_lib IxCK.Ixon where
  srcDir := ".."
  roots := #[`IxCK.Address.Core, `IxCK.Ixon]
  globs := #[.one `IxCK.Address.Core, .submodules `IxCK.Ixon]

/-- The hosts' side of the kernel's limits: each field of
`Admission.Limits` as a flag and an `IX_KERNEL_*` variable, the decline
message and the exit codes (`IxCK.Host.Limits`). Outside the certified
closure: no `IxCK.Kernel` module imports it. -/
@[default_target]
lean_lib IxCK.Host where
  srcDir := ".."
  roots := #[`IxCK.Host.Limits]
  globs := #[.submodules `IxCK.Host]

/-- The resource-mode model and the mode checker: run programs read from
Ixon records, the reference evaluator `runR` with its four monitors, the
mode-safety statement `ModeSafe` (a definition; nothing here is proved
about the checker), and the uncertified checker `IxCK.Resource.check`. It
imports the kernel and the Ixon types; no kernel module imports it. -/
@[default_target]
lean_lib IxCK.Resource where
  srcDir := ".."
  roots := #[`IxCK.Resource]
  globs := #[.andSubmodules `IxCK.Resource]

/-- The source side of Ixon v5 definition assertions: the registry of
`@[no_rc]`, `@[no_alloc]`, `@[bounded_stack]` and its checks
(`IxCK.Source.Asserts`), and the attributes with their scoped parsers
(`IxCK.Source.AssertsAttr`). Here because the root package's frontend and
IxCC's libraries (IxMP) both import it, and this package is the one both
depend on. It imports Lean (attributes, parsers, environment extensions) and
the Ixon types; outside the certified closure: no kernel, Ixon, resource or
host module imports it. -/
@[default_target]
lean_lib IxCK.Source where
  srcDir := ".."
  roots := #[`IxCK.Source.Asserts, `IxCK.Source.AssertsAttr]
  globs := #[.submodules `IxCK.Source]

/-- Certified fixtures that also build without the host package's
dependencies: the Ixon record fixtures, the codec, and the certified entry's
byte admission. The root test library imports them. -/
@[default_target]
lean_lib IxCK.Fixtures where
  srcDir := ".."
  roots := #[`IxCK.Fixtures]
  globs := #[.submodules `IxCK.Fixtures]

/-- Compiled native runner for all `IxCK.Fixtures.*` runtime checks. -/
lean_exe «ixck-fixture-tests» where
  srcDir := ".."
  root := `IxCK.Fixtures.Main
  moreLinkArgs := if System.Platform.isLinux then #["-Wl,--gc-sections"] else #[]

/-- Experimental, unproved x86-64 arena-indexed checker prototype and unmodified
kernel bridges (`IxCK/Experimental/X86`). Explicitly outside the certified
`IxCK.Kernel` library tree and not a default certified target: no certified
`IxCK.Kernel` module imports `IxCK.Experimental.*`. -/
lean_lib IxCK.Experimental where
  srcDir := ".."
  roots := #[`IxCK.Experimental.X86]
  globs := #[.andSubmodules `IxCK.Experimental.X86]

/-- Pure total `IxCC`-compilable `ConIx-KHM` fast-path core engine (`Ix 0.6.0`).
Imports only `Init`, `IxCK.Address.Core`, `IxCK.Ixon.V6.*`, and
`IxCK.Kernel.Checker.{NativeTypes,Native,NativeABI}` (zero `modelModule` imports). -/
lean_lib IxCK.ConIx where
  srcDir := ".."
  roots := #[`IxCK.ConIx]
  globs := #[.andSubmodules `IxCK.ConIx]

/-- Machine-checked ZFC soundness proofs and core capstone for `ConIx-KHM` (`Ix 0.6.0`). -/
@[default_target]
lean_lib IxCK.ConIxProofs where
  srcDir := ".."
  roots := #[`IxCK.ConIxProofs]
  globs := #[.one `IxCK.ConIxProofs, .submodules `IxCK.ConIx.Verify, .submodules `IxCK.ConIx.Audit]
