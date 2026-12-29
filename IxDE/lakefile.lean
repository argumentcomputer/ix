import Lake
open System Lake DSL

/-!
# IxDE 0.7 ("Gauss") Unified Package (`IxDE/lakefile.lean`)

Single canonical pure-Lean Lake package unifying all IxDE 0.7 subsystems:
- **ZERO Mathlib** (depends strictly on lightweight upstream `Ix.*` modules, `IxCK`,
  `Cryptix`, `Blake3`, `batteries`, and `batteries-recycling`).
- **ZERO JSON** anywhere inside `IxDE/**` (enforced at compile time by `IxDE.Audit`).
- **Standard axioms only** (`⊆ [propext, Classical.choice, Quot.sound]`, enforced across
  all safe declarations in `IxDE/**` by `#guard_module_axioms_under IxDE` in `IxDE.Audit`).
- Shares the root workspace's `packagesDir` (`../.lake/packages`) so external packages are
  not re-fetched.

Build & verify from repository root:
  `lake -d IxDE build --wfail`
  `lake -d IxDE build --wfail IxDE IxDE.Audit`
  `lake -d IxDE exe ixde-ixondata-test`
  `lake -d IxDE exe ixde-store-test`
  `lake -d IxDE exe ixde-agentm-test`
  `lake -d IxDE exe ixde-ixns-test`
  `lake -d IxDE exe ixde-server-test`
  `lake -d IxDE exe ixde-apps-test`
  `lake -d IxDE exe ixde-git-test`
-/

package «ix-de» where
  version := v!"0.7.0"
  packagesDir := "../.lake/packages"
  allowNonModules := true
  moreLinkArgs :=
    if System.Platform.isLinux then
      #["-Wl,--allow-shlib-undefined", "-Wl,-rpath,$ORIGIN/../lib"]
    else #[]

require cryptix from "../../Cryptix"
require Blake3 from "../vendor/Blake3"
require batteries from git
  "https://github.com/leanprover-community/batteries" @ "v4.37.0"
require «batteries-recycling» from git
  "https://github.com/leanprover-community/batteries-recycling" @ "966bfe1e564821a4681a8cdf4573efdd074b8b63"
require «ix-ck» from "../IxCK"

-- POSIX `0o600` Unix-socket, `dup2(2,1)` FD hygiene, `O_NOFOLLOW`/`S_ISREG` `pread`,
-- `O_CREAT|O_EXCL|O_NOFOLLOW` `fsync`, and OS CSPRNG C shim compiled into `libixde_unix_c.a`.
target ixde_unix_o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "ixde_unix.o"
  let srcJob ← inputTextFile (pkg.dir / "IxDE" / "Server" / "ixde_unix.c")
  let leanIncludeDir ← getLeanIncludeDir
  let weakArgs := #["-fPIC", "-O2", "-Wall", "-Wextra", "-I", leanIncludeDir.toString]
  buildO oFile srcJob weakArgs #[] "cc" getLeanTrace

target ixde_unix_c pkg : System.FilePath := do
  let oJob ← ixde_unix_o.fetch
  let name := nameToStaticLib "ixde_unix_c"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

-- Non-default: resolves ONLY the lightweight upstream `Ix.*` modules imported by `IxDE.*`
-- (ZERO Mathlib, ZERO Rust archives!). `linter.deprecated` is silenced only on upstream `Ix`
-- (matching `IxCK`), while `IxDE` and `IxDETests` build under full `--wfail` strictness.
lean_lib Ix where
  srcDir := ".."
  leanOptions := #[⟨`linter.deprecated, false⟩]

def ixdeLeanOptions : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`warningAsError, true⟩
]

@[default_target]
lean_lib IxDE where
  roots := #[`IxDE]
  globs := #[.andSubmodules `IxDE]
  moreLinkObjs := #[ixde_unix_c]
  leanOptions := ixdeLeanOptions

@[default_target]
lean_lib IxDETests where
  roots := #[
    `IxDETests.IxonDataTest,
    `IxDETests.StoreTest,
    `IxDETests.AgentMTest,
    `IxDETests.IxNSTest,
    `IxDETests.ServerTest,
    `IxDETests.AppsTest,
    `IxDETests.GitTest
  ]
  moreLinkObjs := #[ixde_unix_c]
  leanOptions := ixdeLeanOptions

-- Canonical IxDE 0.7 CLI executables
@[default_target]
lean_exe «ixde-server» where
  root := `IxDE.Server.Main
  moreLinkObjs := #[ixde_unix_c]
  leanOptions := ixdeLeanOptions

@[default_target]
lean_exe «ixde-notary» where
  root := `IxDE.IxNS.NotaryMain
  moreLinkObjs := #[ixde_unix_c]
  leanOptions := ixdeLeanOptions

@[default_target]
lean_exe «ixde-git» where
  root := `IxDE.Git.Main
  moreLinkObjs := #[ixde_unix_c]
  leanOptions := ixdeLeanOptions

@[default_target]
lean_exe «ixde-console» where
  root := `IxDE.Console.Main
  moreLinkObjs := #[ixde_unix_c]
  leanOptions := ixdeLeanOptions

-- All 7 IxDE 0.7 test executables under the single unified Lakefile
@[default_target]
lean_exe «ixde-ixondata-test» where
  root := `IxDETests.IxonDataTest
  moreLinkObjs := #[ixde_unix_c]
  leanOptions := ixdeLeanOptions

@[default_target]
lean_exe «ixde-store-test» where
  root := `IxDETests.StoreTest
  moreLinkObjs := #[ixde_unix_c]
  leanOptions := ixdeLeanOptions

@[default_target]
lean_exe «ixde-agentm-test» where
  root := `IxDETests.AgentMTest
  moreLinkObjs := #[ixde_unix_c]
  leanOptions := ixdeLeanOptions

@[default_target]
lean_exe «ixde-ixns-test» where
  root := `IxDETests.IxNSTest
  moreLinkObjs := #[ixde_unix_c]
  leanOptions := ixdeLeanOptions

@[default_target]
lean_exe «ixde-server-test» where
  root := `IxDETests.ServerTest
  moreLinkObjs := #[ixde_unix_c]
  leanOptions := ixdeLeanOptions

@[default_target]
lean_exe «ixde-apps-test» where
  root := `IxDETests.AppsTest
  moreLinkObjs := #[ixde_unix_c]
  leanOptions := ixdeLeanOptions

@[default_target]
lean_exe «ixde-git-test» where
  root := `IxDETests.GitTest
  moreLinkObjs := #[ixde_unix_c]
  leanOptions := ixdeLeanOptions
