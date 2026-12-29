import Lake
open System Lake DSL

/-!
# IxDE Gate G2 Standalone Lakefile (`IxDE/lakefile.server.lean`)

Builds and tests `IxDE.Elab` (`PreIxonBridge`, `WarmEnv`, `ProofOps`),
`IxDE.Server` (`Unix`, `Proto`, `Safety`, `Journal`, `Goals`, `Dispatcher`, `Main`),
the `ixde-server` binary, and `IxDETests.ServerTest` (`ixde-server-test`)
without modifying `IxDE/lakefile.lean` or `IxDE/lakefile.store.lean`.

Run from repository root:
  `lake -f IxDE/lakefile.server.lean build --wfail`
  `lake -f IxDE/lakefile.server.lean exe ixde-server-test`
-/

package «ixde-server» where
  version := v!"0.7.0"
  allowNonModules := true
  moreLinkArgs :=
    if System.Platform.isLinux then
      #["-Wl,--allow-shlib-undefined", "-Wl,-rpath,$ORIGIN/../lib"]
    else #[]

require cryptix from "../Cryptix"
require Blake3 from "vendor/Blake3"
require batteries from git
  "https://github.com/leanprover-community/batteries" @ "v4.37.0"
require «batteries-recycling» from git
  "https://github.com/leanprover-community/batteries-recycling" @ "966bfe1e564821a4681a8cdf4573efdd074b8b63"
require «ix-ck» from "IxCK"

-- POSIX Unix-socket (`0o600`), `dup2(2,1)` stdout isolation, `fsync`, and `lstat`
-- C shim compiled directly into `libixde_unix_c.a`.
target ixde_unix_o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "ixde_unix.o"
  let srcJob ← inputTextFile (pkg.dir / "IxDE" / "IxDE" / "Server" / "ixde_unix.c")
  let leanIncludeDir ← getLeanIncludeDir
  let weakArgs := #["-fPIC", "-O2", "-Wall", "-Wextra", "-I", leanIncludeDir.toString]
  buildO oFile srcJob weakArgs #[] "cc" getLeanTrace

target ixde_unix_c pkg : System.FilePath := do
  let oJob ← ixde_unix_o.fetch
  let name := nameToStaticLib "ixde_unix_c"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

-- Non-default: resolves only the `Ix.*` modules imported by `IxDE.*`.
-- `linter.deprecated` is silenced only on upstream `Ix` (matching `IxCK` & `lakefile.store.lean`),
-- while `IxDE` and `IxDETests` build under full `--wfail` strictness.
lean_lib Ix where
  leanOptions := #[⟨`linter.deprecated, false⟩]

@[default_target]
lean_lib IxDE where
  srcDir := "IxDE"
  roots := #[`IxDE.IxonData, `IxDE.PreIxon, `IxDE.Store, `IxDE.Elab, `IxDE.Server]
  globs := #[
    .andSubmodules `IxDE.IxonData,
    .andSubmodules `IxDE.PreIxon,
    .andSubmodules `IxDE.Store,
    .andSubmodules `IxDE.Elab,
    .andSubmodules `IxDE.Server
  ]
  moreLinkObjs := #[ixde_unix_c]

@[default_target]
lean_lib IxDETests where
  srcDir := "IxDE"
  roots := #[`IxDETests.ServerTest]

@[default_target]
lean_exe «ixde-server» where
  srcDir := "IxDE"
  root := `IxDE.Server.Main
  moreLinkObjs := #[ixde_unix_c]

@[default_target]
lean_exe «ixde-server-test» where
  srcDir := "IxDE"
  root := `IxDETests.ServerTest
  moreLinkObjs := #[ixde_unix_c]
