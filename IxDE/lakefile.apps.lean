import Lake
open System Lake DSL

/-!
# IxDE Gate G5 Standalone Lakefile (`IxDE/lakefile.apps.lean`)

Builds and tests the Gate G5 application, UI, and trace-certification stack:
- `IxDE.Wiki` (`E9 18` `WikiPageOp`, `ixon://<128-hex>` citation verification, backlinks,
  ergonomic `/plans.ixon` + `/llms.txt`, proved copy-only `wikiPromote`)
- `IxDE.Issues` (`E9 19` fail-closed proof-gated `IssueOp` + `E9 1A` semantic 3-way
  `ReviewRecord` Case A–D over `IxDE.Store` + PQ sigs + candidate-only merge invariant)
- `IxDE.TraceCert` (progressive proof covers `a ≤ p ≤ c` over `E9 0B` `EventsLogEnvelope`,
  pure deterministic `verifyTraceKernel` → `F8 03` `HostAdmissionReceipt` + Option D2
  `< 500 KiB` `CertiWHIR` `F9 04`/`F9 05` statement bridge, ZERO Mathlib)
- `IxDE.Console` (closed-registry REPL/CLI renderer, `Ixsy` direct `IxON v6` viewer with
  Rule R1 `renderContext`, strict-CSP `127.0.0.1` read-only HTML projection)
- `IxDETests.AppsTest` (`ixde-apps-test`: axiom fences, zero-JSON import fence, full E2E
  and negative-control test runner)

Run from repository root:
  `lake -f IxDE/lakefile.apps.lean build --wfail`
  `lake -f IxDE/lakefile.apps.lean exe ixde-apps-test`
-/

package «ixde-apps» where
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

-- POSIX Unix-socket (`0o600`), `dup2(2,1)`, `fsync`, and `lstat` C shim used by `IxDE.Server`.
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

-- Non-default: resolves only the lightweight `Ix.*` modules imported by `IxDE.*`
-- (ZERO Mathlib!). `linter.deprecated` is silenced only on upstream `Ix`.
lean_lib Ix where
  leanOptions := #[⟨`linter.deprecated, false⟩]

@[default_target]
lean_lib IxDE where
  srcDir := "IxDE"
  roots := #[
    `IxDE.IxonData,
    `IxDE.PreIxon,
    `IxDE.Store,
    `IxDE.Elab,
    `IxDE.Server,
    `IxDE.AgentM,
    `IxDE.Infra,
    `IxDE.Wiki,
    `IxDE.Issues,
    `IxDE.TraceCert,
    `IxDE.Console
  ]
  globs := #[
    .andSubmodules `IxDE.IxonData,
    .andSubmodules `IxDE.PreIxon,
    .andSubmodules `IxDE.Store,
    .andSubmodules `IxDE.Elab,
    .andSubmodules `IxDE.Server,
    .andSubmodules `IxDE.AgentM,
    .andSubmodules `IxDE.Infra,
    .andSubmodules `IxDE.Wiki,
    .andSubmodules `IxDE.Issues,
    .andSubmodules `IxDE.TraceCert,
    .andSubmodules `IxDE.Console
  ]
  moreLinkObjs := #[ixde_unix_c]

@[default_target]
lean_lib IxDETests where
  srcDir := "IxDE"
  roots := #[`IxDETests.AppsTest]

@[default_target]
lean_exe «ixde-apps-test» where
  srcDir := "IxDE"
  root := `IxDETests.AppsTest
  moreLinkObjs := #[ixde_unix_c]
