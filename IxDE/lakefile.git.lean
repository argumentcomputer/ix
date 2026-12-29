import Lake
open System Lake DSL

/-!
# IxDE Gate G6 Pure Lean `IxDE.Git` Standalone Lakefile (`IxDE/lakefile.git.lean`)

Builds and tests the 100% pure Lean `IxDE.Git` package (Option B replacement for
`crates/ixde-git`, ZERO Mathlib, ZERO JSON, `--wfail`, Peak RSS < 8 GiB):
- `IxDE.Git.Plumbing`: direct-`argv` binary-safe real-`git` plumbing (`sha256`/`sha1`,
  `reftable`/`files`, atomic CAS `update-ref --stdin`, `cat-file` (`--batch`, `-t`, `-s`),
  `hash-object`, `mktree`, `commit-tree`, `ls-tree`, `for-each-ref`, `rev-parse`,
  `fsck --full --strict`)
- `IxDE.Git.B2M16Stream`: pure Lean streaming `16 KiB` `B2M16` + `E9 08` outboard codec &
  `O(log N)`-stack verifier built on `Ix.Address.B2M16`
- `IxDE.Git.ObjectStore`: Class-Based 3B Git-Diet (`anchored` | `all` | `none`, closing `P2-12`),
  exact `152 B` `E9 03` `IXPT v1.0` binary pointer codec, `LocalV10Hydrator` (`IxStore v10`),
  and `2+2+124` sharded `refs/ix/store/v1.0/objects` CAS
- `IxDE.Git.OrphanRefs`: atomic CAS orphan/headless refs (`refs/ixde/wiki`, `refs/ixde/issues`,
  `refs/ixde/agents/<id>`, `refs/ixde/ns`, `refs/ixde/op-log`) directly reusing Lean's
  canonical `IxDE.{Store,Wiki,Issues,AgentM,IxNS}` codecs
- `IxDE.Git.Cli` (`ixde-git` executable)
- `IxDE.Git.Proof`: kernel-checked soundness theorems, `#guard_module_axioms_under IxDE.Git`,
  `#guard_msgs in #print axioms`, and compile-time Zero-JSON import fence
- `IxDETests.GitTest` (`ixde-git-test` executable)

Run from repository root:
  `lake -f IxDE/lakefile.git.lean build --wfail`
  `lake -f IxDE/lakefile.git.lean exe ixde-git-test`
-/

package «ixde-git» where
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

-- POSIX `O_NOFOLLOW`/`S_ISREG` `pread`, `O_CREAT|O_EXCL|O_NOFOLLOW` `fsync`, and CSPRNG C shim.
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
    `IxDE.PreIxon.Core,
    `IxDE.Store.Core,
    `IxDE.Store.WorkspaceRevision,
    `IxDE.Server.Unix,
    `IxDE.Elab,
    `IxDE.AgentM,
    `IxDE.TraceCert,
    `IxDE.Wiki,
    `IxDE.Issues,
    `IxDE.IxNS.Hcbpt,
    `IxDE.IxNS.Types,
    `IxDE.Git
  ]
  globs := #[
    .andSubmodules `IxDE.IxonData,
    .one `IxDE.PreIxon.Core,
    .one `IxDE.Store.Core,
    .one `IxDE.Store.WorkspaceRevision,
    .one `IxDE.Server.Unix,
    .andSubmodules `IxDE.Elab,
    .andSubmodules `IxDE.AgentM,
    .andSubmodules `IxDE.TraceCert,
    .andSubmodules `IxDE.Wiki,
    .andSubmodules `IxDE.Issues,
    .one `IxDE.IxNS.Hcbpt,
    .one `IxDE.IxNS.Types,
    .andSubmodules `IxDE.Git
  ]
  moreLinkObjs := #[ixde_unix_c]

@[default_target]
lean_lib IxDETests where
  srcDir := "IxDE"
  roots := #[`IxDETests.GitTest]

@[default_target]
lean_exe «ixde-git» where
  srcDir := "IxDE"
  root := `IxDE.Git.Cli
  moreLinkObjs := #[ixde_unix_c]

@[default_target]
lean_exe «ixde-git-test» where
  srcDir := "IxDE"
  root := `IxDETests.GitTest
  moreLinkObjs := #[ixde_unix_c]
