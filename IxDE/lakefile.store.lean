import Lake
open System Lake DSL

/-!
# IxDE Gate G1 Standalone Lakefile (`IxDE/lakefile.store.lean`)

Builds and tests `IxDE.PreIxon`, `IxDE.Store` (upgraded to `64 B` `B2M16` +
`E9 1D` / `E9 0A` wire envelopes + `513 B` `Ix.Margin` proofs + `Std.HashMap`
indexed VCS store), and `IxDETests.StoreTest` without touching `IxDE/lakefile.lean`.

Run from repository root:
  `lake -f IxDE/lakefile.store.lean build --wfail`
  `lake -f IxDE/lakefile.store.lean exe ixde-store-test`
-/

package «ixde-store» where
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
require «ix-ck» from "IxCK"

-- Non-default: resolves only the `Ix.*` modules imported by `IxDE.*`
-- (`Ix.Address`, `Ix.TagRegistry`, `Ix.Version`, `Ix.Merkle`, `Ix.Margin`).
-- `linter.deprecated` is silenced only on upstream `Ix` (matching `IxCK`),
-- while `IxDE` and `IxDETests` build under full `--wfail` strictness.
lean_lib Ix where
  leanOptions := #[⟨`linter.deprecated, false⟩]

@[default_target]
lean_lib IxDE where
  srcDir := "IxDE"
  roots := #[`IxDE.PreIxon, `IxDE.Store]
  globs := #[.andSubmodules `IxDE.PreIxon, .andSubmodules `IxDE.Store]

@[default_target]
lean_lib IxDETests where
  srcDir := "IxDE"
  roots := #[`IxDETests.StoreTest]

@[default_target]
lean_exe «ixde-store-test» where
  srcDir := "IxDE"
  root := `IxDETests.StoreTest
