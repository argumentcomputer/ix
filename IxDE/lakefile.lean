import Lake
open System Lake DSL

/-!
# IxDE 0.7 ("Gauss") Package (`IxDE/lakefile.lean`)

Pure-Lean developer environment package built on top of `Ix 0.7`:
- Shares the root workspace's `packagesDir` (`../.lake/packages`) so no external
  dependencies are re-fetched.
- Zero JSON anywhere inside `IxDE/**` (enforced by `IxDE.Audit`).
- Standard axioms only (`[propext, Classical.choice, Quot.sound]`, enforced by `IxDE.Audit`).
-/

package «ix-de» where
  version := v!"0.7.0"
  packagesDir := "../.lake/packages"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

require ix from ".."

@[default_target]
lean_lib IxDE where
  roots := #[`IxDE]

lean_lib IxDETests where
  roots := #[`IxDETests.IxonDataTest]

lean_exe «ixde-tests» where
  root := `IxDETests.IxonDataTest
