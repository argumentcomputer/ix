import Lake
open Lake DSL

/-! The mode lane's tests, kernel package only (see README.md): the differential
tester `difftest` and the compiled unit/finding suite `mode-repair-tests`, built
against this tree's `IxCK` package. -/

package «mode-repair-tests»

require «ix-ck» from "../IxCK"

lean_lib DiffTest where
  roots := #[`DiffTest.Hyp, `DiffTest.Gen]

@[default_target]
lean_exe difftest where
  root := `DiffTest.Main

@[default_target]
lean_exe «mode-repair-tests» where
  root := `Main
