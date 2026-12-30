import IxCK.Fixtures.ByteAdmissionCore
import IxCK.Fixtures.CodecCore
import IxCK.Fixtures.CompilerTrustAndNestedBinder
import IxCK.Fixtures.InferFuel
import IxCK.Fixtures.ParserWork
import IxCK.Fixtures.Tier
import IxCK.Fixtures.Units

/-! # Compiled runner for `IxCK.Fixtures` (`ixck-fixture-tests`)

Executes all migrated runtime fixture suites natively and exits non-zero if any
check fails or any suite runs zero checks. -/

def main : IO UInt32 := do
  let suites : List (String × IO (Nat × Nat)) := [
    ("ByteAdmission", Tests.Ix.Kernel.ByteAdmission.runChecks),
    ("Codec", Tests.Ix.Kernel.Codec.runChecks),
    ("CompilerTrustAndNestedBinder", Tests.Ix.Kernel.CompilerTrustAndNestedBinder.runChecks),
    ("InferFuel", Tests.Ix.Kernel.InferFuelFixtures.runChecks),
    ("ParserWork", Tests.Ix.Kernel.ParserWork.runChecks),
    ("Tier", Tests.Ix.Kernel.TierFixtures.runChecks),
    ("Units", Tests.Ix.Kernel.UnitsFixtures.runChecks)
  ]
  let mut totalPassed := 0
  let mut totalFailed := 0
  let mut emptySuites : Array String := #[]
  for (name, run) in suites do
    let (passed, failed) ← run
    IO.println s!"[ixck-fixture-tests] {name}: {passed} passed, {failed} failed"
    if passed + failed == 0 then
      emptySuites := emptySuites.push name
    totalPassed := totalPassed + passed
    totalFailed := totalFailed + failed
  if !emptySuites.isEmpty then
    IO.eprintln s!"[ixck-fixture-tests] FAIL: empty suite(s): {", ".intercalate emptySuites.toList}"
    return 1
  if totalFailed > 0 then
    IO.eprintln s!"[ixck-fixture-tests] FAIL: {totalFailed} failed, {totalPassed} passed"
    return 1
  IO.println s!"[ixck-fixture-tests] PASS: {totalPassed} checks across {suites.length} suites"
  return 0
