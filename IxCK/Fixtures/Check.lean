/-! # Runtime check helper for `IxCK.Fixtures`

Zero-dependency assertion harness used by `IxCK.Fixtures.*` so fixture checks
compile to native code (`ixck-fixture-tests`) rather than running in the Lean
bytecode interpreter during `lake -d IxCK build`. -/

namespace Tests.Ix.Kernel.Fixtures

/-- Run a single named Boolean check, reporting failures to stderr. -/
def check (suite name : String) (ok : Bool) : IO Bool := do
  if ok then
    return true
  else
    IO.eprintln s!"FAIL [{suite}] {name}"
    return false

/-- Mutable tally for a fixture suite's runtime checks. -/
structure Runner where
  suite : String
  passed : IO.Ref Nat
  failed : IO.Ref Nat

/-- Create a fresh runner for `suite`. -/
def Runner.new (suite : String) : IO Runner :=
  return { suite, passed := ← IO.mkRef 0, failed := ← IO.mkRef 0 }

/-- Record one Boolean check. -/
def Runner.check (r : Runner) (name : String) (ok : Bool) : IO Unit := do
  if ← Tests.Ix.Kernel.Fixtures.check r.suite name ok then
    r.passed.modify (· + 1)
  else
    r.failed.modify (· + 1)

/-- Record one decidable `Prop` check (exact runtime equivalent of `#guard`). -/
def Runner.checkProp (r : Runner) (name : String) (p : Prop) [Decidable p] : IO Unit :=
  r.check name (decide p)

/-- Return `(passed, failed)` for the suite. -/
def Runner.finish (r : Runner) : IO (Nat × Nat) :=
  return (← r.passed.get, ← r.failed.get)

end Tests.Ix.Kernel.Fixtures
