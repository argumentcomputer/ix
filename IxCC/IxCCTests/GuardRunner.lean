/-! # Zero-dependency runtime guard runner for `IxCCTests` (`tests-guards`)

Compiles migrated `#guard` and `#eval` checks into native code executed by
`tests-guards` instead of running in Lean's bytecode interpreter during builds. -/

set_option compiler.extract_closed false

namespace IxCCTests.GuardRunner

/-- Run a single named Boolean check, reporting failures to stderr. -/
def check (suite name : String) (ok : Bool) : IO Bool := do
  if ok then
    return true
  else
    IO.eprintln s!"FAIL [{suite}] {name}"
    return false

/-- Mutable tally for a compiled test suite's runtime checks. -/
structure Runner where
  suite : String
  passed : IO.Ref Nat
  failed : IO.Ref Nat

/-- Create a fresh runner for `suite`. -/
def Runner.new (suite : String) : IO Runner :=
  return { suite, passed := ← IO.mkRef 0, failed := ← IO.mkRef 0 }

/-- Record one Boolean check (exact runtime equivalent of `#guard expr` for `Bool`). -/
def Runner.check (r : Runner) (name : String) (ok : Bool) : IO Unit := do
  if ← IxCCTests.GuardRunner.check r.suite name ok then
    r.passed.modify (· + 1)
  else
    r.failed.modify (· + 1)

/-- Record one decidable `Prop` check (exact runtime equivalent of `#guard prop`). -/
def Runner.checkProp (r : Runner) (name : String) (p : Prop) [Decidable p] : IO Unit :=
  r.check name (decide p)

/-- Run an `IO Unit` test action that throws on failure (exact runtime equivalent of `#eval run`). -/
def Runner.checkIO (r : Runner) (name : String) (action : IO Unit) : IO Unit := do
  try
    action
    r.passed.modify (· + 1)
  catch e =>
    IO.eprintln s!"FAIL [{r.suite}] {name}: {e}"
    r.failed.modify (· + 1)

/-- Return `(passed, failed)` for the suite. -/
def Runner.finish (r : Runner) : IO (Nat × Nat) :=
  return (← r.passed.get, ← r.failed.get)

end IxCCTests.GuardRunner
