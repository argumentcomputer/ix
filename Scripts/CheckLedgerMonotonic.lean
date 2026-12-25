/-! # Monotonicity Guard for `Ix/Ledger/AcceptPaths.lean` Ratchets (`Scripts/CheckLedgerMonotonic.lean`)

Diffs every `def max<Name> : Nat := <val>` baseline ceiling in `Ix/Ledger/AcceptPaths.lean`
against a base git revision (`args[0]`, else `$BASE_SHA`, else `HEAD~1`), failing closed if:
1. the current `Ix/Ledger/AcceptPaths.lean` defines zero `max*` constants;
2. any `max*` constant present in the base revision was deleted; or
3. any `max*` constant present in the base revision increased (`curVal > baseVal`).

If the base revision predates the ratchet constants (zero `max*` constants in base), reports
the newly introduced baseline ceilings and exits `0`.

Zero external imports: runs directly under bare `lean --run`.

Usage:
  `lean --run Scripts/CheckLedgerMonotonic.lean [BASE_SHA]`
  `lean --run Scripts/CheckLedgerMonotonic.lean --self-test`
-/

namespace CheckLedgerMonotonic

private def ledgerRelPath : String := "Ix/Ledger/AcceptPaths.lean"

/-- Parse every line of the form `def max<Name> : Nat := <digits>` into `(name, value)`. -/
def parseMaxConstants (src : String) : Array (String × Nat) := Id.run do
  let mut out : Array (String × Nat) := #[]
  for raw in src.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.startsWith "def max" then
      let rest := (line.drop 4).toString
      let toks := (rest.splitOn " ").filter (!·.isEmpty)
      match toks with
      | name :: ":" :: "Nat" :: ":=" :: valStr :: _ =>
        let cleanVal := String.ofList (valStr.toList.takeWhile Char.isDigit)
        if let some v := cleanVal.toNat? then
          out := out.push (name, v)
      | _ => pure ()
  return out

/-- Pure comparison of base ceilings against current ceilings. -/
def checkMonotonic (base current : Array (String × Nat)) : Except String String := do
  if current.isEmpty then
    throw s!"{ledgerRelPath}: found zero `def max* : Nat := ...` ratchet constants"
  if base.isEmpty then
    return s!"baseline introduced ({current.size} ratchet ceiling(s))"
  let mut errs : Array String := #[]
  for (name, baseVal) in base do
    match current.find? (·.1 == name) with
    | none =>
      errs := errs.push s!"ratchet `{name}` deleted (was {baseVal})"
    | some (_, curVal) =>
      if curVal > baseVal then
        errs := errs.push s!"ratchet `{name}` increased: {baseVal} -> {curVal}"
  unless errs.isEmpty do
    throw ("\n".intercalate errs.toList)
  let decreased := base.foldl (init := 0) fun acc (name, baseVal) =>
    match current.find? (·.1 == name) with
    | some (_, curVal) => if curVal < baseVal then acc + 1 else acc
    | none => acc
  return s!"{base.size} base ceiling(s) checked, {current.size} current ceiling(s), {decreased} tightened"

def selfTest : IO Unit := do
  let baseSrc :=
    "def maxPendingRelease : Nat := 29\n" ++
    "def maxHypRecursion : Nat := 10\n"
  let base := parseMaxConstants baseSrc
  unless base == #[("maxPendingRelease", 29), ("maxHypRecursion", 10)] do
    throw <| IO.userError s!"self-test failed: parseMaxConstants got {base.toList}"
  -- Positive: equal and tightened
  let tight := parseMaxConstants
    "def maxPendingRelease : Nat := 28\ndef maxHypRecursion : Nat := 10\ndef maxNew : Nat := 5\n"
  match checkMonotonic base tight with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"self-test rejected tightened ceilings: {e}"
  -- Positive: baseline introduction (empty base)
  match checkMonotonic #[] tight with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"self-test rejected empty base intro: {e}"
  -- Negative: increased ceiling must fail
  let worse := parseMaxConstants
    "def maxPendingRelease : Nat := 30\ndef maxHypRecursion : Nat := 10\n"
  match checkMonotonic base worse with
  | .ok _ => throw <| IO.userError "self-test missed increased ceiling maxPendingRelease 29 -> 30"
  | .error _ => pure ()
  -- Negative: deleted ceiling must fail
  let dropped := parseMaxConstants "def maxPendingRelease : Nat := 29\n"
  match checkMonotonic base dropped with
  | .ok _ => throw <| IO.userError "self-test missed deleted ceiling maxHypRecursion"
  | .error _ => pure ()
  -- Negative: empty current must fail
  match checkMonotonic base #[] with
  | .ok _ => throw <| IO.userError "self-test missed empty current file"
  | .error _ => pure ()

private def resolveBaseRef? (args : List String) : IO (Option String) := do
  match args with
  | [sha] => return some sha
  | [] =>
    if let some sha ← IO.getEnv "BASE_SHA" then
      let s := sha.trimAscii.toString
      if !s.isEmpty then return some s
    let out ← IO.Process.output {
      cmd := "git", args := #["rev-parse", "--verify", "HEAD~1"]
    }
    if out.exitCode == 0 then
      return some out.stdout.trimAscii.toString
    return none
  | _ => throw <| IO.userError "usage: lean --run Scripts/CheckLedgerMonotonic.lean [BASE_SHA | --self-test]"

private def gitShow? (ref path : String) : IO (Option String) := do
  let out ← IO.Process.output { cmd := "git", args := #["show", s!"{ref}:{path}"] }
  if out.exitCode == 0 then return some out.stdout else return none

end CheckLedgerMonotonic

def main (args : List String) : IO UInt32 := do
  CheckLedgerMonotonic.selfTest
  if args == ["--self-test"] then
    IO.println "[ledger-monotonic] self-test passed."
    return 0
  let currentSrc ← IO.FS.readFile "Ix/Ledger/AcceptPaths.lean"
  let current := CheckLedgerMonotonic.parseMaxConstants currentSrc
  let baseRef? ← CheckLedgerMonotonic.resolveBaseRef? args
  let base ← match baseRef? with
    | none => pure #[]
    | some ref =>
      match ← CheckLedgerMonotonic.gitShow? ref "Ix/Ledger/AcceptPaths.lean" with
      | some src => pure (CheckLedgerMonotonic.parseMaxConstants src)
      | none => pure #[]
  match CheckLedgerMonotonic.checkMonotonic base current with
  | .ok msg =>
    let refLabel := baseRef?.getD "<none>"
    IO.println s!"[ledger-monotonic] OK (vs {refLabel}): {msg}"
    return 0
  | .error err =>
    IO.eprintln s!"[ledger-monotonic] FAILED:\n{err}"
    return 1
