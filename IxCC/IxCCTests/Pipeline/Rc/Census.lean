import IxCC.Recheck.Rc.Produce

/-! # Memory-policy census of the in-tree closures

Every closure the repository ships for a benchmark or RC fixture, with the memory policy
`--rc auto` gives it. Plain RC is the only policy that survives; `expectedNonRc` lists, by name,
each row that today compiles under another policy (zero RC, or the immortal fallback after a
plain-RC refusal). The check is exact both ways: a row outside the list that leaves plain RC
fails, and so does a listed row that has reached plain RC (the list must shrink with it). Once
`--rc auto` means plain RC the list is empty.

Rows marked `full` run the whole `RcReplay.produceAuto` (which is what reaches the immortal
fallback); the others compute the selection only (`RcReplay.autoPolicy`), which is what decides
zero RC. -/

set_option autoImplicit false
namespace IxCCTests.Pipeline.Rc.Census
open IxCC

inductive Policy where
  | plainRc | zeroRc | immortal | refused (code : String)
  deriving BEq, Repr

def Policy.render : Policy → String
  | .plainRc => "plain RC" | .zeroRc => "zero RC" | .immortal => "immortal fallback"
  | .refused code => s!"refused {code}"

structure Row where
  name : String
  closure : String
  equations : String
  root : String
  /-- Run `produceAuto` rather than the selection alone. -/
  full : Bool := false

def k1 (name : String) : Row :=
  { name, closure := s!"fixtures/ixon-v4/bench-k1/{name}.ixe",
    equations := s!"fixtures/ixon-v4/bench-k1/{name}.equations.json", root := "entry" }

def ownership (name : String) : Row :=
  { name, closure := s!"fixtures/ownership/{name}.ixe",
    equations := s!"fixtures/ownership/{name}.equations.json", root := "entry" }

def rcFixture (dir root : String) (full : Bool) : Row :=
  { name := s!"rc/{dir} {root}", closure := s!"fixtures/rc/{dir}/anonymous.ixe",
    equations := s!"fixtures/rc/{dir}/consumer.equations.json", root, full }

def rows : List Row :=
  ["fib", "sum-loop", "ackermann", "tak", "gcd", "collatz", "prime-count", "even-odd", "sfib"].map k1 ++
  ["OS01-plain", "OS01-annotated", "OS02-plain", "OS03-plain", "OS03-annotated", "OS03b-plain",
   "OS03b-annotated", "OS14-plain", "OS16-plain", "OS22-plain"].map ownership ++
  [rcFixture "deep" "IxCCTests.Cert.Deep.deep240" true,
   rcFixture "deep" "IxCCTests.Cert.Deep.deep168" true,
   rcFixture "budget" "IxCCTests.Own.Budget.fanUnder" false,
   rcFixture "budget" "IxCCTests.Own.Budget.fanOver" false,
   rcFixture "real-source" "IxCCTests.Own.H0.reverseList" true,
   rcFixture "real-source" "IxCCTests.Own.H0.reverseRepeated" true,
   rcFixture "real-source" "IxCCTests.Own.H0.sharedReverse" true]

/-- Rows that compile under a policy other than plain RC today, with that policy. -/
def expectedNonRc : List (String × Policy) :=
  ["fib", "sum-loop", "ackermann", "tak", "gcd", "collatz", "prime-count", "even-odd",
   "sfib"].map (·, .zeroRc) ++
  ["OS01-plain", "OS01-annotated", "OS02-plain", "OS03-plain", "OS03-annotated", "OS03b-plain",
   "OS03b-annotated", "OS14-plain", "OS22-plain"].map (·, .zeroRc) ++
  [("rc/deep IxCCTests.Cert.Deep.deep240", .immortal)]

def observe (row : Row) : IO Policy := do
  let bytes ← IO.FS.readBinFile row.closure
  let eqs ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile row.equations))
  let inp ← IO.ofExcept ((Recheck.ingress bytes eqs [row.root]).mapError (·.message))
  let cfg : Recheck.Config := { names := [row.root] }
  if row.full then
    match Recheck.RcReplay.produceAuto cfg inp with
    | .ok (.plainRc ..) => pure .plainRc
    | .ok (.zeroRc ..) => pure .zeroRc
    | .ok (.immortal ..) => pure .immortal
    | .error e => pure (.refused e.code)
  else
    match Recheck.RcReplay.produceFir (cfg.forInput inp) inp with
    | .error e => pure (.refused e.code)
    | .ok front => pure (match Recheck.RcReplay.autoPolicy front with
      | .plainRc => .plainRc
      | .zeroRc => .zeroRc)

def run : IO Unit := do
  let mut failures : List String := []
  for row in rows do
    let got ← observe row
    let want := ((expectedNonRc.find? (·.1 == row.name)).map (·.2)).getD .plainRc
    if got == want then
      let tag := if want == .plainRc then "PASS" else "XFAIL"
      IO.println s!"{tag} {row.name}: {got.render}"
    else
      failures := failures ++ [s!"{row.name}: {got.render}, expected {want.render}"]
  for (name, _) in expectedNonRc do
    unless rows.any (·.name == name) do
      failures := failures ++ [s!"{name}: listed in expectedNonRc but not a census row"]
  unless failures.isEmpty do
    throw (IO.userError ("FAIL census:\n" ++ "\n".intercalate failures))

end IxCCTests.Pipeline.Rc.Census
