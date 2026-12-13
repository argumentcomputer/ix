import IxCCTests.Src.Rules
import IxCCTests.Src.Table
import IxCCTests.Src.SharedTerms
import IxCCTests.Src.Runs
import IxCCTests.Src.Differential
import IxCCTests.Src.Pins
import IxCCTests.Src.Diagnostics
import IxCCTests.Src.Bench
import IxCCTests.Src.SortPoly
import IxCCTests.Src.StepCounts
import IxCCTests.Src.WordRules
import IxCCTests.Src.Words
import IxCCTests.Src.StatementWords

/-! The `tests-src` suite: rules, the K1 table, K1 runs
on the eqn route, the native differential, pins, diagnostics, sort-polymorphic
code at `Sort 0` (level-exact relevance, D18), and the
bench-k1 entries, pinned step counts, the fixed-width words' meaning against Lean's
(`Words`), and F6w against the reference bodies on the words fixture (`WordRules`, two loads of
the fixture and 21,996 harness cases, about 5 s). `tests-src --words` runs `Words` and
`WordRules` alone, each phase timed. `tests-src-slow` adds `ack 3 10` and `fib 30` without
primitives. -/

namespace IxCCTests.Src.Run

open IxCC IxCC.Src IxCCTests.Src

def part (a : Assert) (label : String) (action : IO Unit) : IO Unit := do
  let before ← a.get
  let ((), ms) ← timed action
  IO.println s!"  {label}: {(← a.get) - before} assertions, {ms} ms"
  (← IO.getStdout).flush

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--entry", name] =>
    IO.println (← Bench.runEntry name)
    return 0
  | ["--words"] =>
    -- the fixed-width words' parts alone, with each phase timed
    let a ← IO.mkRef 0
    Words.run a
    for line in ← WordRules.run a (verbose := true) do IO.println s!"    {line}"
    IO.println s!"tests-src --words: {← a.get} assertions passed"
    return 0
  | ["--statement-words"] =>
    let a ← IO.mkRef 0
    for line in ← StatementWords.run a do IO.println s!"    {line}"
    IO.println s!"tests-src --statement-words: {← a.get} assertions passed"
    return 0
  | _ => pure ()
  let a ← IO.mkRef 0
  try
    IO.println "tests-src"
    part a "rules and eval_mono" (Rules.run a)
    part a "table on K1" (Table.run a)
    part a "K1 on the eqn route" do
      for r in ← Runs.eqnRoute a do
        IO.println s!"    {r.label} = {r.expected} in {r.ms} ms (clock 16 × {r.calls} Lean calls)"
    part a "least clocks" do
      for line in ← Runs.clockRatios do IO.println s!"    {line}"
    part a "fallback route" do
      for line in ← Runs.fallback a do IO.println s!"    {line}"
    part a "step counts" do
      for line in ← StepCounts.run a do IO.println s!"    {line}"
    part a "differential against native Lean" (Differential.run a)
    part a "pins" (Pins.run a)
    part a "fixed-width words against Lean" (Words.run a)
    part a "fixed-width word rule (F6w) on the words fixture" do
      for line in ← WordRules.run a do IO.println s!"    {line}"
    part a "limb components named by statement (stage W-a)" do
      for line in ← StatementWords.run a do IO.println s!"    {line}"
    part a "diagnostics" do
      Diagnostics.run a
      for line in ← Diagnostics.ixFixture a do IO.println s!"    {line}"
    part a "sort polymorphism at Sort 0" do
      for line in ← SortPoly.run a do IO.println s!"    {line}"
    part a "bench-k1 entries" do
      for line in ← Bench.run a (← IO.appPath) do IO.println s!"    {line}"
    IO.println s!"tests-src: {← a.get} assertions passed"
    return 0
  catch e =>
    IO.eprintln s!"tests-src: FAILED after {← a.get} assertions: {e}"
    return 1

/-- Rows over the 60 s budget, recorded as a coverage
change: `ack 3 10` on the eqn route and `fib 30` with no primitives. -/
def slow (_args : List String) : IO UInt32 := do
  let a ← IO.mkRef 0
  try
    let l ← loadK1
    let (v, calls) := Runs.ackCalls 3 10
    let row ← Runs.runRow a l "K1.ack" [3, 10] v calls
    IO.println s!"  {row.label} = {row.expected} in {row.ms} ms"
    let np ← loadK1 { table := { prims := [] } }
    let row ← Runs.runRow a np "K1.fib" [30] 832040 (Runs.fibCalls 30) (budget := 1 <<< 40)
    IO.println s!"  noPrims {row.label} = {row.expected} in {row.ms} ms"
    IO.println s!"tests-src-slow: {← a.get} assertions passed"
    return 0
  catch e =>
    IO.eprintln s!"tests-src-slow: FAILED after {← a.get} assertions: {e}"
    return 1

end IxCCTests.Src.Run
