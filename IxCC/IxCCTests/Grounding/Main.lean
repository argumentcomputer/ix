import IxCCTests.Grounding.Run
import IxCCTests.Grounding.NoCanon
import IxCCTests.Grounding.Zeta
import IxCCTests.Grounding.GradedHead
import IxCCTests.Grounding.CaseEmpty
import IxCCTests.Grounding.LetClo
import IxCCTests.Grounding.LetWit
import IxCCTests.Grounding.Words
import IxCCTests.Grounding.Pc
import IxCCTests.Grounding.NatLib
import IxCCTests.Grounding.Pipeline
import IxCCTests.Grounding.StatementWords
import IxCCTests.Grounding.LetTyped
import IxCCTests.Grounding.WordParams
import IxCCTests.Grounding.Strings
import IxCCTests.Grounding.NatRep

/-- `tests-grounding` runs the grounding check on the committed closures, with its negative
controls (`IxCCTests.Grounding.Run`), the canonicity-free family's decided fact on the
accepted corpus closures (`IxCCTests.Grounding.NoCanon`), step C's `let` cases on the corpus
closures the check still refuses and planted on `fib` (`IxCCTests.Grounding.Zeta`), and step 1b's
per-spine decision on every committed closure the measurements load, with its planted controls
(`IxCCTests.Grounding.GradedHead`), and step E0's `case` entry of kind `empty` on `resource`, with
its controls (`IxCCTests.Grounding.CaseEmpty`), and step C's closure-capture `let` on `arity` and
`closures` (`IxCCTests.Grounding.LetClo`), and the witness shape of a deep `let` (the minor-premise
shape) on the corpus, `closures` and `src-words`, with its controls
(`IxCCTests.Grounding.LetWit`), and the word family (step W) on `grounding/words` and `src-words`,
with its controls (`IxCCTests.Grounding.Words`), and the Pc family (step Pc: `PUnit.casesOn` at its
ordinary instances) on the corpus and `closures`, with its controls (`IxCCTests.Grounding.Pc`), and
string literals on `strings05` with a mismatched-pin control (`IxCCTests.Grounding.Strings`).

`tests-grounding canonical-str` reports, per root, whether `checkCanonical`'s string-literal clause
alone refuses it (`IxCCTests.Grounding.Strings.canonProbe`); it asserts nothing.

`tests-grounding strings-cost` reports the literal part's own time per closure
(`IxCCTests.Grounding.Strings.cost`); it asserts nothing.

`tests-grounding natrep CLOSURE EQUATIONS NOZERO` runs instead the representation primitives'
gate on a closure carrying their canonical equations and one without the zero equation (`IxCCTests.Grounding.NatRep`).

`tests-grounding pipeline` runs instead the report of the pipeline's grounding check
(`IxCC.Correct.groundCheck`) on every committed root (`IxCCTests.Grounding.Pipeline`); it asserts
nothing. -/
def main (args : List String) : IO UInt32 := do
  if args == ["pipeline"] then
    let _ ← IxCCTests.Grounding.Pipeline.run
    return 0
  if args == ["natlib"] then
    let ok ← IxCCTests.Grounding.NatLib.run
    return if ok then 0 else 1
  if args == ["word-params"] then
    let ok ← IxCCTests.Grounding.WordParams.run
    return if ok then 0 else 1
  if args == ["strings"] then
    let ok ← IxCCTests.Grounding.Strings.run
    return if ok then 0 else 1
  if args == ["canonical-str"] then
    IxCCTests.Grounding.Strings.canonProbe
    return 0
  if args == ["strings-cost"] then
    IxCCTests.Grounding.Strings.cost
    return 0
  if let ["natrep", closure, eqs, noZero] := args then
    let ok ← IxCCTests.Grounding.NatRep.run closure eqs noZero
    return if ok then 0 else 1
  if args == ["statement-words"] then
    let ok ← IxCCTests.Grounding.StatementWords.run
    return if ok then 0 else 1
  if args == ["dead-let"] then
    let ok ← IxCCTests.Grounding.LetTyped.runDeadLetUnit
    return if ok then 0 else 1
  let ok1 ← IxCCTests.Grounding.run
  let ok2 ← IxCCTests.Grounding.NoCanon.run
  let ok3 ← IxCCTests.Grounding.Zeta.run
  let ok4 ← IxCCTests.Grounding.GradedHead.run
  let ok5 ← IxCCTests.Grounding.CaseEmpty.run
  let ok6 ← IxCCTests.Grounding.LetClo.run
  let ok7 ← IxCCTests.Grounding.LetWit.run
  let ok8 ← IxCCTests.Grounding.Words.run
  let ok9 ← IxCCTests.Grounding.Pc.run
  let ok10 ← IxCCTests.Grounding.NatLib.run
  let ok11 ← IxCCTests.Grounding.StatementWords.run
  let ok12 ← IxCCTests.Grounding.LetTyped.run
  let ok13 ← IxCCTests.Grounding.WordParams.run
  let ok14 ← IxCCTests.Grounding.Strings.run
  return if ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8 && ok9 && ok10 && ok11 && ok12 && ok13
    && ok14 then 0 else 1
