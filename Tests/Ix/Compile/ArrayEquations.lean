import Ix.Meta
import Ix.Compile.Equations
import LSpec

/-!
  The stored equations of the pinned `Array` operations, and the `List` helpers, that
  `ix compile` adds with the word equations (`Ix.Compile.ArrayEquations`).

  Every equation and every helper elaborates, as a theorem checked by Lean's kernel, in the
  environment of a file that imports nothing but Lean's library. On a source whose root builds an
  array, pushes to it, reads its size and reads an element in range (`a[i]'h`, `Array.getInternal`),
  `close` adds exactly the theorems of the operations the root reaches outside theorems and the
  fourteen helpers, and the output's `theorems` list names each operation's with kind `array`.

  **Programs without arrays are undisturbed**: on a source without arrays, on one with words
  but no arrays, and on a `for` loop over a range (whose loop carries an `autoParam` whose tactic
  syntax, a `Lean.Syntax` constant, builds arrays), the closure holds no `IxArrayEquations`
  constant and the output no `array` proposal, and a `panic!` (whose message ends in
  `ByteArray.push`, a primitive of the consumer) reaches no array operation; the arrays step adds a seed only when an `Array` operation is reached
  (`ArrayEquations.neededFor` is empty otherwise), so such a closure, and the `.ixe` and sidecar
  written from it, are what they were before the step existed. With words off, the array source
  gets nothing either.
-/

open Lean LSpec

namespace Tests.Ix.Compile.ArrayEquations

def arraySource : String := "namespace ArrayFixture

def entry (n : Nat) : Nat :=
  let a : Array Nat := ((Array.emptyWithCapacity 4).push n).push (n + 1)
  if h : 1 < a.size then a[1]'h + a.size else 0

end ArrayFixture
"

def plainSource : String := "namespace PlainFixture

def entry (a b : Nat) : Nat := a + b

end PlainFixture
"

/-- A `for` loop over a range: its `forIn'` loop carries an `autoParam` whose tactic's syntax
constant (of type `Lean.Syntax`) builds arrays; no array runs. -/
def rangeSource : String := "namespace RangeFixture

def entry (limit : Nat) : Nat := Id.run do
  let mut s := 0
  for n in [1:limit] do
    s := s + n
  return s

end RangeFixture
"

/-- A `panic!` (`List.head!`): its message reaches `Nat.repr`, `String.ofList` and
`List.toByteArray`, which ends in `ByteArray.push`, a primitive of the consumer whose body (which
pushes to an array) never runs. -/
def panicSource : String := "namespace PanicFixture

def entry (n : Nat) : Nat := [n, n + 1].head!

end PanicFixture
"

def wordSource : String := "namespace WordFixture

def entry (a b : Nat) : Nat := ((a.toUInt64 + b.toUInt64).toUInt8).toNat

end WordFixture
"

def elaborate (dir : System.FilePath) (file : String) (text : String) : IO Environment := do
  let path := dir / file
  IO.FS.writeFile path text
  getFileEnv path

def arrayTheorems (names : List Name) : List Name :=
  names.filter fun n => n.getPrefix == `IxArrayEquations

def kinds (names : List Name) : List String :=
  (Ix.Compile.Equations.theorems names).toList.map (·.kind)

def suite : IO (List LSpec.TestSeq) := do
  IO.FS.withTempDir fun dir => do
    let plain ← elaborate dir "Plain.lean" plainSource
    let eqs := Ix.Compile.ArrayEquations.equations
    let helpers := Ix.Compile.ArrayEquations.listHelpers
    let withAll ← Ix.Compile.WordEquations.add plain (eqs ++ helpers)
    let eqsOk := eqs.all fun e =>
      match withAll.find? e.theoremName with
      | some (.thmInfo t) => t.levelParams.length == 1
      | _ => false
    let helpersOk := helpers.all fun e =>
      match withAll.find? e.theoremName with
      | some (.thmInfo t) => t.levelParams.isEmpty
      | _ => false
    let (_, plainClosed, _, _) ← Ix.Compile.Equations.close plain [`PlainFixture.entry] (words := true)
    let word ← elaborate dir "Word.lean" wordSource
    let (_, wordClosed, _, _) ← Ix.Compile.Equations.close word [`WordFixture.entry] (words := true)
    let range ← elaborate dir "Range.lean" rangeSource
    let rangeReached := Ix.Compile.ArrayEquations.reachedOutsideTheorems range [`RangeFixture.entry]
    let (_, rangeClosed, _, _) ← Ix.Compile.Equations.close range [`RangeFixture.entry] (words := true)
    let panicEnv ← elaborate dir "Panic.lean" panicSource
    let panicReached := Ix.Compile.ArrayEquations.reachedOutsideTheorems panicEnv [`PanicFixture.entry]
    let env ← elaborate dir "Array.lean" arraySource
    let (_, closed, _, failed) ← Ix.Compile.Equations.close env [`ArrayFixture.entry] (words := true)
    let (_, closedOff, _, _) ← Ix.Compile.Equations.close env [`ArrayFixture.entry]
    let added := arrayTheorems (closed.map (·.1))
    let reached := Ix.Compile.ArrayEquations.reachedOutsideTheorems env [`ArrayFixture.entry]
    let reachedOps : List Name :=
      [`Array.emptyWithCapacity, `Array.push, `Array.size, `Array.getInternal]
    let expected : List Name :=
      (eqs.filter (reachedOps.contains ·.operation)).map (·.theoremName) ++
        helpers.map (·.theoremName)
    let proposals := (Ix.Compile.Equations.theorems (closed.map (·.1))).toList.filter
      (·.kind == "array")
    return [
      test "8 equations (the operations with a statement form), 14 List helpers"
        (eqs.length == 8 && helpers.length == 14),
      test "every equation elaborates as a theorem with one universe parameter" eqsOk,
      test "every List helper elaborates as a level-monomorphic theorem" helpersOk,
      test s!"the walk reaches the four operations the root uses: {reached.toList}"
        (reachedOps.all reached.contains && reached.toList.length == reachedOps.length),
      test "no unfolding-theorem failure on the array source" failed.isEmpty,
      test s!"the array source's closure holds its operations' theorems and the helpers, and only \
          those: {added}"
        (expected.all added.contains && added.length == expected.length),
      test s!"the output proposes each operation's theorem with kind `array`: \
          {proposals.map (·.subject)}"
        (proposals.length == reachedOps.length &&
          reachedOps.all fun op => proposals.any fun t =>
            t.subject == op && eqs.any fun e => e.operation == op && e.theoremName == t.theorem),
      test "a closure without arrays gets no array equation or helper"
        (arrayTheorems (plainClosed.map (·.1))).isEmpty,
      test "a closure with words but no arrays gets no array equation or helper"
        (arrayTheorems (wordClosed.map (·.1))).isEmpty,
      test s!"a `for` loop over a range reaches no array operation (its loop's `autoParam` tactic \
          syntax is data for the elaborator, not run): {rangeReached.toList}"
        (rangeReached.isEmpty && (arrayTheorems (rangeClosed.map (·.1))).isEmpty),
      test s!"a `panic!` reaches no array operation (its message ends in `ByteArray.push`, a \
          primitive of the consumer): {panicReached.toList}" panicReached.isEmpty,
      test "a closure without arrays gets no `array` proposal"
        (!(kinds (plainClosed.map (·.1))).contains "array" &&
          !(kinds (wordClosed.map (·.1))).contains "array"),
      test "with words off (`ix compile --no-word-equations`) the array source gets nothing"
        (arrayTheorems (closedOff.map (·.1))).isEmpty]

end Tests.Ix.Compile.ArrayEquations
