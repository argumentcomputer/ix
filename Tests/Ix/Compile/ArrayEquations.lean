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
  constant and the output no `array` proposal; the arrays step adds a seed only when an `Array`
  operation is reached (`ArrayEquations.neededFor` is empty otherwise), so such a closure, and the
  `.ixe` and sidecar written from it, are what they were before the step existed. With words off,
  the array source gets nothing either. Byte-array code and direct formatter calls reach their
  backing arrays. Panic formatting alone keeps the original byte-array boundary.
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

/-- Constructing the panic message for `List.head!` reaches `ByteArray.push` through
`Nat.repr`, `String.ofList` and `List.toByteArray`. -/
def panicSource : String := "namespace PanicFixture

def entry (n : Nat) : Nat := [n, n + 1].head!

def positional (n : Nat) : Nat := panicWithPos \"test\" n 0 \"empty\"

def format (n : Nat) : String := mkPanicMessageWithDecl \"test\" \"entry\" n 0 \"empty\"

def formatPos (n : Nat) : String := mkPanicMessage \"test\" n 0 \"empty\"

def mixed (a : ByteArray) (xs : List Nat) : Nat := a.size + xs.head!

end PanicFixture
"

def wordSource : String := "namespace WordFixture

def entry (a b : Nat) : Nat := ((a.toUInt64 + b.toUInt64).toUInt8).toNat

end WordFixture
"

/-- The byte-array operations used by the `nsieve` fixture reach their backing array. -/
def byteArraySource : String := "namespace ByteArrayFixture

def entry (i : Nat) : Nat :=
  let bytes := ((ByteArray.emptyWithCapacity 2).push 1).push 2
  let bytes := bytes.set! i 3
  bytes.size + (bytes.get! i).toNat

end ByteArrayFixture
"

def aliasSource : String := "namespace AliasFixture

def entry (n : Nat) : Nat := ((Array.mkEmpty 4 : Array Nat).push n).size

end AliasFixture
"

def elaborate (dir : System.FilePath) (file : String) (text : String) : IO Environment := do
  let path := dir / file
  IO.FS.writeFile path text
  getFileEnv path

def arrayTheorems (names : List Name) : List Name :=
  names.filter fun n => n.getPrefix == `IxArrayEquations

def kinds (names : List Name) : List String :=
  (Ix.Compile.Equations.theorems names).toList.map (·.kind)

/-- Synthetic kernel environment reproducing the pre-4.37 panic-formatter call
graph (`panicWithPosWithDecl → mkPanicMessageWithDecl → List.toByteArray →
ByteArray.push → Array.push / Array.emptyWithCapacity`) so the `deferFormatters`
branch of `Ix.Compile.ArrayEquations.reachedOutsideTheorems` stays directly
exercised on Lean 4.37.1+ where `String.ofList` switched to `List.utf8Encode`. -/
def legacyFormatterEnv : IO Environment := do
  let env ← Lean.mkEmptyEnvironment
  let mut kenv := env.toKernelEnv
  let u0 : Expr := .sort (.succ .zero)
  let ty := u0
  let mkDef (name : Name) (body : Expr) : Declaration :=
    .defnDecl {
      name, levelParams := [], type := ty, value := body,
      hints := .opaque, safety := .safe, all := [name] }
  let mkAx (name : Name) : Declaration :=
    .axiomDecl { name, levelParams := [], type := ty, isUnsafe := false }
  let app2 (a b : Name) : Expr :=
    .app (.lam `x ty (.const b []) .default) (.const a [])
  let decls : List Declaration := [
    mkAx `Array.emptyWithCapacity,
    mkAx `Array.push,
    mkAx `Array.size,
    mkDef `ByteArray.push (app2 `Array.emptyWithCapacity `Array.push),
    mkDef `ByteArray.size (.const `Array.size []),
    mkDef `mkPanicMessageWithDecl (.const `ByteArray.push []),
    mkDef `mkPanicMessage (.const `ByteArray.push []),
    mkDef `panicWithPosWithDecl (.const `mkPanicMessageWithDecl []),
    mkDef `panicWithPos (.const `mkPanicMessage []),
    mkDef `LegacyPanic.entry (.const `panicWithPosWithDecl []),
    mkDef `LegacyPanic.positional (.const `panicWithPos []),
    mkDef `LegacyPanic.format (.const `mkPanicMessageWithDecl []),
    mkDef `LegacyPanic.formatPos (.const `mkPanicMessage []),
    mkDef `LegacyPanic.mixed (app2 `ByteArray.size `panicWithPosWithDecl)]
  for d in decls do
    match kenv.addDecl {} d with
    | .ok kenv' => kenv := kenv'
    | .error _ => throw <| IO.userError "legacyFormatterEnv: decl rejected by kernel"
  return Lean.Environment.ofKernelEnv kenv

def suite : IO LSpec.Spec := do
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
    let panicWalk := Ix.Compile.ArrayEquations.reachedOutsideTheorems panicEnv
    let panicRoots := [`PanicFixture.entry, `PanicFixture.positional]
    let panicReached := panicWalk panicRoots
    let (_, panicClosed, _, _) ← Ix.Compile.Equations.close panicEnv panicRoots (words := true)
    let mixedLive := panicWalk [`PanicFixture.mixed]
    let legacyEnv ← legacyFormatterEnv
    let legacyWalk := Ix.Compile.ArrayEquations.reachedOutsideTheorems legacyEnv
    let legacyPanic := legacyWalk [`LegacyPanic.entry, `LegacyPanic.positional]
    let direct := legacyWalk [`LegacyPanic.entry, `LegacyPanic.format]
    let directPos := legacyWalk [`LegacyPanic.formatPos, `LegacyPanic.positional]
    let mixed := legacyWalk [`LegacyPanic.mixed]
    let baEnv ← elaborate dir "ByteArray.lean" byteArraySource
    let baReached := Ix.Compile.ArrayEquations.reachedOutsideTheorems baEnv [`ByteArrayFixture.entry]
    let (_, baClosed, _, _) ← Ix.Compile.Equations.close baEnv [`ByteArrayFixture.entry] (words := true)
    let baProposals := (Ix.Compile.Equations.theorems (baClosed.map (·.1))).filter (·.kind == "array")
    let baExpected : List (Name × Name) := [
      (`Array.emptyWithCapacity, `IxArrayEquations.Array_emptyWithCapacity),
      (`Array.push, `IxArrayEquations.Array_push), (`Array.size, `IxArrayEquations.Array_size),
      (`Array.getD, `IxArrayEquations.Array_getD),
      (`Array.getInternal, `IxArrayEquations.Array_getInternal),
      (`Array.setIfInBounds, `IxArrayEquations.Array_setIfInBounds)]
    let aliasEnv ← elaborate dir "Alias.lean" aliasSource
    let aliasReached :=
      Ix.Compile.ArrayEquations.reachedOutsideTheorems aliasEnv [`AliasFixture.entry]
    let (_, aliasClosed, _, _) ←
      Ix.Compile.Equations.close aliasEnv [`AliasFixture.entry] (words := true)
    let aliasProposals :=
      (Ix.Compile.Equations.theorems (aliasClosed.map (·.1))).filter (·.kind == "array")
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
    return do
      itBool "8 equations (the operations with a statement form), 14 List helpers"
        (eqs.length == 8 && helpers.length == 14)
      itBool "every equation elaborates as a theorem with one universe parameter" eqsOk
      itBool "every List helper elaborates as a level-monomorphic theorem" helpersOk
      itBool s!"the walk reaches the four operations the root uses: {reached.toList}"
        (reachedOps.all reached.contains && reached.toList.length == reachedOps.length)
      itBool "no unfolding-theorem failure on the array source" failed.isEmpty
      itBool s!"the array source's closure holds its operations' theorems and the helpers, and only \
          those: {added}"
        (expected.all added.contains && added.length == expected.length)
      itBool s!"the output proposes each operation's theorem with kind `array`: \
          {proposals.map (·.subject)}"
        (proposals.length == reachedOps.length &&
          reachedOps.all fun op => proposals.any fun t =>
            t.subject == op && eqs.any fun e => e.operation == op && e.theoremName == t.theorem)
      itBool "a closure without arrays gets no array equation or helper"
        (arrayTheorems (plainClosed.map (·.1))).isEmpty
      itBool "a closure with words but no arrays gets no array equation or helper"
        (arrayTheorems (wordClosed.map (·.1))).isEmpty
      itBool s!"a `for` loop over a range reaches no array operation (its loop's `autoParam` tactic \
          syntax is data for the elaborator, not run): {rangeReached.toList}"
        (rangeReached.isEmpty && (arrayTheorems (rangeClosed.map (·.1))).isEmpty)
      itBool s!"panic formatting alone adds no array equations or list helpers: {panicReached.toList}"
        (panicReached.isEmpty && legacyPanic.isEmpty &&
          (arrayTheorems (panicClosed.map (·.1))).isEmpty)
      itBool "direct calls to either formatter still discover its array operations"
        ([direct, directPos].all fun ops => ops.contains `Array.emptyWithCapacity && ops.contains `Array.push)
      itBool s!"reading a byte array also includes the operations used only by its program's panic formatter: \
          {mixed.toList} (live: {mixedLive.toList})"
        ([`Array.size, `Array.emptyWithCapacity, `Array.push].all mixed.contains &&
          mixedLive.contains `Array.size)
      itBool s!"byte-array allocation, push, size, get! and set! reach the backing array operations \
          and propose their stored equations: {baProposals.map (·.subject)}"
        (baExpected.all fun (op, thm) => baReached.contains op &&
          baProposals.any fun t => t.subject == op && t.theorem == thm)
      itBool s!"`Array.mkEmpty` is declared as `Array.emptyWithCapacity` is, and reaching it reaches \
          and proposes that operation's equation: {aliasReached.toList}"
        (Ix.Compile.ArrayEquations.operationOf? aliasEnv `Array.mkEmpty ==
            some `Array.emptyWithCapacity &&
          aliasReached.contains `Array.emptyWithCapacity && !aliasReached.contains `Array.mkEmpty &&
          aliasProposals.any fun t => t.subject == `Array.emptyWithCapacity &&
            t.theorem == `IxArrayEquations.Array_emptyWithCapacity)
      itBool "a closure without arrays gets no `array` proposal"
        (!(kinds (plainClosed.map (·.1))).contains "array" &&
          !(kinds (wordClosed.map (·.1))).contains "array")
      itBool "with words off (`ix compile --no-word-equations`) the array source gets nothing"
        (arrayTheorems (closedOff.map (·.1))).isEmpty

end Tests.Ix.Compile.ArrayEquations
