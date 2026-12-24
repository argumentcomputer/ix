import Ix.Meta
import Ix.Compile.Equations
import LSpec

/-!
  The equations of `String.length` and `String.decEq` that `ix compile` adds with the word
  equations (`Ix.Compile.StringEquations`).

  Both elaborate, as level-monomorphic theorems checked by Lean's kernel, in the environment of a
  file that imports nothing but Lean's library, and each states `∀ xs, f xs = rhs` for its
  operation. On a source whose roots take a string's length and compare two strings, `close` adds
  exactly the two theorems and names each with its operation among the output's `equations`; a
  root that only compares gets only `String.decEq`'s. The right-hand sides join the walks for
  the word and `Array` operations (`rightHandSides`).

  **Programs without them are undisturbed**: on a source without strings, on one that appends
  strings but neither measures nor compares them, and on one that mentions `String.length` only
  in a theorem, the closure holds no `IxStringEquations` constant and the output no association
  for either operation. With words off, the string source gets nothing either.
-/

open Lean LSpec

namespace Tests.Ix.Compile.StringEquations

def stringSource : String := "namespace StringFixture

def len (n : Nat) : Nat := (\"abc\" ++ toString n).length

def eq (n : Nat) : Bool := toString n == \"42\"

def fromUtf8 (bs : ByteArray) : Nat :=
  match String.fromUTF8? bs with
  | some s => s.length + 1
  | none => 0

def validateOnly (bs : ByteArray) : Bool := bs.validateUTF8

end StringFixture
"

def plainSource : String := "namespace PlainFixture

def entry (a b : Nat) : Nat := a + b

end PlainFixture
"

def appendSource : String := "namespace AppendFixture

def entry (n : Nat) : String := \"abc\" ++ toString n

end AppendFixture
"

/-- `String.length` appears only in a theorem's statement and proof. -/
def theoremSource : String := "namespace TheoremFixture

theorem len_append (s t : String) : (s ++ t).length = s.length + t.length :=
  String.length_append s t

def entry (n : Nat) : Nat := n + 1

end TheoremFixture
"

def elaborate (dir : System.FilePath) (file : String) (text : String) : IO Environment := do
  let path := dir / file
  IO.FS.writeFile path text
  getFileEnv path

def stringTheorems (names : List Name) : List Name :=
  names.filter fun n => n.getPrefix == `IxStringEquations

/-- The theorem `thm` states `∀ xs, op xs = rhs xs` with `rhs` in `IxStringEquations`: a
telescope of explicit binders over an `Eq` whose sides apply `op` and `rhs` to the bound
variables in order. -/
def statesEquation (env : Environment) (op thm : Name) : Bool :=
  match env.find? thm with
  | some (.thmInfo t) =>
    let rec body : Expr → Nat → Bool
      | .forallE _ _ b .default, n => body b (n + 1)
      | e, n =>
        match e.eq? with
        | some (_, lhs, rhs) =>
          let args := (List.range n).reverse.map fun i => Expr.bvar i
          lhs.getAppFn.isConstOf op && lhs.getAppArgs.toList == args &&
            rhs.getAppFn.constName?.any (·.getPrefix == `IxStringEquations) &&
            rhs.getAppArgs.toList == args && n > 0
        | none => false
    t.levelParams.isEmpty && body t.type 0
  | _ => false

def suite : IO LSpec.Spec := do
  IO.FS.withTempDir fun dir => do
    let plain ← elaborate dir "Plain.lean" plainSource
    let eqs := Ix.Compile.StringEquations.equations
    let withAll ← Ix.Compile.WordEquations.add plain eqs
    let eqsOk := eqs.all fun e => statesEquation withAll e.operation e.theoremName
    let rhsOk := Ix.Compile.StringEquations.rightHandSides withAll ==
      [`IxStringEquations.decEq, `IxStringEquations.length, `IxStringEquations.validateUTF8]
    let (_, plainClosed, plainFound, _) ←
      Ix.Compile.Equations.close plain [`PlainFixture.entry] (words := true)
    let append ← elaborate dir "Append.lean" appendSource
    let appendReached :=
      Ix.Compile.StringEquations.reachedOutsideTheorems append [`AppendFixture.entry]
    let (_, appendClosed, appendFound, _) ←
      Ix.Compile.Equations.close append [`AppendFixture.entry] (words := true)
    let thmEnv ← elaborate dir "Theorem.lean" theoremSource
    let thmRoots := [`TheoremFixture.entry, `TheoremFixture.len_append]
    let thmReached := Ix.Compile.StringEquations.reachedOutsideTheorems thmEnv thmRoots
    let (_, thmClosed, _, _) ← Ix.Compile.Equations.close thmEnv thmRoots (words := true)
    let env ← elaborate dir "String.lean" stringSource
    let roots := [`StringFixture.len, `StringFixture.eq, `StringFixture.fromUtf8]
    let reached := Ix.Compile.StringEquations.reachedOutsideTheorems env roots
    let eqOnly := Ix.Compile.StringEquations.reachedOutsideTheorems env [`StringFixture.eq]
    let utf8Only := Ix.Compile.StringEquations.reachedOutsideTheorems env [`StringFixture.validateOnly]
    let (_, closed, found, failed) ← Ix.Compile.Equations.close env roots (words := true)
    let (_, closedOff, foundOff, _) ← Ix.Compile.Equations.close env roots
    let (_, eqClosed, eqFound, _) ←
      Ix.Compile.Equations.close env [`StringFixture.eq] (words := true)
    let (_, utf8Closed, utf8Found, _) ←
      Ix.Compile.Equations.close env [`StringFixture.validateOnly] (words := true)
    let added := stringTheorems (closed.map (·.1))
    let expected : List (Name × Name) :=
      [(`String.decEq, `IxStringEquations.String_decEq),
       (`String.length, `IxStringEquations.String_length),
       (`ByteArray.validateUTF8, `IxStringEquations.ByteArray_validateUTF8)]
    let assocs := found.toList.filter fun a => a.definition == `String.decEq ||
      a.definition == `String.length || a.definition == `ByteArray.validateUTF8
    let noString := fun (fs : Array Ix.Compile.Equations.Association) =>
      !fs.any fun a => a.definition == `String.decEq || a.definition == `String.length ||
        a.definition == `ByteArray.validateUTF8
    let arrays := (Ix.Compile.Equations.theorems (closed.map (·.1))).toList.filter
      (·.kind == "array")
    return do
      itBool "3 equations, each a level-monomorphic theorem stating `∀ xs, op xs = rhs xs`"
        (eqs.length == 3 && eqsOk)
      itBool "the right-hand sides are present once the equations are added" rhsOk
      itBool s!"the walk reaches all three operations from `len`, `eq`, and `fromUtf8`: {reached.toList}"
        (reached.contains `String.length && reached.contains `String.decEq &&
          reached.contains `ByteArray.validateUTF8)
      itBool s!"from `eq` alone it reaches only `String.decEq`: {eqOnly.toList}"
        (eqOnly.toList == [`String.decEq])
      itBool s!"from `validateOnly` alone it reaches only `ByteArray.validateUTF8`: {utf8Only.toList}"
        (utf8Only.toList == [`ByteArray.validateUTF8])
      itBool "no unfolding-theorem failure on the string source" failed.isEmpty
      itBool s!"the string source's closure holds all three theorems: {added}"
        ([`IxStringEquations.String_decEq, `IxStringEquations.String_length,
          `IxStringEquations.ByteArray_validateUTF8].all added.contains)
      itBool s!"the output names each theorem with its operation among its `equations`: \
          {assocs.map fun a => (a.definition, a.equation)}"
        (assocs.map (fun a => (a.definition, a.equation)) == expected)
      itBool "the `Array` operations of the right-hand sides are proposed"
        ([`Array.size, `Array.getInternal].all fun op => arrays.any (·.subject == op))
      itBool "`eq` alone gets `String.decEq`'s association and not `String.length` or `ByteArray.validateUTF8`"
        ((eqFound.toList.filter (·.definition == `String.length)).isEmpty &&
          (eqFound.toList.filter (·.definition == `ByteArray.validateUTF8)).isEmpty &&
          eqFound.any (·.equation == `IxStringEquations.String_decEq) &&
          !(stringTheorems (eqClosed.map (·.1))).contains `IxStringEquations.String_length &&
          !(stringTheorems (eqClosed.map (·.1))).contains `IxStringEquations.ByteArray_validateUTF8)
      itBool "`validateOnly` alone gets `ByteArray.validateUTF8`'s association only"
        (utf8Found.any (·.equation == `IxStringEquations.ByteArray_validateUTF8) &&
          !(stringTheorems (utf8Closed.map (·.1))).contains `IxStringEquations.String_length &&
          !(stringTheorems (utf8Closed.map (·.1))).contains `IxStringEquations.String_decEq)
      itBool "a closure without strings gets no string equation"
        ((stringTheorems (plainClosed.map (·.1))).isEmpty && noString plainFound)
      itBool s!"appending without measuring, comparing, or validating reaches none: {appendReached.toList}"
        (appendReached.isEmpty && (stringTheorems (appendClosed.map (·.1))).isEmpty &&
          noString appendFound)
      itBool s!"`String.length` only in a theorem adds nothing: {thmReached.toList}"
        (thmReached.isEmpty && (stringTheorems (thmClosed.map (·.1))).isEmpty)
      itBool "with words off (`ix compile --no-word-equations`) the string source gets nothing"
        ((stringTheorems (closedOff.map (·.1))).isEmpty && noString foundOff)

end Tests.Ix.Compile.StringEquations
