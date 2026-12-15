/-
  Unfolding equations for compiled closures (`ix compile --equations`).

  Lean's code generator never compiles kernel recursion (`brecOn`,
  `WellFounded.fix`); it compiles an unchecked `_unsafe_rec` twin. A consumer
  that compiles from the kernel-checked terms instead compiles the right-hand
  side of the unfolding theorem `f.eq_def`, which states `f xs = body` with
  direct recursive calls. Lean realizes these theorems on demand, so an export
  must realize them before it computes its closure: once realized, each
  theorem is in the environment and its dependencies (matchers, splitters, the
  definitions its statement mentions) join the selected closure.

  It also adds (unless `--no-word-equations`), as seeds, the stored equations of the fixed-width
  word operations the roots reach outside types and theorems (`Ix.Compile.WordEquations`), which a consumer
  that evaluates them as primitives takes their meaning from, and names each in
  the output's `theorems` list with its operation (`theorems`, `toJson`): nothing
  in a program refers to such a theorem, so a consumer that reads only what a
  program reaches finds it there. Under the same switch it adds the stored equations of the
  pinned `Array` operations the roots reach outside theorems, with the `List` helpers a
  consumer's grounding reads (`Ix.Compile.ArrayEquations`); a closure that reaches no `Array`
  operation is unchanged by them. Under the same switch it adds the equations of `String.length`
  and `String.decEq` the roots reach outside theorems (`Ix.Compile.StringEquations`), which the
  output names among its `equations` with their operations; a closure that reaches neither is
  unchanged by them.
-/
module
public import Lean.Meta.Eqns
public import Ix.EnvScope
public import Ix.Compile.WordEquations
public import Ix.Compile.ArrayEquations
public import Ix.Compile.StringEquations
-- The structural, well-founded and `partial_fixpoint` equation generators
-- register themselves with `Lean.Meta.getUnfoldEqnFor?` when this module's
-- initializers run; without them it finds no unfolding theorem.
import Lean.Elab.PreDefinition

public section

namespace Ix.Compile.Equations

open Lean Meta

/-- A recursive definition and its realized unfolding theorem. -/
structure Association where
  definition : Lean.Name
  equation : Lean.Name
  deriving Inhabited, Repr, BEq

/-- Realize `f.eq_def` for every recursive definition among `names`: structural,
well-founded (including `WellFounded.Nat.fix` fuel encodings), mutual and
`partial_fixpoint` definitions. Non-recursive definitions and constants that are
not definitions produce nothing. A definition whose equation generation throws
is returned with the message, so that a caller reports it instead of dropping
it. -/
def realize (env : Lean.Environment) (names : List Lean.Name) :
    IO (Lean.Environment × Array Association × Array (Lean.Name × String)) := do
  let ctx : Core.Context := { fileName := "<ix-equations>", fileMap := default, maxHeartbeats := 0 }
  let action : MetaM (Array Association × Array (Lean.Name × String)) := do
    let mut found := #[]
    let mut failed := #[]
    for name in names do
      let some (.defnInfo _) := (← getEnv).find? name | continue
      try
        if let some equation ← getUnfoldEqnFor? name then
          found := found.push { definition := name, equation }
      catch error =>
        failed := failed.push (name, ← error.toMessageData.toString)
    return (found, failed)
  let ((found, failed), state) ← (action.run' {} {}).toIO ctx { env }
  return (state.env, found, failed)

/-- Close `seeds` as a selected input (`Ix.EnvScope.collectSelectedDeps`, the
closure `ix compile --consts` compiles) and over the unfolding theorems of every
recursive definition it reaches, until no new theorem appears. The theorems'
own dependencies join the closure, and the recursive definitions among them
are processed in turn. With `words` (`ix compile`'s default with equations), every
fixed-width word operation reached from `roots` outside theorems
(`WordEquations.reachedOutsideTheorems`: a dependency walk over the values of definitions and
opaques and the rules of recursors that enters no declaration type, no theorem and no word
operation, so an operation reached only through a proof, as an `omega` termination proof reaches
some, or only through a type, adds none)
adds its stored equation and the bridges it mentions (`WordEquations.neededFor`) as seeds.
`roots` are what the compile selected (`seeds` by default).
With `words`, it likewise adds the equations of `String.length`, `String.decEq`, and
`ByteArray.validateUTF8` reached from `roots` (`StringEquations.neededFor`). Returns the
environment with the realized theorems, the
closed constant list, the associations (with each `String` equation the closure holds and its
operation, `StringEquations.associations`) and the failures, each definition visited once. -/
partial def close (env : Lean.Environment) (seeds : List Lean.Name) (words : Bool := false)
    (roots : List Lean.Name := seeds) :
    IO (Lean.Environment × List (Lean.Name × Lean.ConstantInfo) × Array Association ×
      Array (Lean.Name × String)) :=
  loop env seeds {} #[] #[]
where
  loop (env : Lean.Environment) (seeds : List Lean.Name) (visited : Lean.NameSet)
      (found : Array Association) (failed : Array (Lean.Name × String)) :
      IO (Lean.Environment × List (Lean.Name × Lean.ConstantInfo) × Array Association ×
        Array (Lean.Name × String)) := do
    let closed := Ix.EnvScope.collectSelectedDeps env seeds
    -- With `words`, the stored equations of the fixed-width word operations reached outside
    -- theorems from `roots` and from the right-hand sides of the `String` equations already added
    -- (`Ix.Compile.WordEquations`), added once each, as seeds.
    let reached := if words then
        Ix.Compile.WordEquations.reachedOutsideTheorems env
          (roots ++ Ix.Compile.StringEquations.rightHandSides env)
      else {}
    let wordEqns := if words then Ix.Compile.WordEquations.neededFor env reached else []
    if !wordEqns.isEmpty then
      let env ← Ix.Compile.WordEquations.add env wordEqns
      return ← loop env (seeds ++ wordEqns.map (·.theoremName)) visited found failed
    -- With `words`, the stored equations of the pinned `Array` operations reached outside theorems
    -- from `roots` and from the right-hand sides of the `String` equations already added, with the
    -- `List` helpers (`Ix.Compile.ArrayEquations`), added once each, as seeds. None when no `Array`
    -- operation is reached.
    let arrayEqns := if words then
        Ix.Compile.ArrayEquations.neededFor env
          (Ix.Compile.ArrayEquations.reachedOutsideTheorems env
            (roots ++ Ix.Compile.StringEquations.rightHandSides env))
      else []
    if !arrayEqns.isEmpty then
      let env ← Ix.Compile.WordEquations.add env arrayEqns
      return ← loop env (seeds ++ arrayEqns.map (·.theoremName)) visited found failed
    -- With `words`, the equations of `String.length` and `String.decEq` reached from `roots`
    -- outside theorems (`Ix.Compile.StringEquations`), added once each, as seeds.
    let stringEqns := if words then
        Ix.Compile.StringEquations.neededFor env
          (Ix.Compile.StringEquations.reachedOutsideTheorems env roots)
      else []
    if !stringEqns.isEmpty then
      let env ← Ix.Compile.WordEquations.add env stringEqns
      return ← loop env (seeds ++ stringEqns.map (·.theoremName)) visited found failed
    -- the theorems, proved where the functions are, of the limb components named by statement
    let statementThms := (Ix.Compile.WordEquations.statementTheoremsFor env reached).filter
      (!seeds.contains ·)
    if !statementThms.isEmpty then
      return ← loop env (seeds ++ statementThms) visited found failed
    let pending := closed.filterMap fun (name, _) =>
      if visited.contains name then none else some name
    if pending.isEmpty then
      let strings := (Ix.Compile.StringEquations.associations (closed.map (·.1))).toArray.map
        fun (definition, equation) => ({ definition, equation } : Association)
      return (env, closed, found ++ strings, failed)
    let (env, newFound, newFailed) ← realize env pending
    let visited := pending.foldl (·.insert ·) visited
    let equations := newFound.toList.map (·.equation)
    loop env (seeds ++ equations) visited (found ++ newFound) (failed ++ newFailed)

/-- A theorem the closure carries for a consumer, named with its subject and a
kind: `word`, a fixed-width word operation (the subject, `UInt64.add`) and its
stored equation (`Ix.Compile.WordEquations`); `array`, a pinned `Array` operation
(`Array.push`) and its stored equation (`Ix.Compile.ArrayEquations`). A consumer
that reads only what a program reaches finds such a theorem through this list,
since nothing in the program names it. -/
structure TheoremProposal where
  kind : String
  subject : Lean.Name
  «theorem» : Lean.Name
  deriving Inhabited, Repr, BEq

/-- The theorem proposals of a closed constant list: every word equation it
holds, with its operation, and every theorem of a limb component named by statement
(`WordEquations.statementPinned`) it holds with its function. -/
def theorems (closed : List Lean.Name) : Array TheoremProposal :=
  let present : Lean.NameSet := closed.foldl (·.insert ·) {}
  let words : Array TheoremProposal :=
    (Ix.Compile.WordEquations.all.filter (present.contains ·.theoremName)).toArray.map fun e =>
      { kind := "word", subject := e.operation, «theorem» := e.theoremName }
  let statements : Array TheoremProposal :=
    (Ix.Compile.WordEquations.statementPinned.filter fun (f, thm) =>
      present.contains f && present.contains thm).toArray.map fun (f, thm) =>
      { kind := "word", subject := f, «theorem» := thm }
  -- every `Array` equation it holds, with its operation (`Ix.Compile.ArrayEquations`, kind `array`)
  let arrays : Array TheoremProposal :=
    (Ix.Compile.ArrayEquations.equations.filter (present.contains ·.theoremName)).toArray.map
      fun e => { kind := "array", subject := e.operation, «theorem» := e.theoremName }
  words ++ statements ++ arrays

/-- The associations as JSON (`ix/compile-equations/2`): the format name, the
associations sorted by the definition's name, the theorem proposals sorted by
subject, and the failures in the order they were met. -/
def toJson (found : Array Association) (theorems : Array TheoremProposal)
    (failed : Array (Lean.Name × String)) : Lean.Json :=
  let found := found.qsort (fun a b => a.definition.toString < b.definition.toString)
  let theorems := theorems.qsort (fun a b => a.subject.toString < b.subject.toString)
  Lean.Json.mkObj [
    ("format", Lean.Json.str "ix/compile-equations/2"),
    ("equations", Lean.Json.arr <| found.map fun a => Lean.Json.mkObj [
      ("definition", Lean.Json.str a.definition.toString),
      ("equation", Lean.Json.str a.equation.toString)]),
    ("theorems", Lean.Json.arr <| theorems.map fun t => Lean.Json.mkObj [
      ("kind", Lean.Json.str t.kind),
      ("subject", Lean.Json.str t.subject.toString),
      ("theorem", Lean.Json.str t.theorem.toString)]),
    ("failures", Lean.Json.arr <| failed.map fun (name, message) => Lean.Json.mkObj [
      ("definition", Lean.Json.str name.toString), ("message", Lean.Json.str message)])]

end Ix.Compile.Equations

end
