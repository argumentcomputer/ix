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
import Lean.Meta.Tactic.Cases
import Lean.Meta.Tactic.Refl
import Lean.AddDecl

public section

namespace Ix.Compile.Equations

open Lean Meta

/-- A recursive definition and its realized unfolding theorem. -/
structure Association where
  definition : Lean.Name
  equation : Lean.Name
  deriving Inhabited, Repr, BEq

/-- Recursion-depth limit used during equation realization (both for `CoreM`
and for synchronous kernel checking via `maxRecDepth` in `Core.Context.options`). -/
private def equationMaxRecDepth : Nat := 100000

/-- Whether `name` is present in the kernel-checked environment `kenv` as a
realized theorem (or definition, for `unsafe` definitions), excluding missing
declarations and fallback axioms. -/
private def isKernelAccepted (kenv : Lean.Kernel.Environment) (name : Lean.Name) : Bool :=
  match kenv.constants.find? name with
  | some (.thmInfo _) | some (.defnInfo _) => true
  | _ => false

/-- Collect error messages emitted into `Core.State.messages` or async
`Core.State.snapshotTasks` since `(msgStart, snapStart)`. -/
private def collectErrors (msgStart snapStart : Nat) : CoreM (Array String) := do
  let st ← getThe Core.State
  let msgsRef ← IO.mkRef (#[] : Array String)
  let msgs := st.messages.toArray
  for i in [msgStart:msgs.size] do
    let m := msgs[i]!
    if m.severity == MessageSeverity.error then
      let s := (← m.toString).trimAscii.toString
      if !s.isEmpty then
        msgsRef.modify (·.push s)
  let snaps := st.snapshotTasks
  for i in [snapStart:snaps.size] do
    let tree := snaps[i]!.get
    tree.forM fun s => do
      for m in s.diagnostics.msgLog.toArray do
        if m.severity == MessageSeverity.error then
          let txt := (← m.toString).trimAscii.toString
          if !txt.isEmpty then
            msgsRef.modify (·.push txt)
  msgsRef.get

/-- Directly prove and synchronously kernel-check `f.eq_def` for a structurally
recursive definition by splitting its recursive argument (`info.recArgPos`) and
closing each constructor branch by reflexivity. Produces the exact theorem name,
universe parameters, and statement of `Lean.Elab.Structural.mkUnfoldEq`.
Returns `none` (restoring state cleanly) if the direct proof does not apply or
fails kernel checking. -/
private def tryDirectStructuralUnfold (declName : Lean.Name)
    (info : Lean.Elab.Structural.EqnInfo) : MetaM (Option Lean.Name) := do
  let env ← getEnv
  let some (.defnInfo di) := env.find? declName | return none
  if isMatcherCore env declName then
    return none
  if ← isProp di.type then
    return none
  let unfoldName := mkEqLikeNameFor env info.declName unfoldThmSuffix
  if isKernelAccepted env.checked.get unfoldName then
    return some unfoldName
  let saved ← Core.saveState
  tryCatchRuntimeEx (do
    let result? ← withLCtx {} {} <| withNewMCtxDepth <| withoutExporting do
      withEqnOptions declName do
        lambdaTelescope info.value fun xs body => do
          let us := info.levelParams.map mkLevelParam
          let eqType ← mkEq (mkAppN (mkConst declName us) xs) body
          let type ← mkForallFVars xs eqType
          let type ← letToHave type
          let mvar ← mkFreshExprSyntheticOpaqueMVar type
          let (fvars, mvarId) ← mvar.mvarId!.introN xs.size
          let some recFVar := fvars[info.recArgPos]? | return none
          let subgoals ← mvarId.cases recFVar
          for sg in subgoals do
            sg.mvarId.withContext do
              sg.mvarId.refl
          let value ← instantiateMVars mvar
          if value.hasExprMVar || value.hasLevelMVar then
            return none
          return some (type, value)
    match result? with
    | none =>
      saved.restore
      return none
    | some (type, value) =>
      addDecl <| Declaration.thmDecl {
        name := unfoldName
        levelParams := info.levelParams
        type
        value
      }
      if isKernelAccepted (← getEnv).checked.get unfoldName then
        return some unfoldName
      else
        saved.restore
        return none)
    fun _ => do
      saved.restore
      return none

/-- Convert a newly generated kernel `ConstantInfo` to a `Lean.Declaration` for
kernel-checked replay via `Lean.Environment.addDeclCore`. Returns `none` for
mutual definitions (`all.length > 1`) or non-definitional kinds so the caller
falls back to sequential `MetaM` realization on the merged environment. -/
private def constInfoToDecl? : Lean.ConstantInfo → Option Lean.Declaration
  | .thmInfo v => some (.thmDecl v)
  | .defnInfo v => if v.all.length ≤ 1 then some (.defnDecl v) else none
  | .opaqueInfo v => some (.opaqueDecl v)
  | .axiomInfo v => some (.axiomDecl v)
  | _ => none

/-- Dependency names of a newly generated `ConstantInfo` within `newMap`. -/
private def newConstDeps (ci : Lean.ConstantInfo) (newMap : Std.HashMap Lean.Name Lean.ConstantInfo) :
    Array Lean.Name := Id.run do
  let mut out : Array Lean.Name := #[]
  for r in ci.type.getUsedConstants do
    if newMap.contains r then out := out.push r
  match ci.value? (allowOpaque := true) with
  | some v =>
    for r in v.getUsedConstants do
      if newMap.contains r then out := out.push r
  | none => pure ()
  return out

/-- Topologically order `entries` (dependencies before dependents) so they can be
replayed into `env` via `Environment.addDeclCore`. -/
private partial def topoSortNewConsts (entries : Array (Lean.Name × Lean.ConstantInfo)) :
    Array (Lean.Name × Lean.ConstantInfo) := Id.run do
  let mut newMap : Std.HashMap Lean.Name Lean.ConstantInfo :=
    Std.HashMap.emptyWithCapacity entries.size
  for (n, ci) in entries do
    newMap := newMap.insert n ci
  let mut visited : Std.HashSet Lean.Name := Std.HashSet.emptyWithCapacity entries.size
  let mut out : Array (Lean.Name × Lean.ConstantInfo) := Array.emptyWithCapacity entries.size
  let rec visit (n : Lean.Name) (vis : Std.HashSet Lean.Name)
      (acc : Array (Lean.Name × Lean.ConstantInfo)) :
      Std.HashSet Lean.Name × Array (Lean.Name × Lean.ConstantInfo) :=
    if vis.contains n then (vis, acc)
    else
      let vis := vis.insert n
      match newMap.get? n with
      | none => (vis, acc)
      | some ci =>
        let (vis, acc) := (newConstDeps ci newMap).foldl (init := (vis, acc)) fun (v, a) d =>
          visit d v a
        (vis, acc.push (n, ci))
  for (n, _) in entries do
    let (v, a) := visit n visited out
    visited := v
    out := a
  return out

/-- Run `getUnfoldEqnFor?` sequentially on `names` in small `MetaM` batches so
`Meta.State` caches are reclaimed between batches instead of growing unboundedly.
Verifies every realized unfolding theorem was accepted into the kernel-checked
environment, falling back to `tryDirectStructuralUnfold` for structural defs when
default equation generation fails or is rejected. -/
private def realizeBatch (env : Lean.Environment) (names : Array Lean.Name)
    (batchSize : Nat := 32) :
    IO (Lean.Environment × Array Association × Array (Lean.Name × String)) := do
  let opts := maxHeartbeats.set (maxRecDepth.set {} equationMaxRecDepth) 0
  let ctx : Core.Context := {
    fileName := "<ix-equations>"
    fileMap := default
    options := opts
    maxHeartbeats := 0
    maxRecDepth := equationMaxRecDepth
  }
  let mut curEnv := env
  let mut found : Array Association := #[]
  let mut failed : Array (Lean.Name × String) := #[]
  let mut i := 0
  while i < names.size do
    let slice := names.extract i (min (i + batchSize) names.size)
    let action : MetaM (Array Association × Array (Lean.Name × String)) := do
      let mut f := #[]
      let mut e := #[]
      for name in slice do
        let some (.defnInfo _) := (← getEnv).find? name | continue
        let structInfo? := Lean.Elab.Structural.eqnInfoExt.find? (← getEnv) name
        let saved ← Core.saveState
        let msgStart := saved.messages.unreported.size
        let snapStart := saved.snapshotTasks.size
        let outcome ← tryCatchRuntimeEx (do
            match ← getUnfoldEqnFor? name with
            | none => pure (Sum.inl none)
            | some equation =>
              let kenv := (← getEnv).checked.get
              if isKernelAccepted kenv equation then
                pure (Sum.inl (some equation))
              else
                let errs ← collectErrors msgStart snapStart
                let msg :=
                  if errs.isEmpty then s!"kernel rejected realized unfolding theorem `{equation}`"
                  else "\n".intercalate errs.toList
                pure (Sum.inr msg))
          fun error => do
            pure (Sum.inr (← error.toMessageData.toString))
        match outcome with
        | .inl none => pure ()
        | .inl (some equation) =>
          f := f.push { definition := name, equation }
        | .inr errMsg =>
          saved.restore
          let fallback? ← match structInfo? with
            | some info => tryDirectStructuralUnfold name info
            | none => pure none
          match fallback? with
          | some equation =>
            f := f.push { definition := name, equation }
          | none =>
            e := e.push (name, errMsg)
      return (f, e)
    let ((f, e), state) ← (action.run' {} {}).toIO ctx { env := curEnv }
    curEnv := state.env
    found := found ++ f
    failed := failed ++ e
    i := i + batchSize
  return (curEnv, found, failed)

/-- Extract constants newly added to `after.constants.map₂` compared to `before`. -/
private def diffNewConsts (before after : Lean.Environment) :
    Array (Lean.Name × Lean.ConstantInfo) :=
  after.constants.map₂.foldl (init := #[]) fun acc n ci =>
    if before.contains n then acc else acc.push (n, ci)

/-- Filter `names` in a read-only pass into already-realized unfolding equations
and recursive definitions that still need `getUnfoldEqnFor?`. -/
private def partitionPending (env : Lean.Environment) (names : List Lean.Name) :
    IO (Array Association × Array Lean.Name) := do
  let checkEnv := env.setExporting false
  let mut already : Array Association := #[]
  let mut defns : Array Lean.Name := #[]
  for name in names do
    let some (.defnInfo _) := checkEnv.find? name | continue
    let unfoldName := Lean.Meta.mkEqLikeNameFor checkEnv name Lean.Meta.unfoldThmSuffix
    if checkEnv.contains unfoldName && isKernelAccepted checkEnv.checked.get unfoldName then
      already := already.push { definition := name, equation := unfoldName }
    else
      defns := defns.push name
  if defns.isEmpty then
    return (already, #[])
  let ctx : Core.Context := { fileName := "<ix-equations>", fileMap := default, maxHeartbeats := 0 }
  let filterAction : CoreM (Array Lean.Name) := do
    let mut recDefns : Array Lean.Name := #[]
    for name in defns do
      if ← Lean.Meta.isRecursiveDefinition name then
        recDefns := recDefns.push name
    return recDefns
  let (recDefns, _) ← filterAction.toIO ctx { env := checkEnv }
  return (already, recDefns)

/-- Realize `f.eq_def` for every recursive definition among `names`, returning
the updated environment, associations, failures, and names newly added to `env`.
Uses parallel per-chunk `MetaM` elaboration with kernel-checked `addDeclCore`
replay (falling back sequentially on any collision or mutual-block addition) so
large closures avoid sequential single-core `MetaM` bottlenecks and persistent
extension bloat. -/
private def realizeWithAdded (env : Lean.Environment) (names : List Lean.Name) :
    IO (Lean.Environment × Array Association × Array (Lean.Name × String) × Array Lean.Name) := do
  let (already, candidates) ← partitionPending env names
  if candidates.isEmpty then
    return (env, already, #[], #[])
  if candidates.size ≤ 32 then
    let (env', found, failed) ← realizeBatch env candidates
    let added := (diffNewConsts env env').map (·.1)
    return (env', already ++ found, failed, added)
  -- Dynamically steal contiguous chunks of 32 recursive defs across up to 32 workers:
  -- contiguous slices preserve module/matcher locality (avoiding redundant helper
  -- elaboration across workers) while dynamic stealing eliminates chunk stragglers.
  let chunkSize := 32
  let mut chunks : Array (Array Lean.Name) := #[]
  let mut start := 0
  while start < candidates.size do
    chunks := chunks.push (candidates.extract start (min (start + chunkSize) candidates.size))
    start := start + chunkSize
  let workers := min 32 chunks.size
  let nextIdx ← IO.mkRef 0
  let workerTasks ← (Array.range workers).mapM fun _ =>
    IO.asTask do
      let mut out : Array (Nat × Array Lean.Name × Array Association × Array (Lean.Name × String) ×
          Array (Lean.Name × Lean.ConstantInfo)) := #[]
      repeat do
        let ci ← nextIdx.modifyGet fun i => (i, i + 1)
        if h : ci < chunks.size then
          let chunk := chunks[ci]
          let (chunkEnv, f, e) ← realizeBatch env chunk (batchSize := 32)
          -- Return only the newly generated constants (not `chunkEnv`) so the worker's
          -- `MetaM` environment extensions are reclaimed immediately.
          let newConsts := diffNewConsts env chunkEnv
          out := out.push (ci, chunk, f, e, newConsts)
        else
          break
      return out
  let mut orderedResults : Array (Option (Array Lean.Name × Array Association ×
      Array (Lean.Name × String) × Array (Lean.Name × Lean.ConstantInfo))) :=
    Array.replicate chunks.size none
  for t in workerTasks do
    let items ← IO.ofExcept t.get
    for (ci, chunk, f, e, newConsts) in items do
      orderedResults := orderedResults.set! ci (some (chunk, f, e, newConsts))
  let mut mergedEnv := env
  let mut found := already
  let mut failed : Array (Lean.Name × String) := #[]
  let mut addedNames : Array Lean.Name := #[]
  let mut fallbackDefs : Array Lean.Name := #[]
  for res? in orderedResults do
    let some (chunk, f, e, newConsts) := res? | continue
    let ordered := topoSortNewConsts newConsts
    let mut trialEnv := mergedEnv
    let mut trialAdded : Array Lean.Name := #[]
    let mut ok := true
    for (n, ci) in ordered do
      if trialEnv.contains n then
        continue
      match constInfoToDecl? ci with
      | none =>
        ok := false
        break
      | some decl =>
        match trialEnv.addDeclCore 0 (1000000 : USize) decl none true with
        | .ok envNext =>
          trialEnv := envNext
          trialAdded := trialAdded.push n
        | .error _ =>
          ok := false
          break
    if ok then
      mergedEnv := trialEnv
      found := found ++ f
      failed := failed ++ e
      addedNames := addedNames ++ trialAdded
    else
      fallbackDefs := fallbackDefs ++ chunk
  if !fallbackDefs.isEmpty then
    let beforeFb := mergedEnv
    let (envFb, fFb, eFb) ← realizeBatch mergedEnv fallbackDefs (batchSize := 32)
    mergedEnv := envFb
    found := found ++ fFb
    failed := failed ++ eFb
    addedNames := addedNames ++ (diffNewConsts beforeFb mergedEnv).map (·.1)
  return (mergedEnv, found, failed, addedNames)

/-- Realize `f.eq_def` for every recursive definition among `names`: structural,
well-founded (including `WellFounded.Nat.fix` fuel encodings), mutual and
`partial_fixpoint` definitions. Non-recursive definitions and constants that are
not definitions produce nothing. Every returned association is verified to have
been accepted into the kernel-checked environment (`env.checked.get.constants`).
A definition whose equation generation throws or is rejected by the kernel is
returned with its error message instead of being dropped or silently reported as
realized. -/
def realize (env : Lean.Environment) (names : List Lean.Name) :
    IO (Lean.Environment × Array Association × Array (Lean.Name × String)) := do
  let (env', found, failed, _) ← realizeWithAdded env names
  return (env', found, failed)

/-- Incrementally index newly added constants into an existing `UnitIndex`
(`O(|newNames|)` instead of rebuilding over the entire environment). -/
def updateUnitIndex (consts : Lean.ConstMap) (units : Ix.EnvScope.UnitIndex)
    (newNames : Array Lean.Name) : Ix.EnvScope.UnitIndex := Id.run do
  let mut idx := units
  for n in newNames do
    if let some o := Ix.EnvScope.unitAuxOwner? consts n then
      let k := Ix.EnvScope.unitKey consts o
      let members := idx.getD k #[]
      if !members.contains n then
        idx := idx.erase k
        idx := idx.insert k (members.push n)
  return idx

/-- Same as `close`, reusing and returning an incrementally maintained
`Ix.EnvScope.UnitIndex` so callers like `ix-compile` build the environment-wide
auxiliary index only once. -/
partial def closeWithUnits (env : Lean.Environment) (units : Ix.EnvScope.UnitIndex)
    (seeds : List Lean.Name) (words : Bool := false) (roots : List Lean.Name := seeds)
    (initClosed? : Option (List (Lean.Name × Lean.ConstantInfo)) := none) :
    IO (Lean.Environment × Ix.EnvScope.UnitIndex × List (Lean.Name × Lean.ConstantInfo) ×
      Array Association × Array (Lean.Name × String)) := do
  let mut curEnv := env
  let mut curUnits := units
  let mut curSeeds := seeds
  let mut seedsChanged := false
  -- With `words`, add all reached String, Word, Word-decision, Array, and statement-pinned
  -- equations in one batched pass before running `collectSelectedDepsWith`.
  if words then
    let stringEqns := Ix.Compile.StringEquations.neededFor curEnv
      (Ix.Compile.StringEquations.reachedOutsideTheorems curEnv roots)
    if !stringEqns.isEmpty then
      let before := curEnv
      curEnv ← Ix.Compile.WordEquations.add curEnv stringEqns
      let added := (diffNewConsts before curEnv).map (·.1)
      curUnits := updateUnitIndex curEnv.constants curUnits added
      curSeeds := curSeeds ++ stringEqns.map (·.theoremName)
      seedsChanged := true
    let wordRoots := roots ++ Ix.Compile.StringEquations.rightHandSides curEnv
    let reached := Ix.Compile.WordEquations.reachedOutsideTheorems curEnv wordRoots
    let wordEqns := Ix.Compile.WordEquations.neededFor curEnv reached
    let decEqns := Ix.Compile.WordEquations.neededDecFor curEnv reached
    let arrayEqns := Ix.Compile.ArrayEquations.neededFor curEnv
      (Ix.Compile.ArrayEquations.reachedOutsideTheorems curEnv wordRoots)
    let batchEqns := wordEqns ++ decEqns ++ arrayEqns
    if !batchEqns.isEmpty then
      let before := curEnv
      curEnv ← Ix.Compile.WordEquations.add curEnv batchEqns
      let added := (diffNewConsts before curEnv).map (·.1)
      curUnits := updateUnitIndex curEnv.constants curUnits added
      curSeeds := curSeeds ++ batchEqns.map (·.theoremName)
      seedsChanged := true
    let seedSet : Lean.NameSet := curSeeds.foldl (·.insert ·) {}
    let statementThms := (Ix.Compile.WordEquations.statementTheoremsFor curEnv reached).filter
      (!seedSet.contains ·)
    if !statementThms.isEmpty then
      curSeeds := curSeeds ++ statementThms
      seedsChanged := true
  let mut closed := match initClosed?, seedsChanged with
    | some c, false => c
    | _, _ => Ix.EnvScope.collectSelectedDepsWith curEnv curUnits curSeeds
  let mut visited : Lean.NameSet := {}
  let mut found : Array Association := #[]
  let mut failed : Array (Lean.Name × String) := #[]
  repeat do
    let pending := closed.filterMap fun (name, _) =>
      if visited.contains name then none else some name
    if pending.isEmpty then break
    let (nextEnv, newFound, newFailed, addedNames) ← realizeWithAdded curEnv pending
    curEnv := nextEnv
    visited := pending.foldl (·.insert ·) visited
    found := found ++ newFound
    failed := failed ++ newFailed
    if !addedNames.isEmpty then
      curUnits := updateUnitIndex curEnv.constants curUnits addedNames
    if newFound.isEmpty then break
    let equations := newFound.toList.map (·.equation)
    curSeeds := curSeeds ++ equations
    closed := Ix.EnvScope.collectSelectedDepsWith curEnv curUnits curSeeds
  let closedNames := closed.map (·.1)
  let strings := (Ix.Compile.StringEquations.associations closedNames).toArray.map
    fun (definition, equation) => ({ definition, equation } : Association)
  let wordDecs := (Ix.Compile.WordEquations.decAssociations closedNames).toArray.map
    fun (definition, equation) => ({ definition, equation } : Association)
  return (curEnv, curUnits, closed, found ++ strings ++ wordDecs, failed)

/-- Close `seeds` as a selected input (`Ix.EnvScope.collectSelectedDeps`, the
closure `ix compile --consts` compiles) and over the unfolding theorems of every
recursive definition it reaches, until no new theorem appears. The theorems'
own dependencies join the closure, and the recursive definitions among them
are processed in turn. With `words` (`ix compile`'s default with equations), every
fixed-width word operation reached from `roots` outside theorems
(`WordEquations.reachedOutsideTheorems`) adds its stored equation and the bridges
it mentions (`WordEquations.neededFor`) as seeds, plus any reached word decision
equations (`WordEquations.neededDecFor`), `Array` equations (`ArrayEquations.neededFor`),
and `String` equations (`StringEquations.neededFor`). Returns the environment with
the realized theorems, the closed constant list, the associations (including `String`
and word-decision equations) and the failures, each definition visited once. -/
def close (env : Lean.Environment) (seeds : List Lean.Name) (words : Bool := false)
    (roots : List Lean.Name := seeds) :
    IO (Lean.Environment × List (Lean.Name × Lean.ConstantInfo) × Array Association ×
      Array (Lean.Name × String)) := do
  let units := Ix.EnvScope.unitIndex env.constants
  let (env', _, closed, found, failed) ← closeWithUnits env units seeds words roots
  return (env', closed, found, failed)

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
