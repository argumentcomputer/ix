import IxCC.Lir.Syntax
import Std.Data.TreeSet

/-!
# Certified Physical LIR Dead-Function Compaction (`IxCC.Lir.Gc`)

Removes unreachable functions physically from a `Lir.Program` via kernel-reducible
BFS reachability from `P.main :: roots`, compacting `P.funcs` and remapping all
`FunId` references (`.call`, `.tail`, and `P.main`) while returning the partial
remapping array `map : Array (Option FunId)` so callers can remap export tables
or metadata.

Unreachable or out-of-bounds `FunId`s map to `kept.size` (out of bounds of the
compacted program), preserving stuck semantics without aliasing valid functions.

`stubUnreachable` is the index-preserving variant: it keeps every `FunId` and replaces each
unreached function's body with a single `trap` block (`trapStub`).
-/

set_option autoImplicit false

namespace IxCC.Lir.Gc

open IxCC.Lir

abbrev NatSet := Std.TreeSet Nat compare

/-- Functions directly called by a statement. -/
def Stmt.callees : Stmt → List FunId
  | .call _ f _ => [f]
  | _ => []

/-- Functions directly tail-called by a terminator. -/
def Term.callees : Term → List FunId
  | .tail f _ => [f]
  | _ => []

/-- Functions directly called or tail-called by a block. -/
def Block.callees (b : Block) : List FunId :=
  b.body.toList.flatMap Stmt.callees ++ Term.callees b.term

/-- Functions directly called or tail-called by a function. -/
def Func.callees (f : Func) : List FunId :=
  f.blocks.toList.flatMap Block.callees

/-- Direct callees of function `fn` in `P` (empty if out of bounds). -/
def calleesOf (P : Program) (fn : FunId) : List FunId :=
  match P.funcs[fn]? with
  | some f => Func.callees f
  | none => []

/-- All `FunId`s of `P.main` and every `.sysvExport` function in `P`. -/
def exportRoots (P : Program) : List FunId :=
  P.main :: (P.funcs.toList.zipIdx.filterMap fun (f, i) =>
    match f.conv with
    | .sysvExport _ => some i
    | .internal => none)

/-- One BFS frontier expansion over `P`'s call graph, keeping only in-bounds
unvisited functions. -/
def bfsStep (P : Program) (seen : NatSet) (frontier : List FunId) : NatSet × List FunId :=
  let (seen', fresh) := frontier.foldl (init := (seen, ([] : List FunId))) fun (s, acc) f =>
    if f < P.funcs.size && !s.contains f then
      (s.insert f, f :: acc)
    else
      (s, acc)
  (seen', fresh.reverse.flatMap (calleesOf P))

/-- Fuel-bounded BFS reachability over `P`'s call graph. -/
def bfs (P : Program) : Nat → NatSet → List FunId → NatSet
  | 0, seen, _ => seen
  | _, seen, [] => seen
  | fuel + 1, seen, frontier =>
      let (seen', next) := bfsStep P seen frontier
      bfs P fuel seen' next

/-- The set of all in-bounds functions reachable from `P.main :: roots`. -/
def reachable (roots : List FunId) (P : Program) : NatSet :=
  bfs P (P.funcs.size + 1) {} (P.main :: roots)

/-- Single-pass compaction table: returns `(kept, map)` where `kept` lists every
`i < n` with `seen.contains i` in ascending order, and `map[i] = some newIdx` iff
`kept[newIdx] = i` (and `none` otherwise). -/
def buildRemap (n : Nat) (seen : NatSet) : Array FunId × Array (Option FunId) :=
  (List.range n).foldl (init := (#[], #[])) fun (kept, map) i =>
    if seen.contains i then
      (kept.push i, map.push (some kept.size))
    else
      (kept, map.push none)

/-- Remap a `FunId` through `map`, sending unmapped/out-of-bounds IDs to `oob`. -/
def remapFunId (map : Array (Option FunId)) (oob : FunId) (f : FunId) : FunId :=
  match map[f]? with
  | some (some f') => f'
  | _ => oob

def remapStmt (map : Array (Option FunId)) (oob : FunId) : Stmt → Stmt
  | .call rs f as => .call rs (remapFunId map oob f) as
  | s => s

def remapTerm (map : Array (Option FunId)) (oob : FunId) : Term → Term
  | .tail f as => .tail (remapFunId map oob f) as
  | t => t

def remapBlock (map : Array (Option FunId)) (oob : FunId) (b : Block) : Block :=
  { b with
    body := b.body.map (remapStmt map oob)
    term := remapTerm map oob b.term }

def remapFunc (map : Array (Option FunId)) (oob : FunId) (f : Func) : Func :=
  { f with blocks := f.blocks.map (remapBlock map oob) }

/-- Physically compact `P` by retaining only functions reachable from `P.main :: roots`
and remapping all `FunId`s densely to `0 .. kept.size - 1`. Returns `(P', map)` where
`map[oldId]? = some (some newId)` for every retained function and `some none` for
every pruned function. -/
def compact (roots : List FunId) (P : Program) : Program × Array (Option FunId) :=
  let seen := reachable roots P
  let (kept, map) := buildRemap P.funcs.size seen
  let oob := kept.size
  let funcs := kept.map fun oldId =>
    remapFunc map oob (P.funcs[oldId]?.getD default)
  let main := remapFunId map oob P.main
  ({ funcs, main }, map)

/-- Convenience entry point retaining `P.main` and all `.sysvExport` functions. -/
def compactExports (P : Program) : Program × Array (Option FunId) :=
  compact (exportRoots P) P

/-- The one-block `trap` stub of `F`: same name, parameters, result count and calling
convention, so arities, `enter` and per-id tables see the same interface. -/
def trapStub (F : Func) : Func :=
  { F with blocks := #[{ term := .trap }] }

/-- Replace every function that `P.main :: roots` does not reach with its `trapStub`. No
function moves, so every `FunId` keeps its meaning; the reached functions are unchanged. -/
def stubUnreachable (roots : List FunId) (P : Program) : Program :=
  let seen := reachable roots P
  { P with funcs := P.funcs.mapIdx fun i F => if seen.contains i then F else trapStub F }

/-- Recover the dense inverse mapping `newId ↦ oldId` from a compaction map
`map : Array (Option FunId)` produced by `buildRemap`: retained functions appear
in ascending order of `oldId`, so `inv[newId]? = some oldId` iff
`map[oldId]? = some (some newId)`. -/
def invertMap (map : Array (Option FunId)) : Array FunId :=
  (List.range map.size).foldl (init := #[]) fun inv oldId =>
    match map[oldId]? with
    | some (some _) => inv.push oldId
    | _ => inv

/-- Pull back a per-function environment / clobber table `env : FunId → α` across
a compaction map `map`, falling back to `defaultVal` for out-of-bounds indices. -/
def remapEnv {α : Type} (map : Array (Option FunId)) (defaultVal : α)
    (env : FunId → α) : FunId → α :=
  let inv := invertMap map
  fun newId =>
    match inv[newId]? with
    | some oldId => env oldId
    | none => defaultVal

/-- Pull back an optional per-function representation table
`reps : FunId → Option α` across a compaction map `map`. -/
def remapReps {α : Type} (map : Array (Option FunId))
    (reps : FunId → Option α) : FunId → Option α :=
  remapEnv map none reps

/-- Lift compacted per-function data (`compactItems[newId]`) back to pre-GC
`FunId` indices via `map`: retained function `oldId` (where `map[oldId]? =
some (some newId)`) receives `compactItems[newId]?.getD defaultVal`, while
pruned functions receive `defaultVal`. -/
def unmapList {α : Type} (map : Array (Option FunId)) (defaultVal : α)
    (compactItems : List α) : List α :=
  let arr := compactItems.toArray
  map.toList.map fun
    | some newId => arr[newId]?.getD defaultVal
    | none => defaultVal

end IxCC.Lir.Gc
