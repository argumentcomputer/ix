import IxCK.Kernel.Ixon.Reader
import IxCK.Kernel.CheckDecl
import IxCK.Kernel.Cached.CheckerC

/-!
# The inductive installer on one block of a compiled `.ixe`

The per-block half of `gate-check-ixe` (`Tests/Ix/Kernel/InductiveGateCheckIxe.lean`), which
reads only IxCK's modules: the installer's entry (`Ix.Kernel.checkDeclU`) on one inductive
declaration read from an Ixon record, over the dependency closure of the block in the
environment the records before it built.

* `closureOf`: the constants the block's terms, its constructors' and recursors' rules, its
  formers' projection tables and every installed role reach, through a lookup that prefers
  the constants `checkDeclU` installed for the blocks before (`Closure.mine`).
* `viewOps`: the cached core's reduction (`sharedOpsC`'s operations) at an index of the
  closure, extended by the constants the installer conses onto it.
* `recordsOf`: the block's stored record fields (`BlockRecords`), as the reader produces
  them from its decoded Ixon records (`storedBlockRecords`); none from the lowered block.
* `checkBlockAt`: the three together.
-/

namespace GateCheckIxe

open Ix.Kernel (ConstRef)
open Ix.Kernel.Reader

abbrev K := Ix.Kernel.Key .anon
abbrev CI := Ix.Kernel.ConstantInfo .anon
abbrev KEnv := Ix.Kernel.Env .anon
abbrev KDecl := Ix.Kernel.Declaration .anon

/-! ## The installer's reduction over a closure -/

/-- The index the cached core reduces at: the closure's (`base`, of `baseLen` constants),
and the one last built for an environment extending it (`cur`, for the environment whose
first two keys are `curKey`). -/
structure View where
  base : Ix.Kernel.FEnv .anon
  baseLen : Nat
  cur : Ix.Kernel.FEnv .anon
  curKey : Option K × Option K

abbrev M := StateT View (Ix.Kernel.Cached.CheckCM .anon)

def envKey (env : KEnv) : Option K × Option K :=
  (env.consts.head?.map (·.name), (env.consts.drop 1).head?.map (·.name))

/-- The index of `env`, an environment the installer built from the closure by consing
constants onto it. Switching index drops the memo caches, which are valid at one index only. -/
def feFor (env : KEnv) : M (Ix.Kernel.FEnv .anon) := do
  let v ← get
  let key := envKey env
  if key == v.curKey then return v.cur
  let n := env.consts.length
  unless v.baseLen ≤ n do
    throw (.internal "harness: an environment that does not extend the closure")
  let extras := env.consts.take (n - v.baseLen)
  let fe := extras.reverse.foldl Ix.Kernel.FEnv.push v.base
  set { v with cur := fe, curKey := key }
  (Ix.Kernel.Cached.flushC : Ix.Kernel.Cached.CheckCM .anon Unit)
  return fe

/-- The cached core's operations, at the index of the environment each call is given. -/
def viewOps : Ix.Kernel.CheckerOps .anon M where
  annotate env d e := do
    let fe ← feFor env
    Ix.Kernel.Cached.opE .verified fe (·.annotate) d e
  inferType env d e := do
    let fe ← feFor env
    Ix.Kernel.Cached.opE .verified fe (·.infer) d e
  isDefEq env d a b := do
    let fe ← feFor env
    Ix.Kernel.Cached.opB .verified fe d a b
  ensureSort env d e := do
    let fe ← feFor env
    Ix.Kernel.Cached.opS .verified fe d e
  whnf env d e := do
    let fe ← feFor env
    Ix.Kernel.Cached.opE .verified fe (·.whnf) d e
  leqLevel u s := (Ix.Kernel.Cached.isLeqLM u s : Ix.Kernel.Cached.CheckCM .anon Bool)
  orElse x k := fun v s => match x v s with
    | .ok ((true, v'), s') => .ok (((), v'), s')
    | .ok ((false, v'), s') => k none v' s'
    | .error e => k (some e) v s

/-! ## The closure of a block -/

/-- The keys a stored constant reaches: its terms' constants (a theorem's value excepted:
reduction never unfolds it), its `refKeys`, and an inductive's projection table. -/
def depsOf : CI → Array K
  | .thmInfo cv _ => (Ix.Kernel.constKeysOf [cv.type]).toArray
  | ci@(.indInfo cv _) =>
    (ci.refKeys ++ Ix.Kernel.constKeysOf ci.refExprs ++ [Ix.Kernel.projTableName cv.name]).toArray
  | ci => (ci.refKeys ++ Ix.Kernel.constKeysOf ci.refExprs).toArray

structure Closure where
  /-- each key's dependencies, computed once -/
  deps : Std.HashMap K (Array K) := {}
  /-- the roles installed so far -/
  roles : Array K := #[]
  /-- the constants the installer under test installed, which the closures prefer -/
  mine : Std.HashMap K CI := {}

/-- The constants reachable from `seeds`, `look` finding them, and the updated memo. -/
def closureOf (cl : Closure) (look : K → Option CI) (seeds : List K) : List CI × Closure :=
  Id.run do
    let mut cl := cl
    let mut seen : Std.HashSet K := {}
    let mut todo := seeds
    let mut out : Array CI := #[]
    let mut fuel := 100000000
    while fuel > 0 do
      fuel := fuel - 1
      match todo with
      | [] => fuel := 0
      | k :: rest =>
        todo := rest
        if seen.contains k then continue
        seen := seen.insert k
        let some ci := look k | continue
        out := out.push ci
        let ds ← match cl.deps[k]? with
          | some ds => pure ds
          | none =>
            let ds := depsOf ci
            cl := { cl with deps := cl.deps.insert k ds }
            pure ds
        todo := ds.toList ++ todo
    return (out.toList, cl)

/-! ## The stored records of a block -/

/-- The block's stored records as the reader produces them from the decoded records
(`storedBlockRecords`: every field copied from the block's Ixon records, the constructor
types read from their bytes), when they are keyed by the lowered block's first member. -/
def recordsOf (cx : Ctx .anon) (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst)
    (block : List CI) : Option (Ix.Kernel.BlockRecords .anon) :=
  match storedBlockRecords cx owner c ms, block with
  | .ok (k, b), .indInfo cv _ :: _ => if k == cv.name then some b else none
  | _, _ => none

/-! ## The run -/

def classOf (block : List CI) : String :=
  let k := (block.filter fun | .indInfo .. => true | _ => false).length
  let r := (block.filter fun | .recInfo .. => true | _ => false).length
  let size := if k == 1 then "1" else if k ≤ 4 then "2-4" else "5+"
  if Ix.Kernel.basisPinHit block |>.isSome then "basis"
  else if r > k then s!"nested/{size}"
  else if k == 1 then "single/1" else s!"mutual/{size}"

def outcomeOf : Ix.Kernel.CheckError .anon → String
  | .invalid _ => "reject"
  | .notImplemented _ => "decline"
  | .internal _ => "internal"

/-- **The installer on one inductive declaration** `d`, read from the record at `owner`
(`src`), over the closure of its block in the environment `look` sees (`fe`, then the
constants `cl.mine` holds): the class of the block, the installer's verdict, the constants it
installed beyond the closure, and the memo. -/
def checkBlockAt (cx : Ctx .anon) (cl : Closure) (fe : Ix.Kernel.FEnv .anon)
    (ev : Ix.Kernel.Evidences .anon) (owner : Address) (src : Option Ixon.Constant)
    (block : List CI) (d : KDecl) :
    Except (Ix.Kernel.CheckError .anon) (List CI) × Bool × Closure :=
  let recs? := match src with
    | some c => match c.info with
      | .muts ms => recordsOf cx owner c ms block
      | _ => none
    | none => none
  let look : K → Option CI := fun k => cl.mine[k]? <|> fe.find? k
  let seeds := Ix.Kernel.constKeysOf (block.flatMap (·.refExprs)) ++
    block.flatMap (·.refKeys) ++ cl.roles.toList
  let (cs, cl) := closureOf cl look seeds
  let env : KEnv := ⟨cs⟩
  let base := Ix.Kernel.mkFEnv env
  let view : View := { base, baseLen := cs.length, cur := base, curKey := envKey env }
  let res := ((Ix.Kernel.checkDeclU .verified viewOps ev env d recs?).run view).run {}
  match res with
  | .ok ((env', _), _) =>
    let extras := env'.consts.take (env'.consts.length - cs.length)
    (.ok extras, recs?.isSome, { cl with mine := extras.foldl (fun m ci => m.insert ci.name ci) cl.mine })
  | .error e => (.error e, recs?.isSome, cl)

end GateCheckIxe
