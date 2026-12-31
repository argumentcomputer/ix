import IxCC.Fir.Shape
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# An untrusted producer of shape certificates (`IxCC.Fir.ShapeInfer`)

Design note: `plans/ONE-PIPELINE.md`, section 2.2. Nothing here is trusted or proved: the
certificate `infer` proposes is decided by `Fir.Shape.check`, and `run` falls back to the
certificate that states nothing (`trivial`) when the proposal is refused.

**The inference** is a forward data-flow analysis over the whole program, ascending from "no
value seen" for every variable, parameter, result and constructor field:

* an operand's shape is its variable's, `natLt (n + 1)` for a literal, `irr` for `□`;
* a primitive's result is `Fir.Shape.primShape` of its operands' shapes, the same function the
  checker uses (so bounds flow: `natLt a + natLt b` is `natLt (a + b)`, a word operation is a
  word of its width);
* a constructor application is `enum I`, `data d` or a closure (`fn any any`), by the table
  below, and joins its arguments' shapes into the fields of its entry; a projection out of a
  `data d` reads the field's shape (none yet out of a single-payload sum of which only the
  payload-less constructor has been seen); the predecessor a `Nat` peels to is `nat`;
* a call joins its arguments into the callee's parameters and reads the callee's result; a jump
  joins its arguments into the join point's parameters; `ret` and a tail call join into the
  function's result.

Rounds repeat until nothing changes. A bound that keeps growing (a counter in a loop) is widened
to `nat` after `Config.widenAfter` rounds. What is still unseen at a fixed point (the parameters
of a function nothing calls, a join point nothing jumps to, a field nothing builds, the result of
a function that never returns) is set to `any`, one class at a time, and the rounds resume.

**The data table.** `Fir` does not record which inductive a constructor belongs to, so the
producer is told (`Config.indOf`, from the source program). One entry per inductive with a
constructor in the program's table: an enumeration when every such constructor is field-less,
a data entry otherwise. Those entries are monovariant: two uses of one such inductive in a program
share an entry, whose fields join. A single-constructor structure or a single-payload sum type that
`indOf` does not cover (`Prod.mk`, `Option`) gets one dynamic entry per signature of its fields
(`DynData`, `FieldTag`: an array's element kind, a data entry, an enumeration, anything else), so
`Array UInt64 × UInt64` and `Array UInt64 × Bool` in one program have separate entries; `List`
has one entry per element kind. Without `indOf` no constructor is typed by an inductive.

**Roots.** The parameters of an export are whatever the caller passes; `Config.rootParam` is the
shape the producer assumes of each (`any` assumes nothing; `nat` is what today's entry wrapper
passes). The certificate's facts hold under that assumption (`ShapeSound` asks the arguments to
have the parameter shapes), so whoever runs an export must supply it.

**Arrays: the marked place.** The checker has the array rules (`Fir.Shape.ArrOk`, `arrOk`), but
`Fir.lower` still refuses array primitives, so no program this producer sees has one; it gives an
array primitive's result `any` (`primShape`), no `arr` shape is ever inferred, and the native
flow condition (`Fir.Rep.flowsOk`) holds of every certificate produced here. When array
primitives reach `Fir.lower`'s output (lane `prims-core`, design D9), their transfer function
(`Fir.Shape.arrShape`) goes in `rhsShape`, and the demotion loop of section 2.5 (lower an element
shape to `any` along every flow that `Shape.flowOk` refuses, report it) goes after `infer`.
-/

set_option autoImplicit false

namespace IxCC.Fir.ShapeInfer

open IxCC.Shape
open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Program CtorInfo)
open IxCC.Fir.Shape

/-- Signature tag for dynamic single-constructor struct specialization. An enumeration field
(`enum`, e.g. a `Bool`) has its own tag, so that two structures of one constructor that differ
there (`Array UInt64 × Bool` and `Array UInt64 × UInt64`) get two entries: joined into one entry,
the field would be `any`, and a value projected out of it and stored into a limb array would make
that array boxed, and with it every array it flows to (rule R2, lane W's B3). -/
inductive FieldTag where
  | other
  | arr (k : ElemKind)
  | arrNested (k : ElemKind)
  | data (d : Nat)
  | enum
  | nat
  | natPack
  deriving BEq, Inhabited

/-- Dynamic data entry specialized by `(ctorKey, fieldTags)` (for single-ctor structs and
`autoOptions` single-payload sum types). -/
structure DynData where
  key : Key.CtorKey
  sig : List FieldTag
  fields : List (Option Shape)
  nullaries : List Key.CtorKey := []
  optGroup? : Option Nat := none
  deriving Inhabited

/-- What the producer is told. -/
structure Config where
  /-- The inductive of a source constructor, where known. -/
  indOf : Src.CId → Option Src.CId := fun _ => none
  /-- The shape assumed of each parameter of an export. -/
  rootParam : Shape := .any
  /-- Per-export parameter shape overrides (`f ↦ [σ_0, ...]`), falling back to `rootParam`. -/
  rootParams : Src.NatMap (List Shape) := .leaf
  /-- Pre-seeded `DynData` entries (placed at `dynBase t + 0 ..< dynBase t + seedDynDatas.length`)
  for cross-export packed struct boundaries. -/
  seedDynDatas : List DynData := []
  /-- The most rounds the analysis runs. -/
  rounds : Nat := 96
  /-- From this round on, a bound that changes is widened to `nat`. -/
  widenAfter : Nat := 6
  /-- Narrow a variable's shape in the arm of a `Nat` comparison against a literal. -/
  narrow : Bool := true
  /-- Maximum number of dynamic struct/option `DataDecl` specializations. -/
  maxDynDatas : Nat := 512
  /-- Separate `nat` vs 64-bit word/`nat<2^64` in `FieldTag` and allow recursive/LUB
  `DynData` joins (enabled by `runCells` for combined `--nat-cells` closures). -/
  natPackTags : Bool := false

/-! ## Shapes: join and rendering -/

/-- Internal bottom element sentinel for polymorphic empty arrays during untrusted inference
(materialized to `.any` if unresolved at `certOf`). -/
def emptyElem : Shape := .inter .any .any

/-- Least widening bound at or above `n`, if `n ≤ 2^64`: a word width, or `2^63`, the bound below
which a natural is an immediate in the big-`Nat` mode (from `2^63` on it is a cell there). -/
def wordCap? (n : Nat) : Option Nat :=
  if n ≤ 2 ^ 8 then some (2 ^ 8)
  else if n ≤ 2 ^ 16 then some (2 ^ 16)
  else if n ≤ 2 ^ 32 then some (2 ^ 32)
  else if n ≤ 2 ^ 63 then some (2 ^ 63)
  else if n ≤ 2 ^ 64 then some (2 ^ 64)
  else none

def joinNatLt (widen : Bool) (a b : Nat) : Shape :=
  if b ≤ a then .natLt a
  else if widen then
    match wordCap? b with
    | some cap => .natLt cap
    | none => .nat
  else .natLt b

/-- An upper bound of two shapes under `Shape.le`. -/
def join (widen : Bool) : Shape → Shape → Shape
  | .inter .any .any, τ => τ
  | σ, .inter .any .any => σ
  | .arr e n, .arr e' n' => .arr (join widen e e') (if n == n' then n else none)
  | .word w, .word w' =>
    if w == w' then .word w else joinNatLt widen w.size w'.size
  | .word w, .natLt b =>
    if b ≤ w.size then .natLt w.size else joinNatLt widen w.size b
  | .natLt b, .word w =>
    if b ≤ w.size then .natLt w.size else joinNatLt widen b w.size
  | .word _, .nat | .nat, .word _ => .nat
  | .natLt a, .natLt b => joinNatLt widen a b
  | .natLt _, .nat => .nat
  | .nat, .natLt _ => .nat
  | σ, τ => if σ == τ then σ else .any

def joinOpt (widen : Bool) : Option Shape → Option Shape → Option Shape
  | none, r => r
  | l, none => l
  | some a, some b => some (join widen a b)

def joinList (widen : Bool) : List (Option Shape) → List (Option Shape) → List (Option Shape)
  | a :: as, b :: bs => joinOpt widen a b :: joinList widen as bs
  | as, [] => as
  | [], _ => []

/-- A shape on one line. -/
def render : Shape → String
  | .any => "any"
  | .irr => "irr"
  | .nat => "nat"
  | .natLt b => s!"nat<{b}"
  | .word w => s!"word{w.bits}"
  | .enum i => s!"enum#{i}"
  | .data d => s!"data{d}"
  | .fn a b => s!"({render a} -> {render b})"
  | .inter a b => s!"({render a} & {render b})"
  | .arr e n =>
    match n with
    | some n => s!"arr[{n}] {render e}"
    | none => s!"arr {render e}"

/-! ## The data table -/

/-- The constructors of one inductive that the program's table lists, with their arities. -/
structure Group where
  ind : Src.CId
  ctors : List (Key.CtorKey × Nat)
  deriving Inhabited

def addCtor (ind : Src.CId) (k : Key.CtorKey) (arity : Nat) : List Group → List Group
  | [] => [{ ind, ctors := [(k, arity)] }]
  | g :: rest =>
    if g.ind == ind then
      (if g.ctors.any (·.1 == k) then g else { g with ctors := g.ctors ++ [(k, arity)] }) :: rest
    else g :: addCtor ind k arity rest

/-- How a constructor is typed. -/
inductive Kind where
  | clo
  | enum (ind : Src.CId)
  | data (d ci : Nat)
  | listNil
  | listCons
  | autoStruct (arity : Nat)
  | autoOptNone (gi : Nat)
  | autoOptSome (gi : Nat) (nulls : List Key.CtorKey) (arity : Nat)
  | other

/-- The enumerations and data entries of a program. -/
structure Tables where
  enums : List (Src.CId × List Key.CtorKey) := []
  datas : List Group := []
  /-- When `Fir.listCtors P.ctors P.known = some (nilC, consC)`, the base index of the 7
  specialized `List` entries (`[w8, w16, w32, w63, w64, any, bot]`) placed right after `datas`. -/
  listBase : Option Nat := none
  listNil : Option Key.CtorKey := none
  listCons : Option Key.CtorKey := none
  /-- Single-constructor keys (arity > 0, not in a multi-ctor `.case` or `indOf` group) eligible
  for array-field-kind-indexed `DataDecl` specialization (`Prod.mk`, `Output.mk`, `CafBundle`). -/
  autoStructs : List (Key.CtorKey × Nat) := []
  /-- Multi-ctor `.case` groups with ≥ 1 nullary constructors and exactly 1 payload constructor
  (e.g., `Option`, single-payload sum types), dynamically specialized by payload `FieldTag`
  with a polymorphic bottom/fallback entry at `optBase + gi` for the nullary constructors. -/
  autoOptions : List (List Key.CtorKey × Key.CtorKey × Nat) := []
  /-- Precomputed `Src.CId → Kind` index for O(log N) `classify`. -/
  srcKindMap : Src.NatMap Kind := .leaf
  narrow : Bool := true
  maxDynDatas : Nat := 512
  natPackTags : Bool := false
  seedDynLen : Nat := 0
  deriving Inhabited

def listShapeIdx (e : Shape) : Nat :=
  if e == emptyElem then 6
  else match e.elemKind with
  | .packed .w8 => 0
  | .packed .w16 => 1
  | .packed .w32 => 2
  | .packed .w64 => if e.le (.natLt (2 ^ 63)) then 3 else 4
  | .boxed => 5

def listKindIdx : ElemKind → Nat
  | .packed .w8 => 0
  | .packed .w16 => 1
  | .packed .w32 => 2
  | .packed .w64 => 4
  | .boxed => 5

def listElemOfIdx : Nat → Shape
  | 0 => .natLt (2 ^ 8)
  | 1 => .natLt (2 ^ 16)
  | 2 => .natLt (2 ^ 32)
  | 3 => .natLt (2 ^ 63)
  | 4 => .natLt (2 ^ 64)
  | _ => .any

def isListData (t : Tables) (d : Nat) : Option Nat :=
  match t.listBase with
  | some base => if base ≤ d && d < base + 7 then some (d - base) else none
  | none => none

def joinListIdx : Nat → Nat → Nat
  | 6, k => k
  | k, 6 => k
  | a, b => max a b

def optBase (t : Tables) : Nat :=
  t.datas.length + (if t.listBase.isSome then 7 else 0)

def isOptBot (t : Tables) (d : Nat) : Option Nat :=
  let b := optBase t
  if b ≤ d && d < b + t.autoOptions.length then some (d - b) else none

def dynBase (t : Tables) : Nat :=
  optBase t + t.autoOptions.length

mutual
/-- Collect constructor keys that appear together in any `.case` expression. -/
def caseGroupsCode : Code → List (List Key.CtorKey) → List (List Key.CtorKey)
  | .bind _ _ k, acc => caseGroupsCode k acc
  | .jp _ _ _ b k, acc => caseGroupsCode k (caseGroupsCode b acc)
  | .case _ alts d, acc =>
    let ks := alts.map (·.key)
    let acc1 := if ks.length ≥ 2 then ks :: acc else acc
    caseGroupsOpt d (caseGroupsAlts alts acc1)
  | .jmp .., acc | .ret _, acc | .tcall .., acc | .trap, acc => acc

def caseGroupsAlts : List Alt → List (List Key.CtorKey) → List (List Key.CtorKey)
  | [], acc => acc
  | .mk _ b :: rest, acc => caseGroupsAlts rest (caseGroupsCode b acc)

def caseGroupsOpt : Option Code → List (List Key.CtorKey) → List (List Key.CtorKey)
  | none, acc => acc
  | some c, acc => caseGroupsCode c acc
end

private def mergeKeySet (ks : List Key.CtorKey) (sets : List (List Key.CtorKey)) :
    List (List Key.CtorKey) :=
  let (hit, miss) := sets.partition fun s => ks.any fun k => s.contains k
  let merged := (ks :: hit).foldl (init := []) fun acc s =>
    s.foldl (fun a k => if a.contains k then a else a ++ [k]) acc
  merged :: miss

def tables (P : Program) (cfg : Config) : Tables :=
  let listC := Fir.listCtors P.ctors P.known
  let listNilK := listC.map (·.1.key)
  let listConsK := listC.map (·.2.key)
  let isSpecial (k : Key.CtorKey) : Bool :=
    P.known.natZero == some k || P.known.natSucc == some k ||
      listNilK == some k || listConsK == some k
  let groups0 := P.ctors.foldl (init := ([] : List Group)) fun gs r =>
    match r.key with
    | .src c =>
      if isSpecial r.key then gs
      else
        match cfg.indOf c with
        | some ind => addCtor ind r.key r.arity gs
        | none => gs
    | .clo _ _ | .arr => gs
  -- Keys not covered by `cfg.indOf`: group multi-ctor `.case` siblings automatically, and keep
  -- remaining arity > 0 single-ctor structs in `autoStructs` for array-field specialization.
  let covered (k : Key.CtorKey) : Bool :=
    isSpecial k || groups0.any fun g => g.ctors.any (·.1 == k)
  let rawCaseSets := P.funs.toList.foldl (init := ([] : List (List Key.CtorKey))) fun acc (_, fd) =>
    caseGroupsCode fd.body acc
  let caseSets := rawCaseSets.foldl (init := []) fun acc ks =>
    let ks' := ks.filter fun k => match k with | .src _ => !covered k | _ => false
    if ks'.length ≥ 2 then mergeKeySet ks' acc else acc
  let arityOf (k : Key.CtorKey) : Option Nat :=
    (P.ctors.find? (·.key == k)).map (·.arity)
  let autoGroups := caseSets.zipIdx.filterMap fun (ks, idx) =>
    let cs := ks.filterMap fun k => (arityOf k).map (k, ·)
    if cs.isEmpty then none else some { ind := 1000000 + idx, ctors := cs : Group }
  let isAutoOptGroup (g : Group) : Bool :=
    (g.ctors.filter (·.2 > 0)).length == 1 && (g.ctors.filter (·.2 == 0)).length ≥ 1
  let (optAutoGroups, restAutoGroups) := autoGroups.partition isAutoOptGroup
  let autoOptions := optAutoGroups.filterMap fun g =>
    let nulls := (g.ctors.filter (·.2 == 0)).map (·.1)
    match g.ctors.filter (·.2 > 0) with
    | [(someK, ar)] => if nulls.isEmpty then none else some (nulls, someK, ar)
    | _ => none
  let allGroups := groups0 ++ autoGroups
  let inGroup (k : Key.CtorKey) : Bool :=
    isSpecial k || allGroups.any fun g => g.ctors.any (·.1 == k)
  let autoStructs := P.ctors.filterMap fun r =>
    match r.key with
    | .src _ => if !inGroup r.key && r.arity > 0 then some (r.key, r.arity) else none
    | _ => none
  let staticGroups := groups0 ++ restAutoGroups
  let enums := (staticGroups.filter fun g => g.ctors.all (·.2 == 0)).map fun g => (g.ind, g.ctors.map (·.1))
  let datas := staticGroups.filter fun g => !g.ctors.all (·.2 == 0)
  let srcKindMap : Src.NatMap Kind := Id.run do
    let mut m : Src.NatMap Kind := .leaf
    for (k, ar) in autoStructs do
      if let .src c := k then m := m.insert c (.autoStruct ar)
    for ((nulls, someK, ar), gi) in autoOptions.zipIdx do
      if let .src c := someK then m := m.insert c (.autoOptSome gi nulls ar)
      for nk in nulls do
        if let .src c := nk then m := m.insert c (.autoOptNone gi)
    for (g, d) in datas.zipIdx do
      for ((k, _), ci) in g.ctors.zipIdx do
        if let .src c := k then m := m.insert c (.data d ci)
    for (ind, ks) in enums do
      for k in ks do
        if let .src c := k then m := m.insert c (.enum ind)
    if let some (.src c) := listConsK then m := m.insert c .listCons
    if let some (.src c) := listNilK then m := m.insert c .listNil
    return m
  { enums
    datas
    listBase := if listC.isSome then some datas.length else none
    listNil := listNilK
    listCons := listConsK
    autoStructs
    autoOptions
    srcKindMap
    narrow := cfg.narrow
    maxDynDatas := cfg.maxDynDatas
    natPackTags := cfg.natPackTags
    seedDynLen := cfg.seedDynDatas.length }

def keyIndex (k : Key.CtorKey) : List (Key.CtorKey × Nat) → Nat → Option Nat
  | [], _ => none
  | e :: rest, i => if e.1 == k then some i else keyIndex k rest (i + 1)

def findData (k : Key.CtorKey) : List Group → Nat → Option (Nat × Nat)
  | [], _ => none
  | g :: rest, d =>
    match keyIndex k g.ctors 0 with
    | some ci => some (d, ci)
    | none => findData k rest (d + 1)

def findAutoOpt (k : Key.CtorKey) :
    List (List Key.CtorKey × Key.CtorKey × Nat) → Nat → Option Kind
  | [], _ => none
  | (nulls, someK, ar) :: rest, gi =>
    if nulls.contains k then some (.autoOptNone gi)
    else if someK == k then some (.autoOptSome gi nulls ar)
    else findAutoOpt k rest (gi + 1)

def classify (t : Tables) (k : Key.CtorKey) : Kind :=
  match k with
  | .clo _ _ => .clo
  | .src c => t.srcKindMap.getD c .other
  | .arr => .other

/-! ## The analysis state -/

/-- Index `dynDatas` by source constructor id (`Key.CtorKey.src c`) for O(1) lookup. -/
private def buildDynBySrc (dynDatas : Array DynData) : Src.NatMap (Array Nat) :=
  let rec go (i : Nat) (m : Src.NatMap (Array Nat)) : Src.NatMap (Array Nat) :=
    if h : i < dynDatas.size then
      let m' := match dynDatas[i].key with
        | .src c => m.insert c ((m.getD c #[]).push i)
        | _ => m
      go (i + 1) m'
    else m
  go 0 .leaf

private def addDynBySrc (m : Src.NatMap (Array Nat)) (k : Key.CtorKey) (idx : Nat) :
    Src.NatMap (Array Nat) :=
  match k with
  | .src c => m.insert c ((m.getD c #[]).push idx)
  | _ => m

/-- What has been seen so far: a missing variable, result or `none` slot is "no value yet". -/
structure St where
  vars : Src.NatMap (Src.NatMap Shape) := .leaf
  params : Src.NatMap (List (Option Shape)) := .leaf
  rets : Src.NatMap Shape := .leaf
  /-- `fields[d][ci][i]`: field `i` of constructor `ci` of data entry `d`. -/
  fields : Array (Array (List (Option Shape))) := #[]
  /-- Dynamic array-kind-specialized single-ctor entries (`d = dynBase t + idx`). -/
  dynDatas : Array DynData := #[]
  /-- `Src.CId → Array idx` index into `dynDatas` for O(1) key lookup. -/
  dynBySrc : Src.NatMap (Array Nat) := .leaf
  changed : Bool := false
  vmChanged : Bool := false
  newDynAdded : Bool := false
  changedDataKeys : Src.NatSet := .leaf
  changedParams : Src.NatSet := .leaf
  changedRets : Src.NatSet := .leaf
  deriving Inhabited

def St.touch (st : St) (ch : Bool) : St :=
  if ch then { st with changed := true, vmChanged := true } else st

/-- The walk of one function: its variables, and the program-wide state. -/
structure W where
  vm : Src.NatMap Shape
  st : St

/-- What is fixed during the walk of one function. -/
structure Cx where
  P : Program
  t : Tables
  widen : Bool
  f : FunId
  jps : Src.NatMap (List Var)
  jpsAll : Src.NatMap (List (List Var)) := .leaf
  /-- Frozen live functions that dead-function inference must not mutate. -/
  frozen : Src.NatMap Bool := .leaf
  /-- When `true`, do not widen static `fields` or live `dynDatas` (`idx < liveDynLimit`). -/
  deadMode : Bool := false
  liveDynLimit : Nat := 0

def updAt {α : Type} : List α → Nat → (α → α) → List α
  | [], _, _ => []
  | a :: as, 0, f => f a :: as
  | a :: as, i + 1, f => a :: updAt as i f

def optGroupOf (t : Tables) (dynDatas : Array DynData) (d : Nat) : Option Nat :=
  let db := dynBase t
  if db ≤ d then (dynDatas[d - db]?).bind (·.optGroup?) else none

/-- Whether the first field tag list is subsumed by the second, position by position: equal tags;
an `optBot` entry under a concrete `autoOptions` entry of its group; or an array packed in a width
at most the other's. Two entries of one constructor that meet at a binder hold values of one source type, so
arrays whose packed widths differ there differ only in the element range seen so far (an array
filled with `0` is bytes, the limb array it meets is words); taking the wider entry keeps the
struct instead of losing it to `any`, which no later round recovers. -/
private def fieldTagsMoreSpecificFuel (t : Tables) (dynDatas : Array DynData) :
    Nat → List FieldTag → List FieldTag → Bool
  | _, [], [] => true
  | fuel, t1 :: r1, t2 :: r2 =>
    let ok :=
      if t1 == t2 then true
      else match t1, t2 with
        | .natPack, .nat => true
        | .data b, .data d =>
          match isOptBot t b, optGroupOf t dynDatas d with
          | some gi1, some gi2 => gi1 == gi2
          | _, _ =>
            match fuel with
            | 0 => false
            | fuel' + 1 =>
              let db := dynBase t
              if db ≤ b && db ≤ d then
                match dynDatas[b - db]?, dynDatas[d - db]? with
                | some dd1, some dd2 =>
                  dd1.key == dd2.key && dd1.sig.length == dd2.sig.length &&
                    fieldTagsMoreSpecificFuel t dynDatas fuel' dd1.sig dd2.sig
                | _, _ => false
              else false
        | .arr (.packed w1), .arr (.packed w2) => decide (w1.size ≤ w2.size)
        | .arrNested (.packed w1), .arrNested (.packed w2) => decide (w1.size ≤ w2.size)
        | _, _ => false
    ok && fieldTagsMoreSpecificFuel t dynDatas fuel r1 r2
  | _, _, _ => false

private def fieldTagsMoreSpecific (t : Tables) (dynDatas : Array DynData)
    (s1 s2 : List FieldTag) : Bool :=
  fieldTagsMoreSpecificFuel t dynDatas (if t.natPackTags then 6 else 0) s1 s2

/-- If `d1` and `d2` are `DynData` entries of the same constructor where one subsumes the other
(`fieldTagsMoreSpecific`), or (when `t.natPackTags` is enabled) another existing entry of the
same constructor subsumes both, return the subsuming index. -/
def dynMoreSpecific (t : Tables) (dynDatas : Array DynData)
    (dynBySrc : Src.NatMap (Array Nat)) (d1 d2 : Nat) : Option Nat :=
  let db := dynBase t
  if db ≤ d1 && db ≤ d2 then
    match dynDatas[d1 - db]?, dynDatas[d2 - db]? with
    | some dd1, some dd2 =>
      if dd1.key == dd2.key && dd1.sig.length == dd2.sig.length then
        if fieldTagsMoreSpecific t dynDatas dd1.sig dd2.sig then some d2
        else if fieldTagsMoreSpecific t dynDatas dd2.sig dd1.sig then some d1
        else if !t.natPackTags then none
        else
          match dd1.key with
          | .src c =>
            let idxs := dynBySrc.getD c #[]
            (idxs.findSome? fun i =>
              match dynDatas[i]? with
              | some dd =>
                if dd.key == dd1.key && dd.sig.length == dd1.sig.length &&
                    fieldTagsMoreSpecific t dynDatas dd1.sig dd.sig &&
                    fieldTagsMoreSpecific t dynDatas dd2.sig dd.sig then
                  some (db + i)
                else none
              | none => none)
          | _ =>
            let rec findLub (i : Nat) : Option Nat :=
              if h : i < dynDatas.size then
                let dd := dynDatas[i]
                if dd.key == dd1.key && dd.sig.length == dd1.sig.length &&
                    fieldTagsMoreSpecific t dynDatas dd1.sig dd.sig &&
                    fieldTagsMoreSpecific t dynDatas dd2.sig dd.sig then
                  some (db + i)
                else findLub (i + 1)
              else none
            findLub 0
      else none
    | _, _ => none
  else none

/-- Join two shapes with awareness of the 6 specialized `List` entries and `autoOptions` in `t`. -/
def joinT (t : Tables) (dynDatas : Array DynData) (dynBySrc : Src.NatMap (Array Nat))
    (widen : Bool) (σ τ : Shape) : Shape :=
  match σ, τ with
  | .data d1, .data d2 =>
    if d1 == d2 then .data d1
    else
      match t.listBase, isListData t d1, isListData t d2 with
      | some base, some k1, some k2 => .data (base + joinListIdx k1 k2)
      | _, _, _ =>
        match isOptBot t d1, optGroupOf t dynDatas d2 with
        | some gi, some gi2 => if gi == gi2 then .data d2 else .any
        | _, _ =>
          match isOptBot t d2, optGroupOf t dynDatas d1 with
          | some gi, some gi1 => if gi == gi1 then .data d1 else .any
          | _, _ =>
            match dynMoreSpecific t dynDatas dynBySrc d1 d2 with
            | some d => .data d
            | none => .any
  | _, _ => join widen σ τ

def joinOptT (t : Tables) (dynDatas : Array DynData) (dynBySrc : Src.NatMap (Array Nat))
    (widen : Bool) : Option Shape → Option Shape → Option Shape
  | none, r => r
  | l, none => l
  | some a, some b => some (joinT t dynDatas dynBySrc widen a b)

def joinListT (t : Tables) (dynDatas : Array DynData) (dynBySrc : Src.NatMap (Array Nat))
    (widen : Bool) : List (Option Shape) → List (Option Shape) → List (Option Shape)
  | a :: as, b :: bs => joinOptT t dynDatas dynBySrc widen a b :: joinListT t dynDatas dynBySrc widen as bs
  | as, [] => as
  | [], _ => []

def setVarT (t : Tables) (dynDatas : Array DynData) (dynBySrc : Src.NatMap (Array Nat))
    (widen : Bool) (vm : Src.NatMap Shape)
    (x : Var) (r : Option Shape) : Src.NatMap Shape × Bool :=
  match r with
  | none => (vm, false)
  | some σ =>
    match vm.get? x with
    | none => (vm.insert x σ, true)
    | some old =>
      let new := joinT t dynDatas dynBySrc widen old σ
      if new == old then (vm, false) else (vm.insert x new, true)

def argShape? (vm : Src.NatMap Shape) : Arg → Option Shape
  | .var x => vm.get? x
  | .lit (.nat n) => some (.natLt (n + 1))
  | .lit (.str _) => some .any
  | .erased => some .irr

def argShapes? (vm : Src.NatMap Shape) : List Arg → Option (List Shape)
  | [] => some []
  | a :: as =>
    match argShape? vm a, argShapes? vm as with
    | some σ, some σs => some (σ :: σs)
    | _, _ => none

def fieldsOf (st : St) (d ci : Nat) : List (Option Shape) :=
  ((st.fields[d]?).bind (·[ci]?)).getD []

/-- A call's arguments, joined into the callee's parameters. -/
def callArgs (cx : Cx) (w : W) (g : FunId) (as : List Arg) : W :=
  if cx.frozen.getD g false then w
  else
    let cur := w.st.params.getD g []
    let new := joinListT cx.t w.st.dynDatas w.st.dynBySrc cx.widen cur (as.map (argShape? w.vm))
    if new == cur then w
    else { w with st := { w.st with
        params := w.st.params.insert g new
        changed := true
        changedParams := Src.NatSet.insert w.st.changedParams g } }

/-- A constructor's arguments, joined into its entry's fields. -/
def joinFields (cx : Cx) (w : W) (d ci : Nat) (as : List Arg) : W :=
  if cx.deadMode then w
  else
    let cur := fieldsOf w.st d ci
    let new := joinListT cx.t w.st.dynDatas w.st.dynBySrc cx.widen cur (as.map (argShape? w.vm))
    if new == cur then w
    else
      let dk' := match cx.t.datas[d]?.bind (fun g => g.ctors[ci]?) with
        | some (.src c, _) => Src.NatSet.insert w.st.changedDataKeys c
        | _ => w.st.changedDataKeys
      { w with st := { w.st with
          fields := w.st.fields.modify d fun e => e.set! ci new
          changed := true
          changedDataKeys := dk' } }

def fieldSigOf (natPackTags : Bool := false) (s : Option Shape) : FieldTag :=
  match s with
  | some (.arr (.arr e' _) _) => if e' == emptyElem then .other else .arrNested e'.elemKind
  | some (.arr e _) => if e == emptyElem then .other else .arr e.elemKind
  | some (.data d) => .data d
  | some (.enum _) => .enum
  | some (.word _) => if natPackTags then .natPack else .other
  | some (.natLt b) => if natPackTags then (if b ≤ 2 ^ 64 then .natPack else .nat) else .other
  | some .nat => if natPackTags then .nat else .other
  | _ => .other

private def hasUnresolvedDynArg (t : Tables) : List (Option Shape) → Bool
  | [] => false
  | none :: _ => true
  | some (.arr (.arr e' _) _) :: rest => e' == emptyElem || hasUnresolvedDynArg t rest
  | some (.arr e _) :: rest => e == emptyElem || hasUnresolvedDynArg t rest
  | some (.data d) :: rest => isListData t d == some 6 || hasUnresolvedDynArg t rest
  | _ :: rest => hasUnresolvedDynArg t rest

def findDynData (k : Key.CtorKey) (sig : List FieldTag)
    (dynDatas : Array DynData) (dynBySrc : Src.NatMap (Array Nat)) : Option Nat :=
  match k with
  | .src c =>
    (dynBySrc.getD c #[]).findSome? fun i =>
      match dynDatas[i]? with
      | some dd => if dd.key == k && dd.sig == sig then some i else none
      | none => none
  | _ =>
    let rec go (i : Nat) : Option Nat :=
      if h : i < dynDatas.size then
        let dd := dynDatas[i]
        if dd.key == k && dd.sig == sig then some i else go (i + 1)
      else none
    go 0

private def fieldFitsSeed (aShape : Option Shape) (seedShape : Option Shape) : Bool :=
  match aShape, seedShape with
  | some a, some s =>
    a == s ||
    match a, s with
    | .arr ae _, .arr se _ =>
      ae == emptyElem || (ae.le se && se.elemKind != .boxed)
    | _, _ => a.le s && fieldSigOf true (some a) == fieldSigOf true (some s)
  | _, _ => false

private def findSeedDynData (k : Key.CtorKey) (nullaries : List Key.CtorKey)
    (aShapes : List (Option Shape)) (seedLen : Nat) (dynDatas : Array DynData)
    (dynBySrc : Src.NatMap (Array Nat)) : Option Nat :=
  if seedLen == 0 then none
  else match k with
  | .src c =>
    (dynBySrc.getD c #[]).findSome? fun i =>
      if i ≥ seedLen then none
      else match dynDatas[i]? with
      | some dd =>
        if dd.key == k && dd.nullaries == nullaries &&
            dd.fields.length == aShapes.length &&
            (aShapes.zip dd.fields).all (fun (a, s) => fieldFitsSeed a s) then
          some i
        else none
      | none => none
  | _ =>
    let lim := min seedLen dynDatas.size
    let rec go (i : Nat) : Option Nat :=
      if h : i < lim then
        let dd := dynDatas[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _))
        if dd.key == k && dd.nullaries == nullaries &&
            dd.fields.length == aShapes.length &&
            (aShapes.zip dd.fields).all (fun (a, s) => fieldFitsSeed a s) then
          some i
        else go (i + 1)
      else none
    termination_by min seedLen dynDatas.size - i
    go 0

def joinDynStruct (cx : Cx) (w : W) (k : Key.CtorKey) (as : List Arg)
    (nullaries : List Key.CtorKey := []) (optGroup? : Option Nat := none) : Option Shape × W :=
  let aShapes := as.map (argShape? w.vm)
  if hasUnresolvedDynArg cx.t aShapes then (none, w)
  else
    let base := dynBase cx.t
    match findSeedDynData k nullaries aShapes cx.t.seedDynLen w.st.dynDatas w.st.dynBySrc with
    | some idx => (some (.data (base + idx)), w)
    | none =>
      let sig := aShapes.map (fieldSigOf cx.t.natPackTags)
      match findDynData k sig w.st.dynDatas w.st.dynBySrc with
      | some idx =>
        let cur := (w.st.dynDatas[idx]?).map (·.fields) |>.getD []
        let new := joinListT cx.t w.st.dynDatas w.st.dynBySrc cx.widen cur aShapes
        if new == cur then (some (.data (base + idx)), w)
        else if cx.deadMode && idx < cx.liveDynLimit then (some .any, w)
        else
          let dd' := { key := k, sig, fields := new, nullaries, optGroup? : DynData }
          let dk' := match k with
            | .src c => Src.NatSet.insert w.st.changedDataKeys c
            | _ => w.st.changedDataKeys
          (some (.data (base + idx)),
            { w with st := { w.st with
                dynDatas := w.st.dynDatas.set! idx dd'
                changed := true
                changedDataKeys := dk' } })
      | none =>
        if w.st.dynDatas.size < cx.t.maxDynDatas then
          let idx := w.st.dynDatas.size
          let dd : DynData := { key := k, sig, fields := aShapes, nullaries, optGroup? }
          (some (.data (base + idx)),
            { w with st := { w.st with
                dynDatas := w.st.dynDatas.push dd
                dynBySrc := addDynBySrc w.st.dynBySrc k idx
                changed := true
                newDynAdded := true } })
        else (some .any, w)

/-- A shape joined into the result of the function being walked. -/
def joinRet (cx : Cx) (w : W) (r : Option Shape) : W :=
  match r with
  | none => w
  | some σ =>
    match w.st.rets.get? cx.f with
    | none =>
      { w with st := { w.st with
          rets := w.st.rets.insert cx.f σ
          changed := true
          changedRets := Src.NatSet.insert w.st.changedRets cx.f } }
    | some old =>
      let new := joinT cx.t w.st.dynDatas w.st.dynBySrc cx.widen old σ
      if new == old then w
      else { w with st := { w.st with
          rets := w.st.rets.insert cx.f new
          changed := true
          changedRets := Src.NatSet.insert w.st.changedRets cx.f } }

/-- The enumeration in `t` containing both pinned `Bool` constructors of `P`, if present. -/
def boolEnum? (P : Program) (t : Tables) : Option Src.CId :=
  match P.known.boolTrue, P.known.boolFalse with
  | some tt, some ff =>
    (t.enums.find? fun e => e.2.contains tt && e.2.contains ff).map (·.1)
  | _, _ => none

/-- Array primitive transfer function for untrusted inference (handles `empty`, `ofList`, `toList`
and joins polymorphic `emptyElem` with pushed/set element shapes). -/
def arrInferShape (cx : Cx) (dynDatas : Array DynData) (dynBySrc : Src.NatMap (Array Nat))
    (op : Src.ArrOp) (σs : List Shape) : Option Shape :=
  match op, σs with
  | .empty, [_] => some (.arr emptyElem (some 0))
  | .replicate, [_, ν] => some (.arr ν none)
  | .size, [.arr _ (some n)] => some (.natLt (n + 1))
  | .size, [_] => some .nat
  | .get, [.arr e _, _] => if e == emptyElem then none else some e
  | .set, [.arr e n, _, ν] => some (.arr (joinT cx.t dynDatas dynBySrc cx.widen e ν) n)
  | .push, [.arr e n, ν] => some (.arr (joinT cx.t dynDatas dynBySrc cx.widen e ν) (n.map (· + 1)))
  | .pop, [.arr e n] => some (.arr e (n.map (· - 1)))
  | .append, [.arr e _, .arr e' _] => some (.arr (joinT cx.t dynDatas dynBySrc cx.widen e e') none)
  | .extract, [.arr e _, _, _] => some (.arr e none)
  | .copySlice, [.arr e _, _, .arr e' _, _, _] => some (.arr (joinT cx.t dynDatas dynBySrc cx.widen e e') none)
  | .ofList, [.data d] =>
    match isListData cx.t d with
    | some 6 => some (.arr emptyElem none)
    | some k => some (.arr (listElemOfIdx k) none)
    | none => some (.arr .any none)
  | .toList, [.arr e _] =>
    match cx.t.listBase with
    | some base => some (.data (base + listShapeIdx e))
    | none => some .any
  | op, σs => some (arrShape op σs)

/-- The shape of a right-hand side, and the state after its effects on the tables. -/
def rhsShape (cx : Cx) (w : W) : Rhs → Option Shape × W
  | .arg a => (argShape? w.vm a, w)
  | .ctor c as =>
    match classify cx.t c.key with
    | .clo => (some (.fn .any .any), w)
    | .enum ind => (some (if as.isEmpty then .enum ind else .any), w)
    | .data d ci =>
      if as.length == (fieldsOf w.st d ci).length then (some (.data d), joinFields cx w d ci as)
      else (some .any, w)
    | .listNil =>
      match cx.t.listBase with
      | some base => if as.isEmpty then (some (.data (base + 6)), w) else (some .any, w)
      | none => (some .any, w)
    | .listCons =>
      match cx.t.listBase, as with
      | some base, [hd, tl] =>
        match argShape? w.vm hd, argShape? w.vm tl with
        | some shd, some (.data dtl) =>
          match isListData cx.t dtl with
          | some ktl =>
            let khd := listShapeIdx shd
            (some (.data (base + joinListIdx khd ktl)), w)
          | none => joinDynStruct cx w c.key as
        | some _, some _ => joinDynStruct cx w c.key as
        | _, _ => (none, w)
      | _, _ => (some .any, w)
    | .autoStruct ar =>
      if as.length == ar then joinDynStruct cx w c.key as else (some .any, w)
    | .autoOptNone gi =>
      if as.isEmpty then (some (.data (optBase cx.t + gi)), w) else (some .any, w)
    | .autoOptSome gi nulls ar =>
      if as.length == ar then joinDynStruct cx w c.key as nulls (some gi) else (some .any, w)
    | .other => (some .any, w)
  | .proj y c i =>
    match w.vm.get? y with
    | none => (none, w)
    | some (.data d) =>
      match isListData cx.t d with
      | some k =>
        if cx.t.listCons == some c then
          if i == 0 then (some (if k == 6 then emptyElem else listElemOfIdx k), w)
          else if i == 1 then (some (.data d), w)
          else (some .any, w)
        else (some .any, w)
      | none =>
        match isOptBot cx.t d with
        -- So far only the payload-less constructor reaches `y`: the payload is unseen, not
        -- `any`. An `any` here would be final (`any` absorbs every join) and would spread from
        -- the arm into every loop and structure its value reaches.
        | some _ => (none, w)
        | none =>
          let db := dynBase cx.t
          if db ≤ d then
            match w.st.dynDatas[d - db]? with
            | some dd =>
              if dd.key == c then
                match dd.fields[i]? with
                | some s => (s, w)
                | none => (some .any, w)
              else (some .any, w)
            | none => (some .any, w)
          else
            match (cx.t.datas[d]?).bind fun g => keyIndex c g.ctors 0 with
            | some ci =>
              match (fieldsOf w.st d ci)[i]? with
              | some s => (s, w)
              | none => (some .any, w)
            | none => (some .any, w)
    | some (.natLt a) =>
      if cx.P.known.natSucc == some c && i == 0 then (some (.natLt a), w)
      else (some .any, w)
    | some (.word wd) =>
      if cx.P.known.natSucc == some c && i == 0 then (some (.natLt wd.size), w)
      else (some .any, w)
    | some σ =>
      if σ.le .nat && cx.P.known.natSucc == some c && i == 0 then (some .nat, w)
      else (some .any, w)
  | .prim op as =>
    match op with
    | .arr aop =>
      match argShapes? w.vm as with
      | some σs => (arrInferShape cx w.st.dynDatas w.st.dynBySrc aop σs, w)
      | none =>
        match aop with
        | .empty => (some (.arr emptyElem (some 0)), w)
        | _ => (none, w)
    | .word wd wop =>
      (some (.natLt (wop.resultWidth wd).size), w)
    | _ =>
      if isBoolPrim op then
        match boolEnum? cx.P cx.t with
        | some ind => (some (.enum ind), w)
        | none => (some .any, w)
      else ((argShapes? w.vm as).map (primShape op), w)
  | .call g as => (w.st.rets.get? g, callArgs cx w g as)

/-- A jump's arguments, joined into the join point's parameters. -/
def jmpArgs (t : Tables) (widen : Bool) : List Var → List Arg → W → W
  | p :: ps, a :: as, w =>
    let (vm, ch) := setVarT t w.st.dynDatas w.st.dynBySrc widen w.vm p (argShape? w.vm a)
    jmpArgs t widen ps as { vm, st := w.st.touch ch }
  | _, _, w => w

mutual

def goCode (cx : Cx) : Code → W → W
  | .bind x (.prim op as) (.case b alts d), w =>
    let (s, w1) := rhsShape cx w (.prim op as)
    let (vm, ch) := setVarT cx.t w1.st.dynDatas w1.st.dynBySrc cx.widen w1.vm x s
    let w2 : W := { vm, st := w1.st.touch ch }
    if cx.t.narrow && b == x && cx.P.known.boolTrue != cx.P.known.boolFalse then
      match natBoundOfPrim op as with
      | some fact =>
        if fact.var != x then goOpt cx d (goAltsBound cx fact alts w2)
        else goOpt cx d (goAlts cx alts w2)
      | none => goOpt cx d (goAlts cx alts w2)
    else goOpt cx d (goAlts cx alts w2)
  | .bind x r k, w =>
    let (s, w1) := rhsShape cx w r
    let (vm, ch) := setVarT cx.t w1.st.dynDatas w1.st.dynBySrc cx.widen w1.vm x s
    let w2 : W := { vm, st := w1.st.touch ch }
    goCode cx k w2
  | .jp _ _ _ body k, w => goCode cx k (goCode cx body w)
  | .jmp j as, w =>
    (cx.jpsAll.getD j [cx.jps.getD j []]).foldl (init := w) fun wAcc ps =>
      jmpArgs cx.t cx.widen ps as wAcc
  | .case _ alts d, w => goOpt cx d (goAlts cx alts w)
  | .ret a, w => joinRet cx w (argShape? w.vm a)
  | .tcall g as, w =>
    let w1 := callArgs cx w g as
    joinRet cx w1 (w1.st.rets.get? g)
  | .trap, w => w

def goAlts (cx : Cx) : List Alt → W → W
  | [], w => w
  | .mk _ b :: rest, w => goAlts cx rest (goCode cx b w)

def goAltsBound (cx : Cx) (fact : NatBoundFact) : List Alt → W → W
  | [], w => w
  | .mk key b :: rest, w =>
    if fact.matchesKey cx.P.known key then
      let saved := w.vm.get? fact.var
      let refined : Shape :=
        match saved with
        | some σ =>
          if (Shape.natLt fact.bound).le σ && !σ.le (.natLt fact.bound) then .natLt fact.bound
          else σ
        | none => .natLt fact.bound
      let wAfter := goCode cx b { w with vm := w.vm.insert fact.var refined }
      -- An unseen variable stays unseen after the arm: `any` here would be final (`any` absorbs
      -- every join), as for a join point's parameter whose body comes before its jumps.
      let vmRestored :=
        match saved with
        | some σ => wAfter.vm.insert fact.var σ
        | none => wAfter.vm.erase fact.var
      goAltsBound cx fact rest { wAfter with vm := vmRestored }
    else
      goAltsBound cx fact rest (goCode cx b w)

def goOpt (cx : Cx) : Option Code → W → W
  | none, w => w
  | some c, w => goCode cx c w

end

mutual

/-- The parameters of each join point of a body. -/
def joinsOf : Code → Src.NatMap (List Var) → Src.NatMap (List Var)
  | .bind _ _ k, m => joinsOf k m
  | .jp j ps _ b k, m => joinsOf k (joinsOf b (m.insert j ps))
  | .case _ alts d, m => joinsOfOpt d (joinsOfAlts alts m)
  | .jmp .., m | .ret _, m | .tcall .., m | .trap, m => m

def joinsOfAlts : List Alt → Src.NatMap (List Var) → Src.NatMap (List Var)
  | [], m => m
  | .mk _ b :: rest, m => joinsOfAlts rest (joinsOf b m)

def joinsOfOpt : Option Code → Src.NatMap (List Var) → Src.NatMap (List Var)
  | none, m => m
  | some c, m => joinsOf c m

end

mutual

/-- All parameter lists of every `.jp j ps` occurrence in a body (preserves sibling join points
that share a `JoinId`). -/
private def joinsAllOf : Code → Src.NatMap (List (List Var)) → Src.NatMap (List (List Var))
  | .bind _ _ k, m => joinsAllOf k m
  | .jp j ps _ b k, m =>
    let cur := m.getD j []
    joinsAllOf k (joinsAllOf b (m.insert j (ps :: cur)))
  | .case _ alts d, m => joinsAllOfOpt d (joinsAllOfAlts alts m)
  | .jmp .., m | .ret _, m | .tcall .., m | .trap, m => m

private def joinsAllOfAlts :
    List Alt → Src.NatMap (List (List Var)) → Src.NatMap (List (List Var))
  | [], m => m
  | .mk _ b :: rest, m => joinsAllOfAlts rest (joinsAllOf b m)

private def joinsAllOfOpt :
    Option Code → Src.NatMap (List (List Var)) → Src.NatMap (List (List Var))
  | none, m => m
  | some c, m => joinsAllOf c m

end

/-- A function with the parameters of its join points. -/
structure FunInfo where
  f : FunId
  fd : Fir.Fun
  jps : Src.NatMap (List Var)
  jpsAll : Src.NatMap (List (List Var)) := .leaf

def funInfos (P : Program) : List FunInfo :=
  P.funs.toList.map fun e =>
    { f := e.1, fd := e.2, jps := joinsOf e.2.body .leaf, jpsAll := joinsAllOf e.2.body .leaf }

def paramVars (t : Tables) (dynDatas : Array DynData) (dynBySrc : Src.NatMap (Array Nat))
    (widen : Bool) :
    List Var → List (Option Shape) → Src.NatMap Shape × Bool → Src.NatMap Shape × Bool
  | x :: xs, s :: ss, (vm, ch) =>
    let (vm', ch') := setVarT t dynDatas dynBySrc widen vm x s
    paramVars t dynDatas dynBySrc widen xs ss (vm', ch || ch')
  | _, _, acc => acc

/-- One function, once. -/
def funPass (P : Program) (t : Tables) (widen : Bool) (st : St) (fi : FunInfo) : St :=
  let cx : Cx := { P, t, widen, f := fi.f, jps := fi.jps, jpsAll := fi.jpsAll }
  let (vm, ch) := paramVars t st.dynDatas st.dynBySrc widen (fi.fd.params.map (·.1)) (st.params.getD fi.f [])
    (st.vars.getD fi.f .leaf, false)
  let w := goCode cx fi.fd.body { vm, st := st.touch ch }
  { w.st with vars := w.st.vars.insert fi.f w.vm }

/-! ## What stays unseen at a fixed point -/

def fillList (l : List (Option Shape)) : List (Option Shape) := l.map fun s => some (s.getD .any)

/-- Parameters of functions nothing calls. -/
def fillParams (funs : List FunInfo) (st : St) : St :=
  funs.foldl (init := st) fun st fi =>
    let cur := st.params.getD fi.f []
    if cur.any (·.isNone) then
      { st with params := st.params.insert fi.f (fillList cur), changed := true }
    else st

/-- Parameters of join points nothing jumps to. -/
def fillJoins (funs : List FunInfo) (st : St) : St :=
  funs.foldl (init := st) fun st fi =>
    let vm := st.vars.getD fi.f .leaf
    let allJoinParams := fi.jpsAll.toList.flatMap fun (_, pss) => pss.flatten
    let missing := allJoinParams.filter fun p => (vm.get? p).isNone
    if missing.isEmpty then st
    else
      { st with
        vars := st.vars.insert fi.f (missing.foldl (fun m p => m.insert p .any) vm)
        changed := true }

/-- Fields of constructors nothing builds. -/
def fillFields (st : St) : St :=
  -- The replay checker evaluates this path in the kernel. Use structural
  -- list traversals in the same left-to-right order.
  let ch1 := st.fields.toList.any fun e => e.toList.any fun fl => fl.any (·.isNone)
  let ch2 := st.dynDatas.toList.any fun dd => dd.fields.any (·.isNone)
  if ch1 || ch2 then
    { st with
      fields := (st.fields.toList.map fun e => (e.toList.map fillList).toArray).toArray
      dynDatas := (st.dynDatas.toList.map fun dd => { dd with fields := fillList dd.fields }).toArray
      changed := true }
  else st

/-- Results of functions that never return. -/
def fillRets (funs : List FunInfo) (st : St) : St :=
  funs.foldl (init := st) fun st fi =>
    if (st.rets.get? fi.f).isNone then
      { st with rets := st.rets.insert fi.f .any, changed := true }
    else st

/-- The first class of unseen slots that is not empty, set to `any`. -/
def fill (funs : List FunInfo) (st : St) : St :=
  let st1 := fillParams funs st
  if st1.changed then st1
  else
    let st2 := fillJoins funs st1
    if st2.changed then st2
    else
      let st3 := fillFields st2
      if st3.changed then st3 else fillRets funs st3

mutual
private def calleesCodeSet : Code → Src.NatSet → Src.NatSet
  | .bind _ (.call g _) k, acc => calleesCodeSet k (Src.NatSet.insert acc g)
  | .bind _ _ k, acc => calleesCodeSet k acc
  | .jp _ _ _ b k, acc => calleesCodeSet k (calleesCodeSet b acc)
  | .case _ alts d, acc => calleesOptSet d (calleesAltsSet alts acc)
  | .tcall g _, acc => Src.NatSet.insert acc g
  | .jmp .., acc | .ret _, acc | .trap, acc => acc

private def calleesAltsSet : List Alt → Src.NatSet → Src.NatSet
  | [], acc => acc
  | .mk _ b :: rest, acc => calleesAltsSet rest (calleesCodeSet b acc)

private def calleesOptSet : Option Code → Src.NatSet → Src.NatSet
  | none, acc => acc
  | some c, acc => calleesCodeSet c acc
end

private def buildCallersOf (funs : List FunInfo) : Src.NatMap (Array FunId) :=
  funs.foldl (init := .leaf) fun m fi =>
    (calleesCodeSet fi.fd.body .leaf).toList.foldl (init := m) fun m' (g, _) =>
      m'.insert g ((m'.getD g #[]).push fi.f)

mutual
private def projKeysCodeSet : Code → Src.NatSet → Src.NatSet
  | .bind _ (.proj _ (.src c) _) k, acc => projKeysCodeSet k (Src.NatSet.insert acc c)
  | .bind _ _ k, acc => projKeysCodeSet k acc
  | .jp _ _ _ b k, acc => projKeysCodeSet k (projKeysCodeSet b acc)
  | .case _ alts d, acc => projKeysOptSet d (projKeysAltsSet alts acc)
  | .jmp .., acc | .ret _, acc | .tcall .., acc | .trap, acc => acc

private def projKeysAltsSet : List Alt → Src.NatSet → Src.NatSet
  | [], acc => acc
  | .mk _ b :: rest, acc => projKeysAltsSet rest (projKeysCodeSet b acc)

private def projKeysOptSet : Option Code → Src.NatSet → Src.NatSet
  | none, acc => acc
  | some c, acc => projKeysCodeSet c acc
end

private def buildProjUsersOf (funs : List FunInfo) : Src.NatMap (Array FunId) :=
  funs.foldl (init := .leaf) fun m fi =>
    (projKeysCodeSet fi.fd.body .leaf).toList.foldl (init := m) fun m' (c, _) =>
      m'.insert c ((m'.getD c #[]).push fi.f)

/-- Rounds until nothing changes and nothing is unseen, or the fuel runs out.
Tracks dirty functions (`params`/`rets`/self `vm`/widened ctor `.proj`/new `DynData`s) so
converged functions are skipped in subsequent rounds. -/
def loop (P : Program) (t : Tables) (cfg : Config) (funs : List FunInfo)
    (fuel i : Nat) (st : St) : St :=
  let callersOf := buildCallersOf funs
  let projUsersOf := buildProjUsersOf funs
  let allDirty : Src.NatSet := funs.foldl (init := .leaf) fun s fi => Src.NatSet.insert s fi.f
  let rec go : Nat → Nat → Src.NatSet → St → St
    | 0, _, _, st => st
    | f + 1, idx, dirty, st =>
      let effDirty := if idx == cfg.widenAfter then allDirty else dirty
      let widen := decide (cfg.widenAfter ≤ idx)
      let st0 := { st with changed := false, vmChanged := false, newDynAdded := false,
                           changedDataKeys := .leaf, changedParams := .leaf, changedRets := .leaf }
      let (st1, selfDirty) := funs.foldl (init := (st0, (.leaf : Src.NatSet))) fun (s, sd) fi =>
        if effDirty.contains fi.f then
          let s' := funPass P t widen { s with vmChanged := false } fi
          (s', if s'.vmChanged then Src.NatSet.insert sd fi.f else sd)
        else (s, sd)
      if st1.changed then
        let nextDirty :=
          if st1.newDynAdded then allDirty
          else
            let d1 := st1.changedParams.toList.foldl (init := selfDirty) fun acc (g, _) =>
              Src.NatSet.insert acc g
            let d2 := st1.changedRets.toList.foldl (init := d1) fun acc (g, _) =>
              (callersOf.getD g #[]).toList.foldl (init := acc) fun a c => Src.NatSet.insert a c
            st1.changedDataKeys.toList.foldl (init := d2) fun acc (ck, _) =>
              (projUsersOf.getD ck #[]).toList.foldl (init := acc) fun a fn => Src.NatSet.insert a fn
        go f (idx + 1) nextDirty st1
      else
        let st2 := fill funs st1
        if st2.changed then go f (idx + 1) allDirty st2 else st1
  go fuel i allDirty st

private def exportParamSeeds (P : Program) (cfg : Config) (fi : FunInfo) : List (Option Shape) :=
  if P.exports.contains fi.f then
    match cfg.rootParams.get? fi.f with
    | some ss => (List.range fi.fd.params.length).map fun i => some (ss.getD i cfg.rootParam)
    | none => List.replicate fi.fd.params.length (some cfg.rootParam)
  else List.replicate fi.fd.params.length none

def initial (P : Program) (cfg : Config) (t : Tables) (funs : List FunInfo) : St :=
  let params := funs.foldl (init := (.leaf : Src.NatMap (List (Option Shape)))) fun m fi =>
    m.insert fi.f (exportParamSeeds P cfg fi)
  let seedArr := cfg.seedDynDatas.toArray
  { params
    fields := (t.datas.map fun g => (g.ctors.map fun e => List.replicate e.2 none).toArray).toArray
    dynDatas := seedArr
    dynBySrc := buildDynBySrc seedArr }

/-! ## Backward propagation for polymorphic `arrEmpty`, `List`, `autoOptions`, and deferred structs -/

private def dataFieldsOf (t : Tables) (st : St) (d : Nat) (c : Key.CtorKey) :
    Option (List Shape) :=
  match isListData t d with
  | some k =>
    if t.listCons == some c then some [listElemOfIdx k, .data d] else none
  | none =>
    match isOptBot t d with
    | some gi =>
      match t.autoOptions[gi]? with
      | some (nulls, someK, ar) =>
        if someK == c then some (List.replicate ar .any)
        else if nulls.contains c then some []
        else none
      | none => none
    | none =>
      let db := dynBase t
      if db ≤ d then
        match st.dynDatas[d - db]? with
        | some dd =>
          if dd.key == c then some (dd.fields.map (·.getD .any))
          else if dd.nullaries.contains c then some []
          else none
        | none => none
      else
        match (t.datas[d]?).bind fun g => keyIndex c g.ctors 0 with
        | some ci => some ((fieldsOf st d ci).map (·.getD .any))
        | none => none

private def pushBackArg (t : Tables) (st : St) (vm : Src.NatMap Shape) (a : Arg) (expected : Shape) :
    Src.NatMap Shape × Bool :=
  match a with
  | .var y =>
    match vm.get? y, expected with
    | none, .data d => (vm.insert y (.data d), true)
    | some (.arr e n), .arr e' _ =>
      if e == emptyElem && e' != emptyElem then (vm.insert y (.arr e' n), true)
      else if e != emptyElem && e' != emptyElem && e.le e' && !e'.le e then
        (vm.insert y (.arr e' n), true)
      else (vm, false)
    | some (.data d1), .data d2 =>
      match t.listBase, isListData t d1, isListData t d2 with
      | some base, some k1, some k2 =>
        if k2 < 5 && (k1 == 6 || k1 < k2) then (vm.insert y (.data (base + k2)), true)
        else (vm, false)
      | _, _, _ =>
        match isOptBot t d1, optGroupOf t st.dynDatas d2 with
        | some gi1, some gi2 =>
          if gi1 == gi2 then (vm.insert y (.data d2), true) else (vm, false)
        | _, _ =>
          if d1 != d2 && dynMoreSpecific t st.dynDatas st.dynBySrc d1 d2 == some d2 then
            (vm.insert y (.data d2), true)
          else (vm, false)
    | _, _ => (vm, false)
  | _ => (vm, false)

private def pushBackArgs (t : Tables) (st : St) :
    List Arg → List Shape → Src.NatMap Shape × Bool → Src.NatMap Shape × Bool
  | a :: as, s :: ss, (vm, ch) =>
    let (vm', ch') := pushBackArg t st vm a s
    pushBackArgs t st as ss (vm', ch || ch')
  | _, _, acc => acc

mutual
private def backpropCode (t : Tables) (st : St) (fi : FunInfo) :
    Code → Src.NatMap Shape × Bool → Src.NatMap Shape × Bool
  | .bind x r k, (vm, ch) =>
    let sx := vm.getD x .any
    let (vm1, ch1) :=
      match r with
      | .arg a => pushBackArg t st vm a sx
      | .ctor c as =>
        if t.listCons == some c.key then
          match as with
          | [_, tl] => pushBackArg t st vm tl sx
          | _ => (vm, false)
        else
          match sx with
          | .data d =>
            match dataFieldsOf t st d c.key with
            | some fl => pushBackArgs t st as fl (vm, false)
            | none => (vm, false)
          | _ => (vm, false)
      | .prim (.arr .push) [a, _] => pushBackArg t st vm a sx
      | .prim (.arr .set) [a, _, _] => pushBackArg t st vm a sx
      | .prim (.arr .pop) [a] => pushBackArg t st vm a sx
      | .prim (.arr .extract) [a, _, _] => pushBackArg t st vm a sx
      | .prim (.arr .append) [a, b] =>
        let (v1, c1) := pushBackArg t st vm a sx
        let (v2, c2) := pushBackArg t st v1 b sx
        (v2, c1 || c2)
      | .prim (.arr .copySlice) [a, _, b, _, _] =>
        let (v1, c1) := pushBackArg t st vm a sx
        let (v2, c2) := pushBackArg t st v1 b sx
        (v2, c1 || c2)
      | .prim (.arr .ofList) [a] =>
        match t.listBase, sx with
        | some base, .arr e _ =>
          if e != emptyElem then
            let targetK := match e.elemKind with
              | .packed .w64 => 3
              | _ => listShapeIdx e
            pushBackArg t st vm a (.data (base + targetK))
          else (vm, false)
        | _, _ => (vm, false)
      | .call g as =>
        let ps := (st.params.getD g []).map (·.getD .any)
        pushBackArgs t st as ps (vm, false)
      | _ => (vm, false)
    backpropCode t st fi k (vm1, ch || ch1)
  | .jp _ _ _ b k, acc => backpropCode t st fi k (backpropCode t st fi b acc)
  | .jmp j as, (vm, ch) =>
    (fi.jpsAll.getD j [fi.jps.getD j []]).foldl (init := (vm, ch)) fun acc ps =>
      pushBackArgs t st as (ps.map fun p => acc.1.getD p .any) acc
  | .case _ alts d, acc => backpropOpt t st fi d (backpropAlts t st fi alts acc)
  | .ret a, (vm, ch) =>
    let (vm1, ch1) := pushBackArg t st vm a (st.rets.getD fi.f .any)
    (vm1, ch || ch1)
  | .tcall g as, (vm, ch) =>
    let ps := (st.params.getD g []).map (·.getD .any)
    pushBackArgs t st as ps (vm, ch)
  | .trap, acc => acc

private def backpropAlts (t : Tables) (st : St) (fi : FunInfo) :
    List Alt → Src.NatMap Shape × Bool → Src.NatMap Shape × Bool
  | [], acc => acc
  | .mk _ b :: rest, acc => backpropAlts t st fi rest (backpropCode t st fi b acc)

private def backpropOpt (t : Tables) (st : St) (fi : FunInfo) :
    Option Code → Src.NatMap Shape × Bool → Src.NatMap Shape × Bool
  | none, acc => acc
  | some c, acc => backpropCode t st fi c acc
end

private def syncBackpropParams (vm : Src.NatMap Shape) :
    List Var → List (Option Shape) → List (Option Shape) × Bool
  | x :: xs, cur :: rest =>
    let (rest', chRest) := syncBackpropParams vm xs rest
    match vm.get? x, cur with
    | some s, some s0 =>
      if s != s0 then (some s :: rest', true) else (cur :: rest', chRest)
    | some s, none => (some s :: rest', true)
    | none, _ => (cur :: rest', chRest)
  | _, rest => (rest, false)

private def backpropLoop (t : Tables) (funs : List FunInfo) : Nat → St → St
  | 0, st => st
  | fuel + 1, st =>
    let (vars', params', changed) :=
      funs.foldl (init := (st.vars, st.params, false)) fun (vars, params, ch) fi =>
        let vm := vars.getD fi.f .leaf
        let (vm', ch1) := backpropCode t st fi fi.fd.body (vm, false)
        let (ps', ch2) := syncBackpropParams vm' (fi.fd.params.map (·.1)) (params.getD fi.f [])
        let vars1 := if ch1 then vars.insert fi.f vm' else vars
        let params1 := if ch2 then params.insert fi.f ps' else params
        (vars1, params1, ch || ch1 || ch2)
    if changed then backpropLoop t funs fuel { st with vars := vars', params := params' } else st

/-! ## One element kind for arrays that flow into each other (lane W, rule R5)

The forward analysis gives the destination of a flow at least its source's shape, so arrays that
meet (two results joined into one binder, an argument and the parameter it joins) can end up with
different element kinds: an array filled only with the literal `0` is `arr (nat<1)`, packed in
bytes, and the limb array it meets is `arr (nat<2^64)`. The native flow check refuses a packed
array flowing into a different kind, and the demotion that follows boxes the arrays on both sides
and, through every function they share, the program's other arrays. Here the arrays connected by
flows (variables, parameters, join parameters and results; the array an update returns and the
one it updates; the `List` an array is made from or turned into, through its element kind's
specialized entry) form classes; where a class has two packed kinds, or a packed kind and an
array that never receives an element (an empty subtrahend, an empty result), and the join is still
packed, every member is raised to the join (a byte of `0` is a valid limb; an empty array has no element to
fit); a class of arrays that never receive an element (an empty subtrahend passed to a kernel, and
the kernel's parameter) is given 64-bit words, the widest packed kind, since any kind fits no
element and a value read from it then has a word's shape instead of none. A class holding the
result of a `toLimbs` or the argument of an `ofLimbs` is raised to 64-bit words whatever its other
packed kinds: the representation of a `Nat` is an array of limbs, which the array layout requires
to be packed in words (a `#[1]` limb literal would otherwise be bytes, a `#[]` one boxed). The
forward rounds then run again from there. Raising a shape only weakens it, so the
certificate stays a forward fixed point; the checker decides it as before. A class whose join is
not packed is left to the demotion. -/

/-- A position an array value occupies. -/
inductive APos where
  | var (f : FunId) (x : Var)
  | ret (f : FunId)
  deriving BEq, Hashable, Inhabited

private def paramVar? (fiMap : Src.NatMap FunInfo) (g : FunId) (i : Nat) : Option Var :=
  (fiMap.get? g).bind fun fi => (fi.fd.params[i]?).map (·.1)

private def argVarEdges (f : FunId) (dst : Nat → Option APos) : Nat → List Arg → List (APos × APos)
  | i, .var y :: as =>
    match dst i with
    | some p => (.var f y, p) :: argVarEdges f dst (i + 1) as
    | none => argVarEdges f dst (i + 1) as
  | i, _ :: as => argVarEdges f dst (i + 1) as
  | _, [] => []

private def arrOpEdges (f : FunId) (x : Var) (op : Src.ArrOp) (as : List Arg) : List (APos × APos) :=
  let link : Arg → List (APos × APos)
    | .var y => [(.var f y, .var f x)]
    | _ => []
  match op, as with
  | .set, a :: _ | .push, a :: _ | .pop, a :: _ | .extract, a :: _ => link a
  | .append, [a, b] => link a ++ link b
  | .copySlice, [a, _, b, _, _] => link a ++ link b
  | .ofList, [l] | .toList, [l] => link l
  | _, _ => []

mutual
private def arrEdgesCode (fiMap : Src.NatMap FunInfo) (fi : FunInfo) :
    Code → List (APos × APos) → List (APos × APos)
  | .bind x r k, acc =>
    let here : List (APos × APos) := match r with
      | .arg (.var y) => [(.var fi.f y, .var fi.f x)]
      | .call g as =>
        (.ret g, .var fi.f x) :: argVarEdges fi.f (fun i => (paramVar? fiMap g i).map (.var g)) 0 as
      | .prim (.arr op) as => arrOpEdges fi.f x op as
      | _ => []
    arrEdgesCode fiMap fi k (here ++ acc)
  | .jp _ _ _ b k, acc => arrEdgesCode fiMap fi k (arrEdgesCode fiMap fi b acc)
  | .jmp j as, acc =>
    (fi.jpsAll.getD j [fi.jps.getD j []]).foldl (init := acc) fun acc' ps =>
      argVarEdges fi.f (fun i => (ps[i]?).map (.var fi.f)) 0 as ++ acc'
  | .case _ alts d, acc => arrEdgesOpt fiMap fi d (arrEdgesAlts fiMap fi alts acc)
  | .ret (.var y), acc => (.var fi.f y, .ret fi.f) :: acc
  | .ret _, acc => acc
  | .tcall g as, acc =>
    (.ret g, .ret fi.f) :: argVarEdges fi.f (fun i => (paramVar? fiMap g i).map (.var g)) 0 as ++ acc
  | .trap, acc => acc

private def arrEdgesAlts (fiMap : Src.NatMap FunInfo) (fi : FunInfo) :
    List Alt → List (APos × APos) → List (APos × APos)
  | [], acc => acc
  | .mk _ b :: rest, acc => arrEdgesAlts fiMap fi rest (arrEdgesCode fiMap fi b acc)

private def arrEdgesOpt (fiMap : Src.NatMap FunInfo) (fi : FunInfo) :
    Option Code → List (APos × APos) → List (APos × APos)
  | none, acc => acc
  | some c, acc => arrEdgesCode fiMap fi c acc
end

mutual
/-- The limb arrays of a body: each `toLimbs` result and each `ofLimbs` argument. -/
private def limbPosCode (f : FunId) : Code → List APos → List APos
  | .bind x (.prim (.arr .toLimbs) _) k, acc => limbPosCode f k (.var f x :: acc)
  | .bind _ (.prim (.arr .ofLimbs) [.var y]) k, acc => limbPosCode f k (.var f y :: acc)
  | .bind _ _ k, acc => limbPosCode f k acc
  | .jp _ _ _ b k, acc => limbPosCode f k (limbPosCode f b acc)
  | .case _ alts d, acc => limbPosOpt f d (limbPosAlts f alts acc)
  | .jmp .., acc | .ret _, acc | .tcall .., acc | .trap, acc => acc

private def limbPosAlts (f : FunId) : List Alt → List APos → List APos
  | [], acc => acc
  | .mk _ b :: rest, acc => limbPosAlts f rest (limbPosCode f b acc)

private def limbPosOpt (f : FunId) : Option Code → List APos → List APos
  | none, acc => acc
  | some c, acc => limbPosCode f c acc
end

private def posShape (st : St) : APos → Option Shape
  | .var f x => (st.vars.getD f .leaf).get? x
  | .ret f => st.rets.get? f

/-- The members of the class of `start` (a bounded search over the flow graph). -/
private def classOf (adj : Std.HashMap APos (List APos)) (start : APos) (fuel : Nat) :
    List APos × Std.HashSet APos :=
  let rec go : Nat → List APos → List APos → Std.HashSet APos → List APos × Std.HashSet APos
    | 0, _, acc, seen => (acc, seen)
    | _ + 1, [], acc, seen => (acc, seen)
    | n + 1, p :: todo, acc, seen =>
      let next := (adj.getD p []).filter fun q => !seen.contains q
      let seen' := next.foldl (fun s q => s.insert q) seen
      go n (next ++ todo) (p :: acc) seen'
  go fuel [start] [] ((∅ : Std.HashSet APos).insert start)

/-- For each class with two packed element kinds, or one packed kind and an array that never
receives an element (`emptyElem`, which the certificate would read as `any`, boxed), whose join is
packed, or only arrays that never receive an element (given 64-bit words): its members, each with
the raised shape. -/
private def arrKindFloors (t : Tables) (funs : List FunInfo) (st : St) : List (APos × Shape) :=
  let fiMap : Src.NatMap FunInfo := funs.foldl (init := .leaf) fun m fi => m.insert fi.f fi
  let edges := funs.foldl (init := []) fun acc fi => arrEdgesCode fiMap fi fi.fd.body acc
  -- an array's element, or the element of a `List` entry (`none`: no element yet)
  let elemOf (σ : Shape) : Option (Option Shape) := match σ with
    | .arr e _ => some (if e == emptyElem then none else some e)
    | .data d =>
      match isListData t d with
      | some 6 => some none
      | some k => some (some (listElemOfIdx k))
      | none => none
    | _ => none
  let elemAt (p : APos) : Option (Option Shape) := (posShape st p).bind elemOf
  let isArr (p : APos) : Bool := (elemAt p).isSome
  let edges := edges.filter fun (a, b) => isArr a && isArr b
  let adj : Std.HashMap APos (List APos) := edges.foldl (init := {}) fun m (a, b) =>
    (m.insert a (b :: m.getD a [])).insert b (a :: m.getD b [])
  let limbs := (funs.foldl (init := []) fun acc fi => limbPosCode fi.f fi.fd.body acc).filter isArr
  let limbSet : Std.HashSet APos := limbs.foldl (fun s p => s.insert p) ∅
  let bound := edges.length * 2 + 1
  let (_, out) := (adj.toList.map (·.1) ++ limbs).foldl
    (init := ((∅ : Std.HashSet APos), ([] : List (APos × Shape))))
    fun (done, out) p =>
      if done.contains p then (done, out)
      else
        let (members, seen) := classOf adj p bound
        let done := seen.fold (fun d q => d.insert q) done
        let elems := members.filterMap fun q => (elemAt q).bind id
        let kinds := elems.foldl (init := ([] : List ElemKind)) fun ks e =>
          if ks.contains e.elemKind then ks else ks ++ [e.elemKind]
        let hasEmpty := members.any fun q => elemAt q == some none
        -- the element to raise the class to: 64-bit words for a class of limb arrays; else the
        -- join of its packed kinds; for a class of arrays that never receive an element, the
        -- widest packed kind (any is sound: there is no element)
        let j? : Option Shape :=
          if kinds.contains .boxed then none
          else if members.any limbSet.contains then
            if kinds == [.packed .w64] && !hasEmpty then none else some (.natLt (2 ^ 64))
          else if kinds.isEmpty then (if hasEmpty then some (.natLt (2 ^ 64)) else none)
          else if kinds.length < 2 && !hasEmpty then none
          else some (elems.foldl (join true) emptyElem)
        match j? with
        | none => (done, out)
        | some j =>
          match j.elemKind with
          | .packed _ =>
            let raised (q : APos) : Shape := match posShape st q, t.listBase with
              | some (.data d), some base =>
                match isListData t d with
                | some k =>
                  let targetK := match j.elemKind with
                    | .packed .w64 => if k ≤ 3 || k == 6 then 3 else 4
                    | _ => listShapeIdx j
                  .data (base + targetK)
                | none => .arr j none
              | _, _ => .arr j none
            (done, members.map (fun q => (q, raised q)) ++ out)
          | .boxed => (done, out)
  out

/-- Raise each listed position to (at least) its shape. -/
private def applyArrFloors (t : Tables) (funs : List FunInfo) (st : St)
    (floors : List (APos × Shape)) : St :=
  let fiMap : Src.NatMap FunInfo := funs.foldl (init := .leaf) fun m fi => m.insert fi.f fi
  floors.foldl (init := { st with changed := true }) fun st (p, σ) =>
    match p with
    | .var f x =>
      let vm := st.vars.getD f .leaf
      let (vm', _) := setVarT t st.dynDatas st.dynBySrc true vm x (some σ)
      let params := match fiMap.get? f with
        | some fi =>
          match fi.fd.params.findIdx? (·.1 == x) with
          | some i =>
            let cur := st.params.getD f (List.replicate fi.fd.params.length none)
            st.params.insert f (updAt cur i fun o => joinOptT t st.dynDatas st.dynBySrc true o (some σ))
          | none => st.params
        | none => st.params
      { st with vars := st.vars.insert f vm', params }
    | .ret f =>
      let r := match st.rets.get? f with
        | some old => joinT t st.dynDatas st.dynBySrc true old σ
        | none => σ
      { st with rets := st.rets.insert f r }

/-- Raise the classes with two packed kinds and run the forward rounds again, until none is left
or the fuel runs out. -/
private def unifyArrKinds (P : Program) (t : Tables) (cfg : Config) (funs : List FunInfo) :
    Nat → St → St
  | 0, st => st
  | fuel + 1, st =>
    let floors := arrKindFloors t funs st
    if floors.isEmpty then st
    else
      let st1 := applyArrFloors t funs st floors
      let st2 := loop P t cfg funs cfg.rounds cfg.widenAfter st1
      unifyArrKinds P t cfg funs fuel (backpropLoop t funs 16 st2)

/-! ## Live/dead reachability and dead-function demand typing -/

private def reachFromFunsAux (P : Program) : Nat → List FunId → Src.NatSet → Src.NatSet
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, frontier, seen =>
    let (seen', next) := frontier.foldl (init := (seen, ([] : List FunId))) fun (s, nxt) f =>
      match P.fun? f with
      | none => (s, nxt)
      | some fd =>
        (calleesCodeSet fd.body .leaf).toList.foldl (init := (s, nxt)) fun (s', nxt') (g, _) =>
          if s'.contains g then (s', nxt') else (Src.NatSet.insert s' g, g :: nxt')
    reachFromFunsAux P fuel next seen'

def reachableFuns (P : Program) (funs : List FunInfo) : Src.NatMap Bool :=
  let init := P.exports.foldl (init := (.leaf : Src.NatSet)) fun s f => Src.NatSet.insert s f
  let seen := reachFromFunsAux P (funs.length + 1) P.exports init
  seen.map fun _ => true

private def deadDemandArg (liveDynEnd : Nat) (vm : Src.NatMap Shape) (a : Arg) (expected : Shape) :
    Src.NatMap Shape × Bool :=
  if expected == .any then (vm, false)
  else
    match a with
    | .var y =>
      match vm.get? y with
      | none => (vm.insert y expected, true)
      | some (.arr e n) =>
        match expected with
        | .arr e' _ =>
          if e == emptyElem && e' != emptyElem then (vm.insert y (.arr e' n), true)
          else (vm, false)
        | _ => (vm, false)
      | some (.data d1) =>
        match expected with
        | .data d2 =>
          if liveDynEnd ≤ d1 && d2 < liveDynEnd then (vm.insert y (.data d2), true)
          else (vm, false)
        | _ => (vm, false)
      | some _ => (vm, false)
    | _ => (vm, false)

private def deadDemandArgs (liveDynEnd : Nat) :
    List Arg → List Shape → Src.NatMap Shape × Bool → Src.NatMap Shape × Bool
  | a :: as, s :: ss, (vm, ch) =>
    let (vm', ch') := deadDemandArg liveDynEnd vm a s
    deadDemandArgs liveDynEnd as ss (vm', ch || ch')
  | _, _, acc => acc

private def addProjDemand (y : Var) (c : Key.CtorKey) (i : Nat) (s : Shape) :
    List (Var × Key.CtorKey × List (Nat × Shape)) →
    List (Var × Key.CtorKey × List (Nat × Shape))
  | [] => [(y, c, [(i, s)])]
  | (y0, c0, ps) :: rest =>
    if y0 == y && c0 == c then
      let ps' := if ps.any (·.1 == i) then ps else (i, s) :: ps
      (y0, c0, ps') :: rest
    else (y0, c0, ps) :: addProjDemand y c i s rest

private structure DeadAcc where
  vm : Src.NatMap Shape
  projs : List (Var × Key.CtorKey × List (Nat × Shape))
  ret? : Option Shape := none
  changed : Bool

mutual
private def deadDemandCode (t : Tables) (liveDynEnd : Nat) (st : St) (fi : FunInfo) :
    Code → DeadAcc → DeadAcc
  | .bind x r k, acc =>
    let acc1 := deadDemandCode t liveDynEnd st fi k acc
    let sx := acc1.vm.getD x .any
    match r with
    | .arg a =>
      let (vm', ch') := deadDemandArg liveDynEnd acc1.vm a sx
      { acc1 with vm := vm', changed := acc1.changed || ch' }
    | .prim (.arr .push) [a, _] | .prim (.arr .set) [a, _, _]
    | .prim (.arr .pop) [a] | .prim (.arr .extract) [a, _, _] =>
      match sx with
      | .arr e _ =>
        let (vm', ch') := deadDemandArg liveDynEnd acc1.vm a (.arr e none)
        { acc1 with vm := vm', changed := acc1.changed || ch' }
      | _ => acc1
    | .prim (.arr .append) [a, b] | .prim (.arr .copySlice) [a, _, b, _, _] =>
      match sx with
      | .arr e _ =>
        let (vm1, ch1) := deadDemandArg liveDynEnd acc1.vm a (.arr e none)
        let (vm2, ch2) := deadDemandArg liveDynEnd vm1 b (.arr e none)
        { acc1 with vm := vm2, changed := acc1.changed || ch1 || ch2 }
      | _ => acc1
    | .prim (.arr .ofList) [a] =>
      match t.listBase, sx with
      | some base, .arr e _ =>
        if e != emptyElem then
          let targetK := match e.elemKind with
            | .packed .w64 => 3
            | _ => listShapeIdx e
          let (vm', ch') := deadDemandArg liveDynEnd acc1.vm a (.data (base + targetK))
          { acc1 with vm := vm', changed := acc1.changed || ch' }
        else acc1
      | _, _ => acc1
    | .prim .natSub [a, _] | .prim .natDiv [a, _] | .prim .natMod [a, _]
    | .prim .natLand [a, _] | .prim .natShr [a, _] | .prim .natPred [a] =>
      match sx with
      | .natLt b =>
        let (vm', ch') := deadDemandArg liveDynEnd acc1.vm a (.natLt b)
        { acc1 with vm := vm', changed := acc1.changed || ch' }
      | _ => acc1
    | .ctor c as =>
      match sx with
      | .data d =>
        match dataFieldsOf t st d c.key with
        | some fl =>
          let (vm', ch') := deadDemandArgs liveDynEnd as fl (acc1.vm, false)
          { acc1 with vm := vm', changed := acc1.changed || ch' }
        | none => acc1
      | _ => acc1
    | .proj y c i =>
      if sx != .any then { acc1 with projs := addProjDemand y c i sx acc1.projs }
      else acc1
    | .call g as =>
      let ps := (st.params.getD g []).map (·.getD .any)
      let (vm', ch') := deadDemandArgs liveDynEnd as ps (acc1.vm, false)
      { acc1 with vm := vm', changed := acc1.changed || ch' }
    | _ => acc1
  | .jp _ _ _ b k, acc =>
    let acc1 := deadDemandCode t liveDynEnd st fi b acc
    deadDemandCode t liveDynEnd st fi k acc1
  | .jmp j as, acc =>
    (fi.jpsAll.getD j [fi.jps.getD j []]).foldl (init := acc) fun acc' ps =>
      let (vm', ch') := deadDemandArgs liveDynEnd as (ps.map fun p => acc'.vm.getD p .any)
        (acc'.vm, false)
      { acc' with vm := vm', changed := acc'.changed || ch' }
  | .case _ alts d, acc =>
    deadDemandOpt t liveDynEnd st fi d (deadDemandAlts t liveDynEnd st fi alts acc)
  | .ret a, acc =>
    let expRet := acc.ret?.getD (st.rets.getD fi.f .any)
    let (vm', ch') := deadDemandArg liveDynEnd acc.vm a expRet
    { acc with vm := vm', changed := acc.changed || ch' }
  | .tcall g as, acc =>
    let ps := (st.params.getD g []).map (·.getD .any)
    let (vm', ch') := deadDemandArgs liveDynEnd as ps (acc.vm, false)
    let ret' := match acc.ret?, st.rets.get? g with
      | none, some r => if r != .any then some r else none
      | cur, _ => cur
    { acc with vm := vm', ret? := ret', changed := acc.changed || ch' }
  | .trap, acc => acc

private def deadDemandAlts (t : Tables) (liveDynEnd : Nat) (st : St) (fi : FunInfo) :
    List Alt → DeadAcc → DeadAcc
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    deadDemandAlts t liveDynEnd st fi rest (deadDemandCode t liveDynEnd st fi b acc)

private def deadDemandOpt (t : Tables) (liveDynEnd : Nat) (st : St) (fi : FunInfo) :
    Option Code → DeadAcc → DeadAcc
  | none, acc => acc
  | some c, acc => deadDemandCode t liveDynEnd st fi c acc
end

private def fieldsMatchPairs (fl : List (Option Shape)) (pairs : List (Nat × Shape)) : Bool :=
  pairs.all fun (i, s) => fl[i]? == some (some s)

private def findMatchingDyn (c : Key.CtorKey) (pairs : List (Nat × Shape))
    (dynDatas : Array DynData) (dynBySrc : Src.NatMap (Array Nat)) : Option Nat :=
  match c with
  | .src cid =>
    (dynBySrc.getD cid #[]).findSome? fun i =>
      match dynDatas[i]? with
      | some dd => if dd.key == c && fieldsMatchPairs dd.fields pairs then some i else none
      | none => none
  | _ =>
    let rec go (i : Nat) : Option Nat :=
      if h : i < dynDatas.size then
        let dd := dynDatas[i]
        if dd.key == c && fieldsMatchPairs dd.fields pairs then some i else go (i + 1)
      else none
    go 0

private def buildReqFields (arity : Nat) (pairs : List (Nat × Shape)) : List (Option Shape) :=
  (List.range arity).map fun i =>
    match pairs.find? (·.1 == i) with
    | some (_, s) => some s
    | none => some .any

private def materializeProjDemands (P : Program) (t : Tables) (liveDynLimit : Nat)
    (projs : List (Var × Key.CtorKey × List (Nat × Shape)))
    (vm : Src.NatMap Shape) (st : St) (ch : Bool) :
    Src.NatMap Shape × St × Bool :=
  projs.foldl (init := (vm, st, ch)) fun (vm, st, ch) (y, c, pairs) =>
    -- Never clobber a live `DataDecl` already demanded by `ret`/`call`/`ctor`, or an entry
    -- that already satisfies all projected field demands
    let alreadyOk := match vm.get? y with
      | some (.data d) =>
        if d < dynBase t + liveDynLimit then true
        else
          match dataFieldsOf t st d c with
          | some fl => pairs.all fun (i, s) => fl[i]? == some s
          | none => false
      | _ => false
    if alreadyOk then (vm, st, ch)
    else
      -- Try existing static data entry first
      let staticMatch : Option Nat :=
        match findData c t.datas 0 with
        | some (d, ci) =>
          if fieldsMatchPairs (fieldsOf st d ci) pairs then some d else none
        | none => none
      match staticMatch with
      | some d => (vm.insert y (.data d), st, true)
      | none =>
        -- Try existing DynData entry
        let base := dynBase t
        match findMatchingDyn c pairs st.dynDatas st.dynBySrc with
        | some idx => (vm.insert y (.data (base + idx)), st, true)
        | none =>
          match (P.ctors.find? (·.key == c)).map (·.arity) with
          | some arity =>
            if st.dynDatas.size < t.maxDynDatas then
              let idx := st.dynDatas.size
              let reqFields := buildReqFields arity pairs
              let (nulls, og) := match classify t c with
                | .autoOptSome gi ns _ => (ns, some gi)
                | _ => ([], none)
              let dd : DynData :=
                { key := c, sig := reqFields.map (fieldSigOf t.natPackTags), fields := reqFields,
                  nullaries := nulls, optGroup? := og }
              let st' := { st with
                dynDatas := st.dynDatas.push dd
                dynBySrc := addDynBySrc st.dynBySrc c idx }
              (vm.insert y (.data (base + idx)), st', true)
            else (vm, st, ch)
          | none => (vm, st, ch)

private def deadDemandLoop (P : Program) (t : Tables) (liveDynLimit : Nat)
    (deadFuns : List FunInfo) : Nat → St → St
  | 0, st => st
  | fuel + 1, st =>
    let (st', changed) := deadFuns.foldl (init := (st, false)) fun (st, ch) fi =>
      let vm0 := st.vars.getD fi.f .leaf
      let liveDynEnd := dynBase t + liveDynLimit
      let acc : DeadAcc := deadDemandCode t liveDynEnd st fi fi.fd.body
        { vm := vm0, projs := [], ret? := st.rets.get? fi.f, changed := false }
      let (rets1, chRet) := match acc.ret? with
        | some r =>
          if r != Shape.any && st.rets.get? fi.f != some r then (st.rets.insert fi.f r, true)
          else (st.rets, false)
        | none => (st.rets, false)
      let st0 := if chRet then { st with rets := rets1 } else st
      let (vm1, st1, chProj) := materializeProjDemands P t liveDynLimit acc.projs acc.vm st0 acc.changed
      let (ps', chPs) := syncBackpropParams vm1 (fi.fd.params.map (·.1)) (st1.params.getD fi.f [])
      let chAny := chProj || chPs || chRet
      let st2 := { st1 with
        vars := if chProj then st1.vars.insert fi.f vm1 else st1.vars
        params := if chPs then st1.params.insert fi.f ps' else st1.params }
      (st2, ch || chAny)
    if changed then deadDemandLoop P t liveDynLimit deadFuns fuel st' else st'

private def deadFunPass (P : Program) (t : Tables) (frozen : Src.NatMap Bool)
    (liveDynLimit : Nat) (widen : Bool) (st : St) (fi : FunInfo) : St :=
  let cx : Cx :=
    { P, t, widen, f := fi.f, jps := fi.jps, jpsAll := fi.jpsAll, frozen, deadMode := true,
      liveDynLimit }
  let (vm, ch) := paramVars t st.dynDatas st.dynBySrc widen (fi.fd.params.map (·.1)) (st.params.getD fi.f [])
    (st.vars.getD fi.f .leaf, false)
  let w := goCode cx fi.fd.body { vm, st := st.touch ch }
  { w.st with vars := w.st.vars.insert fi.f w.vm }

private def deadLoop (P : Program) (t : Tables) (cfg : Config) (frozen : Src.NatMap Bool)
    (liveDynLimit : Nat) (deadFuns : List FunInfo) : Nat → Nat → St → St
  | 0, _, st => st
  | fuel + 1, i, st =>
    let st1 := deadFuns.foldl (deadFunPass P t frozen liveDynLimit (decide (cfg.widenAfter ≤ i)))
      { st with changed := false }
    if st1.changed then deadLoop P t cfg frozen liveDynLimit deadFuns fuel (i + 1) st1
    else
      let st2 := fillJoins deadFuns st1
      if st2.changed then deadLoop P t cfg frozen liveDynLimit deadFuns fuel (i + 1) st2
      else
        let st3 := fillRets deadFuns st2
        if st3.changed then deadLoop P t cfg frozen liveDynLimit deadFuns fuel (i + 1) st3
        else st1

mutual
private def deadTcallRet (st : St) : Code → Option Shape
  | .bind _ _ k => deadTcallRet st k
  | .jp _ _ _ b k =>
    match deadTcallRet st b with
    | some r => some r
    | none => deadTcallRet st k
  | .case _ alts d =>
    match deadTcallRetAlts st alts with
    | some r => some r
    | none => deadTcallRetOpt st d
  | .tcall g _ =>
    match st.rets.get? g with
    | some r => if r != Shape.any then some r else none
    | none => none
  | .jmp .. | .ret _ | .trap => none

private def deadTcallRetAlts (st : St) : List Alt → Option Shape
  | [] => none
  | .mk _ b :: rest =>
    match deadTcallRet st b with
    | some r => some r
    | none => deadTcallRetAlts st rest

private def deadTcallRetOpt (st : St) : Option Code → Option Shape
  | none => none
  | some c => deadTcallRet st c
end

private def seedDeadRets (deadFuns : List FunInfo) : Nat → St → St
  | 0, st => st
  | fuel + 1, st =>
    let (rets', changed) := deadFuns.foldl (init := (st.rets, false)) fun (rets, ch) fi =>
      match rets.get? fi.f with
      | some _ => (rets, ch)
      | none =>
        match deadTcallRet { st with rets } fi.fd.body with
        | some r => (rets.insert fi.f r, true)
        | none => (rets, ch)
    if changed then seedDeadRets deadFuns fuel { st with rets := rets' } else st

private def inferDeadFuns (P : Program) (t : Tables) (cfg : Config) (liveMap : Src.NatMap Bool)
    (deadFuns : List FunInfo) (stLive : St) : St :=
  if deadFuns.isEmpty then stLive
  else
    let liveDynLimit := stLive.dynDatas.size
    -- Step 0: seed dead-function return shapes from tail calls to live functions first
    let stSeed := seedDeadRets deadFuns (deadFuns.length + 2) stLive
    -- Step 1: infer parameter demands for unreachable functions from live callees
    let stDem := deadDemandLoop P t liveDynLimit deadFuns (deadFuns.length + 16) stSeed
    -- Step 2: fill any remaining unseen dead-function params with `any` and clear dead `vars`
    -- so every dead-function local is computed soundly by the forward pass
    let stInit := deadFuns.foldl (init := stDem) fun st fi =>
      let ps := (st.params.getD fi.f []).map fun s => some (s.getD .any)
      { st with params := st.params.insert fi.f ps, vars := st.vars.insert fi.f .leaf }
    -- Step 3: run forward pass + backprop on dead functions only (live state frozen)
    let st1 := deadLoop P t cfg liveMap liveDynLimit deadFuns 24 0 { stInit with changed := true }
    let st2 := backpropLoop t deadFuns 16 st1
    let st3 := deadLoop P t cfg liveMap liveDynLimit deadFuns 4 0 { st2 with changed := true }
    backpropLoop t deadFuns 16 st3

/-! ## The certificate -/

/-- Replace any unresolved inference sentinel (`emptyElem`, `dListBot`) before emitting `ShapeCert`. -/
def cleanShape (t : Tables) : Shape → Shape
  | .inter .any .any => .any
  | .arr e n => .arr (cleanShape t e) n
  | .data d =>
    match t.listBase, isListData t d with
    | some base, some 6 => .data (base + 5)
    | _, _ => .data d
  | σ => σ

/-- Synchronize `vars` and `joins` for every `JoinId` of `fi`: when sibling join points share a
`JoinId` (with matching arity), every copy's parameter variables receive the pairwise join of all
copies' shapes so `Fir.Shape.paramsOk` holds for every `.jp j ps` occurrence. -/
private def syncJoinShapes (joinFn : Shape → Shape → Shape) (fi : FunInfo)
    (vars : Src.NatMap Shape) : Src.NatMap Shape × Src.NatMap (List Shape) :=
  let getV (m : Src.NatMap Shape) (x : Var) : Shape := m.getD x .any
  fi.jpsAll.toList.foldl (init := (vars, (.leaf : Src.NatMap (List Shape)))) fun (vm, jm) (j, pss) =>
    match pss with
    | [] => (vm, jm)
    | [ps] => (vm, jm.insert j (ps.map (getV vm)))
    | ps0 :: rest =>
      let initShapes := ps0.map (getV vm)
      let joined := rest.foldl (init := initShapes) fun acc ps =>
        if ps.length == acc.length then
          (acc.zip ps).map fun (s, p) => joinFn s (getV vm p)
        else acc
      let vm' := pss.foldl (init := vm) fun m ps =>
        if ps.length == joined.length then
          (ps.zip joined).foldl (init := m) fun m' (p, s) =>
            if s == .any then m'.erase p else m'.insert p s
        else m
      (vm', jm.insert j joined)

/-- The certificate a state stands for: what is unseen is `any`. -/
def certOf (t : Tables) (funs : List FunInfo) (st : St) : ShapeCert :=
  let funs' := funs.foldl (init := (.leaf : Src.NatMap FunShapes)) fun m fi =>
    let vm := st.vars.getD fi.f .leaf
    let ps := st.params.getD fi.f []
    -- a parameter's variable is listed at the parameter's shape, whatever was seen of it
    let vm := ((fi.fd.params.map (·.1)).zip ps).foldl (init := vm) fun m e =>
      m.insert e.1 (cleanShape t (e.2.getD .any))
    let vars0 := vm.toList.foldl (init := (.leaf : Src.NatMap Shape)) fun m e =>
      let s := cleanShape t e.2
      if s == .any then m else m.insert e.1 s
    let (vars, joins) := syncJoinShapes (joinT t st.dynDatas st.dynBySrc false) fi vars0
    m.insert fi.f
      { params := (fi.fd.params.map (·.1)).map fun x => vars.getD x .any
        ret := cleanShape t ((st.rets.get? fi.f).getD .any)
        vars, joins }
  let staticDatas : List (DataDecl Key.CtorKey) :=
    (t.datas.zip st.fields.toList).map fun e =>
      { ind := e.1.ind, params := []
        ctors := (e.1.ctors.zip e.2.toList).map fun c => (c.1.1, c.2.map fun o => cleanShape t (o.getD .any))
        struct := e.1.ctors.length == 1 }
  let listDatas : List (DataDecl Key.CtorKey) :=
    match t.listBase, t.listNil, t.listCons with
    | some base, some nilK, some consK =>
      (List.range 7).map fun k =>
        { ind := 900000 + k, params := []
          ctors := [(nilK, []), (consK, [listElemOfIdx k, .data (base + k)])]
          struct := false }
    | _, _, _ => []
  let optBotDecls : List (DataDecl Key.CtorKey) :=
    t.autoOptions.zipIdx.map fun ((nulls, someK, ar), gi) =>
      { ind := 920000 + gi, params := []
        ctors := (someK, List.replicate ar .any) :: nulls.map (·, [])
        struct := false }
  let dynDataDecls : List (DataDecl Key.CtorKey) :=
    st.dynDatas.toList.zipIdx.map fun (dd, idx) =>
      { ind := 950000 + idx, params := []
        ctors := (dd.key, dd.fields.map fun o => cleanShape t (o.getD .any)) ::
          dd.nullaries.map (·, [])
        struct := dd.nullaries.isEmpty }
  { funs := funs'
    datas := staticDatas ++ listDatas ++ optBotDecls ++ dynDataDecls
    enums := t.enums }

/-! ## Array `flowsOk` check & demotion loop (untrusted) -/

/-- Whether shape `σ` contains NO packed arrays, assuming every `d` with `tbl[d] = true`
transitively holds no packed arrays. -/
def shapeAllBoxed (tbl : Array Bool) : Shape → Bool
  | .arr e _ => e.elemKind == .boxed && shapeAllBoxed tbl e
  | .data d => tbl.getD d false
  | .inter a b => shapeAllBoxed tbl a && shapeAllBoxed tbl b
  | _ => true

/-- Check that `tbl` is a sound greatest-fixed-point witness of all-boxed `DataDecl`s:
every `d` with `tbl[d] = true` has all constructor fields `shapeAllBoxed tbl`. -/
def allBoxedTableOk (cert : ShapeCert) (tbl : Array Bool) : Bool :=
  tbl.size == cert.datas.length &&
    (cert.datas.zipIdx).all fun (D, d) =>
      !(tbl.getD d false) || D.ctors.all fun (_, fl) => fl.all (shapeAllBoxed tbl)

/-- Compute the greatest fixed point `allBoxedTable` over `cert.datas`: starts with all `true`
and clears any `d` whose fields contain a packed array or reference a cleared `d'`. -/
def allBoxedTable (cert : ShapeCert) : Array Bool :=
  let n := cert.datas.length
  let rec loop : Nat → Array Bool → Array Bool
    | 0, tbl => Array.replicate n false
    | fuel + 1, tbl =>
      let tbl' := (cert.datas.zipIdx).foldl (init := tbl) fun acc (D, d) =>
        if acc.getD d false then
          let ok := D.ctors.all fun (_, fl) => fl.all (shapeAllBoxed acc)
          if ok then acc else if h : d < acc.size then acc.set d false else acc
        else acc
      if tbl' == tbl then tbl' else loop fuel tbl'
  loop (n + 1) (Array.replicate n true)

/-- Structurally recursive right-hand helper for `flowOkRep` on `.arr e _`. -/
def flowOkRepArr (tbl : Array Bool) (e : Shape) (recE : Shape → Bool) : Shape → Bool
  | .arr e' _ => e.elemKind == e'.elemKind && recE e'
  | .inter a b => flowOkRepArr tbl e recE a && flowOkRepArr tbl e recE b
  | τ => shapeAllBoxed tbl (.arr e none) && shapeAllBoxed tbl τ

/-- Structurally recursive right-hand helper for `flowOkRep` on `.data d`. -/
def flowOkRepData (tbl : Array Bool) (d : Nat) : Shape → Bool
  | .data d' => d == d' || (tbl.getD d false && tbl.getD d' false)
  | .inter a b => flowOkRepData tbl d a && flowOkRepData tbl d b
  | τ => tbl.getD d false && shapeAllBoxed tbl τ

/-- Structurally recursive right-hand helper for `flowOkRep` on scalar/enum/fn/any/irr shapes. -/
def flowOkRepOther (tbl : Array Bool) (σ : Shape) : Shape → Bool
  | .inter a b => flowOkRepOther tbl σ a && flowOkRepOther tbl σ b
  | τ => shapeAllBoxed tbl σ && shapeAllBoxed tbl τ

/-- Native representation flow compatibility between `σ` and `τ` under verified all-boxed table `tbl`:
* Packed arrays may ONLY flow into arrays of the EXACT same `ElemKind` and compatible element rep;
* Data entries holding packed arrays may ONLY flow into the same data entry `d == d'`;
* Everything else (including `.any`, `.nat`, `.natLt`, `.word`, `.enum`, `.irr`, `.fn`, and
  all-boxed data/arrays) may flow freely when both sides are all-boxed.
Structurally recursive on `σ` (and inner helpers on `τ`) so it is 100% kernel-evaluable (D17). -/
def flowOkRep (tbl : Array Bool) : Shape → Shape → Bool
  | .inter a b, τ => flowOkRep tbl a τ || flowOkRep tbl b τ
  | .arr e _, τ => flowOkRepArr tbl e (flowOkRep tbl e) τ
  | .data d, τ => flowOkRepData tbl d τ
  | σ, τ => flowOkRepOther tbl σ τ

/-- Demote a shape's top-level packed array (if any) to `.arr .any none` (`.boxed`). -/
def demoteArrShape : Shape → Shape
  | .arr _ _ => .arr .any none
  | σ => σ

/-- Check whether every flow in `P` under `(cert, tbl)` preserves packed array element kinds. -/
def argsFlowData (tbl : Array Bool) (fs : FunShapes) : List Arg → List Shape → Bool
  | a :: as, τ :: τs => flowOkRep tbl (argShape fs a) τ && argsFlowData tbl fs as τs
  | _, _ => true

def rhsFlowsData (P : Program) (cert : ShapeCert) (tbl : Array Bool) (fs : FunShapes) (x : Var) :
    Rhs → Bool
  | .arg a => flowOkRep tbl (argShape fs a) (fs.var x)
  | .ctor c as =>
    match fs.var x with
    | .data d =>
      match (cert.data? d).bind fun D => ctorFields D c.key with
      | some fl => argsFlowData tbl fs as fl
      | none => argsFlowData tbl fs as (List.replicate as.length .any)
    | _ => argsFlowData tbl fs as (List.replicate as.length .any)
  | .proj y c i =>
    match projShape P cert fs y c i with
    | some σ => flowOkRep tbl σ (fs.var x)
    | none => shapeAllBoxed tbl (fs.var y) && flowOkRep tbl .any (fs.var x)
  | .prim (.arr op) as =>
    let dst := fs.var x
    match op, as with
    | .empty, [_] => true
    | .replicate, [_, v] =>
      match dst with
      | .arr e _ => flowOkRep tbl (argShape fs v) e
      | _ => shapeAllBoxed tbl dst && flowOkRep tbl (argShape fs v) .any
    | .size, [_] => shapeAllBoxed tbl dst
    | .get, [a, _] =>
      match argShape fs a with
      | .arr e _ => flowOkRep tbl e dst
      | _ => shapeAllBoxed tbl (argShape fs a) && flowOkRep tbl .any dst
    | .set, [a, _, v] =>
      let sa := argShape fs a
      let elemOk := match sa with
        | .arr e _ => flowOkRep tbl (argShape fs v) e
        | _ => flowOkRep tbl (argShape fs v) .any
      elemOk && flowOkRep tbl sa dst && flowOkRep tbl dst sa
    | .push, [a, v] =>
      let sa := argShape fs a
      let elemOk := match sa with
        | .arr e _ => flowOkRep tbl (argShape fs v) e
        | _ => flowOkRep tbl (argShape fs v) .any
      elemOk && flowOkRep tbl sa dst && flowOkRep tbl dst sa
    | .pop, [a] | .extract, [a, _, _] =>
      flowOkRep tbl (argShape fs a) dst && flowOkRep tbl dst (argShape fs a)
    | .append, [a, b] | .copySlice, [a, _, b, _, _] =>
      flowOkRep tbl (argShape fs a) dst && flowOkRep tbl (argShape fs b) dst &&
      flowOkRep tbl dst (argShape fs a) && flowOkRep tbl dst (argShape fs b)
    | .ofList, [a] =>
      match argShape fs a, dst with
      | .data d, .arr e _ =>
        match listDataElem? P cert d with
        | some e' => e'.elemKind == e.elemKind && flowOkRep tbl e' e
        | none => e.elemKind == .boxed && shapeAllBoxed tbl e && tbl.getD d false
      | σ, .arr e _ => e.elemKind == .boxed && shapeAllBoxed tbl e && shapeAllBoxed tbl σ
      | σ, _ => shapeAllBoxed tbl σ && shapeAllBoxed tbl dst
    | .toList, [a] =>
      match argShape fs a, dst with
      | .arr e _, .data d =>
        match listDataElem? P cert d with
        | some e' => flowOkRep tbl e e'
        | none => shapeAllBoxed tbl e && tbl.getD d false
      | .arr e _, _ => shapeAllBoxed tbl e && shapeAllBoxed tbl dst
      | σ, _ => shapeAllBoxed tbl σ && shapeAllBoxed tbl dst
    | .toLimbs, [_] =>
      match dst with
      | .arr e _ => flowOkRep tbl (.natLt (2 ^ 64)) e
      | _ => shapeAllBoxed tbl dst
    | .ofLimbs, [_] => flowOkRep tbl .nat dst
    | _, _ => false
  | .prim _ _ => true
  | .call g as =>
    argsFlowData tbl fs as (cert.fn g).params && flowOkRep tbl (cert.fn g).ret (fs.var x)

mutual
def codeFlowsData (P : Program) (cert : ShapeCert) (tbl : Array Bool) (fs : FunShapes) :
    Code → Bool
  | .bind x r k => rhsFlowsData P cert tbl fs x r && codeFlowsData P cert tbl fs k
  | .jp _ _ _ b k => codeFlowsData P cert tbl fs b && codeFlowsData P cert tbl fs k
  | .jmp j as => argsFlowData tbl fs as (fs.join j)
  | .case _ alts d => altsFlowsData P cert tbl fs alts && optFlowsData P cert tbl fs d
  | .ret a => flowOkRep tbl (argShape fs a) fs.ret
  | .tcall g as =>
    argsFlowData tbl fs as (cert.fn g).params && flowOkRep tbl (cert.fn g).ret fs.ret
  | .trap => true

def altsFlowsData (P : Program) (cert : ShapeCert) (tbl : Array Bool) (fs : FunShapes) :
    List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeFlowsData P cert tbl fs b && altsFlowsData P cert tbl fs rest

def optFlowsData (P : Program) (cert : ShapeCert) (tbl : Array Bool) (fs : FunShapes) :
    Option Code → Bool
  | none => true
  | some c => codeFlowsData P cert tbl fs c
end

/-- Whether `cert` satisfies the native array flow condition on every function of `P`. -/
def flowsOkArr (P : Program) (cert : ShapeCert) : Bool :=
  let tbl := allBoxedTable cert
  allBoxedTableOk cert tbl &&
    P.funs.toList.all fun e => codeFlowsData P cert tbl (cert.fn e.1) e.2.body

private def rhsFlowsDataFast (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (tbl : Array Bool) (fs : FunShapes) (x : Var) : Rhs → Bool
  | .arg a => flowOkRep tbl (argShape fs a) (fs.var x)
  | .ctor c as =>
    match fs.var x with
    | .data d =>
      match (datas[d]?).bind fun D => ctorFields D c.key with
      | some fl => argsFlowData tbl fs as fl
      | none => argsFlowData tbl fs as (List.replicate as.length .any)
    | _ => argsFlowData tbl fs as (List.replicate as.length .any)
  | .proj y c i =>
    match projShapeFast P datas fs y c i with
    | some σ => flowOkRep tbl σ (fs.var x)
    | none => shapeAllBoxed tbl (fs.var y) && flowOkRep tbl .any (fs.var x)
  | .prim (.arr op) as =>
    let dst := fs.var x
    match op, as with
    | .empty, [_] => true
    | .replicate, [_, v] =>
      match dst with
      | .arr e _ => flowOkRep tbl (argShape fs v) e
      | _ => shapeAllBoxed tbl dst && flowOkRep tbl (argShape fs v) .any
    | .size, [_] => shapeAllBoxed tbl dst
    | .get, [a, _] =>
      match argShape fs a with
      | .arr e _ => flowOkRep tbl e dst
      | _ => shapeAllBoxed tbl (argShape fs a) && flowOkRep tbl .any dst
    | .set, [a, _, v] =>
      let sa := argShape fs a
      let elemOk := match sa with
        | .arr e _ => flowOkRep tbl (argShape fs v) e
        | _ => flowOkRep tbl (argShape fs v) .any
      elemOk && flowOkRep tbl sa dst && flowOkRep tbl dst sa
    | .push, [a, v] =>
      let sa := argShape fs a
      let elemOk := match sa with
        | .arr e _ => flowOkRep tbl (argShape fs v) e
        | _ => flowOkRep tbl (argShape fs v) .any
      elemOk && flowOkRep tbl sa dst && flowOkRep tbl dst sa
    | .pop, [a] | .extract, [a, _, _] =>
      flowOkRep tbl (argShape fs a) dst && flowOkRep tbl dst (argShape fs a)
    | .append, [a, b] | .copySlice, [a, _, b, _, _] =>
      flowOkRep tbl (argShape fs a) dst && flowOkRep tbl (argShape fs b) dst &&
      flowOkRep tbl dst (argShape fs a) && flowOkRep tbl dst (argShape fs b)
    | .ofList, [a] =>
      match argShape fs a, dst with
      | .data d, .arr e _ =>
        match listDataElemFast listC datas d with
        | some e' => e'.elemKind == e.elemKind && flowOkRep tbl e' e
        | none => e.elemKind == .boxed && shapeAllBoxed tbl e && tbl.getD d false
      | σ, .arr e _ => e.elemKind == .boxed && shapeAllBoxed tbl e && shapeAllBoxed tbl σ
      | σ, _ => shapeAllBoxed tbl σ && shapeAllBoxed tbl dst
    | .toList, [a] =>
      match argShape fs a, dst with
      | .arr e _, .data d =>
        match listDataElemFast listC datas d with
        | some e' => flowOkRep tbl e e'
        | none => shapeAllBoxed tbl e && tbl.getD d false
      | .arr e _, _ => shapeAllBoxed tbl e && shapeAllBoxed tbl dst
      | σ, _ => shapeAllBoxed tbl σ && shapeAllBoxed tbl dst
    | .toLimbs, [_] =>
      match dst with
      | .arr e _ => flowOkRep tbl (.natLt (2 ^ 64)) e
      | _ => shapeAllBoxed tbl dst
    | .ofLimbs, [_] => flowOkRep tbl .nat dst
    | _, _ => false
  | .prim _ _ => true
  | .call g as =>
    argsFlowData tbl fs as (cert.fn g).params && flowOkRep tbl (cert.fn g).ret (fs.var x)

mutual
private def codeFlowsDataFast (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (tbl : Array Bool) (fs : FunShapes) : Code → Bool
  | .bind x r k =>
    rhsFlowsDataFast P cert datas listC tbl fs x r && codeFlowsDataFast P cert datas listC tbl fs k
  | .jp _ _ _ b k =>
    codeFlowsDataFast P cert datas listC tbl fs b && codeFlowsDataFast P cert datas listC tbl fs k
  | .jmp j as => argsFlowData tbl fs as (fs.join j)
  | .case _ alts d =>
    altsFlowsDataFast P cert datas listC tbl fs alts && optFlowsDataFast P cert datas listC tbl fs d
  | .ret a => flowOkRep tbl (argShape fs a) fs.ret
  | .tcall g as =>
    argsFlowData tbl fs as (cert.fn g).params && flowOkRep tbl (cert.fn g).ret fs.ret
  | .trap => true

private def altsFlowsDataFast (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (tbl : Array Bool) (fs : FunShapes) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    codeFlowsDataFast P cert datas listC tbl fs b && altsFlowsDataFast P cert datas listC tbl fs rest

private def optFlowsDataFast (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (tbl : Array Bool) (fs : FunShapes) : Option Code → Bool
  | none => true
  | some c => codeFlowsDataFast P cert datas listC tbl fs c
end

private theorem rhsFlowsDataFast_eq (P : Program) (cert : ShapeCert) (tbl : Array Bool)
    (fs : FunShapes) (x : Var) (r : Rhs) :
    rhsFlowsDataFast P cert cert.datas.toArray (Fir.listCtors P.ctors P.known) tbl fs x r =
      rhsFlowsData P cert tbl fs x r := by
  cases r with
  | arg _ => rfl
  | ctor c as =>
    unfold rhsFlowsDataFast rhsFlowsData
    cases fs.var x <;> simp [ShapeCert.data?]
  | proj y c i =>
    simp [rhsFlowsDataFast, rhsFlowsData, projShapeFast_eq]
  | prim op as =>
    cases op with
    | arr aop =>
      cases aop <;> simp [rhsFlowsDataFast, rhsFlowsData, listDataElemFast_eq]
    | _ => rfl
  | call _ _ => rfl

mutual
private theorem codeFlowsDataFast_eq (P : Program) (cert : ShapeCert) (tbl : Array Bool)
    (fs : FunShapes) : ∀ c : Code,
    codeFlowsDataFast P cert cert.datas.toArray (Fir.listCtors P.ctors P.known) tbl fs c =
      codeFlowsData P cert tbl fs c
  | .bind x r k => by simp only [codeFlowsDataFast, codeFlowsData, rhsFlowsDataFast_eq, codeFlowsDataFast_eq]
  | .jp _ _ _ b k => by simp only [codeFlowsDataFast, codeFlowsData, codeFlowsDataFast_eq]
  | .jmp _ _ => rfl
  | .case _ alts d => by simp only [codeFlowsDataFast, codeFlowsData, altsFlowsDataFast_eq, optFlowsDataFast_eq]
  | .ret _ => rfl
  | .tcall _ _ => rfl
  | .trap => rfl

private theorem altsFlowsDataFast_eq (P : Program) (cert : ShapeCert) (tbl : Array Bool)
    (fs : FunShapes) : ∀ alts : List Alt,
    altsFlowsDataFast P cert cert.datas.toArray (Fir.listCtors P.ctors P.known) tbl fs alts =
      altsFlowsData P cert tbl fs alts
  | [] => rfl
  | .mk _ b :: rest => by simp only [altsFlowsDataFast, altsFlowsData, codeFlowsDataFast_eq, altsFlowsDataFast_eq]

private theorem optFlowsDataFast_eq (P : Program) (cert : ShapeCert) (tbl : Array Bool)
    (fs : FunShapes) : ∀ d : Option Code,
    optFlowsDataFast P cert cert.datas.toArray (Fir.listCtors P.ctors P.known) tbl fs d =
      optFlowsData P cert tbl fs d
  | none => rfl
  | some c => codeFlowsDataFast_eq P cert tbl fs c
end

/-- Compiled fast path for `flowsOkArr`: precomputes `cert.datas.toArray` (`O(1)` lookup) and
`Fir.listCtors P.ctors P.known` once, and checks functions in parallel 64-item chunks. -/
def flowsOkArrFast (P : Program) (cert : ShapeCert) : Bool :=
  let tbl := allBoxedTable cert
  allBoxedTableOk cert tbl &&
    let datas := cert.datas.toArray
    let listC := Fir.listCtors P.ctors P.known
    parAllChunks P.funs.toList fun e =>
      codeFlowsDataFast P cert datas listC tbl (cert.fn e.1) e.2.body

@[csimp] theorem flowsOkArr_eq_fast : @flowsOkArr = @flowsOkArrFast := by
  funext P cert
  unfold flowsOkArr flowsOkArrFast
  dsimp only
  rw [parAllChunks_eq]
  have hfn : (fun e : FunId × Fir.Fun =>
      codeFlowsDataFast P cert cert.datas.toArray (Fir.listCtors P.ctors P.known)
        (allBoxedTable cert) (cert.fn e.1) e.2.body) =
      (fun e : FunId × Fir.Fun =>
        codeFlowsData P cert (allBoxedTable cert) (cert.fn e.1) e.2.body) := by
    funext e; exact codeFlowsDataFast_eq P cert (allBoxedTable cert) (cert.fn e.1) e.2.body
  rw [hfn]

private def demoteDataDecl (P : Program) (cert : ShapeCert) (idx : Nat)
    (D : DataDecl Key.CtorKey) : DataDecl Key.CtorKey :=
  let ctors1 := D.ctors.map fun (k, fl) => (k, fl.map demoteArrShape)
  match listDataElem? P cert idx, Fir.listCtors P.ctors P.known with
  | some _, some (_, consC) =>
    { D with ctors := ctors1.map fun (k, fl) =>
        if k == consC.key then
          match fl with
          | [_, tl] => (k, [.any, tl])
          | _ => (k, fl)
        else (k, fl) }
  | _, _ => { D with ctors := ctors1 }

/-- Demote every packed array in `cert` to `.arr .any none` (`.boxed`) — and widen any specialized
`List` data declarations so `.ofList`/`.toList` keep `flowsOkArr` — as a safe fallback. -/
def demoteAllPacked (P : Program) (cert : ShapeCert) : ShapeCert :=
  let demoteFS (fs : FunShapes) : FunShapes :=
    { params := fs.params.map demoteArrShape
      ret := demoteArrShape fs.ret
      vars := Src.NatMap.ofList (fs.vars.toList.map fun (x, s) => (x, demoteArrShape s))
      joins := Src.NatMap.ofList (fs.joins.toList.map fun (j, ss) => (j, ss.map demoteArrShape)) }
  { cert with
    funs := Src.NatMap.ofList (cert.funs.toList.map fun (f, fs) => (f, demoteFS fs))
    datas := cert.datas.zipIdx.map fun (D, idx) => demoteDataDecl P cert idx D }

/-- Collect variables/rets/datas that participate in a `flowsOkArr` violation and demote only those
packed arrays (falling back to `demoteAllPacked` if fuel expires). -/
structure FlowDemote where
  vars : List (FunId × Var) := []
  anyVars : List (FunId × Var) := []
  rets : List FunId := []
  paramIdxs : List (FunId × Nat) := []
  joinIdxs : List (FunId × JoinId × Nat) := []
  datas : List Nat := []
  dataFields : List (Nat × Key.CtorKey × Nat) := []

private def FlowDemote.add (a b : FlowDemote) : FlowDemote :=
  ⟨a.vars ++ b.vars, a.anyVars ++ b.anyVars, a.rets ++ b.rets, a.paramIdxs ++ b.paramIdxs,
   a.joinIdxs ++ b.joinIdxs, a.datas ++ b.datas, a.dataFields ++ b.dataFields⟩

private def FlowDemote.isEmpty (d : FlowDemote) : Bool :=
  d.vars.isEmpty && d.anyVars.isEmpty && d.rets.isEmpty && d.paramIdxs.isEmpty &&
    d.joinIdxs.isEmpty && d.datas.isEmpty && d.dataFields.isEmpty

private def demoteTarget (tbl : Array Bool) (fallback : FlowDemote) : Shape → FlowDemote
  | .arr e _ => if !shapeAllBoxed tbl (.arr e none) then fallback else {}
  | .data d => if tbl.getD d false then {} else { datas := [d] }
  | _ => {}

private def demoteArgFlow (tbl : Array Bool) (f : FunId) (fs : FunShapes) (a : Arg) (τ : Shape)
    (targetFallback : FlowDemote := {}) : FlowDemote :=
  let σ := argShape fs a
  if flowOkRep tbl σ τ then {}
  else
    let dSrc : FlowDemote := match σ with
      | .arr e _ =>
        if !shapeAllBoxed tbl (.arr e none) then
          match a with
          | .var y => { vars := [(f, y)] }
          | _ => {}
        else {}
      | .data d => if tbl.getD d false then {} else { datas := [d] }
      | _ => {}
    if dSrc.isEmpty then demoteTarget tbl targetFallback τ else dSrc

private def demoteArgsFlow (tbl : Array Bool) (f : FunId) (fs : FunShapes)
    (onTarget : Nat → Shape → FlowDemote) : Nat → List Arg → List Shape → FlowDemote
  | i, a :: as, τ :: τs =>
    (demoteArgFlow tbl f fs a τ (onTarget i τ)).add (demoteArgsFlow tbl f fs onTarget (i + 1) as τs)
  | _, _, _ => {}

private def demoteRetFlow (tbl : Array Bool) (g : FunId) (gRet : Shape) (dst : Shape)
    (dstFallback : FlowDemote) : FlowDemote :=
  if flowOkRep tbl gRet dst then {}
  else
    let dSrc : FlowDemote := match gRet with
      | .arr e _ => if !shapeAllBoxed tbl (.arr e none) then { rets := [g] } else {}
      | .data d => if tbl.getD d false then {} else { datas := [d] }
      | _ => {}
    if dSrc.isEmpty then demoteTarget tbl dstFallback dst else dSrc

private def demoteRhsFlow (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (tbl : Array Bool) (f : FunId) (fs : FunShapes) (x : Var) : Rhs → FlowDemote
  | .arg a => demoteArgFlow tbl f fs a (fs.var x) { vars := [(f, x)] }
  | .ctor c as =>
    match fs.var x with
    | .data d =>
      match (datas[d]?).bind fun D => ctorFields D c.key with
      | some fl => demoteArgsFlow tbl f fs (fun i _ => { dataFields := [(d, c.key, i)] }) 0 as fl
      | none => demoteArgsFlow tbl f fs (fun _ _ => {}) 0 as (List.replicate as.length .any)
    | _ => demoteArgsFlow tbl f fs (fun _ _ => {}) 0 as (List.replicate as.length .any)
  | .proj y c i =>
    match projShapeFast P datas fs y c i with
    | some σ =>
      if flowOkRep tbl σ (fs.var x) then {}
      else
        let dSrc : FlowDemote := match fs.var y, σ with
          | .data d, .arr e _ => if !shapeAllBoxed tbl (.arr e none) then { dataFields := [(d, c, i)] } else {}
          | .data _, .data d' => if tbl.getD d' false then {} else { datas := [d'] }
          | .data d, _ => if tbl.getD d false then {} else { datas := [d] }
          | _, _ => {}
        let dDst := demoteTarget tbl { vars := [(f, x)] } (fs.var x)
        if dSrc.isEmpty then dDst else dSrc
    | none =>
      let dY := if shapeAllBoxed tbl (fs.var y) then {} else demoteTarget tbl { vars := [(f, y)] } (fs.var y)
      let dX := if flowOkRep tbl .any (fs.var x) then {} else demoteTarget tbl { vars := [(f, x)] } (fs.var x)
      dY.add dX
  | .prim (.arr op) as =>
    let dst := fs.var x
    match op, as with
    | .set, [a, _, v] | .push, [a, v] =>
      let sa := argShape fs a
      let dElem := match sa with
        | .arr e _ => demoteArgFlow tbl f fs v e (match a with | .var y => { vars := [(f, y)] } | _ => {})
        | _ => demoteArgFlow tbl f fs v .any
      let d1 := dElem.add (demoteArgFlow tbl f fs a dst { vars := [(f, x)] })
      if flowOkRep tbl dst sa then d1 else d1.add (demoteTarget tbl { vars := [(f, x)] } dst)
    | .pop, [a] | .extract, [a, _, _] =>
      let d1 := demoteArgFlow tbl f fs a dst { vars := [(f, x)] }
      if flowOkRep tbl dst (argShape fs a) then d1 else d1.add (demoteTarget tbl { vars := [(f, x)] } dst)
    | .append, [a, b] | .copySlice, [a, _, b, _, _] =>
      let d1 := (demoteArgFlow tbl f fs a dst { vars := [(f, x)] }).add
        (demoteArgFlow tbl f fs b dst { vars := [(f, x)] })
      if flowOkRep tbl dst (argShape fs a) && flowOkRep tbl dst (argShape fs b) then d1
      else d1.add (demoteTarget tbl { vars := [(f, x)] } dst)
    | .ofList, [a] =>
      if rhsFlowsDataFast P cert datas listC tbl fs x (.prim (.arr .ofList) [a]) then {}
      else
        let dSrc : FlowDemote := match a, argShape fs a with
          | .var y, .data d =>
            if tbl.getD d false then { anyVars := [(f, y)] } else { datas := [d] }
          | _, .data d => { datas := [d] }
          | .var y, σ => demoteTarget tbl { vars := [(f, y)] } σ
          | _, _ => {}
        dSrc.add (demoteTarget tbl { vars := [(f, x)] } dst)
    | .toList, [a] =>
      if rhsFlowsDataFast P cert datas listC tbl fs x (.prim (.arr .toList) [a]) then {}
      else
        let dArr : FlowDemote := match a with
          | .var y => demoteTarget tbl { vars := [(f, y)] } (fs.var y)
          | _ => {}
        let dDst : FlowDemote := match dst with
          | .data d =>
            if tbl.getD d false then { anyVars := [(f, x)] } else { datas := [d] }
          | _ => demoteTarget tbl { vars := [(f, x)] } dst
        dArr.add dDst
    | .replicate, [_, v] =>
      if rhsFlowsDataFast P cert datas listC tbl fs x (.prim (.arr .replicate) [Arg.erased, v]) then {}
      else
        let dV := match dst with
          | .arr e _ => demoteArgFlow tbl f fs v e { vars := [(f, x)] }
          | _ => demoteArgFlow tbl f fs v .any { vars := [(f, x)] }
        dV.add (demoteTarget tbl { vars := [(f, x)] } dst)
    | .get, [a, _] =>
      if rhsFlowsDataFast P cert datas listC tbl fs x (.prim (.arr .get) as) then {}
      else
        let dArr : FlowDemote := match a with
          | .var y => demoteTarget tbl { vars := [(f, y)] } (fs.var y)
          | _ => {}
        dArr.add (demoteTarget tbl { vars := [(f, x)] } dst)
    | _, _ =>
      if rhsFlowsDataFast P cert datas listC tbl fs x (.prim (.arr op) as) then {}
      else demoteTarget tbl { vars := [(f, x)] } dst
  | .prim _ _ => {}
  | .call g as =>
    let d1 := demoteArgsFlow tbl f fs (fun i _ => { paramIdxs := [(g, i)] }) 0 as (cert.fn g).params
    d1.add (demoteRetFlow tbl g (cert.fn g).ret (fs.var x) { vars := [(f, x)] })

mutual
private def demoteCodeFlow (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (tbl : Array Bool) (f : FunId) (fs : FunShapes) : Code → FlowDemote
  | .bind x r k =>
    (demoteRhsFlow P cert datas listC tbl f fs x r).add
      (demoteCodeFlow P cert datas listC tbl f fs k)
  | .jp _ _ _ b k =>
    (demoteCodeFlow P cert datas listC tbl f fs b).add
      (demoteCodeFlow P cert datas listC tbl f fs k)
  | .jmp j as => demoteArgsFlow tbl f fs (fun i _ => { joinIdxs := [(f, j, i)] }) 0 as (fs.join j)
  | .case _ alts d =>
    (demoteAltsFlow P cert datas listC tbl f fs alts).add
      (demoteOptFlow P cert datas listC tbl f fs d)
  | .ret a => demoteArgFlow tbl f fs a fs.ret { rets := [f] }
  | .tcall g as =>
    let d1 := demoteArgsFlow tbl f fs (fun i _ => { paramIdxs := [(g, i)] }) 0 as (cert.fn g).params
    d1.add (demoteRetFlow tbl g (cert.fn g).ret fs.ret { rets := [f] })
  | .trap => {}

private def demoteAltsFlow (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (tbl : Array Bool) (f : FunId) (fs : FunShapes) : List Alt → FlowDemote
  | [] => {}
  | .mk _ b :: rest =>
    (demoteCodeFlow P cert datas listC tbl f fs b).add
      (demoteAltsFlow P cert datas listC tbl f fs rest)

private def demoteOptFlow (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (tbl : Array Bool) (f : FunId) (fs : FunShapes) : Option Code → FlowDemote
  | none => {}
  | some c => demoteCodeFlow P cert datas listC tbl f fs c
end

private def dataRefsInShapeSet (tbl : Array Bool) :
    Shape → Src.NatSet × List Nat → Src.NatSet × List Nat
  | .data d, (s, nxt) =>
    if tbl.getD d false || s.contains d then (s, nxt) else (Src.NatSet.insert s d, d :: nxt)
  | .arr e _, st => dataRefsInShapeSet tbl e st
  | .inter a b, st => dataRefsInShapeSet tbl b (dataRefsInShapeSet tbl a st)
  | _, st => st

private def expandDemoteDatasAux (datas : Array (DataDecl Key.CtorKey)) (tbl : Array Bool) :
    Nat → List Nat → Src.NatSet → Src.NatSet
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, frontier, seen =>
    let (seen', next) := frontier.foldl (init := (seen, ([] : List Nat))) fun st d =>
      match datas[d]? with
      | some D =>
        D.ctors.foldl (init := st) fun st2 (_, fl) =>
          fl.foldl (init := st2) fun st3 s => dataRefsInShapeSet tbl s st3
      | none => st
    expandDemoteDatasAux datas tbl fuel next seen'

private def expandDemoteDatas (cert : ShapeCert) (tbl : Array Bool) (fuel : Nat)
    (ds : List Nat) : Src.NatSet :=
  let (seen0, frontier0) := ds.foldl (init := ((.leaf : Src.NatSet), ([] : List Nat))) fun (s, f) d =>
    if s.contains d then (s, f) else (Src.NatSet.insert s d, d :: f)
  expandDemoteDatasAux cert.datas.toArray tbl fuel frontier0 seen0

private def demoteDataDeclFast (listC : Option (CtorInfo × CtorInfo))
    (datasArr : Array (DataDecl Key.CtorKey)) (idx : Nat)
    (D : DataDecl Key.CtorKey) : DataDecl Key.CtorKey :=
  let ctors1 := D.ctors.map fun (k, fl) => (k, fl.map demoteArrShape)
  match listDataElemFast listC datasArr idx, listC with
  | some _, some (_, consC) =>
    { D with ctors := ctors1.map fun (k, fl) =>
        if k == consC.key then
          match fl with
          | [_, tl] => (k, [.any, tl])
          | _ => (k, fl)
        else (k, fl) }
  | _, _ => { D with ctors := ctors1 }

private def applyFlowDemoteTracked (fiMap : Src.NatMap FunInfo)
    (listC : Option (CtorInfo × CtorInfo)) (tbl : Array Bool)
    (datasArr : Array (DataDecl Key.CtorKey)) (cert : ShapeCert)
    (d : FlowDemote) : ShapeCert × Src.NatSet × Bool :=
  let demoteVar (st : Src.NatMap FunShapes × Src.NatSet) (f : FunId) (x : Var) :
      Src.NatMap FunShapes × Src.NatSet :=
    let (m, touched) := st
    let fs := m.getD f {}
    let cur := fs.var x
    let next := demoteArrShape cur
    if next == cur then (m, touched)
    else (m.insert f { fs with vars := fs.vars.insert x next }, Src.NatSet.insert touched f)
  let st1 := d.vars.foldl (init := (cert.funs, (.leaf : Src.NatSet))) fun st (f, x) => demoteVar st f x
  let st1b := d.anyVars.foldl (init := st1) fun (m, touched) (f, x) =>
    let fs := m.getD f {}
    if fs.var x == .any then (m, touched)
    else (m.insert f { fs with vars := fs.vars.insert x .any }, Src.NatSet.insert touched f)
  let st2 := d.paramIdxs.foldl (init := st1b) fun st (g, i) =>
    match (fiMap.get? g).bind fun fi => fi.fd.params[i]? with
    | some p => demoteVar st g p.1
    | none => st
  let (funs3, touchedVars) := d.joinIdxs.foldl (init := st2) fun st (f, j, i) =>
    match fiMap.get? f with
    | some fi =>
      (fi.jpsAll.getD j [fi.jps.getD j []]).foldl (init := st) fun st' ps =>
        match ps[i]? with
        | some p => demoteVar st' f p
        | none => st'
    | none => st
  let (funs4, touchedAll) := d.rets.foldl (init := (funs3, touchedVars)) fun (m, touched) f =>
    let fs := m.getD f {}
    let next := demoteArrShape fs.ret
    if next == fs.ret then (m, touched)
    else (m.insert f { fs with ret := next }, Src.NatSet.insert touched f)
  -- Keep `params` and `joins` synchronized with `vars` (only for functions whose vars changed)
  let funs5 := touchedVars.toList.foldl (init := funs4) fun m (f, _) =>
    match fiMap.get? f with
    | none => m
    | some fi =>
      let fs := m.getD fi.f {}
      let (vars, joins) := syncJoinShapes (join false) fi fs.vars
      let params := (fi.fd.params.map (·.1)).map fun x => vars.getD x .any
      m.insert fi.f { fs with vars, params, joins }
  if d.datas.isEmpty && d.dataFields.isEmpty then
    ({ cert with funs := funs5 }, touchedAll, false)
  else
    let fieldDemoteDatas : List Nat :=
      d.dataFields.foldl (init := []) fun acc (idx, ck, fi) =>
        match (datasArr[idx]?).bind fun D => (ctorFields D ck).bind fun fl => fl[fi]? with
        | some (.data d') => if tbl.getD d' false then acc else d' :: acc
        | _ => acc
    let (seen0, frontier0) := (d.datas ++ fieldDemoteDatas).foldl
      (init := ((.leaf : Src.NatSet), ([] : List Nat))) fun (s, f) dd =>
        if s.contains dd then (s, f) else (Src.NatSet.insert s dd, dd :: f)
    let allDatasSet := expandDemoteDatasAux datasArr tbl (datasArr.size + 1) frontier0 seen0
    let fieldHitsByData : Src.NatMap (List (Key.CtorKey × Nat)) :=
      d.dataFields.foldl (init := .leaf) fun m (idx, ck, fi) =>
        m.insert idx ((ck, fi) :: m.getD idx [])
    let datas' := cert.datas.zipIdx.map fun (D, idx) =>
      let D1 := if allDatasSet.contains idx then demoteDataDeclFast listC datasArr idx D else D
      match fieldHitsByData.get? idx with
      | none => D1
      | some hits =>
        { D1 with ctors := D1.ctors.map fun (k, fl) =>
            let khits := hits.filter (·.1 == k)
            if khits.isEmpty then (k, fl)
            else (k, fl.zipIdx.map fun (s, fi) =>
              if khits.any (·.2 == fi) then demoteArrShape s else s) }
    ({ cert with funs := funs5, datas := datas' }, touchedAll, true)

private def applyFlowDemoteWithMap (P : Program) (fiMap : Src.NatMap FunInfo) (cert : ShapeCert)
    (d : FlowDemote) : ShapeCert :=
  (applyFlowDemoteTracked fiMap (Fir.listCtors P.ctors P.known) (allBoxedTable cert)
    cert.datas.toArray cert d).1

private def applyFlowDemote (P : Program) (funs : List FunInfo) (cert : ShapeCert)
    (d : FlowDemote) : ShapeCert :=
  let fiMap : Src.NatMap FunInfo :=
    funs.foldl (init := .leaf) fun m fi => m.insert fi.f fi
  applyFlowDemoteWithMap P fiMap cert d

/-- Collect variables, function parameters, join parameters, and returns that fail
`Fir.Shape.check` after a `flowsOkArr` demotion so only the affected definitions widen to `.any`
(preserving all unaffected packed arrays across the rest of the program). -/
structure CheckWiden where
  vars : List (FunId × Var) := []
  rets : List FunId := []
  paramIdxs : List (FunId × Nat) := []
  joinIdxs : List (FunId × JoinId × Nat) := []

private def CheckWiden.add (a b : CheckWiden) : CheckWiden :=
  ⟨a.vars ++ b.vars, a.rets ++ b.rets, a.paramIdxs ++ b.paramIdxs, a.joinIdxs ++ b.joinIdxs⟩

private def CheckWiden.isEmpty (w : CheckWiden) : Bool :=
  w.vars.isEmpty && w.rets.isEmpty && w.paramIdxs.isEmpty && w.joinIdxs.isEmpty

private def widenBadArgIdxs (fs : FunShapes) : Nat → List Arg → List Shape → List Nat
  | _, [], _ | _, _, [] => []
  | i, a :: as, τ :: τs =>
    let rest := widenBadArgIdxs fs (i + 1) as τs
    if argOk fs a τ then rest else i :: rest

mutual
private def widenCodeCheck (P : Program) (cert : ShapeCert) (f : FunId) (fs : FunShapes) :
    Code → CheckWiden
  | .bind x r k =>
    let dHere : CheckWiden := match r with
      | .call g as =>
        let badPs := widenBadArgIdxs fs 0 as (cert.fn g).params
        if !badPs.isEmpty then { paramIdxs := badPs.map (g, ·) }
        else if rhsOk P cert fs r (fs.var x) || fs.var x == .any then {}
        else { vars := [(f, x)] }
      | _ =>
        if rhsOk P cert fs r (fs.var x) || fs.var x == .any then {}
        else { vars := [(f, x)] }
    dHere.add (widenCodeCheck P cert f fs k)
  | .jp _ _ _ b k =>
    (widenCodeCheck P cert f fs b).add (widenCodeCheck P cert f fs k)
  | .jmp j as =>
    { joinIdxs := (widenBadArgIdxs fs 0 as (fs.join j)).map fun i => (f, j, i) }
  | .case _ alts d =>
    (widenAltsCheck P cert f fs alts).add (widenOptCheck P cert f fs d)
  | .ret a =>
    if argOk fs a fs.ret || fs.ret == .any then {} else { rets := [f] }
  | .tcall g as =>
    let dArgs : CheckWiden :=
      { paramIdxs := (widenBadArgIdxs fs 0 as (cert.fn g).params).map (g, ·) }
    if (cert.fn g).ret.le fs.ret || fs.ret == .any then dArgs
    else dArgs.add { rets := [f] }
  | .trap => {}

private def widenAltsCheck (P : Program) (cert : ShapeCert) (f : FunId) (fs : FunShapes) :
    List Alt → CheckWiden
  | [] => {}
  | .mk _ b :: rest => (widenCodeCheck P cert f fs b).add (widenAltsCheck P cert f fs rest)

private def widenOptCheck (P : Program) (cert : ShapeCert) (f : FunId) (fs : FunShapes) :
    Option Code → CheckWiden
  | none => {}
  | some c => widenCodeCheck P cert f fs c
end

private def applyCheckWidenTracked (fiMap : Src.NatMap FunInfo) (cert : ShapeCert)
    (w : CheckWiden) : ShapeCert × Src.NatSet :=
  let widenVar (st : Src.NatMap FunShapes × Src.NatSet) (f : FunId) (x : Var) :
      Src.NatMap FunShapes × Src.NatSet :=
    let (m, touched) := st
    let orig := (cert.fn f).var x
    let next : Shape := match orig with
      | .natLt _ => .nat
      | _ => .any
    let fs := m.getD f {}
    if orig == .any || fs.var x == next then (m, touched)
    else (m.insert f { fs with vars := fs.vars.insert x next }, Src.NatSet.insert touched f)
  let st1 := w.vars.foldl (init := (cert.funs, (.leaf : Src.NatSet))) fun st (f, x) => widenVar st f x
  let st2 := w.paramIdxs.foldl (init := st1) fun st (g, i) =>
    match (fiMap.get? g).bind fun fi => fi.fd.params[i]? with
    | some p => widenVar st g p.1
    | none => st
  let (funs3, touchedVars) := w.joinIdxs.foldl (init := st2) fun st (f, j, i) =>
    match fiMap.get? f with
    | some fi =>
      (fi.jpsAll.getD j [fi.jps.getD j []]).foldl (init := st) fun st' ps =>
        match ps[i]? with
        | some p => widenVar st' f p
        | none => st'
    | none => st
  let (funs4, touchedAll) := w.rets.foldl (init := (funs3, touchedVars)) fun (m, touched) f =>
    let orig := (cert.fn f).ret
    let next : Shape := match orig with
      | .natLt _ => .nat
      | _ => .any
    let fs := m.getD f {}
    if orig == .any || fs.ret == next then (m, touched)
    else (m.insert f { fs with ret := next }, Src.NatSet.insert touched f)
  let funs5 := touchedVars.toList.foldl (init := funs4) fun m (f, _) =>
    match fiMap.get? f with
    | none => m
    | some fi =>
      let fs := m.getD fi.f {}
      let (vars, joins) := syncJoinShapes (join false) fi fs.vars
      let params := (fi.fd.params.map (·.1)).map fun x => vars.getD x .any
      m.insert fi.f { fs with vars, params, joins }
  ({ cert with funs := funs5 }, touchedAll)

private def applyCheckWidenWithMap (fiMap : Src.NatMap FunInfo) (cert : ShapeCert)
    (w : CheckWiden) : ShapeCert :=
  (applyCheckWidenTracked fiMap cert w).1

private def applyCheckWiden (funs : List FunInfo) (cert : ShapeCert) (w : CheckWiden) :
    ShapeCert :=
  let fiMap : Src.NatMap FunInfo :=
    funs.foldl (init := .leaf) fun m fi => m.insert fi.f fi
  applyCheckWidenWithMap fiMap cert w

private def splitListChunks {α : Type} (sz : Nat) : Nat → List α → List (List α)
  | 0, xs => if xs.isEmpty then [] else [xs]
  | n + 1, xs =>
    if xs.isEmpty then []
    else xs.take sz :: splitListChunks sz n (xs.drop sz)

private def demoteAllPar (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (tbl : Array Bool) (chunks : List (List (FunId × Fir.Fun))) : FlowDemote :=
  if chunks.length ≤ 1 then
    chunks.foldl (init := {}) fun acc ch =>
      ch.foldl (init := acc) fun a (f, fd) =>
        a.add (demoteCodeFlow P cert datas listC tbl f (cert.fn f) fd.body)
  else
    let tasks := chunks.map fun ch =>
      Task.spawn fun _ =>
        ch.foldl (init := ({} : FlowDemote)) fun a (f, fd) =>
          a.add (demoteCodeFlow P cert datas listC tbl f (cert.fn f) fd.body)
    tasks.foldl (init := {}) fun acc t => acc.add t.get

private def settleFlows (P : Program) (funs : List FunInfo) (fuel : Nat) (cert : ShapeCert) :
    ShapeCert :=
  let fiMap : Src.NatMap FunInfo :=
    funs.foldl (init := .leaf) fun m fi => m.insert fi.f fi
  let listC := Fir.listCtors P.ctors P.known
  let fList := P.funs.toList
  let chunks := splitListChunks 64 fList.length fList
  let rec go : Nat → ShapeCert → ShapeCert
    | 0, cert => if flowsOkArr P cert && check P cert then cert else demoteAllPacked P cert
    | rem + 1, cert =>
      let tbl := allBoxedTable cert
      let datas := cert.datas.toArray
      let d := demoteAllPar P cert datas listC tbl chunks
      if !d.isEmpty then
        go rem (applyFlowDemoteWithMap P fiMap cert d)
      else if !flowsOkArr P cert then
        demoteAllPacked P cert
      else if !check P cert then
        let w := fList.foldl (init := ({} : CheckWiden)) fun acc (f, fd) =>
          acc.add (widenCodeCheck P cert f (cert.fn f) fd.body)
        if w.isEmpty then demoteAllPacked P cert
        else go rem (applyCheckWidenWithMap fiMap cert w)
      else cert
  go fuel cert

private def isTransientDyn (t : Tables) (seedLen : Nat := 0) : Shape → Bool
  | .any => true
  | .arr e _ => e == .any
  | .data d => dynBase t + seedLen ≤ d || isListData t d == some 5
  | _ => false

/-- Reset dynamic struct entries and `.any`/dynData-typed slots after the first converged live pass
so structs constructed from arrays/scalars that grew during early rounds get clean, unpolluted
`DynData` specializations on the second pass. Preserves pre-seeded `cfg.seedDynDatas`. -/
private def resetTransientDyn (P : Program) (cfg : Config) (t : Tables) (funs : List FunInfo)
    (st : St) : St :=
  let seedLen := cfg.seedDynDatas.length
  let vars' := funs.foldl (init := (.leaf : Src.NatMap (Src.NatMap Shape))) fun m fi =>
    let vm := st.vars.getD fi.f .leaf
    let vm' := vm.toList.foldl (init := (.leaf : Src.NatMap Shape)) fun acc (x, s) =>
      if isTransientDyn t seedLen s then acc else acc.insert x s
    m.insert fi.f vm'
  let params' := funs.foldl (init := (.leaf : Src.NatMap (List (Option Shape)))) fun m fi =>
    let ps :=
      if P.exports.contains fi.f then
        exportParamSeeds P cfg fi
      else
        (st.params.getD fi.f (List.replicate fi.fd.params.length none)).map fun o =>
          match o with
          | some s => if isTransientDyn t seedLen s then none else some s
          | none => none
    m.insert fi.f ps
  let fields' := st.fields.map fun g => g.map fun fl => fl.map fun o =>
    match o with
    | some s => if isTransientDyn t seedLen s then none else some s
    | none => none
  let seedArr := cfg.seedDynDatas.toArray
  { vars := vars', params := params', rets := .leaf, fields := fields',
    dynDatas := seedArr, dynBySrc := buildDynBySrc seedArr, changed := true }

/-- Pre-`settleFlows` certificate (for diagnostics). -/
def inferPreSettle (P : Program) (cfg : Config := {}) : ShapeCert :=
  let t := tables P cfg
  let funs := funInfos P
  let liveMap :=
    if P.exports.isEmpty then
      funs.foldl (init := (.leaf : Src.NatMap Bool)) fun m fi => m.insert fi.f true
    else reachableFuns P funs
  let liveFuns := funs.filter fun fi => liveMap.getD fi.f false
  let deadFuns := funs.filter fun fi => !(liveMap.getD fi.f false)
  let st := loop P t cfg liveFuns cfg.rounds 0 (initial P cfg t funs)
  let st1 := backpropLoop t liveFuns 16 st
  -- Clean second pass with transient Round-0 DynDatas/anys cleared
  let stClean := resetTransientDyn P cfg t funs st1
  let st2 := loop P t cfg liveFuns cfg.rounds 0 stClean
  let st3 := backpropLoop t liveFuns 16 st2
  -- One element kind per class of arrays that flow into each other (rule R5)
  let st3u := unifyArrKinds P t cfg liveFuns 4 st3
  let st4 := inferDeadFuns P t cfg liveMap deadFuns st3u
  certOf t funs st4

/-- **The proposed certificate** (untrusted). -/
def infer (P : Program) (cfg : Config := {}) : ShapeCert :=
  let funs := funInfos P
  settleFlows P funs 256 (inferPreSettle P cfg)

/-- **The certificate that states nothing**: every shape `any`. It always checks. -/
def trivial (P : Program) : ShapeCert :=
  let funs := funInfos P
  { funs := funs.foldl (init := (.leaf : Src.NatMap FunShapes)) fun m fi =>
      m.insert fi.f
        { params := List.replicate fi.fd.params.length .any
          joins := fi.jps.toList.foldl (init := (.leaf : Src.NatMap (List Shape))) fun m e =>
            m.insert e.1 (List.replicate e.2.length .any) } }

/-- The producer with its check: the proposal when the checker accepts it (`true`), the
certificate that states nothing otherwise (`false`). -/
def run (P : Program) (cfg : Config := {}) : ShapeCert × Bool :=
  let cert := infer P cfg
  if check P cert && flowsOkArr P cert then (cert, true)
  else
    let cert2 := settleFlows P (funInfos P) 32 (demoteAllPacked P cert)
    if check P cert2 && flowsOkArr P cert2 then (cert2, true) else (trivial P, false)

/-! ## Arrays that may hold naturals' cells

Under the big-`Nat` cells layout a natural from `2^63` on is a cell. A list whose certified
element shape is not below `2^63` may hold cells, which a packed array cannot store; and the packed
`toList` tags each element as the immediate `2w + 1`, which a `.packed .w64` element from `2^63` on
does not fit. Both arrays are made boxed, where each element is the natural itself. -/

mutual
/-- The array variables of `f` that must be boxed under cells: one bound by `ofList` of a list
whose certified element shape is unknown or not below `2^63`, and the operand of a `toList` whose
certified elements are packed 64-bit words not below `2^63`. -/
private def cellArraysCode (P : Program) (cert : ShapeCert) (f : FunId) : Code → List (FunId × Var)
  | .bind x (.prim (.arr .ofList) [xs]) k =>
    let small := match argShape (cert.fn f) xs with
      | .data d => match listDataElem? P cert d with
        | some e => e.le (.natLt (2 ^ 63))
        | none => false
      | _ => false
    (if small then [] else [(f, x)]) ++ cellArraysCode P cert f k
  | .bind _ (.prim (.arr .toList) (.var y :: _)) k =>
    let big : Bool := match (cert.fn f).var y with
      | .arr e _ => e.elemKind == .packed .w64 && !e.le (.natLt (2 ^ 63))
      | _ => false
    (if big then [(f, y)] else []) ++ cellArraysCode P cert f k
  | .bind _ _ k => cellArraysCode P cert f k
  | .jp _ _ _ b k => cellArraysCode P cert f b ++ cellArraysCode P cert f k
  | .case _ alts d => cellArraysAlts P cert f alts ++ cellArraysOpt P cert f d
  | .jmp .. | .ret _ | .tcall .. | .trap => []
private def cellArraysAlts (P : Program) (cert : ShapeCert) (f : FunId) :
    List Alt → List (FunId × Var)
  | [] => []
  | .mk _ b :: rest => cellArraysCode P cert f b ++ cellArraysAlts P cert f rest
private def cellArraysOpt (P : Program) (cert : ShapeCert) (f : FunId) :
    Option Code → List (FunId × Var)
  | none => []
  | some c => cellArraysCode P cert f c
end

mutual
private def widenCodeCheckCells (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (f : FunId) (fs : FunShapes) : Code → CheckWiden
  | .bind x r k =>
    let dHere : CheckWiden := match r with
      | .call g as =>
        let badPs := widenBadArgIdxs fs 0 as (cert.fn g).params
        if !badPs.isEmpty then { paramIdxs := badPs.map (g, ·) }
        else if rhsOkFast P cert datas listC fs r (fs.var x) || fs.var x == .any then {}
        else { vars := [(f, x)] }
      | _ =>
        if rhsOkFast P cert datas listC fs r (fs.var x) || fs.var x == .any then {}
        else { vars := [(f, x)] }
    dHere.add (widenCodeCheckCells P cert datas listC f fs k)
  | .jp j ps _ b k =>
    let dHere : CheckWiden :=
      if paramsOk fs ps (fs.join j) then {}
      else
        { vars := ps.map (f, ·)
          joinIdxs := (List.range ps.length).map fun i => (f, j, i) }
    dHere.add ((widenCodeCheckCells P cert datas listC f fs b).add
      (widenCodeCheckCells P cert datas listC f fs k))
  | .jmp j as =>
    { joinIdxs := (widenBadArgIdxs fs 0 as (fs.join j)).map fun i => (f, j, i) }
  | .case _ alts d =>
    (widenAltsCheckCells P cert datas listC f fs alts).add
      (widenOptCheckCells P cert datas listC f fs d)
  | .ret a =>
    if argOk fs a fs.ret || fs.ret == .any then {} else { rets := [f] }
  | .tcall g as =>
    let dArgs : CheckWiden :=
      { paramIdxs := (widenBadArgIdxs fs 0 as (cert.fn g).params).map (g, ·) }
    if (cert.fn g).ret.le fs.ret || fs.ret == .any then dArgs
    else dArgs.add { rets := [f] }
  | .trap => {}

private def widenAltsCheckCells (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (f : FunId) (fs : FunShapes) : List Alt → CheckWiden
  | [] => {}
  | .mk _ b :: rest =>
    (widenCodeCheckCells P cert datas listC f fs b).add
      (widenAltsCheckCells P cert datas listC f fs rest)

private def widenOptCheckCells (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (f : FunId) (fs : FunShapes) : Option Code → CheckWiden
  | none => {}
  | some c => widenCodeCheckCells P cert datas listC f fs c
end

private def widenCellsAllPar (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (chunks : List (List (FunId × Fir.Fun))) : CheckWiden :=
  if chunks.length ≤ 1 then
    chunks.foldl (init := {}) fun acc ch =>
      ch.foldl (init := acc) fun a (f, fd) =>
        a.add (widenCodeCheckCells P cert datas listC f (cert.fn f) fd.body)
  else
    let tasks := chunks.map fun ch =>
      Task.spawn fun _ =>
        ch.foldl (init := ({} : CheckWiden)) fun a (f, fd) =>
          a.add (widenCodeCheckCells P cert datas listC f (cert.fn f) fd.body)
    tasks.foldl (init := {}) fun acc t => acc.add t.get

private def expandNeighbors (callersOf : Src.NatMap (Array FunId))
    (calleesOf : Src.NatMap (Array FunId)) (s : Src.NatSet) : Src.NatSet :=
  s.toList.foldl (init := s) fun acc (f, _) =>
    let acc1 := (callersOf.getD f #[]).foldl (init := acc) fun a c => Src.NatSet.insert a c
    (calleesOf.getD f #[]).foldl (init := acc1) fun a c => Src.NatSet.insert a c

private def demoteSubset (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (tbl : Array Bool) (fiMap : Src.NatMap FunInfo) (dirty : Src.NatSet) : FlowDemote :=
  dirty.toList.foldl (init := {}) fun acc (f, _) =>
    match fiMap.get? f with
    | none => acc
    | some fi => acc.add (demoteCodeFlow P cert datas listC tbl f (cert.fn f) fi.fd.body)

private def widenCellsSubset (P : Program) (cert : ShapeCert)
    (datas : Array (DataDecl Key.CtorKey)) (listC : Option (CtorInfo × CtorInfo))
    (fiMap : Src.NatMap FunInfo) (dirty : Src.NatSet) : CheckWiden :=
  dirty.toList.foldl (init := {}) fun acc (f, _) =>
    match fiMap.get? f with
    | none => acc
    | some fi => acc.add (widenCodeCheckCells P cert datas listC f (cert.fn f) fi.fd.body)

private def settleFlowsCells (P : Program) (funs : List FunInfo) (fuel : Nat) (cert : ShapeCert) :
    ShapeCert :=
  let fiMap : Src.NatMap FunInfo :=
    funs.foldl (init := .leaf) fun m fi => m.insert fi.f fi
  let callersOf := buildCallersOf funs
  let calleesOf : Src.NatMap (Array FunId) :=
    funs.foldl (init := .leaf) fun m fi =>
      m.insert fi.f ((calleesCodeSet fi.fd.body .leaf).toList.map (·.1)).toArray
  let listC := Fir.listCtors P.ctors P.known
  let fList := P.funs.toList
  let chunks := splitListChunks 64 fList.length fList
  -- `dirtyFlow? = none` means scan all functions in parallel; `some s` means scan subset `s`.
  -- Reuses `tbl` and `datas` whenever `cert.datas` did not change.
  let rec go : Nat → ShapeCert → Array Bool → Array (DataDecl Key.CtorKey) →
      Option Src.NatSet → Option Src.NatSet → ShapeCert
    | 0, cert, _, _, _, _ =>
      if flowsOkArr P cert && check P cert then cert else demoteAllPacked P cert
    | rem + 1, cert, tbl, datas, dirtyFlow?, dirtyCheck? =>
      let d := match dirtyFlow? with
        | none => demoteAllPar P cert datas listC tbl chunks
        | some s =>
          if s.size ≥ fList.length / 2 then demoteAllPar P cert datas listC tbl chunks
          else demoteSubset P cert datas listC tbl fiMap s
      if !d.isEmpty then
        let (cert', touched, dataCh) := applyFlowDemoteTracked fiMap listC tbl datas cert d
        if dataCh then
          go rem cert' (allBoxedTable cert') cert'.datas.toArray none none
        else
          let nextF := expandNeighbors callersOf calleesOf touched
          let nextC := match dirtyCheck? with
            | none => none
            | some sc => some (nextF.toList.foldl (init := sc) fun a (g, _) => Src.NatSet.insert a g)
          go rem cert' tbl datas (some nextF) nextC
      else
        -- If we checked a subset and found 0 flow violations, verify globally once before moving to check.
        let needFullFlow := dirtyFlow?.isSome
        let dFull := if needFullFlow then demoteAllPar P cert datas listC tbl chunks else {}
        if !dFull.isEmpty then
          let (cert', touched, dataCh) := applyFlowDemoteTracked fiMap listC tbl datas cert dFull
          if dataCh then
            go rem cert' (allBoxedTable cert') cert'.datas.toArray none none
          else
            let nextF := expandNeighbors callersOf calleesOf touched
            go rem cert' tbl datas (some nextF) none
        else if !flowsOkArr P cert then
          demoteAllPacked P cert
        else
          let w := match dirtyCheck? with
            | none => widenCellsAllPar P cert datas listC chunks
            | some s =>
              if s.size ≥ fList.length / 2 then widenCellsAllPar P cert datas listC chunks
              else widenCellsSubset P cert datas listC fiMap s
          if !w.isEmpty then
            let (cert', touched) := applyCheckWidenTracked fiMap cert w
            let nextN := expandNeighbors callersOf calleesOf touched
            go rem cert' tbl datas (some nextN) (some nextN)
          else
            let needFullCheck := dirtyCheck?.isSome
            let wFull := if needFullCheck then widenCellsAllPar P cert datas listC chunks else {}
            if !wFull.isEmpty then
              let (cert', touched) := applyCheckWidenTracked fiMap cert wFull
              let nextN := expandNeighbors callersOf calleesOf touched
              go rem cert' tbl datas (some nextN) (some nextN)
            else if !check P cert then
              demoteAllPacked P cert
            else cert
  go fuel cert (allBoxedTable cert) cert.datas.toArray none none

mutual
/-- Check whether every construction of `List` entry `d` (either `consC hd _` or `arrToList a`)
in `code` only supplies elements certified `≤ .natLt (2 ^ 63)`. -/
private def list63WritersCode (consK : Key.CtorKey) (d : Nat) (fs : FunShapes) : Code → Bool
  | .bind x (.ctor c (hd :: _)) k =>
    let ok := !(c.key == consK && fs.var x == .data d) || (argShape fs hd).le (.natLt (2 ^ 63))
    ok && list63WritersCode consK d fs k
  | .bind x (.prim (.arr .toList) (a :: _)) k =>
    let ok := !(fs.var x == .data d) ||
      match argShape fs a with
      | .arr e _ => e.le (.natLt (2 ^ 63))
      | _ => false
    ok && list63WritersCode consK d fs k
  | .bind _ _ k => list63WritersCode consK d fs k
  | .jp _ _ _ b k => list63WritersCode consK d fs b && list63WritersCode consK d fs k
  | .case _ alts def? =>
    list63WritersAlts consK d fs alts && list63WritersOpt consK d fs def?
  | .jmp .. | .ret _ | .tcall .. | .trap => true
private def list63WritersAlts (consK : Key.CtorKey) (d : Nat) (fs : FunShapes) :
    List Alt → Bool
  | [] => true
  | .mk _ b :: rest => list63WritersCode consK d fs b && list63WritersAlts consK d fs rest
private def list63WritersOpt (consK : Key.CtorKey) (d : Nat) (fs : FunShapes) :
    Option Code → Bool
  | none => true
  | some c => list63WritersCode consK d fs c
end

/-- Narrow any specialized `List` entry whose element shape was raised to `natLt (2^64)` (e.g.
`List.replicate n 0` from `Array.replicate n 0` meeting a limb array) down to `natLt (2^63)` when
every `consC`/`toList` writer into it is certified `≤ natLt (2^63)`, keeping it `.packed .w64`
while certifying every element is an immediate (never a cell). Re-checked via `check` and
`flowsOkArr`. -/
private def narrowPacked64Lists (P : Program) (cert : ShapeCert) : ShapeCert :=
  match Fir.listCtors P.ctors P.known with
  | none => cert
  | some (_, consC) =>
    let datas' := cert.datas.zipIdx.map fun (D, d) =>
      match listDataElem? P cert d with
      | some e =>
        if e == .natLt (2 ^ 64) &&
            P.funs.toList.all fun (f, fd) => list63WritersCode consC.key d (cert.fn f) fd.body then
          { D with ctors := D.ctors.map fun (k, fl) =>
              if k == consC.key then
                match fl with
                | [_, tl] => (k, [.natLt (2 ^ 63), tl])
                | _ => (k, fl)
              else (k, fl) }
        else D
      | none => D
    let cand := { cert with datas := datas' }
    if check P cand && flowsOkArr P cand then cand else cert

/-! ## Kernel-reducible export boundary traversal helpers -/

private def collectShapeDatasAux (datas : Array (DataDecl Key.CtorKey)) :
    Nat → Shape → Src.NatSet → Src.NatSet
  | 0, _, seen => seen
  | fuel + 1, .data d, seen =>
    if seen.contains d then seen
    else
      let seen1 := Src.NatSet.insert seen d
      match datas[d]? with
      | some D =>
        D.ctors.foldl (init := seen1) fun a (_, fl) =>
          fl.foldl (init := a) fun a' s => collectShapeDatasAux datas fuel s a'
      | none => seen1
  | fuel + 1, .arr e _, seen => collectShapeDatasAux datas fuel e seen
  | fuel + 1, .inter a b, seen =>
    collectShapeDatasAux datas fuel b (collectShapeDatasAux datas fuel a seen)
  | _ + 1, _, seen => seen

/-- Collect all `DataId`s transitively referenced from `σ` through `cert.datas`. -/
def collectShapeDatas (cert : ShapeCert) (fuel : Nat) (s : Shape) (acc : List Nat) : List Nat :=
  let init := acc.foldl (init := (.leaf : Src.NatSet)) fun m d => Src.NatSet.insert m d
  (collectShapeDatasAux cert.datas.toArray fuel s init).toList.map (·.1)

private def shapeHasAnyAux (datas : Array (DataDecl Key.CtorKey)) :
    Nat → Shape → Src.NatSet → Bool × Src.NatSet
  | 0, _, seen => (true, seen)
  | _ + 1, .any, seen => (true, seen)
  | fuel + 1, .arr e _, seen => shapeHasAnyAux datas fuel e seen
  | fuel + 1, .inter a b, seen =>
    let (h1, s1) := shapeHasAnyAux datas fuel a seen
    if h1 then (true, s1) else shapeHasAnyAux datas fuel b s1
  | fuel + 1, .data d, seen =>
    if seen.contains d then (false, seen)
    else
      let s0 := Src.NatSet.insert seen d
      match datas[d]? with
      | none => (true, s0)
      | some D =>
        D.ctors.foldl (init := (false, s0)) fun (h, s) (_, fl) =>
          if h then (true, s)
          else fl.foldl (init := (false, s)) fun (h', s') σ =>
            if h' then (true, s') else shapeHasAnyAux datas fuel σ s'
  | _ + 1, _, seen => (false, seen)

/-- Whether `σ` transitively contains `.any` (with visited `seen` guarding recursive `DataDecl`s). -/
def shapeHasAny (cert : ShapeCert) (fuel : Nat) (seen : List Nat) (s : Shape) : Bool :=
  let init := seen.foldl (init := (.leaf : Src.NatSet)) fun m d => Src.NatSet.insert m d
  (shapeHasAnyAux cert.datas.toArray fuel s init).1

/-- Fuel-bounded structurally recursive function reachability from `roots` via `calleesCodeSet`. -/
def reachFromFuns (P : Program) (fuel : Nat) (roots : List FunId) : List FunId :=
  let init := roots.foldl (init := (.leaf : Src.NatSet)) fun s f => Src.NatSet.insert s f
  (reachFromFunsAux P fuel roots init).toList.map (·.1)

mutual
/-- Whether `code` allocates constructor `k` into a variable whose shape is not `.data d`. -/
def codeCtorAllocsMismatch (k : Key.CtorKey) (d : Nat) (fs : FunShapes) : Code → Bool
  | .bind x (.ctor c _) rest =>
    (c.key == k && fs.var x != .data d) || codeCtorAllocsMismatch k d fs rest
  | .bind _ _ rest => codeCtorAllocsMismatch k d fs rest
  | .jp _ _ _ b rest =>
    codeCtorAllocsMismatch k d fs b || codeCtorAllocsMismatch k d fs rest
  | .case _ alts def? =>
    altsCtorAllocsMismatch k d fs alts || optCtorAllocsMismatch k d fs def?
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsCtorAllocsMismatch (k : Key.CtorKey) (d : Nat) (fs : FunShapes) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => codeCtorAllocsMismatch k d fs b || altsCtorAllocsMismatch k d fs rest

def optCtorAllocsMismatch (k : Key.CtorKey) (d : Nat) (fs : FunShapes) : Option Code → Bool
  | none => false
  | some c => codeCtorAllocsMismatch k d fs c
end

private def isArrProducerOp : Src.ArrOp → Bool
  | .size | .get | .toList | .ofLimbs => false
  | _ => true

mutual
/-- Whether `code` produces any boxed/unknown array (an array-producing op with all-boxed dst). -/
def codeHasBoxedArrAlloc (tbl : Array Bool) (fs : FunShapes) : Code → Bool
  | .bind x (.prim (.arr op) _) rest =>
    (isArrProducerOp op && shapeAllBoxed tbl (fs.var x)) || codeHasBoxedArrAlloc tbl fs rest
  | .bind _ _ rest => codeHasBoxedArrAlloc tbl fs rest
  | .jp _ _ _ b rest => codeHasBoxedArrAlloc tbl fs b || codeHasBoxedArrAlloc tbl fs rest
  | .case _ alts def? => altsHasBoxedArrAlloc tbl fs alts || optHasBoxedArrAlloc tbl fs def?
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsHasBoxedArrAlloc (tbl : Array Bool) (fs : FunShapes) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => codeHasBoxedArrAlloc tbl fs b || altsHasBoxedArrAlloc tbl fs rest

def optHasBoxedArrAlloc (tbl : Array Bool) (fs : FunShapes) : Option Code → Bool
  | none => false
  | some c => codeHasBoxedArrAlloc tbl fs c
end

mutual
private def paramProjKeysCode (P : Program)
    (step : FunId → Var → Code → Src.NatMap Src.NatSet × List Key.CtorKey →
      Src.NatMap Src.NatSet × List Key.CtorKey)
    (p : Var) : Code → Src.NatMap Src.NatSet × List Key.CtorKey →
      Src.NatMap Src.NatSet × List Key.CtorKey
  | .bind _ (.proj y ck _) k, (vis, acc) =>
    let acc' := if y == p && !acc.contains ck then ck :: acc else acc
    paramProjKeysCode P step p k (vis, acc')
  | .bind _ (.call g as) k, st =>
    let st' := as.zipIdx.foldl (init := st) fun (vis, a) (arg, i) =>
      if arg == .var p then
        match P.fun? g with
        | some fd =>
          match fd.params[i]? with
          | some (gp, _) =>
            let s := vis.getD g .leaf
            if s.contains gp then (vis, a)
            else step g gp fd.body (vis.insert g (Src.NatSet.insert s gp), a)
          | none => (vis, a)
        | none => (vis, a)
      else (vis, a)
    paramProjKeysCode P step p k st'
  | .bind _ _ k, st => paramProjKeysCode P step p k st
  | .jp _ _ _ b k, st => paramProjKeysCode P step p k (paramProjKeysCode P step p b st)
  | .case _ alts d, st => paramProjKeysOpt P step p d (paramProjKeysAlts P step p alts st)
  | .tcall g as, st =>
    as.zipIdx.foldl (init := st) fun (vis, a) (arg, i) =>
      if arg == .var p then
        match P.fun? g with
        | some fd =>
          match fd.params[i]? with
          | some (gp, _) =>
            let s := vis.getD g .leaf
            if s.contains gp then (vis, a)
            else step g gp fd.body (vis.insert g (Src.NatSet.insert s gp), a)
          | none => (vis, a)
        | none => (vis, a)
      else (vis, a)
  | .jmp .., st | .ret _, st | .trap, st => st
private def paramProjKeysAlts (P : Program)
    (step : FunId → Var → Code → Src.NatMap Src.NatSet × List Key.CtorKey →
      Src.NatMap Src.NatSet × List Key.CtorKey)
    (p : Var) : List Alt → Src.NatMap Src.NatSet × List Key.CtorKey →
      Src.NatMap Src.NatSet × List Key.CtorKey
  | [], st => st
  | .mk _ b :: rest, st => paramProjKeysAlts P step p rest (paramProjKeysCode P step p b st)
private def paramProjKeysOpt (P : Program)
    (step : FunId → Var → Code → Src.NatMap Src.NatSet × List Key.CtorKey →
      Src.NatMap Src.NatSet × List Key.CtorKey)
    (p : Var) : Option Code → Src.NatMap Src.NatSet × List Key.CtorKey →
      Src.NatMap Src.NatSet × List Key.CtorKey
  | none, st => st
  | some c, st => paramProjKeysCode P step p c st
end

private def exportParamProjKeysAux (P : Program) :
    Nat → FunId → Var → Code → Src.NatMap Src.NatSet × List Key.CtorKey →
      Src.NatMap Src.NatSet × List Key.CtorKey
  | 0, _, _, _, st => st
  | fuel + 1, _, p, code, st => paramProjKeysCode P (exportParamProjKeysAux P fuel) p code st

/-- Structurally recursive constructor-projection key collector for an export parameter. -/
def exportParamProjKeys (P : Program) (fuel : Nat) (p : Var) (code : Code)
    (acc : List Key.CtorKey) : List Key.CtorKey :=
  (exportParamProjKeysAux P fuel 0 p code (.leaf, acc)).2

mutual
private def paramArrUseCode (P : Program)
    (step : FunId → Var → Code → Src.NatMap Src.NatSet → Src.NatMap Src.NatSet × Bool)
    (p : Var) : Code → Src.NatMap Src.NatSet → Src.NatMap Src.NatSet × Bool
  | .bind _ (.prim (.arr op) as) k, vis =>
    let hit : Bool := match op, as with
      | .size, a :: _ | .get, a :: _ | .set, a :: _ | .push, a :: _
      | .pop, a :: _ | .extract, a :: _ | .toList, a :: _ | .ofLimbs, a :: _ => a == .var p
      | .append, [a, b] => a == .var p || b == .var p
      | .copySlice, [a, _, b, _, _] => a == .var p || b == .var p
      | _, _ => false
    if hit then (vis, true) else paramArrUseCode P step p k vis
  | .bind _ (.call g as) k, vis =>
    let (vis', hit) := as.zipIdx.foldl (init := (vis, false)) fun (v, h) (arg, i) =>
      if h then (v, true)
      else if arg == .var p then
        match P.fun? g with
        | some fd =>
          match fd.params[i]? with
          | some (gp, _) =>
            let s := v.getD g .leaf
            if s.contains gp then (v, false)
            else step g gp fd.body (v.insert g (Src.NatSet.insert s gp))
          | none => (v, false)
        | none => (v, false)
      else (v, false)
    if hit then (vis', true) else paramArrUseCode P step p k vis'
  | .bind _ _ k, vis => paramArrUseCode P step p k vis
  | .jp _ _ _ b k, vis =>
    let (vis1, h1) := paramArrUseCode P step p b vis
    if h1 then (vis1, true) else paramArrUseCode P step p k vis1
  | .case _ alts d, vis =>
    let (vis1, h1) := paramArrUseAlts P step p alts vis
    if h1 then (vis1, true) else paramArrUseOpt P step p d vis1
  | .tcall g as, vis =>
    as.zipIdx.foldl (init := (vis, false)) fun (v, h) (arg, i) =>
      if h then (v, true)
      else if arg == .var p then
        match P.fun? g with
        | some fd =>
          match fd.params[i]? with
          | some (gp, _) =>
            let s := v.getD g .leaf
            if s.contains gp then (v, false)
            else step g gp fd.body (v.insert g (Src.NatSet.insert s gp))
          | none => (v, false)
        | none => (v, false)
      else (v, false)
  | .jmp .., vis | .ret _, vis | .trap, vis => (vis, false)
private def paramArrUseAlts (P : Program)
    (step : FunId → Var → Code → Src.NatMap Src.NatSet → Src.NatMap Src.NatSet × Bool)
    (p : Var) : List Alt → Src.NatMap Src.NatSet → Src.NatMap Src.NatSet × Bool
  | [], vis => (vis, false)
  | .mk _ b :: rest, vis =>
    let (vis1, h1) := paramArrUseCode P step p b vis
    if h1 then (vis1, true) else paramArrUseAlts P step p rest vis1
private def paramArrUseOpt (P : Program)
    (step : FunId → Var → Code → Src.NatMap Src.NatSet → Src.NatMap Src.NatSet × Bool)
    (p : Var) : Option Code → Src.NatMap Src.NatSet → Src.NatMap Src.NatSet × Bool
  | none, vis => (vis, false)
  | some c, vis => paramArrUseCode P step p c vis
end

private def exportParamArrUseAux (P : Program) :
    Nat → FunId → Var → Code → Src.NatMap Src.NatSet → Src.NatMap Src.NatSet × Bool
  | 0, _, _, _, vis => (vis, false)
  | fuel + 1, _, p, code, vis => paramArrUseCode P (exportParamArrUseAux P fuel) p code vis

/-- Structurally recursive array-use detector for an export parameter. -/
def exportParamArrUse (P : Program) (fuel : Nat) (p : Var) (code : Code) : Bool :=
  (exportParamArrUseAux P fuel 0 p code .leaf).2

private def runCellsCore (P : Program) (rootParams : Src.NatMap (List Shape))
    (seedDynDatas : List DynData := []) (cfg : Config := {}) : ShapeCert × Bool :=
  let cellsCfg : Config :=
    { cfg with
      rootParams
      seedDynDatas
      rounds := max cfg.rounds 256
      maxDynDatas := max cfg.maxDynDatas 2048
      natPackTags := true }
  let funs := funInfos P
  -- Straight-line `arrPush` chains (e.g. unrolled byte-array builders across call boundaries)
  -- demote backward one binding per round of `settleFlowsCells`; early-exit on convergence keeps
  -- shorter programs at the same round count while accommodating deeper chains.
  let settleFuel : Nat := 1024
  let cert0 := settleFlowsCells P funs settleFuel (inferPreSettle P cellsCfg)
  let (cert, ok) :=
    if check P cert0 && flowsOkArr P cert0 then (cert0, true)
    else
      let cert2 := settleFlowsCells P funs settleFuel (demoteAllPacked P cert0)
      if check P cert2 && flowsOkArr P cert2 then (cert2, true) else (trivial P, false)
  let cert := if ok then narrowPacked64Lists P cert else cert
  let xs := P.funs.toList.foldl (init := []) fun acc (f, fd) =>
    acc ++ cellArraysCode P cert f fd.body
  if !ok || xs.isEmpty then (cert, ok)
  else
    let cert2 := settleFlowsCells P funs settleFuel (applyFlowDemote P funs cert { vars := xs })
    if check P cert2 && flowsOkArr P cert2 then (cert2, true) else (cert, ok)

/-- Detect cross-export packed representation conflicts in `cert` and return a `FlowDemote` that
boxes conflicting `DataId`s and top-level export arrays so all exports agree on one global layout. -/
private def exportConflictDemote (P : Program) (cert : ShapeCert) : FlowDemote :=
  let tbl := allBoxedTable cert
  let fuel := cert.datas.length + 1
  let expDatas : List Nat := P.exports.foldl (init := []) fun acc f =>
    let acc1 := collectShapeDatas cert fuel (cert.fn f).ret acc
    match P.fun? f with
    | none => acc1
    | some fd =>
      fd.params.foldl (init := acc1) fun a (p, _) =>
        collectShapeDatas cert fuel ((cert.fn f).var p) a
  let packedDatas := expDatas.filter fun d => !(tbl.getD d false)
  let anyRetRoots : List FunId := P.exports.filter fun f =>
    shapeHasAny cert fuel [] (cert.fn f).ret
  let anyRetReach : List FunId :=
    if anyRetRoots.isEmpty then [] else reachFromFuns P (P.size + 1) anyRetRoots
  let expParamKeys : List (FunId × Var × List Key.CtorKey) :=
    P.exports.foldl (init := []) fun acc g =>
      match P.fun? g with
      | none => acc
      | some gd =>
        gd.params.foldl (init := acc) fun a (p, _) =>
          (g, p, exportParamProjKeys P 6 p gd.body []) :: a
  let conflictDatas : List Nat := packedDatas.filter fun d =>
    match cert.data? d with
    | none => true
    | some D =>
      D.ctors.any fun (k, _) =>
        expDatas.any (fun d' =>
          d' != d && match cert.data? d' with
          | some D' => D'.ctors.any (·.1 == k)
          | none => false) ||
        anyRetReach.any (fun g =>
          match P.fun? g with
          | some gd => codeCtorAllocsMismatch k d (cert.fn g) gd.body
          | none => false) ||
        expParamKeys.any (fun (g, p, ks) =>
          (cert.fn g).var p != .data d && ks.contains k)
  let expRetArrs : List (FunId × Shape) := P.exports.filterMap fun f =>
    match (cert.fn f).ret with
    | .arr e _ => some (f, e)
    | _ => none
  let expParamArrs : List (FunId × Var × Shape) := P.exports.foldl (init := []) fun acc g =>
    match P.fun? g with
    | none => acc
    | some gd =>
      gd.params.foldl (init := acc) fun a (p, _) =>
        match (cert.fn g).var p with
        | .arr e _ => (g, p, e) :: a
        | _ => a
  let hasAnyArrParam : Bool := P.exports.any fun g =>
    match P.fun? g with
    | none => false
    | some gd =>
      gd.params.any fun (p, _) =>
        (cert.fn g).var p == .any && exportParamArrUse P 6 p gd.body
  let hasArrConsumer : Bool := hasAnyArrParam || !expParamArrs.isEmpty
  let arrConflict : Bool :=
    if !hasArrConsumer then false
    else
      let allElems := expRetArrs.map (·.2) ++ expParamArrs.map (·.2.2)
      let anyPacked := allElems.any fun e => e.elemKind != .boxed
      if !anyPacked then false
      else
        let kindsMismatch := match allElems with
          | [] => false
          | e0 :: rest => rest.any fun e =>
              e.elemKind != e0.elemKind || !flowOkRep tbl e e0 || !flowOkRep tbl e0 e
        let paramMismatch := expRetArrs.any fun (_, er) =>
          expParamArrs.any fun (_, _, ep) => !(er.le ep && flowOkRep tbl er ep)
        let anyRetBoxedArr := P.exports.any fun f =>
          (cert.fn f).ret == .any &&
            (reachFromFuns P (P.size + 1) [f]).any fun g =>
              match P.fun? g with
              | some gd => codeHasBoxedArrAlloc tbl (cert.fn g) gd.body
              | none => false
        hasAnyArrParam || kindsMismatch || paramMismatch || anyRetBoxedArr
  let conflictRets : List FunId :=
    if arrConflict then expRetArrs.filterMap fun (f, e) =>
      if e.elemKind != .boxed then some f else none
    else []
  let conflictVars : List (FunId × Var) :=
    if arrConflict then expParamArrs.filterMap fun (g, p, e) =>
      if e.elemKind != .boxed then some (g, p) else none
    else []
  { datas := conflictDatas, rets := conflictRets, vars := conflictVars }

private def settleExportConflicts (P : Program) (funs : List FunInfo) :
    Nat → ShapeCert → ShapeCert
  | 0, cert => cert
  | fuel + 1, cert =>
    let d := exportConflictDemote P cert
    if d.isEmpty then cert
    else
      let cert2 := settleFlowsCells P funs 1024 (applyFlowDemote P funs cert d)
      if check P cert2 && flowsOkArr P cert2 then
        settleExportConflicts P funs fuel cert2
      else cert

/-- `run` for the cells layout with explicit per-export parameter seeds and optional pre-seeded
`DynData` entries (`runCells` is the `.leaf`/`[]` case). Enforces global representation
agreement across all exports by demoting any remaining cross-export packed conflicts to `.boxed`. -/
def runCellsWith (P : Program) (rootParams : Src.NatMap (List Shape))
    (seedDynDatas : List DynData := []) (cfg : Config := {}) : ShapeCert × Bool :=
  let (cert, ok) := runCellsCore P rootParams seedDynDatas cfg
  if !ok then (cert, false)
  else (settleExportConflicts P (funInfos P) 4 cert, true)

/-- `run` for the cells layout: the arrays `cellArraysCode` finds are made boxed, with every
array they flow into or from (`settleFlowsCells`), when the certificate passes `check` and
`flowsOkArr` afterwards; otherwise the settled certificate. -/
def runCells (P : Program) (cfg : Config := {}) : ShapeCert × Bool :=
  runCellsCore P .leaf [] cfg

/-! ## Cross-export packed parameter inference (untrusted) -/

/-- Canonical upper bound of a packed element shape matching its `ElemKind` (and preserving
`≤ 2^63` immediate bounds for `.w64` when already certified `< 2^63`). -/
private def canonicalPackedElem (e : Shape) : Shape :=
  match e.elemKind with
  | .packed .w8 => .natLt (2 ^ 8)
  | .packed .w16 => .natLt (2 ^ 16)
  | .packed .w32 => .natLt (2 ^ 32)
  | .packed .w64 => if e.le (.natLt (2 ^ 63)) then .natLt (2 ^ 63) else .natLt (2 ^ 64)
  | .boxed => .any

private structure ExportScanAcc where
  ctorObs : List (Key.CtorKey × List Shape) := []
  seenObsDatas : Src.NatSet := .leaf
  boxedCtors : List Key.CtorKey := []
  retArrElems : List Shape := []
  boxedRetArr : Bool := false

private def addBoxedCtor (acc : ExportScanAcc) (k : Key.CtorKey) : ExportScanAcc :=
  if acc.boxedCtors.contains k then acc else { acc with boxedCtors := k :: acc.boxedCtors }

private def addCtorObs (acc : ExportScanAcc) (d : Nat) (k : Key.CtorKey) (fl : List Shape) :
    ExportScanAcc :=
  if acc.seenObsDatas.contains d then acc
  else { acc with
    ctorObs := (k, fl) :: acc.ctorObs
    seenObsDatas := Src.NatSet.insert acc.seenObsDatas d }

private def scanExportShape (datas1 : Array (DataDecl Key.CtorKey)) (tbl1 : Array Bool)
    (consumesCtor : Key.CtorKey → Bool) :
    Nat → Shape → ExportScanAcc × Src.NatSet → ExportScanAcc × Src.NatSet
  | 0, _, st => st
  | fuel + 1, .data d, (acc, seen) =>
    if seen.contains d then (acc, seen)
    else
      let seen1 := Src.NatSet.insert seen d
      match datas1[d]? with
      | none => (acc, seen1)
      | some D =>
        match D.ctors with
        | [(k, fl)] =>
          if tbl1.getD d true then
            (if consumesCtor k then acc else addBoxedCtor acc k, seen1)
          else
            let acc1 := addCtorObs acc d k fl
            fl.foldl (init := (acc1, seen1)) fun st s =>
              scanExportShape datas1 tbl1 consumesCtor fuel s st
        | ctors =>
          ctors.foldl (init := (acc, seen1)) fun (a, sn) (k, fl) =>
            let a1 := if consumesCtor k then a else addBoxedCtor a k
            fl.foldl (init := (a1, sn)) fun st s =>
              scanExportShape datas1 tbl1 consumesCtor fuel s st
  | fuel + 1, .arr e _, st =>
    scanExportShape datas1 tbl1 consumesCtor fuel e st
  | fuel + 1, .inter a b, st =>
    scanExportShape datas1 tbl1 consumesCtor fuel b
      (scanExportShape datas1 tbl1 consumesCtor fuel a st)
  | _ + 1, _, st => st

mutual
private def scanCtorAllocsCode (datas1 : Array (DataDecl Key.CtorKey)) (tbl1 : Array Bool)
    (consumesCtor : Key.CtorKey → Bool) (fs : FunShapes) :
    Code → ExportScanAcc → ExportScanAcc
  | .bind x (.ctor c _) rest, acc =>
    let acc1 :=
      if consumesCtor c.key then acc
      else match fs.var x with
      | .data d =>
        if tbl1.getD d true then addBoxedCtor acc c.key
        else match datas1[d]? with
        | some D => match D.ctors with
          | [(k, fl)] =>
            if k == c.key then addCtorObs acc d k fl
            else addBoxedCtor acc c.key
          | _ => addBoxedCtor acc c.key
        | none => addBoxedCtor acc c.key
      | _ => addBoxedCtor acc c.key
    scanCtorAllocsCode datas1 tbl1 consumesCtor fs rest acc1
  | .bind _ _ rest, acc => scanCtorAllocsCode datas1 tbl1 consumesCtor fs rest acc
  | .jp _ _ _ b rest, acc =>
    scanCtorAllocsCode datas1 tbl1 consumesCtor fs rest
      (scanCtorAllocsCode datas1 tbl1 consumesCtor fs b acc)
  | .case _ alts def?, acc =>
    scanCtorAllocsOpt datas1 tbl1 consumesCtor fs def?
      (scanCtorAllocsAlts datas1 tbl1 consumesCtor fs alts acc)
  | .jmp .., acc | .ret _, acc | .tcall .., acc | .trap, acc => acc

private def scanCtorAllocsAlts (datas1 : Array (DataDecl Key.CtorKey)) (tbl1 : Array Bool)
    (consumesCtor : Key.CtorKey → Bool) (fs : FunShapes) :
    List Alt → ExportScanAcc → ExportScanAcc
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    scanCtorAllocsAlts datas1 tbl1 consumesCtor fs rest
      (scanCtorAllocsCode datas1 tbl1 consumesCtor fs b acc)

private def scanCtorAllocsOpt (datas1 : Array (DataDecl Key.CtorKey)) (tbl1 : Array Bool)
    (consumesCtor : Key.CtorKey → Bool) (fs : FunShapes) :
    Option Code → ExportScanAcc → ExportScanAcc
  | none, acc => acc
  | some c, acc => scanCtorAllocsCode datas1 tbl1 consumesCtor fs c acc
end

private def singleCtorKeyOf (cert1 : ShapeCert) (d : Nat) : Option Key.CtorKey :=
  match cert1.data? d with
  | some D => match D.ctors with | [(k, _)] => some k | _ => none
  | none => none

private def joinFieldShapes (cert1 : ShapeCert) (db : Nat) (s1 s2 : Shape) : Shape :=
  match s1, s2 with
  | .arr e1 _, .arr e2 _ =>
    let ej := join true e1 e2
    if ej.elemKind != .boxed then .arr (canonicalPackedElem ej) none else .arr .any none
  | .data d1, .data d2 =>
    if d1 == d2 then .data d1
    else if d1 < db || d2 < db then .any
    else match singleCtorKeyOf cert1 d1, singleCtorKeyOf cert1 d2 with
    | some k1, some k2 => if k1 == k2 then .data d1 else .any
    | _, _ => .any
  | _, _ => join true s1 s2

private def normalizeFieldShape : Shape → Shape
  | .arr e _ =>
    if e.elemKind != .boxed then .arr (canonicalPackedElem e) none else .arr .any none
  | s => s

private def shapeHasPackedSeed (packedIds : List Nat) : Shape → Bool
  | .arr e _ => e.elemKind != .boxed || shapeHasPackedSeed packedIds e
  | .data d => packedIds.contains d
  | .inter a b => shapeHasPackedSeed packedIds a || shapeHasPackedSeed packedIds b
  | _ => false

/-- Build a single unified `DynData` entry for constructor `k` from ALL observations in `ctorObs`,
widening packed array fields across producers and rejecting any constructor in `boxedCtors`. -/
private def buildUnifiedCtor (cert1 : ShapeCert) (db : Nat)
    (ctorObs : List (Key.CtorKey × List Shape)) (boxedCtors : List Key.CtorKey) :
    Nat → Key.CtorKey → List (Key.CtorKey × Nat) → List DynData →
    Option (Nat × List (Key.CtorKey × Nat) × List DynData)
  | 0, _, _, _ => none
  | fuel + 1, k, built, dyns =>
    if boxedCtors.contains k then none
    else match built.find? (·.1 == k) with
    | some (_, id) => some (id, built, dyns)
    | none =>
      let obs := ctorObs.filterMap fun (k', fl) => if k' == k then some fl else none
      match obs with
      | [] => none
      | fl0 :: rest =>
        if rest.any (·.length != fl0.length) then none
        else
          let joined : List Shape := rest.foldl (init := fl0.map normalizeFieldShape) fun acc fl =>
            (acc.zip fl).map fun (a, b) => joinFieldShapes cert1 db a b
          let resolveField : List Shape × List (Key.CtorKey × Nat) × List DynData → Shape →
              Option (List Shape × List (Key.CtorKey × Nat) × List DynData) :=
            fun (acc, b, d) s =>
              match s with
              | .data sub =>
                if sub < db then some (.data sub :: acc, b, d)
                else match singleCtorKeyOf cert1 sub with
                | some kSub =>
                  if kSub == k then none
                  else match buildUnifiedCtor cert1 db ctorObs boxedCtors fuel kSub b d with
                  | some (sub', b', d') => some (.data sub' :: acc, b', d')
                  | none => none
                | none => none
              | .arr (.data sub) len =>
                if sub < db then some (.arr (.data sub) len :: acc, b, d)
                else match singleCtorKeyOf cert1 sub with
                | some kSub =>
                  if kSub == k then none
                  else match buildUnifiedCtor cert1 db ctorObs boxedCtors fuel kSub b d with
                  | some (sub', b', d') => some (.arr (.data sub') len :: acc, b', d')
                  | none => none
                | none => none
              | .arr e _ =>
                if shapeHasPackedSeed [] (.arr e none) then
                  some (.arr (canonicalPackedElem e) none :: acc, b, d)
                else some (.arr .any none :: acc, b, d)
              | _ => some (s :: acc, b, d)
          match joined.foldlM resolveField ([], built, dyns) with
          | none => none
          | some (flRev, built', dyns') =>
            let fl' := flRev.reverse
            let packedIds := built'.map (·.2)
            if !(fl'.any (shapeHasPackedSeed packedIds)) then none
            else
              let newId := db + dyns'.length
              let sig := fl'.map fun s => fieldSigOf true (some s)
              let dd : DynData := { key := k, sig, fields := fl'.map some }
              some (newId, built' ++ [(k, newId)], dyns' ++ [dd])

/-- Like `inferPackedExportParams`, also returning the verified `(cert, ok)` matching the returned
`(rootParams, seedDyns)` so callers (e.g. `Box.runWithLayout`) can skip recomputing Round 1's
`runCellsWith` on the unchanged program. -/
def inferPackedExportParamsWithCert (P : Program) (cfg : Config := {}) :
    Src.NatMap (List Shape) × List DynData × Option (ShapeCert × Bool) :=
  let cellsCfg : Config :=
    { cfg with
      rounds := max cfg.rounds 256
      maxDynDatas := max cfg.maxDynDatas 2048
      natPackTags := true }
  let t := tables P cellsCfg
  let db := dynBase t
  let (cert1, ok1) := runCells P cfg
  if !ok1 then (.leaf, [], some (cert1, ok1))
  else
    let tbl1 := allBoxedTable cert1
    let datas1 := cert1.datas.toArray
    let fuel := cert1.datas.length + 1
    let expParamProjMap : Src.NatMap (List (List Key.CtorKey)) :=
      P.exports.foldl (init := .leaf) fun m f =>
        match P.fun? f with
        | none => m
        | some fd => m.insert f (fd.params.map fun (p, _) => exportParamProjKeys P 6 p fd.body [])
    let expParamArrMap : Src.NatMap (List Bool) :=
      P.exports.foldl (init := .leaf) fun m f =>
        match P.fun? f with
        | none => m
        | some fd => m.insert f (fd.params.map fun (p, _) => exportParamArrUse P 6 p fd.body)
    let exportConsumesCtor (f : FunId) (k : Key.CtorKey) : Bool :=
      (expParamProjMap.getD f []).any (·.contains k)
    let exportConsumesArr (f : FunId) : Bool :=
      (expParamArrMap.getD f []).any id
    let scan := P.exports.foldl (init := ({} : ExportScanAcc)) fun acc f =>
      let ret := (cert1.fn f).ret
      let acc1 := match ret with
        | .arr e _ =>
          if e.elemKind == .boxed then
            if exportConsumesArr f then acc else { acc with boxedRetArr := true }
          else { acc with retArrElems := e :: acc.retArrElems }
        | _ => acc
      let acc2 := (scanExportShape datas1 tbl1 (exportConsumesCtor f) fuel ret (acc1, .leaf)).1
      if (shapeHasAnyAux datas1 fuel ret .leaf).1 then
        let reach := reachFromFuns P (P.size + 1) [f]
        reach.foldl (init := acc2) fun a g =>
          match P.fun? g with
          | none => a
          | some gd =>
            let a1 := scanCtorAllocsCode datas1 tbl1 (exportConsumesCtor f) (cert1.fn g) gd.body a
            if ret == .any && !exportConsumesArr f &&
                codeHasBoxedArrAlloc tbl1 (cert1.fn g) gd.body then
              { a1 with boxedRetArr := true }
            else a1
      else acc2
    let uniqKeys := scan.ctorObs.foldl (init := ([] : List Key.CtorKey)) fun ks (k, _) =>
      if ks.contains k then ks else ks ++ [k]
    let (builtCtors, seedDyns) := uniqKeys.foldl
      (init := (([] : List (Key.CtorKey × Nat)), ([] : List DynData)))
      fun (built, dyns) k =>
        match buildUnifiedCtor cert1 db scan.ctorObs scan.boxedCtors 8 k built dyns with
        | some (_, built', dyns') => (built', dyns')
        | none => (built, dyns)
    let ctorShapes : List (Key.CtorKey × Shape) := builtCtors.map fun (k, id) => (k, .data id)
    let retArrShape? : Option Shape :=
      if scan.boxedRetArr || scan.retArrElems.isEmpty then none
      else
        let ej := scan.retArrElems.foldl (join true) emptyElem
        if ej.elemKind != .boxed && scan.retArrElems.all (·.elemKind == ej.elemKind) then
          some (.arr (canonicalPackedElem ej) none)
        else none
    if retArrShape?.isNone && ctorShapes.isEmpty then
      (.leaf, [], some (settleExportConflicts P (funInfos P) 4 cert1, true))
    else
      let rootParams := P.exports.foldl (init := (.leaf : Src.NatMap (List Shape))) fun m g =>
        match P.fun? g with
        | none => m
        | some fd =>
          let projList := expParamProjMap.getD g []
          let arrList := expParamArrMap.getD g []
          let ps := (List.range fd.params.length).map fun idx =>
            let ks := projList.getD idx []
            match ks.findSome? fun k => (ctorShapes.find? (·.1 == k)).map (·.2) with
            | some σ => σ
            | none =>
              if arrList.getD idx false then
                retArrShape?.getD .any
              else .any
          if ps.any (· != .any) then m.insert g ps else m
      if rootParams.toList.isEmpty then
        (.leaf, [], some (settleExportConflicts P (funInfos P) 4 cert1, true))
      else
        -- Verify Pass 2 preserves every seeded parameter shape after conflict settlement.
        let (cert2, ok2) := runCellsWith P rootParams seedDyns cfg
        let paramsPreserved := ok2 && rootParams.toList.all fun (g, ps) =>
          match P.fun? g with
          | none => true
          | some fd =>
            (fd.params.zipIdx).all fun (p, idx) =>
              (cert2.fn g).var p.1 == ps.getD idx .any
        if paramsPreserved then (rootParams, seedDyns, some (cert2, ok2))
        else (.leaf, [], some (settleExportConflicts P (funInfos P) 4 cert1, true))

/-- Two-pass untrusted inference of packed array/struct parameter shapes across multi-root exports
(e.g. `envBuild → Table32 → envProbe`): runs `runCells`, collects constraints across ALL exports
(never first-export-wins: poisons any constructor with a boxed/multi-ctor/`.any` producer and
widens multi-width packed producers into one unified `DynData` entry), seeds matching consumer
export parameters, and verifies Pass 2 preserves every seeded parameter shape. -/
def inferPackedExportParams (P : Program) (cfg : Config := {}) :
    Src.NatMap (List Shape) × List DynData :=
  let (rps, dyns, _) := inferPackedExportParamsWithCert P cfg
  (rps, dyns)

/-- Opt-in profiled variant of `inferPackedExportParamsWithCert` (used only when `IXCC_PHASE_LOG=1`). -/
def inferPackedExportParamsProfiledWithCert (P : Program) (cfg : Config := {}) :
    IO (Src.NatMap (List Shape) × List DynData × Option (ShapeCert × Bool)) := do
  let log := fun (nm : String) (t0 : Nat) => do
    let t1 ← IO.monoMsNow
    IO.eprintln s!"[ixcc-phase] shape.{nm}: {t1 - t0} ms"
    pure t1
  let t0 ← IO.monoMsNow
  let cellsCfg : Config :=
    { cfg with
      rounds := max cfg.rounds 256
      maxDynDatas := max cfg.maxDynDatas 2048
      natPackTags := true }
  let t := tables P cellsCfg
  let funs := funInfos P
  let db := dynBase t
  let liveMap :=
    if P.exports.isEmpty then
      funs.foldl (init := (.leaf : Src.NatMap Bool)) fun m fi => m.insert fi.f true
    else reachableFuns P funs
  let liveFuns := funs.filter fun fi => liveMap.getD fi.f false
  let deadFuns := funs.filter fun fi => !(liveMap.getD fi.f false)
  let t1 ← log s!"tables+live(live={liveFuns.length},dead={deadFuns.length},datas={t.datas.length})" t0
  let st := loop P t cellsCfg liveFuns cellsCfg.rounds 0 (initial P cellsCfg t funs)
  let t2 ← log s!"loop1(dyns={st.dynDatas.size})" t1
  let st1 := backpropLoop t liveFuns 16 st
  let stClean := resetTransientDyn P cellsCfg t funs st1
  let t3 ← log "bp1+reset" t2
  let st2 := loop P t cellsCfg liveFuns cellsCfg.rounds 0 stClean
  let t4 ← log s!"loop2(dyns={st2.dynDatas.size})" t3
  let st3 := backpropLoop t liveFuns 16 st2
  let st3u := unifyArrKinds P t cellsCfg liveFuns 4 st3
  let t5 ← log s!"bp2+unify(dyns={st3u.dynDatas.size})" t4
  let st4 := inferDeadFuns P t cellsCfg liveMap deadFuns st3u
  let pre := certOf t funs st4
  let t6 ← log s!"dead+certOf(datas={pre.datas.length})" t5
  let settleFuel : Nat := 1024
  let cert0 := settleFlowsCells P funs settleFuel pre
  let t7 ← log "settle1" t6
  let (cert, ok) :=
    if check P cert0 && flowsOkArr P cert0 then (cert0, true)
    else
      let cert2 := settleFlowsCells P funs settleFuel (demoteAllPacked P cert0)
      if check P cert2 && flowsOkArr P cert2 then (cert2, true) else (trivial P, false)
  let cert := if ok then narrowPacked64Lists P cert else cert
  let xs := P.funs.toList.foldl (init := []) fun acc (f, fd) =>
    acc ++ cellArraysCode P cert f fd.body
  let (cert1, ok1) :=
    if !ok || xs.isEmpty then (cert, ok)
    else
      let cert2 := settleFlowsCells P funs settleFuel (applyFlowDemote P funs cert { vars := xs })
      if check P cert2 && flowsOkArr P cert2 then (cert2, true) else (cert, ok)
  let t8 ← log s!"cells1(ok={ok1},xs={xs.length})" t7
  if !ok1 then return (.leaf, [], some (cert1, ok1))
  let tbl1 := allBoxedTable cert1
  let datas1 := cert1.datas.toArray
  let fuel := cert1.datas.length + 1
  let expParamProjMap : Src.NatMap (List (List Key.CtorKey)) :=
    P.exports.foldl (init := .leaf) fun m f =>
      match P.fun? f with
      | none => m
      | some fd => m.insert f (fd.params.map fun (p, _) => exportParamProjKeys P 6 p fd.body [])
  let expParamArrMap : Src.NatMap (List Bool) :=
    P.exports.foldl (init := .leaf) fun m f =>
      match P.fun? f with
      | none => m
      | some fd => m.insert f (fd.params.map fun (p, _) => exportParamArrUse P 6 p fd.body)
  let exportConsumesCtor (f : FunId) (k : Key.CtorKey) : Bool :=
    (expParamProjMap.getD f []).any (·.contains k)
  let exportConsumesArr (f : FunId) : Bool :=
    (expParamArrMap.getD f []).any id
  let scan := P.exports.foldl (init := ({} : ExportScanAcc)) fun acc f =>
    let ret := (cert1.fn f).ret
    let acc1 := match ret with
      | .arr e _ =>
        if e.elemKind == .boxed then
          if exportConsumesArr f then acc else { acc with boxedRetArr := true }
        else { acc with retArrElems := e :: acc.retArrElems }
      | _ => acc
    let acc2 := (scanExportShape datas1 tbl1 (exportConsumesCtor f) fuel ret (acc1, .leaf)).1
    if (shapeHasAnyAux datas1 fuel ret .leaf).1 then
      let reach := reachFromFuns P (P.size + 1) [f]
      reach.foldl (init := acc2) fun a g =>
        match P.fun? g with
        | none => a
        | some gd =>
          let a1 := scanCtorAllocsCode datas1 tbl1 (exportConsumesCtor f) (cert1.fn g) gd.body a
          if ret == .any && !exportConsumesArr f &&
              codeHasBoxedArrAlloc tbl1 (cert1.fn g) gd.body then
            { a1 with boxedRetArr := true }
          else a1
    else acc2
  let uniqKeys := scan.ctorObs.foldl (init := ([] : List Key.CtorKey)) fun ks (k, _) =>
    if ks.contains k then ks else ks ++ [k]
  let (builtCtors, seedDyns) := uniqKeys.foldl
    (init := (([] : List (Key.CtorKey × Nat)), ([] : List DynData)))
    fun (built, dyns) k =>
      match buildUnifiedCtor cert1 db scan.ctorObs scan.boxedCtors 8 k built dyns with
      | some (_, built', dyns') => (built', dyns')
      | none => (built, dyns)
  let ctorShapes : List (Key.CtorKey × Shape) := builtCtors.map fun (k, id) => (k, .data id)
  let retArrShape? : Option Shape :=
    if scan.boxedRetArr || scan.retArrElems.isEmpty then none
    else
      let ej := scan.retArrElems.foldl (join true) emptyElem
      if ej.elemKind != .boxed && scan.retArrElems.all (·.elemKind == ej.elemKind) then
        some (.arr (canonicalPackedElem ej) none)
      else none
  let t9 ← log s!"scan+build(obs={scan.ctorObs.length},seeds={seedDyns.length})" t8
  if retArrShape?.isNone && ctorShapes.isEmpty then
    return (.leaf, [], some (settleExportConflicts P funs 4 cert1, true))
  let rootParams := P.exports.foldl (init := (.leaf : Src.NatMap (List Shape))) fun m g =>
    match P.fun? g with
    | none => m
    | some fd =>
      let projList := expParamProjMap.getD g []
      let arrList := expParamArrMap.getD g []
      let ps := (List.range fd.params.length).map fun idx =>
        let ks := projList.getD idx []
        match ks.findSome? fun k => (ctorShapes.find? (·.1 == k)).map (·.2) with
        | some σ => σ
        | none =>
          if arrList.getD idx false then
            retArrShape?.getD .any
          else .any
      if ps.any (· != .any) then m.insert g ps else m
  if rootParams.toList.isEmpty then
    return (.leaf, [], some (settleExportConflicts P funs 4 cert1, true))
  let (cert2, ok2) := runCellsWith P rootParams seedDyns cfg
  let _ ← log s!"runCells2(ok={ok2})" t9
  let paramsPreserved := ok2 && rootParams.toList.all fun (g, ps) =>
    match P.fun? g with
    | none => true
    | some fd =>
      (fd.params.zipIdx).all fun (p, idx) =>
        (cert2.fn g).var p.1 == ps.getD idx .any
  return if paramsPreserved then (rootParams, seedDyns, some (cert2, ok2))
    else (.leaf, [], some (settleExportConflicts P funs 4 cert1, true))

/-! ## Reading a refusal -/

def renderArg : Arg → String
  | .var x => s!"v{x}"
  | .lit (.nat n) => s!"{n}"
  | .lit (.str _) => "<str>"
  | .erased => "□"

def renderRhs (fs : FunShapes) : Rhs → String
  | .arg a => s!"{renderArg a} : {render (argShape fs a)}"
  | .ctor c as => s!"ctor#{c.tag}/{as.length} {as.map fun a => render (argShape fs a)}"
  | .proj y _ i => s!"proj v{y}.{i} of {render (fs.var y)}"
  | .prim op as => s!"{op.name} {as.map fun a => render (argShape fs a)}"
  | .call g as => s!"call f{g} {as.map fun a => render (argShape fs a)}"

mutual

/-- The first node of a body the checker refuses, described for reading. -/
def whyCode (P : Program) (cert : ShapeCert) (fs : FunShapes) : Code → Option String
  | .bind x r k =>
    if rhsOk P cert fs r (fs.var x) then whyCode P cert fs k
    else some s!"bind v{x} : {render (fs.var x)} := {renderRhs fs r}"
  | .jp j ps _ body k =>
    if paramsOk fs ps (fs.join j) then
      match whyCode P cert fs body with
      | some s => some s
      | none => whyCode P cert fs k
    else some s!"join point j{j}: parameters {ps.map fun p => render (fs.var p)} declared \
      {(fs.join j).map render}"
  | .jmp j as =>
    if argsOk fs as (fs.join j) then none
    else some s!"jump j{j} {as.map fun a => render (argShape fs a)} to {(fs.join j).map render}"
  | .case _ alts d =>
    match whyAlts P cert fs alts with
    | some s => some s
    | none => whyOpt P cert fs d
  | .ret a =>
    if argOk fs a fs.ret then none
    else some s!"ret {renderArg a} : {render (argShape fs a)} at result {render fs.ret}"
  | .tcall g as =>
    if argsOk fs as (cert.fn g).params && (cert.fn g).ret.le fs.ret then none
    else some s!"tail call f{g} {as.map fun a => render (argShape fs a)} to \
      {(cert.fn g).params.map render} -> {render (cert.fn g).ret} at result {render fs.ret}"
  | .trap => none

def whyAlts (P : Program) (cert : ShapeCert) (fs : FunShapes) : List Alt → Option String
  | [] => none
  | .mk _ b :: rest =>
    match whyCode P cert fs b with
    | some s => some s
    | none => whyAlts P cert fs rest

def whyOpt (P : Program) (cert : ShapeCert) (fs : FunShapes) : Option Code → Option String
  | none => none
  | some c => whyCode P cert fs c

end

/-- Why the checker refuses function `f`, if it does. -/
def whyFun (P : Program) (cert : ShapeCert) (f : FunId) (fd : Fir.Fun) : Option String :=
  let fs := cert.fn f
  if !paramsOk fs (fd.params.map (·.1)) fs.params then
    some s!"f{f}: parameters {(fd.params.map (·.1)).map fun x => render (fs.var x)} declared \
      {fs.params.map render}"
  else (whyCode P cert fs fd.body).map fun s => s!"f{f}: {s}"

mutual

/-- The functions a body calls. -/
def callsOf : Code → List FunId → List FunId
  | .bind _ r k, acc =>
    callsOf k (match r with
      | .call g _ => g :: acc
      | _ => acc)
  | .jp _ _ _ b k, acc => callsOf k (callsOf b acc)
  | .case _ alts d, acc => callsOfOpt d (callsOfAlts alts acc)
  | .tcall g _, acc => g :: acc
  | .jmp .., acc | .ret _, acc | .trap, acc => acc

def callsOfAlts : List Alt → List FunId → List FunId
  | [], acc => acc
  | .mk _ b :: rest, acc => callsOfAlts rest (callsOf b acc)

def callsOfOpt : Option Code → List FunId → List FunId
  | none, acc => acc
  | some c, acc => callsOf c acc

end

/-- The functions reachable from `root` by calls (the fuel bounds the number of steps). -/
def reachable (P : Program) (root : FunId) : List FunId :=
  go (P.funs.toList.length + 1) [root] .leaf []
where
  go : Nat → List FunId → Src.NatSet → List FunId → List FunId
    | 0, _, _, acc => acc.reverse
    | _ + 1, [], _, acc => acc.reverse
    | fuel + 1, f :: todo, seen, acc =>
      if seen.contains f then go fuel todo seen acc
      else
        match P.fun? f with
        | some fd => go fuel (callsOf fd.body [] ++ todo) (seen.insert f) (f :: acc)
        | none => go fuel todo (seen.insert f) acc

/-- The first function reachable from `root` that the checker refuses, with the reason. -/
def whyRoot (P : Program) (cert : ShapeCert) (root : FunId) : Option String :=
  (reachable P root).findSome? fun f => (P.fun? f).bind fun fd => whyFun P cert f fd

/-- How many variables of the reachable functions have each kind of shape:
`(nat, natLt, enum, data, fn, any or unlisted, other)`. -/
structure Census where
  nat : Nat := 0
  natLt : Nat := 0
  enum : Nat := 0
  data : Nat := 0
  fn : Nat := 0
  other : Nat := 0
  deriving Inhabited

def Census.add (c : Census) : Shape → Census
  | .nat => { c with nat := c.nat + 1 }
  | .natLt _ => { c with natLt := c.natLt + 1 }
  | .enum _ => { c with enum := c.enum + 1 }
  | .data _ => { c with data := c.data + 1 }
  | .fn _ _ => { c with fn := c.fn + 1 }
  | .any => c
  | _ => { c with other := c.other + 1 }

/-- The census of the listed variables of the functions reachable from `root`. -/
def census (P : Program) (cert : ShapeCert) (root : FunId) : Census :=
  (reachable P root).foldl (init := {}) fun c f =>
    (cert.fn f).vars.toList.foldl (init := c) fun c e => c.add e.2

end IxCC.Fir.ShapeInfer
