/- Engineer MR's driver for the mode-lane repairs (branch `jcb/ixcc-mode-repair`, made from
`jcb/ixvmc-mo` at 6db9089a7, rebased by engineer MV onto `origin/jcb/certified-ixvm` at f2b985847,
whose records hold binder modes in a binder-data section: see `withSection`). Kernel package
only: run from the repository root as
`lake -d IxCK env lean --run ModeRepairTests/Main.lean` after `lake -d IxCK build IxCK.Resource
IxCK.Kernel.Ixon.Prelude`. Every expectation is asserted; the process exits 1 if any fails.

* Part 1: the 41 cases of `Tests/Ix/ResourceModes.lean` that need no record fixture (that file
  imports the root package, so it cannot run here), with their expectations; a case whose
  expectation a repair changes says so beside it, and the suite file says the same.
* Part 2: the sixteen findings (REPLY-2-TO-IXVM.md §4) with their controls, from engineer MT's
  `Findings.lean` (branch `jcb/ixcc-mode-findings` at 3c673bc38), each with the checker's expected
  verdict and `runR`'s expected outcome at every fuel tried.
* Part 3 (engineer MW): V5, the places where the checker or its oracle failed open, each with an
  accepting and a refusing (or declining) case.

Every case also asserts what soundness gives on its inputs: if the checker accepts and the
inputs meet `InputsOk` (decided by `inputsOkB`), no fuel tried ends in a violation. A finding
not yet repaired is marked `open`, and its unsoundness is then expected rather than a failure. -/
import IxCK.Resource
import IxCK.Kernel.Ixon.Prelude

namespace ModeRepair

open IxCK.Resource Ixon

/-! ## COPIED verbatim from Tests/Ix/ResourceModes.lean:37-152 at 6db9089a7 -/

def addr (k : Nat) : Address := ⟨⟨#[k.toUInt8, 0x5a]⟩⟩
def mem (k : Nat) : Ref := .member (addr k) 0
def ctr (k j : Nat) : Ref := .ctor (addr k) 0 j

/-- A list, `Nat`, a box with an inherited field, a box with a `@[shared]` field,
a key with an erased field. -/
def L := mem 1
def nilR := ctr 1 0
def consR := ctr 1 1
def natR := mem 2
def B := mem 3
def boxR := ctr 3 0
def S := mem 4
def sboxR := ctr 4 0
def K := mem 5
def keyR := ctr 5 0

def addR := mem 10
def consumeR := mem 11
def lenR := mem 12
def consumeNR := mem 13
def consume2R := mem 14
def consumeBR := mem 15
def consumeSR := mem 16
def incR := mem 17
def useR := mem 18
def tblR := mem 19

def fld (c : Cls := .val) (fm : FieldMode := .inherited) (m : BinderMode := .many) : Field :=
  { mode := m, fmode := fm, cls := c }

def par (m : BinderMode := .many) (c : Cls := .val) (s : Skel := .data) (noLeaf : Bool := false) :
    Param :=
  { mode := m, cls := c, skel := s, noLeaf }

/-- A list parameter: no leaf inhabits its type. -/
def parL (m : BinderMode := .many) : Param := par m .val .data true

/-- A closure, its captures computed. -/
def lam (p : Param) (body : Term) (res : ResultMode := .shared) (rc : Cls := .val) : Term :=
  .lam p res rc ((freeVars 4096 1 body).toOption.getD []).toArray body

def app (f : Term) (args : List Term) (c : Cls := .val) : Term :=
  (args.zipIdx.foldl (fun g (a, i) => Term.app g a (if i + 1 == args.length then c else .val)) f)

def add (a b : Term) : Term := app (.const addR .val) [a, b] .leaf
def lenOf (t : Term) : Term := app (.const lenR .val) [t] .leaf
def v (i : Nat) (c : Cls := .val) : Term := .var i c

/-- A case on a list: `nil => n | cons h t => c` (`c` under `h` and `t`). -/
def caseL : CaseInfo :=
  { ind := L, arity := 3, major := 0,
    alts := #[{ alt := 1, args := #[] }, { alt := 2, args := #[.field 0, .field 1] }] }

def onList (major : Term) (n : Term) (c : Term) (hc : Cls := .val) (rc : Cls := .val) : Term :=
  .case caseL major #[n, lam (par .many hc) (lam (par .many .val) c .shared rc) .shared rc] #[] rc

def body (ps : List Param) (t : Term) (res : ResultMode := .shared) (rc : Cls := .val)
    (rs : Skel := .data) : RunDef :=
  .body ps.toArray res rc rs t

/-- An arrow skeleton `Nat → Nat` or `List → Nat`, default modes. -/
def arrowSk (m : BinderMode := .many) : Skel := .arrow m .data .shared .data

def lib : Array (Ref × RunDef) := #[
  (L, .ind #[nilR, consR]),
  (nilR, .ctor L 0 1 #[]),
  (consR, .ctor L 1 1 #[fld, fld]),
  (natR, .ind #[]),
  (B, .ind #[boxR]), (boxR, .ctor B 0 0 #[fld]),
  (S, .ind #[sboxR]), (sboxR, .ctor S 0 0 #[fld .val .shared]),
  (K, .ind #[keyR]), (keyR, .ctor K 0 0 #[fld .val .inherited .erased, fld .leaf]),
  (addR, .prim .add),
  (consumeR, body [par .unique] (.natLit 0) .shared .leaf),
  (consumeNR, body [par .unique .leaf] (v 0 .leaf) .shared .leaf),
  (consume2R, body [par .unique, par .many .leaf] (.natLit 0) .shared .leaf),
  (consumeBR, body [par .unique] (.natLit 0) .shared .leaf),
  (consumeSR, body [par .unique] (.natLit 0) .shared .leaf),
  (incR, body [par .many .leaf] (add (v 0 .leaf) (.natLit 1)) .shared .leaf),
  (lenR, body [parL] (onList (v 0) (.natLit 0) (add (lenOf (v 0)) (.natLit 1)) .val .leaf)
    .shared .leaf),
  -- `use (k : List → Nat) (xs : List) : Nat := k xs + len xs`
  (useR, body [par .many .val (arrowSk), par .many] (add (app (v 1) [v 0] .leaf) (lenOf (v 0)))
    .shared .leaf),
  -- a static: `tbl : List := [1]`
  (tblR, body [] (app (.const consR .val) [.irr, .natLit 1, app (.const nilR .val) [.irr] .imm]) .shared .val)
]

def prog (defs : List (Ref × RunDef)) : Prog := { defs := lib ++ defs.toArray, nat := some natR }

/-! ## Input heaps -/

structure HB where
  objs : Array Obj := #[]

def HB.alloc (b : HB) (c : Cell) : HB × Val :=
  ({ objs := b.objs.push ⟨c, b.objs.size⟩ }, .ref b.objs.size b.objs.size [])

def HB.heap (b : HB) : Heap := { objs := b.objs, nextCap := b.objs.size }

def HB.list (b : HB) (ns : List Nat) : HB × Val :=
  ns.foldr (fun n (b, tl) =>
    let (b, h) := b.alloc (.num n)
    b.alloc (.ctor consR #[h, tl])) (b, .imm (.con nilR))

/-- Inputs: the heap and the arguments. -/
def oneList : Heap × List Val := let (b, xs) := ({} : HB).list [1, 2]; (b.heap, [xs])
def oneNat : Heap × List Val := let (b, n) := ({} : HB).alloc (.num 7); (b.heap, [n])
def irrArg : Heap × List Val := (({} : HB).heap, [.imm .irr])
def irrAndList : Heap × List Val := let (b, xs) := ({} : HB).list [1]; (b.heap, [.imm .irr, xs])
def oneKey : Heap × List Val :=
  let (b, n) := ({} : HB).alloc (.num 5)
  let (b, k) := b.alloc (.ctor keyR #[.imm .irr, n])
  (b.heap, [k])
def oneFun : Heap × List Val := let (b, f) := ({} : HB).alloc (.pap incR #[]); (b.heap, [f])
def noArgs : Heap × List Val := (({} : HB).heap, [])

/-! ## COPIED verbatim from Tests/Ix/ResourceModes.lean:156-167 at 6db9089a7 -/

def noExtern : ExternOracle := fun _ _ _ => none

def outcomeName : Outcome → String
  | .value .. => "a value"
  | .violation k => s!"violation {repr k}"
  | .stuck => "stuck"
  | .outOfFuel => "out of fuel"

def verdictName : Verdict → String
  | .accept .. => "accept"
  | .refuse at_ w => s!"refuse at {at_}: {w}"
  | .decline r => s!"decline: {r}"

/-! ## COPIED from engineer MT's `DiffTest/Hyp.lean` (lines 14-144, unpushed, read 2026-11-13):
`InputsOk` decided. Kept in step with `Statement.lean`'s `InputsOk` by hand. -/

def walkFuel : Nat := 4096

def objAt (h : Heap) (l : Nat) : Option Obj := h.objs[l]?

def reachSet (h : Heap) : Nat → Val → List Nat
  | 0, _ => []
  | _ + 1, .imm _ => []
  | n + 1, .ref loc _ _ =>
    loc :: match objAt h loc with
      | some o => o.cell.vals.flatMap (reachSet h n)
      | none => []

def reaches (h : Heap) (v : Val) (l : Nat) : Bool := (reachSet h walkFuel v).contains l

def notLeafCell (o : Obj) : Bool := o.cell.isNum == false || natClass != .leaf

def ownSet (P : Prog) (h : Heap) : Nat → Val → List Nat
  | 0, _ => []
  | _ + 1, .imm _ => []
  | n + 1, .ref loc _ _ =>
    match objAt h loc with
    | none => []
    | some o =>
      let here := if notLeafCell o then [loc] else []
      here ++ (ownedSlots P o.cell).flatMap fun i =>
        match o.cell.slot? i with
        | some sv => ownSet P h n sv
        | none => []

def valOk (h : Heap) : Val → Bool
  | .imm _ => true
  | .ref loc cap t => t.isEmpty && match objAt h loc with
    | some o => o.cap == cap
    | none => false

def inputCell (P : Prog) : Cell → Bool
  | .ctor .. | .num _ | .str _ => true
  | .pap r args => (papSkel P r args.size).isSome
  | .clo .. | .once .. => false

def heapOk (P : Prog) (h : Heap) : Bool :=
  (List.range h.objs.size).all fun loc =>
    match objAt h loc with
    | none => true
    | some o => inputCell P o.cell && decide (o.cap < h.nextCap) &&
        o.cell.vals.all fun v => valOk h v && !reaches h v loc

def papArgOk (h : Heap) : Val → Bool
  | .imm _ => true
  | .ref loc _ t => t.isEmpty && match objAt h loc with
    | some o => o.cell.isNum
    | none => false

def closureAt (P : Prog) (h : Heap) (s : Skel) : Val → Bool
  | .ref loc _ t => t.isEmpty && match objAt h loc with
    | some o => match o.cell with
      | .pap r args => args.all (papArgOk h) && match papSkel P r args.size with
        | some sk => s.admits sk
        | none => false
      | _ => false
    | none => false
  | .imm _ => false

def defaultPaps (P : Prog) (h : Heap) (v : Val) : Bool :=
  (reachSet h walkFuel v).all fun l =>
    match objAt h l with
    | some o => match o.cell with
      | .pap r args => args.all (papArgOk h) && match papSkel P r args.size with
        | some sk => sk.isDefault
        | none => false
      | _ => true
    | none => true

def isIrr (v : Val) : Bool := v == .imm .irr

def isImm : Val → Bool
  | .imm _ => true
  | _ => false

def isFreshNum (h : Heap) : Val → Bool
  | .ref loc _ t => t.isEmpty && match objAt h loc with
    | some o => o.cell.isNum
    | none => false
  | .imm _ => false

def argOk (P : Prog) (h : Heap) (p : Param) (a : Val) : Bool :=
  valOk h a &&
  (p.mode != .erased || isIrr a) &&
  -- repair K: the class and skeleton clauses only at a parameter that is not erased
  (p.mode == .erased ||
    ((p.cls != .irr || isIrr a) &&
     (p.cls != .imm || isImm a) &&
     (p.cls != .leaf || isFreshNum h a) &&
     (match p.skel with
       | .arrow .. => closureAt P h p.skel a
       | _ => defaultPaps P h a)))

def ownTree (P : Prog) (h : Heap) (v : Val) : Bool := Id.run do
  let mut seen : List (Nat × Nat × Nat) := []
  for p in (ownSet P h walkFuel v).eraseDups do
    let some o := objAt h p | continue
    for i in ownedSlots P o.cell do
      match o.cell.slot? i with
      | some (.ref l _ _) =>
        let leafTarget := match objAt h l with
          | some ol => !notLeafCell ol
          | none => false
        if leafTarget then continue
        if seen.any fun (l', p', i') => l' == l && (p' != p || i' != i) then return false
        seen := (l, p, i) :: seen
      | _ => pure ()
  return true

def inputsOkB (P : Prog) (h : Heap) (params : Array Param) (args : List Val) : Bool :=
  args.length == params.size && heapOk P h &&
  (List.range args.length).all fun i =>
    match params[i]?, args[i]? with
    | some p, some a =>
      argOk P h p a &&
      (!p.mode.isUnique || (ownTree P h a &&
        (List.range args.length).all fun j =>
          j == i || match args[j]? with
            | some b => (ownSet P h walkFuel a).all fun l => !reaches h b l
            | none => true))
    | _, _ => false

/-! ## END OF COPIED LINES. Everything below is MR's (the finding programs are MT's encodings). -/

/-! ## The harness -/

/-- An expected outcome of `runR`. -/
inductive OExp where
  | value
  | vio (k : Violation)
  | stuck
  | oof
  /-- not a violation (a value, stuck or out of fuel) -/
  | noVio
  /-- a value or out of fuel -/
  | valOrOof
  /-- the violation or out of fuel -/
  | vioOrOof (k : Violation)
  deriving Inhabited

def OExp.ok : OExp → Outcome → Bool
  | .value, .value .. => true
  | .vio k, .violation k' => k == k'
  | .stuck, .stuck => true
  | .oof, .outOfFuel => true
  | .noVio, .violation _ => false
  | .noVio, _ => true
  | .valOrOof, .value .. => true
  | .valOrOof, .outOfFuel => true
  | .vioOrOof k, .violation k' => k == k'
  | .vioOrOof _, .outOfFuel => true
  | _, _ => false

def OExp.name : OExp → String
  | .value => "a value"
  | .vio k => s!"violation {repr k}"
  | .stuck => "stuck"
  | .oof => "out of fuel"
  | .noVio => "no violation"
  | .valOrOof => "a value or out of fuel"
  | .vioOrOof k => s!"violation {repr k} or out of fuel"

/-- Expected outcomes by fuel: entry `(n, e)` holds from fuel `n` until the next entry. -/
abbrev Table := List (Nat × OExp)

def Table.at (t : Table) (f : Nat) : OExp :=
  ((t.filter (·.1 ≤ f)).getLast?.map (·.2)).getD .noVio

/-- An expected verdict: accept, refuse (with a fragment of its witness), decline. -/
inductive VExp where
  | accept
  | refuse (frag : String := "")
  | decline
  deriving Inhabited

def VExp.ok : VExp → Verdict → Bool
  | .accept, .accept .. => true
  | .refuse frag, .refuse _ w => frag.isEmpty || (w.splitOn frag).length > 1
  | .decline, .decline _ => true
  | _, _ => false

def VExp.name : VExp → String
  | .accept => "accept"
  | .refuse frag => if frag.isEmpty then "refuse" else s!"refuse ({frag})"
  | .decline => "decline"

def stdFuels : List Nat := [10, 20, 50, 100, 1000, 100000]
def fuels0to12 : List Nat := (List.range 13) ++ [100000]

def outcomeLong : Outcome → String
  | .value v _ => s!"a value {repr v}"
  | o => outcomeName o

/-- One case: a program, a seed and its inputs, the bodies to check, what the checker and the
run must do. `inputs`: whether the inputs meet `InputsOk` (decided), when asserted. `open_`: the
finding is not repaired yet, so the checker's accepting a violating run is expected. -/
structure Case where
  label : String
  P : Prog
  ext : ExternOracle := noExtern
  seed : Ref
  inp : Heap × List Val
  toCheck : List Ref
  verdict : VExp
  fuels : List Nat := stdFuels
  run : Table
  inputs : Option Bool := some true
  open_ : Bool := false
  lim : Limits := {}
  /-- the extern oracle meets `ExternOk` (since repair I a fresh reference must carry its cell's capability) -/
  extOk : Bool := true

structure Tally where
  pass : Nat := 0
  fail : Nat := 0
  failed : Array String := #[]

def note (t : IO.Ref Tally) (label : String) (ok : Bool) : IO Unit := do
  if ok then t.modify fun s => { s with pass := s.pass + 1 }
  else t.modify fun s => { s with fail := s.fail + 1, failed := s.failed.push label }

def runCase (t : IO.Ref Tally) (c : Case) : IO Unit := do
  let verdict := checkBodies c.lim c.P c.toCheck
  let vOk := c.verdict.ok verdict
  let inOk := match c.P.find? c.seed with
    | some (.body ps ..) => inputsOkB c.P c.inp.1 ps c.inp.2
    | _ => false
  let iOk := match c.inputs with
    | some b => b == inOk
    | none => true
  let mut lines : Array String := #[]
  let mut rOk := true
  let mut violates := false
  let mut os : List Outcome := []
  for f in c.fuels do
    let o := runR c.P c.ext f c.seed c.inp.1 c.inp.2
    os := os ++ [o]
    let e := Table.at c.run f
    let ok := e.ok o
    if !ok then rOk := false
    if let .violation _ := o then violates := true
    lines := lines.push s!"    fuel {f}: {outcomeLong o}{if ok then "" else s!"   EXPECTED {e.name}"}"
  -- fuel monotonicity (since repair B): over increasing fuel, out of fuel and then one outcome
  let rest := os.dropWhile fun o => match o with | .outOfFuel => true | _ => false
  let mono := match rest with
    | [] => true
    | o :: more => more.all fun o' => outcomeName o' == outcomeName o
  -- what soundness gives on these inputs
  let unsound := verdict.isAccept && inOk && violates && c.extOk
  let sOk := !unsound || c.open_
  let ok := vOk && iOk && rOk && sOk && mono
  IO.println s!"{if ok then "ok  " else "FAIL"} [{c.label}] checker: {verdictName verdict}{if vOk then "" else s!"   EXPECTED {c.verdict.name}"}; InputsOk {inOk}{if iOk then "" else "   NOT AS EXPECTED"}{if unsound then (if c.open_ then "; accepted and violates (open finding)" else "; ACCEPTED AND VIOLATES") else ""}{if mono then "" else "; NOT FUEL-MONOTONE"}"
  for l in lines do IO.println l
  note t c.label ok

def check1 (t : IO.Ref Tally) (label : String) (ok : Bool) (detail : String) : IO Unit := do
  IO.println s!"{if ok then "ok  " else "FAIL"} [{label}] {detail}"
  note t label ok

/-! ## Records built by hand at the Ixon v5 layout (since the rebase onto f2b985847)

A binder's mode is no longer inline in the expression: it is in the record's binder-data section
(`Ixon.Constant.binders`), one block per root expression with a binder and one per variant of a
sharing entry with a binder, one node per `lam`, `all` and binderful `share`, in pre-order
(`Ixon.Expr.numberedNodes`). `check` and `readProg` refuse a record whose section is not complete
(`Reading.complete`, `Constant.bindersComplete`). `withSection c mode` gives `c` its complete
section: every share node at variant 0, each binder node with the datum `never` (`undecided` in an
unsafe or partial record) and the mode `mode shared index ordinal` (the block's key and the
node's ordinal in it; a share node's ordinal counts too). -/

def withSection (c : Ixon.Constant) (mode : Bool → Nat → Nat → AllMode := fun _ _ _ => {}) :
    Ixon.Constant := Id.run do
  let full := Ixon.binderfulEntries c.sharing
  let undecided := c.info.uncheckedSafety
  let nodesOf (sh : Bool) (idx : Nat) (shape : Array (Option Nat)) : Array BinderNode :=
    shape.zipIdx.map fun (k, o) => match k with
      | none => if undecided then .undecided (mode sh idx o) else .never (mode sh idx o)
      | some _ => .share 0
  let mut roots : Array BinderBlock := #[]
  let mut todo : List Nat := []
  for (e, r) in c.info.binderRoots.zipIdx do
    let shape := e.numberedNodes full #[]
    if shape.isEmpty then continue
    roots := roots.push { shared := false, index := r.toUInt64, variant := 0, nodes := nodesOf false r shape }
    todo := todo ++ shape.toList.filterMap id
  let mut seen : Array Bool := Array.replicate c.sharing.size false
  let mut entries : Array BinderBlock := #[]
  for _ in [0:c.sharing.size + 1] do
    let mut next : List Nat := []
    for n in todo do
      if seen[n]?.getD true then continue
      seen := seen.set! n true
      let shape := (c.sharing[n]?.getD (.sort 0)).numberedNodes full #[]
      entries := entries.push { shared := true, index := n.toUInt64, variant := 0, nodes := nodesOf true n shape }
      next := next ++ shape.toList.filterMap id
    todo := next
  return { c with binders := roots ++ entries.qsort (·.index < ·.index) }

/-! ## Part 1: the suite's 41 cases without a record fixture

COPIED from Tests/Ix/ResourceModes.lean:191-410 at 6db9089a7, with their `runCase` replaced by
`suiteCase` (same arguments, run at fuel 100000 as theirs). Expectations changed by a repair are
marked `-- REPAIR <letter>:` with the reason. -/

def suiteCase (label : String) (defs : List (Ref × RunDef)) (entry : Ref) (input : Heap × List Val)
    (run : Option Violation) (accept : Bool) (toCheck : List Ref := [entry]) (lim : Limits := {}) : Case :=
  { label := s!"suite: {label}", P := prog defs, seed := entry, inp := input, toCheck,
    verdict := if accept then .accept else .refuse, fuels := [100000],
    run := [(0, match run with | some k => .vio k | none => .value)], inputs := none, lim }

-- `useErased (@[erased] n : Nat) : Nat := n + 1`
def useErased := mem 100
-- `keep (@[erased] n : Nat) (b : List) : List := b`
def keepE := mem 101
-- `leak (k : Key) : Nat := k.ghost`; `idOf (k : Key) : Nat := k.id`
def leak := mem 102
def idOf := mem 103
-- `let (@[erased] x) := xs; len x`
def eraseLet := mem 104

def erasedCases : List Case := [
  suiteCase "erased: reading an erased parameter" [(useErased, body [par .erased .leaf]
    (add (v 0 .leaf) (.natLit 1)) .shared .leaf)] useErased irrArg (some .erasedRead) false,
  suiteCase "erased: an erased parameter never read" [(keepE, body [par .erased .leaf, par]
    (v 0))] keepE irrAndList none true,
  suiteCase "erased: projecting an erased field" [(leak, body [par] (.proj K 0 (v 0) .leaf) .shared .leaf)]
    leak oneKey (some .erasedRead) false,
  suiteCase "erased: projecting a kept field" [(idOf, body [par] (.proj K 1 (v 0) .leaf) .shared .leaf)]
    idOf oneKey none true,
  suiteCase "erased: reading an erased let" [(eraseLet, body [par]
    (.letE (.value .erased) .val (v 0) (lenOf (v 0))) .shared .leaf)] eraseLet oneList
    (some .erasedRead) false
]

def twice := mem 110
def once1 := mem 111
def share1 := mem 112
def caller := mem 113
def headU := mem 114
def headBad := mem 115
def deep := mem 116
def boxS := mem 117
def boxI := mem 118
def twiceN := mem 119

def uniqueCases : List Case := [
  -- `twice (@[unique] xs) := consume xs + consume xs`
  suiteCase "unique: a binding transferred twice" [(twice, body [par .unique]
    (add (app (.const consumeR .val) [v 0] .leaf) (app (.const consumeR .val) [v 0] .leaf)) .shared .leaf)]
    twice oneList (some .revokedUse) false,
  suiteCase "unique: a binding transferred once" [(once1, body [par .unique]
    (app (.const consumeR .val) [v 0] .leaf) .shared .leaf)] once1 oneList none true,
  -- `share1 (xs : List) := consume xs`; `caller (xs) := share1 xs + len xs`
  suiteCase "unique: a shared parameter given away, then read by its caller"
    [(share1, body [par] (app (.const consumeR .val) [v 0] .leaf) .shared .leaf),
     (caller, body [par] (add (app (.const share1 .val) [v 0] .leaf) (lenOf (v 0))) .shared .leaf)]
    caller oneList (some .revokedUse) false [share1, caller],
  -- `headU (@[unique] xs) := match xs with | [] => 0 | _ :: t => len t`
  suiteCase "unique: a consuming match, the fields used" [(headU, body [par .unique]
    (onList (v 0) (.natLit 0) (lenOf (v 0)) .val .leaf) .shared .leaf)] headU oneList none true,
  -- `headBad (@[unique] xs) := match xs with | [] => 0 | _ :: _ => len xs`
  suiteCase "unique: a consumed major read in an alternative" [(headBad, body [par .unique]
    (onList (v 0) (.natLit 0) (lenOf (v 2)) .val .leaf) .shared .leaf)] headBad oneList
    (some .revokedUse) false,
  -- `deep (@[unique] xs) := match xs with | [] => 0 | h :: t => consume (h :: t) + len t`
  suiteCase "unique: deep transfer revokes the fields" [(deep, body [par .unique]
    (onList (v 0) (.natLit 0)
      (add (app (.const consumeR .val) [app (.const consR .val) [.irr, v 1, v 0]] .leaf) (lenOf (v 0))) .val .leaf)
    .shared .leaf)] deep oneList (some .revokedUse) false,
  -- `boxS (@[unique] x : List) := let s := ⟨x⟩ : S; consumeS s + len x` (a `@[shared]` field stops deep uniqueness;
  -- `x` must be `@[unique]`, not plain: a plain parameter may be caller-borrowed so `consumeS ⟨x⟩` would escape)
  suiteCase "unique: a @[shared] field stops deep uniqueness" [(boxS, body [par .unique]
    (.letE (.value .many) .val (app (.const sboxR .val) [v 0])
      (add (app (.const consumeSR .val) [v 0] .leaf) (lenOf (v 1)))) .shared .leaf)] boxS oneList none true,
  -- `boxI (x : List) := let s := ⟨x⟩ : B; consumeB s + len x` (an inherited field)
  suiteCase "unique: an inherited field is transferred with its box" [(boxI, body [par]
    (.letE (.value .many) .val (app (.const boxR .val) [v 0])
      (add (app (.const consumeBR .val) [v 0] .leaf) (lenOf (v 1)))) .shared .leaf)] boxI oneList
    (some .revokedUse) false,
  -- `twiceN (@[unique] n : Nat) := consumeN n + consumeN n` (a leaf is never unique)
  suiteCase "unique: a leaf transferred twice" [(twiceN, body [par .unique .leaf]
    (add (app (.const consumeNR .val) [v 0 .leaf] .leaf) (app (.const consumeNR .val) [v 0 .leaf] .leaf))
    .shared .leaf)] twiceN oneNat none true
]

def esc := mem 120
def peek := mem 121
def same := mem 122
def stash := mem 123
def give := mem 124
def letEsc := mem 125
def letOk := mem 126
def escN := mem 127
def addN := mem 128
def headN := mem 129
def storeN := mem 132
def shf := mem 133

def borrowCases : List Case := [
  suiteCase "borrow: a borrowed parameter returned" [(esc, body [par .borrowed] (v 0))] esc oneList
    (some .borrowEscape) false,
  -- REPAIR A: accepted as landed; refused now. `len`'s result is a `shared` leaf, which now
  -- carries its argument's regions (its parameter's `noLeaf` is no longer read), and it is
  -- returned at `shared`. The run returns a fresh number: the checker is incomplete here.
  suiteCase "borrow: a borrowed parameter read" [(peek, body [par .borrowed] (lenOf (v 0)) .shared .leaf)]
    peek oneList none true,  -- L1: accepted
  suiteCase "borrow: a borrowed parameter returned borrowed" [(same, body [par .borrowed] (v 0) .borrowed)]
    same oneList none true,
  -- `stash (@[borrowed] b : List) : List := [b]`
  suiteCase "borrow: a borrowed parameter stored in a cell" [(stash, body [par .borrowed]
    (app (.const consR .val) [.irr, v 0, app (.const nilR .val) [.irr] .imm]))] stash oneList
    (some .borrowEscape) false,
  suiteCase "borrow: a borrowed parameter given away" [(give, body [par .borrowed]
    (app (.const consumeR .val) [v 0] .leaf) .shared .leaf)] give oneList (some .borrowEscape) false,
  suiteCase "borrow: a let's loan returned" [(letEsc, body [par] (.letE .borrow .val (v 0) (v 0)))]
    letEsc oneList (some .borrowEscape) false,
  -- REPAIR A: accepted as landed; refused now, for the same reason: `len x` carries the let's
  -- region, so the let's value outlives the loan to the checker.
  suiteCase "borrow: a let's loan read" [(letOk, body [par] (.letE .borrow .val (v 0) (lenOf (v 0)))
    .shared .leaf)] letOk oneList none true,  -- L1: accepted
  suiteCase "borrow: a borrowed leaf returned" [(escN, body [par .borrowed .leaf] (v 0 .leaf) .shared .leaf)]
    escN oneNat none true,  -- L1 W1: borrowEscape before  -- L1: accepted
  suiteCase "borrow: arithmetic on a borrowed leaf" [(addN, body [par .borrowed .leaf]
    (add (v 0 .leaf) (.natLit 1)) .shared .leaf)] addN oneNat none true,
  -- `headN (@[borrowed] xs : List Nat) : Nat := match xs with | [] => 0 | h :: _ => h`
  suiteCase "borrow: a leaf read out of a borrowed container is not confined" [(headN, body [par .borrowed]
    (onList (v 0) (.natLit 0) (v 1 .leaf) .leaf .leaf) .shared .leaf)] headN oneList none true,
  -- `storeN (@[borrowed] n : Nat) : Nat := match [n] with | [] => 0 | h :: _ => h`
  suiteCase "borrow: a borrowed leaf stored in a cell and read back is a counted value" [(storeN,
    body [par .borrowed .leaf]
      (onList (app (.const consR .val) [.irr, v 0 .leaf, app (.const nilR .val) [.irr] .imm])
        (.natLit 0) (v 1 .leaf) .leaf .leaf) .shared .leaf)] storeN oneNat none true,
  -- `shf (@[borrowed] b : List) : List := (⟨b⟩ : S).1` (a borrowed value in a `@[shared]` field)
  suiteCase "borrow: a borrowed value stored in a @[shared] field and returned" [(shf,
    body [par .borrowed] (.proj S 0 (app (.const sboxR .val) [v 0]) .val))] shf oneList
    (some .borrowEscape) false
]

def twiceCall := mem 130
def onceCall := mem 131

def onceCases : List Case := [
  suiteCase "once: a once parameter called twice" [(twiceCall, body [par .once .val arrowSk]
    (add (app (v 0) [.natLit 1] .leaf) (app (v 0) [.natLit 2] .leaf)) .shared .leaf)] twiceCall oneFun
    (some .onceReentry) false,
  suiteCase "once: a once parameter called once" [(onceCall, body [par .once .val arrowSk]
    (app (v 0) [.natLit 1] .leaf) .shared .leaf)] onceCall oneFun none true
]

def capOnce := mem 140
def capOuter := mem 141
def capPlain := mem 142
def papT := mem 143

def captureCases : List Case := [
  -- `capOnce (@[unique] xs) := let g := fun u => consume xs; g 0 + g 1`
  suiteCase "capture: a closure consuming its capture called twice" [(capOnce, body [par .unique]
    (.letE (.value .many) .val (lam (par .many .leaf) (app (.const consumeR .val) [v 1] .leaf) .shared .leaf)
      (add (app (v 0) [.natLit 0] .leaf) (app (v 0) [.natLit 1] .leaf))) .shared .leaf)] capOnce oneList
    (some .revokedUse) false,
  -- `capOuter (@[unique] xs) := let g := fun u => len xs; len xs`
  suiteCase "capture: a unique binding captured, then read outside" [(capOuter, body [par .unique]
    (.letE (.value .many) .val (lam (par .many .leaf) (lenOf (v 1)) .shared .leaf) (lenOf (v 1)))
    .shared .leaf)] capOuter oneList (some .revokedUse) false,
  -- `capPlain (xs : List) := let g := fun u => len xs; g 0 + len xs`
  suiteCase "capture: a shared binding captured and read" [(capPlain, body [par]
    (.letE (.value .many) .val (lam (par .many .leaf) (lenOf (v 1)) .shared .leaf)
      (add (app (v 0) [.natLit 0] .leaf) (lenOf (v 1)))) .shared .leaf)] capPlain oneList none true,
  -- `papT (@[unique] xs) := let g := consume2 xs; len xs`
  suiteCase "capture: a partial application transfers its unique argument" [(papT, body [par .unique]
    (.letE (.value .many) .val (app (.const consume2R .val) [v 0]) (lenOf (v 1))) .shared .leaf)] papT oneList
    (some .revokedUse) false
]

def callUse := mem 150
def callUseOk := mem 151
def badStatic := mem 152
def okStatic := mem 153

def skeletonCases : List Case := [
  -- `callUse (xs) := use (fun (@[unique] y) => consume y) xs`
  suiteCase "skeleton: a closure with a unique binder at a plain arrow" [(callUse, body [par]
    (app (.const useR .val) [lam (par .unique) (app (.const consumeR .val) [v 0] .leaf) .shared .leaf, v 0] .leaf)
    .shared .leaf)] callUse oneList (some .revokedUse) false,
  suiteCase "skeleton: a closure with a plain binder at a plain arrow" [(callUseOk, body [par]
    (app (.const useR .val) [lam (par .many) (lenOf (v 0)) .shared .leaf, v 0] .leaf) .shared .leaf)]
    callUseOk oneList none true,
  -- `badStatic := consume tbl + len tbl`
  suiteCase "static: a static given away, then read" [(badStatic, body []
    (add (app (.const consumeR .val) [.const tblR .val] .leaf) (lenOf (.const tblR .val))) .shared .leaf)] badStatic
    noArgs (some .revokedUse) false,
  suiteCase "static: a static read twice" [(okStatic, body []
    (add (lenOf (.const tblR .val)) (lenOf (.const tblR .val))) .shared .leaf)] okStatic noArgs none true
]

/-- A case on `Key`: `key g n => alt g n`. -/
def caseK : CaseInfo :=
  { ind := K, arity := 2, major := 0, alts := #[{ alt := 1, args := #[.field 0, .field 1] }] }

def firstOf := mem 160
def altConst := mem 161
def secondOf := mem 162
def altLam := mem 163

def alternativeCases : List Case := [
  -- `firstOf (a : List) (b : Nat) : List := a`; `altConst (k : Key) := Key.casesOn k firstOf`
  suiteCase "must-reject: an erased field passed to an alternative that is not a λ" [
    (firstOf, body [par, par .many .leaf] (v 1)),
    (altConst, body [par] (.case caseK (v 0) #[.const firstOf .val] #[] .val))]
    altConst oneKey (some .erasedRead) false,
  -- `secondOf (b : Nat) : Nat := b`; `altLam (k : Key) := Key.casesOn k (fun (@[erased] g) => secondOf)`
  suiteCase "erased: a λ alternative binds the erased field, the rest passed on" [
    (secondOf, body [par .many .leaf] (v 0 .leaf) .shared .leaf),
    (altLam, body [par] (.case caseK (v 0) #[lam (par .erased) (.const secondOf .val) .shared .leaf] #[]
      .leaf) .shared .leaf)]
    altLam oneKey none true
]

/-- A step limit declines (their `limitCase`). -/
def limitCase (t : IO.Ref Tally) : IO Unit := do
  let verdict := checkBodies { steps := 3 } (prog []) [lenR]
  let ok := match verdict with
    | .decline _ => true
    | _ => false
  check1 t "suite: limits: the step limit declines" ok (verdictName verdict)

/-- Their `fastPathCase`: a closure of default records is accepted without reading; an annotated
axiom is read and refused outside the extern set, accepted inside it. -/
def fastPathCase (t : IO.Ref Tally) : IO Unit := do
  let plain : Ixon.Constant :=
    { info := .axio ⟨false, 0, .sort 0⟩, sharing := #[], refs := #[], univs := #[.zero] }
  let moded : Ixon.Constant :=
    { info := .axio ⟨false, 0, .all (.sort 0) (.sort 0)⟩,
      sharing := #[], refs := #[], univs := #[.zero],
      binders := #[{ shared := false, index := 0, variant := 0,
                     nodes := #[.never { input := .unique }] }] }
  let table : Ix.Kernel.RoleTable := { version := 0, bound := #[], evidence := #[] }
  let mk (c : Ixon.Constant) (externs : List Address := []) : Subject :=
    { table, store := fun a => if a == addr 200 then some c else none, seeds := [addr 200], externs }
  let v1 := check {} Ix.Kernel.Env.empty (mk plain)
  let v2 := check {} Ix.Kernel.Env.empty (mk moded)
  let v3 := check {} Ix.Kernel.Env.empty (mk moded [addr 200])
  let ok := (match v1 with | .accept 0 true => true | _ => false) &&
    (match v2 with | .refuse _ w => (w.splitOn "not in the extern set").length > 1 | _ => false) &&
    (match v3 with | .accept _ false => true | _ => false)
  check1 t "suite: fast path and externs: default records unread; an annotated axiom only as an extern" ok
    s!"{verdictName v1}; {verdictName v2}; {verdictName v3}"

def suiteCases : List Case :=
  erasedCases ++ uniqueCases ++ borrowCases ++ onceCases ++ captureCases ++ skeletonCases ++ alternativeCases

/-! ## Part 1b: the finding cases added to Tests/Ix/ResourceModes.lean, COPIED verbatim from
its section "Findings of the mode study" (so that text elaborates and runs here), with `runCase`
the driver's `suiteCase`. Part 2 runs the same programs at every fuel. -/

namespace SuiteFindings

def runCase (label : String) (defs : List (Ref × RunDef)) (entry : Ref) (input : Heap × List Val)
    (run : Option Violation) (accept : Bool) (toCheck : List Ref := [entry]) (lim : Limits := {}) : Case :=
  suiteCase label defs entry input run accept toCheck lim

/-- The suite's `fuelCase` (not copied: it is harness): out of fuel, then a value, at the given
ascending fuels (with `runCase`'s fuel monotonicity, as the suite's version asserts). -/
def fuelCase (label : String) (defs : List (Ref × RunDef)) (entry : Ref) (input : Heap × List Val)
    (fuels : List Nat) (accept : Bool) (toCheck : List Ref := [entry]) : Case :=
  { label := s!"suite: {label}", P := prog defs, seed := entry, inp := input, toCheck,
    verdict := if accept then .accept else .refuse, fuels,
    run := [(0, .valOrOof), (fuels.getLastD 0, .value)], inputs := none }

/-- The suite's `stuckCase` (not copied: it is harness): a stuck run at fuel 100000. -/
def stuckCase (label : String) (defs : List (Ref × RunDef)) (entry : Ref) (input : Heap × List Val)
    (accept : Bool) (toCheck : List Ref := [entry]) : Case :=
  { label := s!"suite: {label}", P := prog defs, seed := entry, inp := input, toCheck,
    verdict := if accept then .accept else .refuse, fuels := [100000], run := [(0, .stuck)], inputs := none }

-- BEGIN COPY of Tests/Ix/ResourceModes.lean, "Findings of the mode study"

-- Finding 1: `idN (n : Nat) : Nat := n`; `g4 (@[borrowed] n : Nat) : Nat := idN n`
def idN := mem 300
def g4 := mem 301
def g4b := mem 341
-- Finding 2: `app1 (f : Unit → Nat) : Nat := f ()`; `g3 (@[borrowed] n : Nat) : Nat := app1 (fun _ => n)`
def app1 := mem 302
def g3 := mem 303
def g3p := mem 342
-- Finding 3: `bad (h : List Nat = Nat) (xs : List Nat) : Nat := cast h (id xs)`;
-- `g2 (h : Nat = List Nat) (h' : List Nat = Nat) (@[borrowed] n : Nat) : Nat := bad h' (cast h n)`
def EqI := mem 6
def reflR := ctr 6 0
def caseEq : CaseInfo := { ind := EqI, arity := 4, major := 2, alts := #[{ alt := 3, args := #[] }] }
def idR := mem 308
def bad3 := mem 309
def g2 := mem 310

def idNDef (noLeaf : Bool) : Ref × RunDef := (idN, body [par .many .leaf .data noLeaf] (v 0 .leaf) .shared .leaf)
def app1Def (noLeaf : Bool) : Ref × RunDef :=
  (app1, body [par .many .val arrowSk noLeaf] (app (v 0) [.natLit 0] .leaf) .shared .leaf)
def eqDefs : List (Ref × RunDef) := [(EqI, .ind #[reflR]), (reflR, .ctor EqI 0 2 #[]),
  (idR, body [par .many .irr, par] (v 0)),
  (bad3, body [par .many .irr, parL] (.case caseEq .irr #[app (.const idR .val) [.irr, v 0]] #[] .leaf) .shared .leaf)]
def in3 : Heap × List Val := let (b, n) := ({} : HB).alloc (.num 7); (b.heap, [.imm .irr, .imm .irr, n])
-- Finding 7: `f (a b : Nat) (@[erased] x : List Nat) (c d e : Nat) : Nat := a`, `g` the same
-- parameters, `g a b x c d e := f a b x c d e`; the control has the erased parameter first
def fV := mem 335
def gV := mem 336
def fXV := mem 343
def gXV := mem 344
def sixV : List Param :=
  [par .many .leaf, par .many .leaf, par .erased .val (.dataApp .data .data) true, par .many .leaf, par .many .leaf,
   par .many .leaf]
def sixXV : List Param :=
  [par .erased .val (.dataApp .data .data) true, par .many .leaf, par .many .leaf, par .many .leaf, par .many .leaf,
   par .many .leaf]
def p7Defs : List (Ref × RunDef) := [(fV, body sixV (v 5 .leaf) .shared .leaf),
  (gV, body sixV (app (.const fV .val) [v 5 .leaf, v 4 .leaf, v 3, v 2 .leaf, v 1 .leaf, v 0 .leaf] .leaf) .shared .leaf)]
def p7xDefs : List (Ref × RunDef) := [(fXV, body sixXV (v 4 .leaf) .shared .leaf),
  (gXV, body sixXV (app (.const fXV .val) [v 5, v 4 .leaf, v 3 .leaf, v 2 .leaf, v 1 .leaf, v 0 .leaf] .leaf)
    .shared .leaf)]
def fiveNats : HB × List Val :=
  let (b, n1) := ({} : HB).alloc (.num 1)
  let (b, n2) := b.alloc (.num 2)
  let (b, n3) := b.alloc (.num 3)
  let (b, n4) := b.alloc (.num 4)
  let (b, n5) := b.alloc (.num 5)
  (b, [n1, n2, n3, n4, n5])
def in7 : Heap × List Val :=
  let (b, ns) := fiveNats; (b.heap, ns.take 2 ++ [.imm .irr] ++ ns.drop 2)
def in7x : Heap × List Val :=
  let (b, ns) := fiveNats; (b.heap, .imm .irr :: ns)
def fuels0to12 : List Nat := List.range 13 ++ [100000]
-- Finding 8: `dup (@[unique] x : List Nat) : Nat := consume (x :: x)`; `dup2 … := consume [x, x]`;
-- the control `pairOk (@[unique] x y : List Nat) : Nat := consume (x :: y)`
def dup := mem 315
def dup2 := mem 345
def pairOk := mem 346
def twoLists : Heap × List Val :=
  let (b, xs) := ({} : HB).list [1, 2]
  let (b, ys) := b.list [3]
  (b.heap, [xs, ys])
-- Finding 9: `g5 (@[borrowed] xs : List Nat) : List Nat := let f := fun _ => xs; f 0`; the control `g5p`
-- with `xs` plain
def g5 := mem 317
def g5p := mem 353
-- Found with repair D: a partial application of a function value holding a value moved into it is
-- once-only. `kc17 (@[unique] a : List Nat) (n : Nat) : Nat := n`; `kc3 (@[unique] a) (b c : Nat) : Nat := b`;
-- `d1 (k : (@[unique] a : List Nat) → Nat → Nat) (@[unique] x) : Nat := let h := k x; h 1 + h 2`, `d1h … := k x 1`;
-- `d2 (@[unique] x) : Nat := let h := kc3 x; let h2 := h 1; h2 2 + h2 3`, `d2h … := let h := kc3 x; h 1 2`
def kc17 := mem 347
def d1 := mem 348
def d1h := mem 349
def kc3 := mem 350
def d2 := mem 351
def d2h := mem 352
def skU : Skel := .arrow .unique .data .shared (.arrow .many .data .shared .data)
def kcDefs : List (Ref × RunDef) := [(kc17, body [par .unique, par .many .leaf] (v 0 .leaf) .shared .leaf),
  (kc3, body [par .unique, par .many .leaf, par .many .leaf] (v 1 .leaf) .shared .leaf)]
def inD1 : Heap × List Val :=
  let (b, xs) := ({} : HB).list [1, 2]
  let (b, k) := b.alloc (.pap kc17 #[])
  (b.heap, [k, xs])
-- Finding 13: `use13 (k : (@[borrowed] a : List Nat) → Nat → Nat) (@[unique] y : List Nat) : Nat :=
-- k y (consume y)`, with `kk (@[borrowed] a : List Nat) (n : Nat) : Nat := match a with | [] => 0 | _ => 1`
-- given as `k`
def sk13 : Skel := .arrow .borrowed .data .shared (.arrow .many .data .shared .data)
def kk := mem 327
def use13 := mem 328
def p13Defs : List (Ref × RunDef) := [
  (kk, body [par .borrowed, par .many .leaf] (onList (v 1) (.natLit 0) (.natLit 1) .val .leaf) .shared .leaf),
  (use13, body [par .many .val sk13, par .unique]
    (app (v 1) [v 0, app (.const consumeR .val) [v 0] .leaf] .leaf) .shared .leaf)]
def in13 : Heap × List Val :=
  let (b, xs) := ({} : HB).list [1, 2]
  let (b, f) := b.alloc (.pap kk #[])
  (b.heap, [f, xs])
-- Found with repair N: a spine longer than the checker's depth left at it. `S6` is a structure of
-- five `Nat` fields and a `@[shared]` `List Nat` field; `g6 (@[borrowed] xs : List Nat) : List Nat :=
-- (S6.mk 1 2 3 4 5 xs).sh`, checked at depth 6 (its spine of six arguments is cut at 4 as landed)
-- and at the default depth; the control `g6p` has `xs` plain
def S6 := mem 354
def s6mk := ctr 354 0
def g6 := mem 355
def g6p := mem 356
def s6Defs : List (Ref × RunDef) := [(S6, .ind #[s6mk]),
  (s6mk, .ctor S6 0 0 #[fld .leaf, fld .leaf, fld .leaf, fld .leaf, fld .leaf, fld .val .shared]),
  (g6, body [par .borrowed] (.proj S6 5 (app (.const s6mk .val)
    [.natLit 1, .natLit 2, .natLit 3, .natLit 4, .natLit 5, v 0]) .val)),
  (g6p, body [par] (.proj S6 5 (app (.const s6mk .val)
    [.natLit 1, .natLit 2, .natLit 3, .natLit 4, .natLit 5, v 0]) .val))]
-- Findings 10 and 11: `callTwice (f : Nat → Nat) : Nat := f 0 + f 1`; `callOnce (@[once] f : Nat → Nat) : Nat := f 0`;
-- `bad10 (@[unique] xs) := callTwice (fun _ => consume xs)`; `alias10 (@[unique] xs) := let g := fun _ => consume xs;
-- let h := g; h 0 + g 0`; `h11 (@[once] f) := callTwice f`; the controls `ok10`, `ok11` call `callOnce` instead
def callTwice := mem 319
def bad10 := mem 320
def alias10 := mem 321
def h11 := mem 323
def callOnce := mem 357
def ok10 := mem 358
def ok11 := mem 359
def onceDefs : List (Ref × RunDef) := [
  (callTwice, body [par .many .val arrowSk] (add (app (v 0) [.natLit 0] .leaf) (app (v 0) [.natLit 1] .leaf))
    .shared .leaf),
  (callOnce, body [par .once .val arrowSk] (app (v 0) [.natLit 0] .leaf) .shared .leaf)]
def consumeClo : Term := lam (par .many .leaf) (app (.const consumeR .val) [v 1] .leaf) .shared .leaf
-- Finding 12: `addB (@[borrowed] n : Nat) : Nat → Nat := Nat.add n`; the control `addP` with `n` plain
def addB := mem 325
def addP := mem 362
-- Finding 16: `use16 (k : List Nat → Nat → Nat) (@[unique] y : List Nat) (b : E) : Nat :=
-- (match b with | e0 => k | e1 => k) y (consume y)`, the case of class leaf, with
-- `kk16 (a : List Nat) (n : Nat) : Nat := len a` given as `k`; the control `use16p` has `y` plain
-- and applies the case to `y` and `1`
def E2 := mem 9
def e0R := ctr 9 0
def e1R := ctr 9 1
def caseE : CaseInfo :=
  { ind := E2, arity := 3, major := 0, alts := #[{ alt := 1, args := #[] }, { alt := 2, args := #[] }] }
def kk16 := mem 337
def use16 := mem 338
def use16p := mem 364
def sk16 : Skel := .arrow .many .data .shared (.arrow .many .data .shared .data)
def p16Defs : List (Ref × RunDef) := [
  (E2, .ind #[e0R, e1R]), (e0R, .ctor E2 0 0 #[]), (e1R, .ctor E2 1 0 #[]),
  (kk16, body [par, par .many .leaf] (lenOf (v 1)) .shared .leaf)]
def in16 : Heap × List Val :=
  let (b, xs) := ({} : HB).list [1, 2]
  let (b, k) := b.alloc (.pap kk16 #[])
  (b.heap, [k, xs, .imm (.con e0R)])
-- Found after repair E (repair Q): `useBox (b : Box (Nat → Nat)) : Nat := b.1 0 + b.1 1`;
-- `bad11b (@[once] f : Nat → Nat) : Nat := useBox ⟨f⟩`; the control `ok11b` has `f` plain
def useBox := mem 360
def bad11b := mem 361
def ok11b := mem 380
-- Repair R: `retAlt (@[once] f : Nat → Nat) (b : E) : Nat := callTwice (match b with | e0 => f | e1 => f)`;
-- the control `retAltP` has `f` plain
def retAlt := mem 377
def retAltP := mem 387
def funAndE0 : Heap × List Val :=
  let (b, f) := ({} : HB).alloc (.pap incR #[])
  (b.heap, [f, .imm (.con e0R)])
def retAltBody : Term := app (.const callTwice .val) [.case caseE (v 0 .imm) #[v 1, v 1] #[] .val] .leaf
-- Repair S: `retF (@[once] f : Nat → Nat) : Nat → Nat := f`; `useRet (@[once] f) : Nat := let h := retF f; h 0 + h 1`;
-- the control `useRetP` calls `retP`, the same with `f` plain
def retF := mem 367
def retP := mem 368
def useRet := mem 378
def useRetP := mem 388
def useRetBody (r : Ref) : Term := .letE (.value .many) .val (app (.const r .val) [v 0] .val)
  (add (app (v 0) [.natLit 0] .leaf) (app (v 0) [.natLit 1] .leaf))
-- Repair T: `twiceOnce (@[once] f : Nat → Nat) : Nat := callOnce f + callOnce f`; the control
-- `twiceOnceP` has `f` plain
def twiceOnce := mem 379
def twiceOnceP := mem 389
def twiceOnceBody : Term := add (app (.const callOnce .val) [v 0] .leaf) (app (.const callOnce .val) [v 0] .leaf)
-- Finding 17 (repair O): a unique mode on a leaf. `u17a (@[borrowed] n : Nat) : Nat := let (@[unique] m) := n; m`
-- (control `u17ap`, `n` plain); `idU (w : WrapN) : @[unique] WrapN := w`, `u17b (@[borrowed] w : WrapN) : WrapN := idU w`;
-- `idUP {α} (@[unique] x : α) : @[unique] α := x`, `u17c (@[borrowed] n : Nat) : Nat := idUP n` (control `u17cp`, `n` plain);
-- `u17d (@[borrowed] w : WrapN) : Nat := match w with | ⟨@[unique] m⟩ => m` (control `u17dp`, `w` plain)
def WNi := mem 420
def wnR := ctr 420 0
def caseWN : CaseInfo := { ind := WNi, arity := 2, major := 0, alts := #[{ alt := 1, args := #[.field 0] }] }
def u17a := mem 410
def u17ap := mem 411
def idU := mem 412
def u17b := mem 413
def idUP := mem 414
def u17c := mem 415
def u17cp := mem 416
def u17d := mem 417
def u17dp := mem 418
def matchWNU : Term := .case caseWN (v 0 .leaf) #[lam (par .unique .leaf) (v 0 .leaf) .shared .leaf] #[] .leaf
def oDefs : List (Ref × RunDef) := [
  (WNi, .ind #[wnR]), (wnR, .ctor WNi 0 0 #[fld .leaf]),
  (u17a, body [par .borrowed .leaf] (.letE (.value .unique) .leaf (v 0 .leaf) (v 0 .leaf)) .shared .leaf),
  (u17ap, body [par .many .leaf] (.letE (.value .unique) .leaf (v 0 .leaf) (v 0 .leaf)) .shared .leaf),
  (idU, body [par .many .leaf] (v 0 .leaf) .unique .leaf),
  (u17b, body [par .borrowed .leaf] (app (.const idU .val) [v 0 .leaf] .leaf) .shared .leaf),
  (idUP, body [par .many .irr, par .unique .val .unknown] (v 0) .unique .val .unknown),
  (u17c, body [par .borrowed .leaf] (app (.const idUP .val) [.irr, v 0 .leaf] .leaf) .shared .leaf),
  (u17cp, body [par .many .leaf] (app (.const idUP .val) [.irr, v 0 .leaf] .leaf) .shared .leaf),
  (u17d, body [par .borrowed .leaf] matchWNU .shared .leaf),
  (u17dp, body [par .many .leaf] matchWNU .shared .leaf)]
-- Finding 18 (repair P): `mkSB (x : List Nat) : SBox := SBox.mk x`; `leak18 (@[borrowed] xs : List Nat) :
-- List Nat := (mkSB xs).val`, `leak18m … := match mkSB xs with | ⟨y⟩ => y`; the controls have `xs` plain
def mkSB := mem 430
def leak18 := mem 445
def leak18p := mem 465
def leak18m := mem 447
def leak18mp := mem 467
def caseS : CaseInfo := { ind := S, arity := 2, major := 0, alts := #[{ alt := 1, args := #[.field 0] }] }
def mkSBDef : Ref × RunDef := (mkSB, body [par] (app (.const sboxR .val) [v 0]))
def projSB : Term := .proj S 0 (app (.const mkSB .val) [v 0]) .val
def matchSB : Term := .case caseS (app (.const mkSB .val) [v 0]) #[lam par (v 0) .shared .val] #[] .val
-- Repair U / Fix 2: `mkSBU (x : List Nat) : @[unique] SBox := SBox.mk x` is itself refused by Fix 2
-- (`paramVal` gives plain `.many` params caller region `1`); the control `mkSBUU` takes `@[unique] x`.
def mkSBU := mem 431
def mkSBUU := mem 240
def isSB := mem 441
def leakU := mem 456
def leakUp := mem 476
def uDefs : List (Ref × RunDef) := [(E2, .ind #[e0R, e1R]), (e0R, .ctor E2 0 0 #[]), (e1R, .ctor E2 1 0 #[]),
  (mkSBU, body [par] (app (.const sboxR .val) [v 0]) .unique),
  (mkSBUU, body [par .unique] (app (.const sboxR .val) [v 0]) .unique),
  (isSB, body [par] (.const e0R .imm) .shared .imm)]
def isSBmk : Term := app (.const isSB .val) [app (.const mkSBU .val) [v 0]] .imm
def isSBmkU : Term := app (.const isSB .val) [app (.const mkSBUU .val) [v 0]] .imm
-- Finding 15 (repair J): `NP` with one constructor and two `Nat` fields; `mkK {α β} (a : α) (b : β) : Nat → α :=
-- fun _ => a`; `g15 (@[borrowed] k : NP) : Nat → Nat := NP.casesOn k (@mkK Nat Nat)`, on an input whose first
-- field holds a list cell (ill-typed): a stuck run since repair J; on a well-typed input, a value
def NP := mem 8
def npR := ctr 8 0
def caseNP : CaseInfo := { ind := NP, arity := 2, major := 0, alts := #[{ alt := 1, args := #[.field 0, .field 1] }] }
def mkK := mem 332
def g15 := mem 333
def p15Defs : List (Ref × RunDef) := [
  (NP, .ind #[npR]), (npR, .ctor NP 0 0 #[fld .leaf, fld .leaf]),
  (mkK, body [par .many .irr, par .many .irr, par .many .val .unknown, par .many .val .unknown]
    (lam (par .many .leaf) (v 2) .shared .val) .shared .val (.arrow .many .data .shared .unknown)),
  (g15, body [par .borrowed] (.case caseNP (v 0) #[app (.const mkK .val) [.irr, .irr]] #[] .val)
    .shared .val arrowSk)]
def in15 : Heap × List Val :=
  let (b, xs) := ({} : HB).list [1]
  let (b, n) := b.alloc (.num 3)
  let (b, k) := b.alloc (.ctor npR #[xs, n])
  (b.heap, [k])
def in15ok : Heap × List Val :=
  let (b, n0) := ({} : HB).alloc (.num 2)
  let (b, n) := b.alloc (.num 3)
  let (b, k) := b.alloc (.ctor npR #[n0, n])
  (b.heap, [k])
def useBoxDef : Ref × RunDef :=
  (useBox, body [par] (add (app (.proj B 0 (v 0) .val) [.natLit 0] .leaf) (app (.proj B 0 (v 0) .val) [.natLit 1] .leaf))
    .shared .leaf)

-- (the suite's `fuelCase` definition stands here; the driver's is above)

def findingCases : List Case := [
  runCase "finding 1: a borrowed number through a call of `Nat → Nat` (its parameter read as no-leaf)"
    [idNDef true, (g4, body [par .borrowed .leaf] (app (.const idN .val) [v 0 .leaf] .leaf) .shared .leaf)]
    g4 oneNat none true,  -- L1 W1: borrowEscape before  -- L1: accepted
  runCase "finding 1, control: the parameter not read as no-leaf"
    [idNDef false, (g4, body [par .borrowed .leaf] (app (.const idN .val) [v 0 .leaf] .leaf) .shared .leaf)]
    g4 oneNat none true,  -- L1 W1: borrowEscape before  -- L1: accepted
  runCase "finding 1, control: the result returned borrowed"
    [idNDef true, (g4b, body [par .borrowed .leaf] (app (.const idN .val) [v 0 .leaf] .leaf) .borrowed .leaf)]
    g4b oneNat none true,
  runCase "finding 2: a borrowed number captured by a closure passed at a function type"
    [app1Def true, (g3, body [par .borrowed .leaf]
      (app (.const app1 .val) [lam (par .many .leaf) (v 1 .leaf) .shared .leaf] .leaf) .shared .leaf)]
    g3 oneNat none true [g3, app1],  -- L1 W1: borrowEscape before  -- L1: accepted
  runCase "finding 2, control: the parameter not read as no-leaf"
    [app1Def false, (g3, body [par .borrowed .leaf]
      (app (.const app1 .val) [lam (par .many .leaf) (v 1 .leaf) .shared .leaf] .leaf) .shared .leaf)]
    g3 oneNat none true [g3, app1],  -- L1 W1: borrowEscape before  -- L1: accepted
  runCase "finding 2, control: the captured number not borrowed"
    [app1Def true, (g3p, body [par .many .leaf]
      (app (.const app1 .val) [lam (par .many .leaf) (v 1 .leaf) .shared .leaf] .leaf) .shared .leaf)]
    g3p oneNat none true [g3p, app1],
  runCase "finding 3: a borrowed number cast to a list under an absurd hypothesis"
    (eqDefs ++ [(g2, body [par .many .irr, par .many .irr, par .borrowed .leaf]
      (app (.const bad3 .val) [.irr, .case caseEq .irr #[v 0 .leaf] #[] .val] .leaf) .shared .leaf)])
    g2 in3 none true [g2, bad3],  -- L1 W1: borrowEscape before  -- L1: accepted
  fuelCase "finding 7: a call of six arguments, the third erased, at every fuel from 0 to 12"
    p7Defs gV in7 fuels0to12 true [gV, fV],
  fuelCase "finding 7, control: the erased parameter first" p7xDefs gXV in7x fuels0to12 true [gXV, fXV],
  runCase "finding 8: a unique list stored twice in one cell, the cell given away"
    [(dup, body [par .unique] (app (.const consumeR .val) [app (.const consR .val) [.irr, v 0, v 0]] .leaf)
      .shared .leaf)] dup oneList (some .revokedUse) false,
  runCase "finding 8: a unique list stored in a cell and in a cell inside it, the cell given away"
    [(dup2, body [par .unique] (app (.const consumeR .val) [app (.const consR .val)
      [.irr, v 0, app (.const consR .val) [.irr, v 0, app (.const nilR .val) [.irr] .imm]]] .leaf) .shared .leaf)]
    dup2 oneList (some .revokedUse) false,
  runCase "finding 8, control: two unique lists in one cell, the cell given away"
    [(pairOk, body [par .unique, par .unique]
      (app (.const consumeR .val) [app (.const consR .val) [.irr, v 1, v 0]] .leaf) .shared .leaf)]
    pairOk twoLists none true,
  runCase "finding 9: a closure capturing a borrowed list, applied, its result returned"
    [(g5, body [par .borrowed] (.letE (.value .many) .val (lam (par .many .leaf) (v 1) .shared .val)
      (app (v 0) [.natLit 0])))] g5 oneList (some .borrowEscape) false,
  runCase "finding 9, control: the list not borrowed"
    [(g5p, body [par] (.letE (.value .many) .val (lam (par .many .leaf) (v 1) .shared .val)
      (app (v 0) [.natLit 0])))] g5p oneList none true,
  runCase "finding 13: a function value applied to a borrowed list, then to its consumption"
    p13Defs use13 in13 (some .revokedUse) false [use13, kk],
  runCase "a partial application of a function value at a unique binder, called twice"
    (kcDefs ++ [(d1, body [par .many .val skU, par .unique] (.letE (.value .many) .val (app (v 1) [v 0] .val)
      (add (app (v 0) [.natLit 1] .leaf) (app (v 0) [.natLit 2] .leaf))) .shared .leaf)])
    d1 inD1 (some .revokedUse) false,
  runCase "a partial application of a once-only partial application, called twice"
    (kcDefs ++ [(d2, body [par .unique] (.letE (.value .many) .val (app (.const kc3 .val) [v 0] .val)
      (.letE (.value .many) .val (app (v 0) [.natLit 1] .val)
        (add (app (v 0) [.natLit 2] .leaf) (app (v 0) [.natLit 3] .leaf)))) .shared .leaf)])
    d2 oneList (some .revokedUse) false,
  -- refused since repair D though the runs are clean: the result's aliases include the moved
  -- argument (d1h) or the consumed once-only binding (d2h)
  runCase "a function value at a unique binder applied to all its arguments (refused, runs clean)"
    (kcDefs ++ [(d1h, body [par .many .val skU, par .unique] (app (v 1) [v 0, .natLit 1] .leaf) .shared .leaf)])
    d1h inD1 none false,
  runCase "a once-only partial application applied to all its remaining arguments (refused, runs clean)"
    (kcDefs ++ [(d2h, body [par .unique] (.letE (.value .many) .val (app (.const kc3 .val) [v 0] .val)
      (app (v 0) [.natLit 1, .natLit 2] .leaf)) .shared .leaf)])
    d2h oneList none false,
  runCase "a spine longer than the checker's depth left at it: a borrowed list stored in a @[shared] field"
    s6Defs g6 oneList (some .borrowEscape) false [g6] { depth := 6 },
  runCase "the same at the default depth" s6Defs g6 oneList (some .borrowEscape) false,
  runCase "the same, the list not borrowed, at depth 6" s6Defs g6p oneList none true [g6p] { depth := 6 },
  runCase "finding 10: a closure consuming its capture, lent to a body that calls it twice"
    (onceDefs ++ [(bad10, body [par .unique] (app (.const callTwice .val) [consumeClo] .leaf) .shared .leaf)])
    bad10 oneList (some .revokedUse) false [bad10, callTwice],
  runCase "finding 10: a closure consuming its capture, aliased by a let, both called"
    [(alias10, body [par .unique] (.letE (.value .many) .val consumeClo
      (.letE (.value .many) .val (v 0) (add (app (v 0) [.natLit 0] .leaf) (app (v 1) [.natLit 0] .leaf))))
      .shared .leaf)] alias10 oneList (some .revokedUse) false,
  runCase "finding 10, control: the closure passed to a once parameter"
    (onceDefs ++ [(ok10, body [par .unique] (app (.const callOnce .val) [consumeClo] .leaf) .shared .leaf)])
    ok10 oneList none true [ok10, callOnce],
  runCase "finding 11: a once parameter passed to a body that calls it twice"
    (onceDefs ++ [(h11, body [par .once .val arrowSk] (app (.const callTwice .val) [v 0] .leaf) .shared .leaf)])
    h11 oneFun (some .onceReentry) false [h11, callTwice],
  runCase "finding 11, control: a once parameter passed to a once parameter"
    (onceDefs ++ [(ok11, body [par .once .val arrowSk] (app (.const callOnce .val) [v 0] .leaf) .shared .leaf)])
    ok11 oneFun none true [ok11, callOnce],
  runCase "finding 12: a primitive's partial application holding a borrowed number, returned"
    [(addB, body [par .borrowed .leaf] (app (.const addR .val) [v 0 .leaf] .val) .shared .val arrowSk)]
    addB oneNat none true,  -- L1 W1: borrowEscape before  -- L1: accepted
  runCase "finding 12, control: the number not borrowed"
    [(addP, body [par .many .leaf] (app (.const addR .val) [v 0 .leaf] .val) .shared .val arrowSk)]
    addP oneNat none true,
  runCase "finding 16: a case's two extra arguments, the second consuming the first"
    (p16Defs ++ [(use16, body [par .many .val sk16, par .unique, par .many .imm]
      (.case caseE (v 0 .imm) #[v 2, v 2] #[v 1, app (.const consumeR .val) [v 1] .leaf] .leaf) .shared .leaf)])
    use16 in16 (some .revokedUse) false [use16, kk16],
  runCase "finding 16, control: the extra arguments a plain list and a number"
    (p16Defs ++ [(use16p, body [par .many .val sk16, par .many, par .many .imm]
      (.case caseE (v 0 .imm) #[v 2, v 2] #[v 1, .natLit 1] .leaf) .shared .leaf)])
    use16p in16 none true [use16p, kk16],
  runCase "a once parameter stored in a cell, the cell lent to a body that calls the field twice"
    [useBoxDef, (bad11b, body [par .once .val arrowSk] (app (.const useBox .val) [app (.const boxR .val) [v 0]] .leaf)
      .shared .leaf)] bad11b oneFun (some .onceReentry) false [bad11b, useBox],
  runCase "the same, the parameter plain"
    [useBoxDef, (ok11b, body [par .many .val arrowSk] (app (.const useBox .val) [app (.const boxR .val) [v 0]] .leaf)
      .shared .leaf)] ok11b oneFun none true [ok11b, useBox],
  runCase "a once parameter returned by a case alternative, the case's value lent to a body that calls it twice"
    (onceDefs ++ p16Defs ++ [(retAlt, body [par .once .val arrowSk, par .many .imm] retAltBody .shared .leaf)])
    retAlt funAndE0 (some .onceReentry) false,
  runCase "the same, the parameter plain"
    (onceDefs ++ p16Defs ++ [(retAltP, body [par .many .val arrowSk, par .many .imm] retAltBody .shared .leaf)])
    retAltP funAndE0 none true,
  runCase "a once parameter returned, the result called twice by the caller"
    [(retF, body [par .once .val arrowSk] (v 0) .shared .val arrowSk),
     (useRet, body [par .once .val arrowSk] (useRetBody retF) .shared .leaf)]
    useRet oneFun (some .onceReentry) false [useRet, retF],
  runCase "the same, the parameter plain"
    [(retP, body [par .many .val arrowSk] (v 0) .shared .val arrowSk),
     (useRetP, body [par .many .val arrowSk] (useRetBody retP) .shared .leaf)]
    useRetP oneFun none true [useRetP, retP],
  runCase "a once parameter passed to two once parameters"
    (onceDefs ++ [(twiceOnce, body [par .once .val arrowSk] twiceOnceBody .shared .leaf)])
    twiceOnce oneFun (some .onceReentry) false [twiceOnce, callOnce],
  runCase "the same, the parameter plain"
    (onceDefs ++ [(twiceOnceP, body [par .many .val arrowSk] twiceOnceBody .shared .leaf)])
    twiceOnceP oneFun none true [twiceOnceP, callOnce],
  runCase "finding 17: a borrowed number bound at a unique let, returned" oDefs u17a oneNat none true,  -- L1 W1: borrowEscape before  -- L1: accepted
  runCase "finding 17, control: the number not borrowed" oDefs u17ap oneNat none true,
  runCase "finding 17: a borrowed number through a unique result of class leaf" oDefs u17b oneNat
    none true [u17b, idU],  -- L1 W1: borrowEscape before  -- L1: accepted
  runCase "finding 17: a borrowed number through a polymorphic unique result" oDefs u17c oneNat
    none true [u17c, idUP],  -- L1 W1: borrowEscape before  -- L1: accepted
  runCase "finding 17, control: the number not borrowed" oDefs u17cp oneNat none true [u17cp, idUP],
  runCase "finding 17: a borrowed wrapper of a number matched, its field bound unique and returned" oDefs u17d oneNat
    none true,  -- L1 W1: borrowEscape before  -- L1: accepted
  runCase "finding 17, control: the wrapper not borrowed" oDefs u17dp oneNat none true,
  runCase "finding 18: a borrowed list stored in a @[shared] field by a callee, projected"
    [mkSBDef, (leak18, body [par .borrowed] projSB)] leak18 oneList (some .borrowEscape) false [leak18, mkSB],
  runCase "finding 18, control: the list not borrowed"
    [mkSBDef, (leak18p, body [par] projSB)] leak18p oneList none true [leak18p, mkSB],
  runCase "finding 18: the same field matched"
    [mkSBDef, (leak18m, body [par .borrowed] matchSB)] leak18m oneList (some .borrowEscape) false [leak18m, mkSB],
  runCase "finding 18, control: the list not borrowed"
    [mkSBDef, (leak18mp, body [par] matchSB)] leak18mp oneList none true [leak18mp, mkSB],
  runCase "a borrowed list retained by a call whose result is unique"
    (uDefs ++ [(leakU, body [par .borrowed] isSBmk .shared .imm)]) leakU oneList (some .borrowEscape) false
    [leakU, mkSBU, isSB],
  runCase "the same, the list unique (mkSBUU)"
    (uDefs ++ [(leakUp, body [par .unique] isSBmkU .shared .imm)]) leakUp oneList none true [leakUp, mkSBUU, isSB],
  stuckCase "finding 15: an input cell's Nat field holding a list, read by a case" p15Defs g15 in15 true [g15, mkK],
  runCase "finding 15, control: a well-typed input" p15Defs g15 in15ok none true [g15, mkK]
]

-- END COPY

end SuiteFindings

/-! ## Part 2: the findings (MT's encodings, `Findings.lean` at 3c673bc38) -/

/-! ### Finding 1: `noLeaf` true for `Nat` -/

def idN := mem 300
def g4 := mem 301
def g4b := mem 341

def p1 (noLeafIdN : Bool) : Prog := prog [
  (idN, body [par .many .leaf .data noLeafIdN] (v 0 .leaf) .shared .leaf),
  (g4, body [par .borrowed .leaf] (app (.const idN .val) [v 0 .leaf] .leaf) .shared .leaf),
  -- `g4b (@[borrowed] n : Nat) : @[borrowed] Nat := idN n`
  (g4b, body [par .borrowed .leaf] (app (.const idN .val) [v 0 .leaf] .leaf) .borrowed .leaf)]

def f1Cases : List Case := [
  -- REPAIR A: accepted as landed
  { label := "F1 g4, idN's parameter noLeaf := true", P := p1 true, seed := g4, inp := oneNat, toCheck := [g4],
    verdict := .accept, run := [(0, .value)] },  -- L1 W1: borrowEscape before  -- L1: accepted
  { label := "F1 control: noLeaf := false", P := p1 false, seed := g4, inp := oneNat, toCheck := [g4],
    verdict := .accept, run := [(0, .value)] },  -- L1 W1: borrowEscape before  -- L1: accepted
  { label := "F1 control: the result returned borrowed", P := p1 true, seed := g4b, inp := oneNat, toCheck := [g4b],
    verdict := .accept, run := [(0, .value)] }]

def must {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

/-- Finding 1 on the real records: the prelude's and evidence records, the default role table,
one hand-built record `idN : Nat → Nat := fun n => n`. `expectNoLeaf`: what the reading claims
of `Nat` (true as landed). -/
def finding1b (t : IO.Ref Tally) (expectNoLeaf : Bool) : IO Unit := do
  let tbl ← must "defaultTable" Ix.Kernel.Reader.defaultTable
  let recs ← must "preludeRecords" Ix.Kernel.Reader.preludeRecords
  let evid ← must "evidenceRecords" Ix.Kernel.Reader.evidenceRecords
  let blobs ← must "evidenceBlobs" Ix.Kernel.Reader.evidenceBlobs
  let some natA := tbl.addressOf? .nat | throw (IO.userError "no nat role")
  let idNA := addr 250
  let idNDef : Ixon.Definition :=
    { kind := Ix.DefKind.defn, safety := Ix.DefinitionSafety.safe, lvls := 0,
      typ := Ixon.Expr.leanAll (.ref 0 #[]) (.ref 0 #[]), value := Ixon.Expr.leanLam (.ref 0 #[]) (.var 0) }
  let idNRec : Ixon.Constant :=
    withSection { info := Ixon.ConstantInfo.defn idNDef, sharing := #[], refs := #[natA], univs := #[] }
  let base : Ix.Kernel.Reader.Store := fun a =>
    ((recs.find? (·.1 == a)).map (·.2)) <|> ((evid.find? (·.1 == a)).map (·.2))
  let store : Ix.Kernel.Reader.Store := fun a => if a == idNA then some idNRec else base a
  let blob : Address → Option ByteArray := fun a => blobs.lookup a
  let s : Subject := { table := tbl, store, blob, seeds := [idNA] }
  let rd := Reading.make s
  let x ← must "rcx idN" (rd.rcx noClasses (.member idNA 0))
  let nl := x.noLeafType (.ref 0 #[])
  check1 t "F1b noLeafType at the record's `Nat`" (nl == expectNoLeaf) s!"{nl} (expected {expectNoLeaf})"
  match rd.readDef noClasses #[] true (.member idNA 0) with
  | .ok (.body ps ..) =>
    let got := ps.toList.map (·.noLeaf)
    check1 t "F1b readDef idN: its parameter's noLeaf" (got == [expectNoLeaf]) s!"{got}"
  | .ok _ => check1 t "F1b readDef idN" false "not a body"
  | .error e => check1 t "F1b readDef idN" false s!"fails: {e}"
  match tbl.addressOf? .natRec with
  | none => check1 t "F1b Nat.rec" false "no natRec role"
  | some recA =>
    let rd2 := Reading.make { s with seeds := [recA] }
    match Ix.Kernel.Reader.resolve store recA with
    | none => check1 t "F1b Nat.rec" false "does not resolve"
    | some rr =>
      match rd2.readDef noClasses #[] false rr with
      | .ok (.stuck ps _ _ _) =>
        let got := ps.toList.map (·.noLeaf)
        let want := if expectNoLeaf then [true, false, true, true] else [false, false, false, false]
        check1 t "F1b Nat.rec's interface: noLeaf per parameter" (got == want) s!"{got}"
      | .ok _ => check1 t "F1b Nat.rec" false "not stuck"
      | .error e => check1 t "F1b Nat.rec" false s!"readDef fails: {e}"

/-! ### Finding 2: `noLeaf` on a function type -/

def app1 := mem 302
def g3 := mem 303
def g3p := mem 342

def p2 (noLeafApp1 : Bool) : Prog := prog [
  (app1, body [par .many .val arrowSk noLeafApp1] (app (v 0) [.natLit 0] .leaf) .shared .leaf),
  (g3, body [par .borrowed .leaf] (app (.const app1 .val) [lam (par .many .leaf) (v 1 .leaf) .shared .leaf] .leaf)
    .shared .leaf),
  -- `g3p (n : Nat) : Nat := app1 (fun _ => n)`
  (g3p, body [par .many .leaf] (app (.const app1 .val) [lam (par .many .leaf) (v 1 .leaf) .shared .leaf] .leaf)
    .shared .leaf)]

def f2Cases : List Case := [
  -- REPAIR A: accepted as landed
  { label := "F2 g3, app1's parameter noLeaf := true", P := p2 true, seed := g3, inp := oneNat,
    toCheck := [g3, app1], verdict := .accept, run := [(0, .value)] },  -- L1 W1: borrowEscape before  -- L1: accepted
  { label := "F2 control: noLeaf := false", P := p2 false, seed := g3, inp := oneNat, toCheck := [g3, app1],
    verdict := .accept, run := [(0, .value)] },  -- L1 W1: borrowEscape before  -- L1: accepted
  { label := "F2 control: the captured number not borrowed", P := p2 true, seed := g3p, inp := oneNat,
    toCheck := [g3p, app1], verdict := .accept, run := [(0, .value)] }]

/-! ### Finding 3: an absurd hypothesis -/

def EqI := mem 6
def reflR := ctr 6 0
def caseEq : CaseInfo := { ind := EqI, arity := 4, major := 2, alts := #[{ alt := 3, args := #[] }] }
def idR := mem 308
def bad3 := mem 309
def g2 := mem 310

def p3 : Prog := prog [
  (EqI, .ind #[reflR]), (reflR, .ctor EqI 0 2 #[]),
  (idR, body [par .many .irr, par] (v 0)),
  (bad3, body [par .many .irr, parL] (.case caseEq .irr #[app (.const idR .val) [.irr, v 0]] #[] .leaf) .shared .leaf),
  (g2, body [par .many .irr, par .many .irr, par .borrowed .leaf]
    (app (.const bad3 .val) [.irr, .case caseEq .irr #[v 0 .leaf] #[] .val] .leaf) .shared .leaf)]

def in3 : Heap × List Val := let (b, n) := ({} : HB).alloc (.num 7); (b.heap, [.imm .irr, .imm .irr, n])

def f3Cases : List Case := [
  -- REPAIR A: accepted as landed
  { label := "F3 g2 (a cast under an absurd hypothesis)", P := p3, seed := g2, inp := in3, toCheck := [g2, bad3],
    verdict := .accept, run := [(0, .oof), (20, .value)] },  -- L1 W1: borrowEscape before  -- L1: accepted
  { label := "F3 control: bad on a real list", P := p3, seed := bad3, inp := irrAndList, toCheck := [bad3],
    verdict := .accept, run := [(0, .stuck)] }]

/-! ### Finding 4: the oracle's program (Po) against the canonical one (Pc), at the program level -/

def Wi := mem 7
def wR := ctr 7 0
def caseW : CaseInfo := { ind := Wi, arity := 2, major := 0, alts := #[{ alt := 1, args := #[.field 0, .field 1] }] }
def leak4 := mem 311

def po4 : Prog := prog [
  (Wi, .ind #[wR]), (wR, .ctor Wi 0 0 #[fld .leaf, fld .val]),
  (leak4, body [par .borrowed .leaf, par] (.case caseW (app (.const wR .val) [v 1 .leaf, v 0])
    #[lam (par .many .leaf) (lam par (v 1 .leaf) .shared .leaf) .shared .leaf] #[] .leaf) .shared .leaf)]

def pc4 : Prog := prog [
  (Wi, .ind #[wR]), (wR, .ctor Wi 0 0 #[fld .leaf, fld .irr]),
  (leak4, body [par .borrowed .leaf, par .many .irr] (.case caseW (app (.const wR .val) [v 1 .leaf, .irr] .leaf)
    #[lam (par .many .leaf) (lam (par .many .irr) (v 1 .leaf) .shared .leaf) .shared .leaf] #[] .leaf) .shared .leaf)]

def in4 : Heap × List Val := let (b, n) := ({} : HB).alloc (.num 7); (b.heap, [n, .imm .irr])

def f4Cases : List Case := [
  -- the checker's program: its run is clean (the class gap is between two programs, finding 4's point)
  { label := "F4 Po (the oracle's program at depth 1)", P := po4, seed := leak4, inp := in4, toCheck := [leak4],
    verdict := .accept, run := [(0, .value)] },
  { label := "F4 Pc (the canonical program)", P := pc4, seed := leak4, inp := in4, toCheck := [leak4],
    verdict := .accept, run := [(0, .value)] }]  -- L1 W1: borrowEscape before  -- L1: accepted

def former (k : Nat) : Ix.Kernel.Expr .anon :=
  (List.range k).foldl (fun acc _ => .forallE (.sort (.succ .zero)) acc default) (.sort (.succ .zero))

/-- The oracle at its depth limit (repair L): a k-ary type former needs depth k + 1 to be found
`irr`; below that the oracle declines (as landed it answered `val`, finding 4). `expect`: `none` a
decline, `some c` the class. -/
def finding4oracle (t : IO.Ref Tally) : IO Unit := do
  let sh : Ix.Kernel.Key .anon → Option (List CtorShape) := fun _ => none
  for (k, d, expect) in [(1, 1, none), (1, 2, some Cls.irr), (16, 16, none), (16, 17, some Cls.irr),
      (17, 17, none)] do
    let c := oTypeClass Ix.Kernel.Env.empty sh {} d [] 0 (former k)
    let ok := match c, expect with
      | .error e, none => e.startsWith "decline:"
      | .ok x, some y => x == y
      | _, _ => false
    let cs := match c with | .ok x => s!"ok {repr x}" | .error e => s!"error {e}"
    check1 t s!"F4 oracle: oTypeClass at depth {d} of a {k}-ary former" ok cs
  -- the default limits (depth 16): the classifier the checker uses
  let cl := oracleClassifier Ix.Kernel.Env.empty sh {}
  let c := cl.type 0 (former 16)
  check1 t "F4 oracle: the checker's classifier at its default depth, a 16-ary former"
    (match c with | .error e => e.startsWith "decline:" | .ok _ => false)
    (match c with | .ok x => s!"ok {repr x}" | .error e => s!"error {e}")

/-! ### Finding 5: an extern stores a confined argument in a `@[shared]` field -/

def mkS := mem 312
def leak5 := mem 313
def leak5c := mem 314

def p5 : Prog := prog [
  (mkS, .extern #[par] .shared .val .data),
  (leak5, body [par .borrowed] (.proj S 0 (app (.const mkS .val) [v 0]) .val)),
  (leak5c, body [par .borrowed] (.proj S 0 (app (.const sboxR .val) [v 0]) .val))]

def extS : ExternOracle := fun r args h =>
  if r == mkS then
    match args with
    | [a] => some ({ h with objs := h.objs.push ⟨.ctor sboxR #[a], h.nextCap⟩, nextCap := h.nextCap + 1 },
        .ref h.objs.size h.nextCap [])
    | _ => none
  else none

def f5Cases : List Case := [
  { label := "F5 leak5 (extern mkS)", P := p5, ext := extS, seed := leak5, inp := oneList, toCheck := [leak5],
    verdict := .refuse "borrowEscape", run := [(0, .vio .borrowEscape)] },  -- REPAIR P: accepted before
  { label := "F5 control: SBox.mk itself", P := p5, ext := extS, seed := leak5c, inp := oneList,
    toCheck := [leak5c], verdict := .refuse "borrowEscape", run := [(0, .vio .borrowEscape)] }]

/-! ### Finding 6: `check` accepts a store that does not read -/

def readName : Except String Prog → String
  | .ok P => s!"reads ({P.defs.size} constants)"
  | .error e => s!"does not read: {e}"

def verdictLong : Verdict → String
  | .accept n fp => s!"accept (checked {n}, fastPath {fp})"
  | v => verdictName v

/-- `brokenAccepted`: whether `check` (as landed) accepts the stores that do not read. -/
def finding6 (t : IO.Ref Tally) (brokenAccepted : Bool) : IO Unit := do
  let table : Ix.Kernel.RoleTable := { version := 0, bound := #[], evidence := #[] }
  let mkAx (ty : Ixon.Expr) : Ixon.Constant :=
    { info := .axio ⟨false, 0, ty⟩, sharing := #[], refs := #[], univs := #[.zero] }
  let plain := mkAx (.sort 0)
  let broken := mkAx (.ref 0 #[])
  let mk (c : Ixon.Constant) : Subject :=
    { table, store := fun a => if a == addr 200 then some c else none, seeds := [addr 200] }
  let vp := check {} Ix.Kernel.Env.empty (mk plain)
  check1 t "F6 control: `plain` (type Sort 0) on the fast path" (match vp with | .accept 0 true => true | _ => false)
    s!"{verdictLong vp}; readProg: {readName (readProg (mk plain) noClasses)}"
  let vb := check {} Ix.Kernel.Env.empty (mk broken)
  let rb := readProg (mk broken) noClasses
  check1 t "F6 fast path: a type with a reference out of range"
    (vb.isAccept == brokenAccepted && match rb with | .error _ => true | .ok _ => false)
    s!"{verdictLong vb}; readProg: {readName rb}"
  let aDef : Ixon.Definition :=
    { kind := Ix.DefKind.defn, safety := Ix.DefinitionSafety.safe, lvls := 0,
      typ := Ixon.Expr.all (.sort 0) (.sort 0), value := Ixon.Expr.lam (.sort 0) (.var 0) }
  -- v5: the erased binder's mode is in the section (type root 0, value root 1, node 0 each)
  let aRec : Ixon.Constant :=
    withSection { info := Ixon.ConstantInfo.defn aDef, sharing := #[], refs := #[], univs := #[.zero] }
      (fun _ _ _ => { input := .erased })
  let s2 : Subject :=
    { table, store := fun a => if a == addr 201 then some aRec else if a == addr 200 then some broken else none,
      seeds := [addr 201, addr 200] }
  let v2 := check {} Ix.Kernel.Env.empty s2
  check1 t "F6 slow path: a moded seed beside the broken axiom" (v2.isAccept == brokenAccepted)
    s!"{verdictLong v2}; readProg: {readName (readProg s2 noClasses)}"
  let s3 : Subject := { s2 with seeds := [addr 201] }
  let v3 := check {} Ix.Kernel.Env.empty s3
  check1 t "F6 slow path control: the moded seed alone" (match v3 with | .accept 1 false => true | _ => false)
    s!"{verdictLong v3}; readProg: {readName (readProg s3 noClasses)}"

/-! ### Finding 7: `collect` cut by fuel -/

def fR := mem 304
def gR := mem 305
def fX := mem 306
def gX := mem 307

def six : List Param :=
  [par .many .leaf, par .many .leaf, par .erased .leaf, par .many .leaf, par .many .leaf, par .many .leaf]
def sixX : List Param :=
  [par .erased .leaf, par .many .leaf, par .many .leaf, par .many .leaf, par .many .leaf, par .many .leaf]

def p7 : Prog := prog [
  (fR, body six (v 5 .leaf) .shared .leaf),
  (gR, body six (app (.const fR .val) [v 5 .leaf, v 4 .leaf, v 3 .leaf, v 2 .leaf, v 1 .leaf, v 0 .leaf] .leaf)
    .shared .leaf)]

def p7x : Prog := prog [
  (fX, body sixX (v 4 .leaf) .shared .leaf),
  (gX, body sixX (app (.const fX .val) [v 5 .leaf, v 4 .leaf, v 3 .leaf, v 2 .leaf, v 1 .leaf, v 0 .leaf] .leaf)
    .shared .leaf)]

def in7 : Heap × List Val :=
  let (b, n1) := ({} : HB).alloc (.num 1)
  let (b, n2) := b.alloc (.num 2)
  let (b, n3) := b.alloc (.num 3)
  let (b, n4) := b.alloc (.num 4)
  let (b, n5) := b.alloc (.num 5)
  (b.heap, [n1, n2, .imm .irr, n3, n4, n5])

def in7x : Heap × List Val :=
  let (b, n1) := ({} : HB).alloc (.num 1)
  let (b, n2) := b.alloc (.num 2)
  let (b, n3) := b.alloc (.num 3)
  let (b, n4) := b.alloc (.num 4)
  let (b, n5) := b.alloc (.num 5)
  (b.heap, [.imm .irr, n1, n2, n3, n4, n5])

def fV := mem 335
def gV := mem 336

/-- The corrected program: the erased parameter at `List Nat` (class `val`). -/
def sixV : List Param :=
  [par .many .leaf, par .many .leaf, par .erased .val (.dataApp .data .data) true, par .many .leaf, par .many .leaf,
   par .many .leaf]

def p7v : Prog := prog [
  (fV, body sixV (v 5 .leaf) .shared .leaf),
  (gV, body sixV (app (.const fV .val) [v 5 .leaf, v 4 .leaf, v 3, v 2 .leaf, v 1 .leaf, v 0 .leaf] .leaf) .shared .leaf)]

def fXV := mem 343
def gXV := mem 344

/-- The control of the corrected program: the erased `List Nat` parameter first. -/
def sixXV : List Param :=
  [par .erased .val (.dataApp .data .data) true, par .many .leaf, par .many .leaf, par .many .leaf, par .many .leaf,
   par .many .leaf]

def p7xv : Prog := prog [
  (fXV, body sixXV (v 4 .leaf) .shared .leaf),
  (gXV, body sixXV (app (.const fXV .val) [v 5, v 4 .leaf, v 3 .leaf, v 2 .leaf, v 1 .leaf, v 0 .leaf] .leaf)
    .shared .leaf)]

-- REPAIR B: as landed, every program below was out of fuel at 0 to 5 and the first two ended
-- in `erasedRead` at fuels 6 and 7 (a value from 8; the controls out of fuel to 7, a value from 8)
def f7Cases : List Case := [
  { label := "F7v x : List Nat erased at position 2", P := p7v, seed := gV, inp := in7, toCheck := [gV, fV],
    verdict := .accept, fuels := fuels0to12, run := [(0, .oof), (6, .value)] },
  { label := "F7v control: the erased parameter first", P := p7xv, seed := gXV, inp := in7x, toCheck := [gXV, fXV],
    verdict := .accept, fuels := fuels0to12, run := [(0, .oof), (6, .value)] },
  -- the first encoding: no input meets `InputsOk` (an erased parameter of class leaf)
  { label := "F7 x : Nat erased at position 2 (its input admissible since K)", P := p7, seed := gR, inp := in7,
    toCheck := [gR, fR], verdict := .accept, fuels := fuels0to12,
    run := [(0, .oof), (6, .value)] },  -- REPAIR K: no admissible input before
  { label := "F7 control: the erased parameter first", P := p7x, seed := gX, inp := in7x, toCheck := [gX, fX],
    verdict := .accept, fuels := fuels0to12, run := [(0, .oof), (6, .value)] }]  -- REPAIR K: as above

/-! ### Finding 8: a unique value stored twice in one cell -/

def dup := mem 315
def deep8 := mem 316
def dup2 := mem 345
def pairOk := mem 346

def p8 : Prog := prog [
  (dup, body [par .unique] (app (.const consumeR .val) [app (.const consR .val) [.irr, v 0, v 0]] .leaf) .shared .leaf),
  (deep8, body [par .unique] (onList (v 0) (.natLit 0)
      (add (app (.const consumeR .val) [app (.const consR .val) [.irr, v 1, v 0]] .leaf) (lenOf (v 0))) .val .leaf)
    .shared .leaf),
  -- `dup2 (@[unique] x : List Nat) : Nat := consume [x, x]`, the second through a cell of its own
  (dup2, body [par .unique] (app (.const consumeR .val) [app (.const consR .val)
    [.irr, v 0, app (.const consR .val) [.irr, v 0, app (.const nilR .val) [.irr] .imm]]] .leaf) .shared .leaf),
  -- `pairOk (@[unique] x y : List Nat) : Nat := consume (x :: y)`
  (pairOk, body [par .unique, par .unique] (app (.const consumeR .val) [app (.const consR .val) [.irr, v 1, v 0]] .leaf)
    .shared .leaf)]

def twoLists : Heap × List Val :=
  let (b, xs) := ({} : HB).list [1, 2]
  let (b, ys) := b.list [3]
  (b.heap, [xs, ys])

def f8Cases : List Case := [
  -- REPAIR C: accepted as landed
  { label := "F8 dup: consume (x :: x)", P := p8, seed := dup, inp := oneList, toCheck := [dup],
    verdict := .refuse "revokedUse: a value that may be shared, at a unique position", run := [(0, .vio .revokedUse)] },
  -- REPAIR C: accepted as landed
  { label := "F8 dup2: consume [x, x]", P := p8, seed := dup2, inp := oneList, toCheck := [dup2],
    verdict := .refuse "revokedUse: a value that may be shared, at a unique position", run := [(0, .vio .revokedUse)] },
  { label := "F8 control: their `deep`", P := p8, seed := deep8, inp := oneList, toCheck := [deep8],
    verdict := .refuse "revokedUse", run := [(0, .oof), (20, .vio .revokedUse)] },
  { label := "F8 control: consume (x :: y), two unique lists", P := p8, seed := pairOk, inp := twoLists,
    toCheck := [pairOk], verdict := .accept, run := [(0, .valOrOof), (20, .value)] }]

/-! ### Finding 9: `applyValue` drops the function's regions -/

def g5 := mem 317
def g5c := mem 318
def g5p := mem 353

def p9 : Prog := prog [
  (g5, body [par .borrowed] (.letE (.value .many) .val (lam (par .many .leaf) (v 1) .shared .val) (app (v 0) [.natLit 0]))),
  (g5c, body [par .borrowed] (lam (par .many .leaf) (v 1) .shared .val) .shared .val arrowSk),
  -- `g5p (xs : List Nat) : List Nat := let f := fun _ => xs; f 0`
  (g5p, body [par] (.letE (.value .many) .val (lam (par .many .leaf) (v 1) .shared .val) (app (v 0) [.natLit 0])))]

def f9Cases : List Case := [
  -- REPAIR D: accepted as landed
  { label := "F9 g5: let f := fun _ => xs; f 0", P := p9, seed := g5, inp := oneList, toCheck := [g5],
    verdict := .refuse "borrowEscape", run := [(0, .vio .borrowEscape)] },
  { label := "F9 control: the closure returned", P := p9, seed := g5c, inp := oneList, toCheck := [g5c],
    verdict := .refuse "borrowEscape", run := [(0, .vio .borrowEscape)] },
  { label := "F9 control: xs not borrowed", P := p9, seed := g5p, inp := oneList, toCheck := [g5p],
    verdict := .accept, run := [(0, .valOrOof), (20, .value)] }]

/-! ### Two more, found while writing repair D (by reading; run): a partial application of a
function value holding a value moved into it is once-only, and the checker reused it

`kc17 (@[unique] a : List Nat) (n : Nat) : Nat := n`; `kc3 (@[unique] a : List Nat) (b c : Nat) : Nat := b`.
* D1 `d1 (k : (@[unique] a : List Nat) → Nat → Nat) (@[unique] x : List Nat) : Nat := let h := k x; h 1 + h 2`:
  `k x` is a partial application holding `x` (transferred into it); its first call transfers `x`
  again, so its second call is `revokedUse`.
* D2 `d2 (@[unique] x : List Nat) : Nat := let h := kc3 x; let h2 := h 1; h2 2 + h2 3`: `h` is
  once-only (`papVal`), but `h2 := h 1` is a partial application holding the same moved value and
  was not once-only.
Repair D (r2) refuses both, because the result's aliases include the moved argument (D1) or the
consumed once-only binding (D2), which are dead. The same dead alias refuses the honest single
uses D1' `k x 1` and D2' `let h := kc3 x; h 1 2`, which run to a value: a cost of r2 as written. -/

def kc17 := mem 347
def d1 := mem 348
def d1h := mem 349
def kc3 := mem 350
def d2 := mem 351
def d2h := mem 352

def skU : Skel := .arrow .unique .data .shared (.arrow .many .data .shared .data)

def pD : Prog := prog [
  (kc17, body [par .unique, par .many .leaf] (v 0 .leaf) .shared .leaf),
  (kc3, body [par .unique, par .many .leaf, par .many .leaf] (v 1 .leaf) .shared .leaf),
  (d1, body [par .many .val skU, par .unique] (.letE (.value .many) .val (app (v 1) [v 0] .val)
    (add (app (v 0) [.natLit 1] .leaf) (app (v 0) [.natLit 2] .leaf))) .shared .leaf),
  (d1h, body [par .many .val skU, par .unique] (app (v 1) [v 0, .natLit 1] .leaf) .shared .leaf),
  (d2, body [par .unique] (.letE (.value .many) .val (app (.const kc3 .val) [v 0] .val)
    (.letE (.value .many) .val (app (v 0) [.natLit 1] .val)
      (add (app (v 0) [.natLit 2] .leaf) (app (v 0) [.natLit 3] .leaf)))) .shared .leaf),
  (d2h, body [par .unique] (.letE (.value .many) .val (app (.const kc3 .val) [v 0] .val)
    (app (v 0) [.natLit 1, .natLit 2] .leaf)) .shared .leaf)]

def inD1 : Heap × List Val :=
  let (b, xs) := ({} : HB).list [1, 2]
  let (b, k) := b.alloc (.pap kc17 #[])
  (b.heap, [k, xs])

def dCases : List Case := [
  -- REPAIR D: accepted as landed
  { label := "D1 let h := k x; h 1 + h 2 (k's binder unique)", P := pD, seed := d1, inp := inD1, toCheck := [d1],
    verdict := .refuse "revokedUse", run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  -- REPAIR D: accepted as landed; refused now, its run a value (cost of r2)
  { label := "D1' k x 1 (cost: refused, runs clean)", P := pD, seed := d1h, inp := inD1, toCheck := [d1h],
    verdict := .refuse "revokedUse", run := [(0, .valOrOof), (100000, .value)] },
  -- REPAIR D: accepted as landed
  { label := "D2 let h := kc3 x; let h2 := h 1; h2 2 + h2 3", P := pD, seed := d2, inp := oneList,
    toCheck := [d2], verdict := .refuse "revokedUse",
    run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  -- REPAIR D: accepted as landed; refused now, its run a value (cost of r2)
  { label := "D2' let h := kc3 x; h 1 2 (cost: refused, runs clean)", P := pD, seed := d2h, inp := oneList,
    toCheck := [d2h], verdict := .refuse "revokedUse", run := [(0, .valOrOof), (100000, .value)] }]

/-! ### Findings 10 and 11: once -/

def callTwice := mem 319
def bad10 := mem 320
def alias10 := mem 321
def capOnce10 := mem 322
def h11 := mem 323
def twiceCall11 := mem 324
def callOnce := mem 357
def ok10 := mem 358
def ok11 := mem 359
def useBox := mem 360
def bad11b := mem 361

def p10 : Prog := prog [
  (callTwice, body [par .many .val arrowSk true] (add (app (v 0) [.natLit 0] .leaf) (app (v 0) [.natLit 1] .leaf))
    .shared .leaf),
  (bad10, body [par .unique] (app (.const callTwice .val)
    [lam (par .many .leaf) (app (.const consumeR .val) [v 1] .leaf) .shared .leaf] .leaf) .shared .leaf),
  (alias10, body [par .unique] (.letE (.value .many) .val
    (lam (par .many .leaf) (app (.const consumeR .val) [v 1] .leaf) .shared .leaf)
    (.letE (.value .many) .val (v 0) (add (app (v 0) [.natLit 0] .leaf) (app (v 1) [.natLit 0] .leaf)))) .shared .leaf),
  (capOnce10, body [par .unique]
    (.letE (.value .many) .val (lam (par .many .leaf) (app (.const consumeR .val) [v 1] .leaf) .shared .leaf)
      (add (app (v 0) [.natLit 0] .leaf) (app (v 0) [.natLit 1] .leaf))) .shared .leaf),
  (h11, body [par .once .val arrowSk] (app (.const callTwice .val) [v 0] .leaf) .shared .leaf),
  (twiceCall11, body [par .once .val arrowSk]
    (add (app (v 0) [.natLit 1] .leaf) (app (v 0) [.natLit 2] .leaf)) .shared .leaf),
  -- `callOnce (@[once] f : Nat → Nat) : Nat := f 0`
  (callOnce, body [par .once .val arrowSk] (app (v 0) [.natLit 0] .leaf) .shared .leaf),
  -- `ok10 (@[unique] xs) : Nat := callOnce (fun _ => consume xs)`; `ok11 (@[once] f) : Nat := callOnce f`
  (ok10, body [par .unique] (app (.const callOnce .val)
    [lam (par .many .leaf) (app (.const consumeR .val) [v 1] .leaf) .shared .leaf] .leaf) .shared .leaf),
  (ok11, body [par .once .val arrowSk] (app (.const callOnce .val) [v 0] .leaf) .shared .leaf),
  -- `useBox (b : Box (Nat → Nat)) : Nat := b.1 0 + b.1 1`; `bad11b (@[once] f) : Nat := useBox ⟨f⟩`
  (useBox, body [par] (add (app (.proj B 0 (v 0) .val) [.natLit 0] .leaf) (app (.proj B 0 (v 0) .val) [.natLit 1] .leaf))
    .shared .leaf),
  (bad11b, body [par .once .val arrowSk] (app (.const useBox .val) [app (.const boxR .val) [v 0]] .leaf) .shared .leaf)]

def f10Cases : List Case := [
  -- REPAIR E: accepted as landed
  { label := "F10a bad10: a once-only closure lent to callTwice", P := p10, seed := bad10, inp := oneList,
    toCheck := [bad10, callTwice], verdict := .refuse "onceReentry",
    run := [(0, .oof), (20, .vio .revokedUse)] },
  -- REPAIR E: accepted as landed
  { label := "F10b alias10: a once-only closure aliased by a let", P := p10, seed := alias10, inp := oneList,
    toCheck := [alias10], verdict := .refuse "revokedUse", run := [(0, .oof), (20, .vio .revokedUse)] },
  { label := "F10 control: their `capOnce`", P := p10, seed := capOnce10, inp := oneList, toCheck := [capOnce10],
    verdict := .refuse "revokedUse", run := [(0, .oof), (20, .vio .revokedUse)] },
  { label := "F10 control: the once-only closure passed to a once parameter", P := p10, seed := ok10, inp := oneList,
    toCheck := [ok10, callOnce], verdict := .accept, run := [(0, .valOrOof), (100000, .value)] }]

def f11Cases : List Case := [
  -- REPAIR E: accepted as landed
  { label := "F11 h11: a once binding passed to callTwice", P := p10, seed := h11, inp := oneFun,
    toCheck := [h11, callTwice], verdict := .refuse "onceReentry", run := [(0, .oof), (20, .vio .onceReentry)] },
  { label := "F11 control: their `once: called twice`", P := p10, seed := twiceCall11, inp := oneFun,
    toCheck := [twiceCall11], verdict := .refuse "onceReentry", run := [(0, .oof), (20, .vio .onceReentry)] },
  { label := "F11 control: the once binding passed to a once parameter", P := p10, seed := ok11, inp := oneFun,
    toCheck := [ok11, callOnce], verdict := .accept, run := [(0, .valOrOof), (100000, .value)] }]

/-! ### Finding 12: a primitive's partial application -/

def addB := mem 325
def addBc := mem 326
def addP := mem 362
def addBb := mem 363

def p12 : Prog := prog [
  (addB, body [par .borrowed .leaf] (app (.const addR .val) [v 0 .leaf] .val) .shared .val arrowSk),
  (addBc, body [par .borrowed .leaf] (app (.const consR .val) [.irr, v 0 .leaf] .val) .shared .val arrowSk),
  -- `addP (n : Nat) : Nat → Nat := Nat.add n`
  (addP, body [par .many .leaf] (app (.const addR .val) [v 0 .leaf] .val) .shared .val arrowSk),
  -- `addBb (@[borrowed] n : Nat) : Nat := let g := Nat.add n; g 1`
  (addBb, body [par .borrowed .leaf] (.letE (.value .many) .val (app (.const addR .val) [v 0 .leaf] .val)
    (app (v 0) [.natLit 1] .leaf)) .shared .leaf)]

def f12Cases : List Case := [
  -- REPAIR F: accepted as landed
  { label := "F12 addB n := Nat.add n", P := p12, seed := addB, inp := oneNat, toCheck := [addB],
    verdict := .accept, run := [(0, .value)] },  -- L1 W1: borrowEscape before  -- L1: accepted
  { label := "F12 control: a constructor's partial application", P := p12, seed := addBc, inp := oneNat,
    toCheck := [addBc], verdict := .accept, run := [(0, .value)] },  -- L1 W1: borrowEscape before  -- L1: accepted
  { label := "F12 control: n not borrowed", P := p12, seed := addP, inp := oneNat, toCheck := [addP],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] },
  -- REPAIR F: accepted before F; refused now, the run clean (the sum is a fresh number): the
  -- partial application carries `n`'s regions, and applying it gives a leaf carrying the function
  -- value's regions (repair D), as a `shared` leaf result carries its arguments' (repair A)
  { label := "F12 cost: let g := Nat.add n; g 1, n borrowed", P := p12, seed := addBb,
    inp := oneNat, toCheck := [addBb], verdict := .accept, run := [(0, .valOrOof), (100000, .value)] }]  -- L1: accepted

/-! ### Finding 13: a two-argument function value -/

def sk13 : Skel := .arrow .borrowed .data .shared (.arrow .many .data .shared .data)
def kk := mem 327
def use13 := mem 328
def use13c := mem 329
def kk0 := mem 334

def p13 : Prog := prog [
  -- `kk (@[borrowed] a : List Nat) (n : Nat) : Nat := match a with | [] => 0 | _ => 1` (MT's `kk`
  -- read `len a`, which the checker refuses since repair A, a borrowed list's length being a
  -- leaf carrying its region; that hid the finding, so `kk` reads `a` by a match instead)
  (kk, body [par .borrowed, par .many .leaf] (onList (v 1) (.natLit 0) (.natLit 1) .val .leaf) .shared .leaf),
  (kk0, body [par .borrowed, par .many .leaf] (.natLit 0) .shared .leaf),
  (use13, body [par .many .val sk13, par .unique]
    (app (v 1) [v 0, app (.const consumeR .val) [v 0] .leaf] .leaf) .shared .leaf),
  (use13c, body [par .unique] (app (.const kk .val) [v 0, app (.const consumeR .val) [v 0] .leaf] .leaf) .shared .leaf)]

def in13 (k : Ref) : Heap × List Val :=
  let (b, xs) := ({} : HB).list [1, 2]
  let (b, f) := b.alloc (.pap k #[])
  (b.heap, [f, xs])

def f13Cases : List Case := [
  -- REPAIR D: accepted as landed; refused since D (the first application's result aliases `y`,
  -- consumed before the second application); repair G is the finding's own repair
  { label := "F13 use13: k y (consume y)", P := p13, seed := use13, inp := in13 kk, toCheck := [use13, kk],
    verdict := .refuse "revokedUse", run := [(0, .vio .revokedUse)] },
  { label := "F13 control: the saturated call kk y (consume y)", P := p13, seed := use13c, inp := oneList,
    toCheck := [use13c, kk], verdict := .refuse "revokedUse", run := [(0, .vio .revokedUse)] },
  -- REPAIR D: accepted as landed; refused now (the checker judges `use13` by `k`'s skeleton,
  -- which lets `k` read its first argument); the run is a value, `k` never reading it
  { label := "F13 localiser: a k that never reads its first argument", P := p13, seed := use13, inp := in13 kk0,
    toCheck := [use13], verdict := .refuse "revokedUse", run := [(0, .valOrOof), (20, .value)] }]

/-! ### Finding 14: `DefaultOk` -/

def mk14 := mem 330
def s14 := mem 331

def p14 : Prog :=
  { defs := lib.filter (·.2.defaultModes) ++ #[
      (mk14, .extern #[par .many .leaf] .shared .val .data),
      (s14, body [par .many .leaf] (lenOf (app (.const mk14 .val) [v 0 .leaf])) .shared .leaf)],
    nat := some natR }

def ext14 (off : Nat) : ExternOracle := fun r args h =>
  if r == mk14 then
    match args with
    | [a] => some ({ h with objs := h.objs.push ⟨.ctor consR #[a, .imm (.con nilR)], h.nextCap⟩,
                            nextCap := h.nextCap + 1 },
        .ref h.objs.size (h.nextCap + off) [])
    | _ => none
  else none

def f14Cases : List Case := [
  { label := "F14 an all-default program, an extern returning a dead reference", P := p14, ext := ext14 7,
    seed := s14, inp := oneNat, toCheck := [s14], verdict := .accept, run := [(0, .vio .revokedUse)],
    extOk := false },  -- REPAIR I: an admissible oracle as landed, outside ExternOk now (finding14ext)
  { label := "F14 control: the extern returns its cell's capability", P := p14, ext := ext14 0, seed := s14,
    inp := oneNat, toCheck := [s14], verdict := .accept, run := [(0, .oof), (20, .value)] }]

/-- Repair I's clause of `ExternOk`, decided on one call: a fresh reference the extern returns or
stores carries its cell's capability in the new heap, and every new cell's capability is below the
new counter. -/
def freshCapsOk (h h' : Heap) (v : Val) : Bool :=
  let fresh (w : Val) : Bool := match w with
    | .ref loc cap _ => decide (loc < h.objs.size) || (h'.objs[loc]?.map (·.cap)) == some cap
    | .imm _ => true
  fresh v && (List.range h'.objs.size).all fun l =>
    decide (l < h.objs.size) || match h'.objs[l]? with
      | some o => decide (o.cap < h'.nextCap) && o.cell.vals.all fresh
      | none => true

def finding14ext (t : IO.Ref Tally) : IO Unit := do
  let (h, args) := oneNat
  for (off, want) in [(7, false), (0, true)] do
    match ext14 off mk14 args h with
    | some (h', v) =>
      let ok := freshCapsOk h h' v
      check1 t s!"F14 the oracle returning capability nextCap+{off} meets repair I's clause: {want}" (ok == want)
        s!"{ok}"
    | none => check1 t s!"F14 oracle {off}" false "no answer"

/-! ### Finding 15: an input cell's field outside its class (MT's encoding) -/

def NP := mem 8
def npR := ctr 8 0
def caseNP : CaseInfo := { ind := NP, arity := 2, major := 0, alts := #[{ alt := 1, args := #[.field 0, .field 1] }] }
def mkK := mem 332
def g15 := mem 333

def p15 : Prog := prog [
  (NP, .ind #[npR]), (npR, .ctor NP 0 0 #[fld .leaf, fld .leaf]),
  (mkK, body [par .many .irr, par .many .irr, par .many .val .unknown, par .many .val .unknown]
    (lam (par .many .leaf) (v 2) .shared .val) .shared .val (.arrow .many .data .shared .unknown)),
  (g15, body [par .borrowed] (.case caseNP (v 0) #[app (.const mkK .val) [.irr, .irr]] #[] .val)
    .shared .val arrowSk)]

def in15 : Heap × List Val :=
  let (b, xs) := ({} : HB).list [1]
  let (b, n) := b.alloc (.num 3)
  let (b, k) := b.alloc (.ctor npR #[xs, n])
  (b.heap, [k])

def in15ok : Heap × List Val :=
  let (b, n0) := ({} : HB).alloc (.num 2)
  let (b, n) := b.alloc (.num 3)
  let (b, k) := b.alloc (.ctor npR #[n0, n])
  (b.heap, [k])

def f15Cases : List Case := [
  { label := "F15 g15 on an ill-typed input (field 0 a list cell)", P := p15, seed := g15, inp := in15,
    toCheck := [g15, mkK], verdict := .accept, run := [(0, .stuck)] },  -- REPAIR J: borrowEscape before (open)
  { label := "F15 control: a well-typed input", P := p15, seed := g15, inp := in15ok, toCheck := [g15, mkK],
    verdict := .accept, run := [(0, .value)] }]

/-! ### Finding 16: a case's extra arguments judged at the case's class -/

def E2 := mem 9
def e0R := ctr 9 0
def e1R := ctr 9 1
def caseE : CaseInfo :=
  { ind := E2, arity := 3, major := 0, alts := #[{ alt := 1, args := #[] }, { alt := 2, args := #[] }] }
def kk16 := mem 337
def use16 := mem 338
def use16c := mem 339
def use16v := mem 340
def use16p := mem 364

def sk16 : Skel := .arrow .many .data .shared (.arrow .many .data .shared .data)

def p16 : Prog := prog [
  (E2, .ind #[e0R, e1R]), (e0R, .ctor E2 0 0 #[]), (e1R, .ctor E2 1 0 #[]),
  (kk16, body [par, par .many .leaf] (lenOf (v 1)) .shared .leaf),
  (use16, body [par .many .val sk16 true, par .unique, par .many .imm .data true]
    (.case caseE (v 0 .imm) #[v 2, v 2] #[v 1, app (.const consumeR .val) [v 1] .leaf] .leaf) .shared .leaf),
  (use16c, body [par .many .val sk16 true, par .unique, par .many .imm .data true]
    (app (v 2) [v 1, app (.const consumeR .val) [v 1] .leaf] .leaf) .shared .leaf),
  (use16v, body [par .many .val sk16 true, par .unique, par .many .imm .data true]
    (.case caseE (v 0 .imm) #[v 2, v 2] #[v 1, app (.const consumeR .val) [v 1] .leaf] .val) .shared .val),
  -- `use16p (k) (y : List Nat) (b : E) : Nat := (match b with | e0 => k | e1 => k) y 1`
  (use16p, body [par .many .val sk16 true, par .many, par .many .imm .data true]
    (.case caseE (v 0 .imm) #[v 2, v 2] #[v 1, .natLit 1] .leaf) .shared .leaf)]

def in16 : Heap × List Val :=
  let (b, xs) := ({} : HB).list [1, 2]
  let (b, k) := b.alloc (.pap kk16 #[])
  (b.heap, [k, xs, .imm (.con e0R)])

def f16Cases : List Case := [
  -- REPAIR G: accepted as landed
  { label := "F16 use16: (match b with | _ => k) y (consume y), the case of class leaf", P := p16, seed := use16,
    inp := in16, toCheck := [use16, kk16], verdict := .refuse "revokedUse", run := [(0, .vio .revokedUse)] },
  { label := "F16 control: no case", P := p16, seed := use16c, inp := in16, toCheck := [use16c, kk16],
    verdict := .refuse "revokedUse", run := [(0, .oof), (20, .vio .revokedUse)] },
  { label := "F16 control: the case at class val", P := p16, seed := use16v, inp := in16, toCheck := [use16v, kk16],
    verdict := .refuse "revokedUse", run := [(0, .vio .revokedUse)] },
  { label := "F16 control: the case applied to a plain list and a number", P := p16, seed := use16p, inp := in16,
    toCheck := [use16p, kk16], verdict := .accept, run := [(0, .valOrOof), (100000, .value)] }]

/-! ### The routes of a once binding and of a once-only value (repair Q and after)

Every way a value read from a `@[once]` binding `f` can be stored, duplicated or passed on, each
beside the same program with `f` plain (the control, accepted, runs clean), and the routes of a
once-only closure `g := fun _ => consume xs` where its rules differ. `bad11b` (route 1) is the
counterexample found after E. -/

def useSBox := mem 365
def apply2 := mem 366
def retF := mem 367
def retP := mem 368
def ext9 := mem 369
def retG := mem 400

/-- The once-only closure `fun _ => consume xs`, under `n` binders above `xs`. -/
def gClo (n : Nat) : Term := lam (par .many .leaf) (app (.const consumeR .val) [v (n + 1)] .leaf) .shared .leaf

def callBoth (t : Term) : Term := add (app t [.natLit 0] .leaf) (app t [.natLit 1] .leaf)

/-- Route `i`'s body over a parameter `f` (and, for the case routes, `b : E` after it). -/
def routeBody : Nat → Term
  | 1 => app (.const useBox .val) [app (.const boxR .val) [v 0]] .leaf
  | 2 => app (.const useSBox .val) [app (.const sboxR .val) [v 0]] .leaf
  | 3 => .letE (.value .many) .val (app (.const apply2 .val) [v 0] .val) (app (v 0) [.natLit 0] .leaf)
  | 4 => app (.const callTwice .val) [lam (par .many .leaf) (app (v 1) [v 0 .leaf] .leaf) .shared .leaf] .leaf
  | 5 => .letE (.value .many) .val (v 0) (callBoth (v 0))
  | 6 => .case caseE (v 0 .imm) #[.const callTwice .val, .const callTwice .val] #[v 1] .leaf
  | 7 => app (.const callTwice .val) [.case caseE (v 0 .imm) #[v 1, v 1] #[] .val] .leaf
  | 8 => .letE (.value .many) .val (app (.const retF .val) [v 0] .val) (callBoth (v 0))
  | 9 => app (.const ext9 .val) [v 0] .leaf
  | _ => add (app (.const callOnce .val) [v 0] .leaf) (app (.const callOnce .val) [v 0] .leaf)

def routeBodyPlain (i : Nat) : Term :=
  if i == 8 then .letE (.value .many) .val (app (.const retP .val) [v 0] .val) (callBoth (v 0)) else routeBody i

def routeName : Nat → String
  | 1 => "an inherited constructor field (useBox ⟨f⟩)"
  | 2 => "a @[shared] constructor field (useSBox ⟨f⟩)"
  | 3 => "a partial application's argument (let p := apply2 f; p 0)"
  | 4 => "a closure's capture (callTwice (fun n => f n))"
  | 5 => "a plain let (let h := f; h 0 + h 1)"
  | 6 => "a case's extra argument ((match b with | _ => callTwice) f)"
  | 7 => "a case alternative's result (callTwice (match b with | _ => f))"
  | 8 => "the function's own result (let h := retF f; h 0 + h 1)"
  | 9 => "an extern's argument (ext9 f)"
  | _ => "two once positions (callOnce f + callOnce f)"

def routeOnce (i : Nat) : Ref := mem (369 + i)
def routePlain (i : Nat) : Ref := mem (379 + i)
def isCaseRoute (i : Nat) : Bool := i == 6 || i == 7

def routeParams (m : BinderMode) (i : Nat) : List Param :=
  if isCaseRoute i then [par m .val arrowSk, par .many .imm] else [par m .val arrowSk]

/-- The once-only closure's routes: in a cell, a case alternative's result, the function's own
result, two once positions. -/
def gBody : Nat → Term
  | 1 => .letE (.value .many) .val (gClo 0) (app (.const useBox .val) [app (.const boxR .val) [v 0]] .leaf)
  | 7 => .letE (.value .many) .val (gClo 1)
      (app (.const callTwice .val) [.case caseE (v 1 .imm) #[v 0, v 0] #[] .val] .leaf)
  | 8 => .letE (.value .many) .val (app (.const retG .val) [v 0] .val) (callBoth (v 0))
  | _ => .letE (.value .many) .val (gClo 0)
      (add (app (.const callOnce .val) [v 0] .leaf) (app (.const callOnce .val) [v 0] .leaf))

def routeG (i : Nat) : Ref := mem (389 + i)

def pQ : Prog := { p10 with defs := p10.defs ++ #[
  (E2, .ind #[e0R, e1R]), (e0R, .ctor E2 0 0 #[]), (e1R, .ctor E2 1 0 #[]),
  -- `useSBox (b : SBox (Nat → Nat)) : Nat := b.1 0 + b.1 1`
  (useSBox, body [par] (callBoth (.proj S 0 (v 0) .val)) .shared .leaf),
  -- `apply2 (k : Nat → Nat) (n : Nat) : Nat := k n + k n`
  (apply2, body [par .many .val arrowSk, par .many .leaf]
    (add (app (v 1) [v 0 .leaf] .leaf) (app (v 1) [v 0 .leaf] .leaf)) .shared .leaf),
  -- `retF (@[once] f : Nat → Nat) : Nat → Nat := f`; `retP` the same with `f` plain
  (retF, body [par .once .val arrowSk] (v 0) .shared .val arrowSk),
  (retP, body [par .many .val arrowSk] (v 0) .shared .val arrowSk),
  (ext9, .extern #[par .many .val arrowSk] .shared .leaf .data),
  -- `retG (@[unique] xs : List Nat) : Nat → Nat := fun _ => consume xs`
  (retG, body [par .unique] (gClo 0) .shared .val arrowSk)] ++
  ((List.range 10).map (· + 1)).toArray.flatMap (fun i => #[
    (routeOnce i, body (routeParams .once i) (routeBody i) .shared .leaf),
    (routePlain i, body (routeParams .many i) (routeBodyPlain i) .shared .leaf)]) ++
  #[(routeG 1, body [par .unique] (gBody 1) .shared .leaf),
    (routeG 7, body [par .unique, par .many .imm] (gBody 7) .shared .leaf),
    (routeG 8, body [par .unique] (gBody 8) .shared .leaf),
    (routeG 10, body [par .unique] (gBody 10) .shared .leaf)] }

def funAndE0 : Heap × List Val :=
  let (b, f) := ({} : HB).alloc (.pap incR #[])
  (b.heap, [f, .imm (.con e0R)])

def listAndE0 : Heap × List Val :=
  let (b, xs) := ({} : HB).list [1, 2]
  (b.heap, [xs, .imm (.con e0R)])

/-- What each route's once version does after this repair: the verdict (`none` an open
finding, accepted), its run. -/
def routeExpect : Nat → Option String × OExp
  | 1 => (some "onceReentry", .vio .onceReentry)          -- repair Q
  | 2 => (some "onceReentry", .vio .onceReentry)          -- E (flowTo .share)
  | 3 => (some "onceReentry", .vio .onceReentry)          -- E (papVal's flowTo .share)
  | 4 => (some "onceReentry", .vio .onceReentry)          -- E (anLam's flowTo .share)
  | 5 => (some "onceReentry", .vio .onceReentry)          -- E (bindInner)
  | 6 => (some "onceReentry", .vio .onceReentry)          -- E and G (applyValue's callResult)
  | 7 => (some "a case alternative's result", .vio .onceReentry)  -- repair R (accepted before)
  | 8 => (some "a once binding where it may be called again: the result", .vio .onceReentry)  -- repair S
  | 9 => (some "onceReentry", .stuck)                      -- E (callResult); no extern oracle
  | _ => (some "a once binding passed on after it was called or passed on", .vio .onceReentry)  -- repair T

def routeCases : List Case := ((List.range 10).map (· + 1)).flatMap fun i =>
  let inp := if isCaseRoute i then funAndE0 else oneFun
  let toCheck := if i == 8 then [routeOnce i, retF] else [routeOnce i]
  let toCheckP := if i == 8 then [routePlain i, retP] else [routePlain i]
  let (vx, ox) := routeExpect i
  let tbl (o : OExp) : Table := match o with
    | .vio k => [(0, .vioOrOof k), (100000, .vio k)]
    | .stuck => [(0, .stuck)]
    | o => [(0, o)]
  [{ label := s!"route {i}, once f: {routeName i}", P := pQ, seed := routeOnce i, inp, toCheck,
     verdict := (match vx with | some w => .refuse w | none => .accept), run := tbl ox, open_ := vx.isNone },
   { label := s!"route {i}, control, f plain: {routeName i}", P := pQ, seed := routePlain i, inp,
     toCheck := toCheckP, verdict := .accept,
     run := if i == 9 then [(0, .stuck)] else [(0, .valOrOof), (100000, .value)] }]

def routeGCases : List Case := [1, 7, 8, 10].map fun i =>
  { label := s!"route {i}, the once-only closure g: {routeName i}", P := pQ, seed := routeG i,
    inp := if i == 7 then listAndE0 else oneList,
    toCheck := if i == 8 then [routeG i, retG] else [routeG i],
    verdict := .refuse, run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] }

/-! Route 7 with the once binding made inside the alternative:
`callTwice (match b with | _ => let (@[once] h) := k; h)` with `k` plain; the control binds `h`
plainly. As landed the join reset the state to before the case, so `h`'s once flag was gone
by the time the joined result flowed anywhere. -/

def r7in := mem 401
def r7inP := mem 402

def letOnceAlt (m : LetMode) : Term := .letE m .val (v 1) (v 0)

def pR : Prog := { pQ with defs := pQ.defs ++ #[
  (r7in, body [par .many .val arrowSk, par .many .imm]
    (app (.const callTwice .val) [.case caseE (v 0 .imm) #[letOnceAlt (.value .once), letOnceAlt (.value .once)]
      #[] .val] .leaf) .shared .leaf),
  (r7inP, body [par .many .val arrowSk, par .many .imm]
    (app (.const callTwice .val) [.case caseE (v 0 .imm) #[letOnceAlt (.value .many), letOnceAlt (.value .many)]
      #[] .val] .leaf) .shared .leaf)] }

def r7Cases : List Case := [
  -- REPAIR R: accepted before
  { label := "route 7, a once binding made inside the alternative", P := pR, seed := r7in, inp := funAndE0,
    toCheck := [r7in], verdict := .refuse "a case alternative's result",
    run := [(0, .vioOrOof .onceReentry), (100000, .vio .onceReentry)] },
  { label := "route 7, control: the alternative's let plain", P := pR, seed := r7inP, inp := funAndE0,
    toCheck := [r7inP], verdict := .accept, run := [(0, .valOrOof), (100000, .value)] }]

/-! ### Repair N: a spine longer than the checker's depth left at it (found by reading; run)

`termSpine n` cut a spine at the checker's remaining depth, so `S6.mk 1 2 3 4 5 xs` checked at
depth 6 (spine cut at 4) was judged as a partial application of `S6.mk` to two arguments followed
by four applications of a function value: `anCtor`'s partial branch does not apply the `@[shared]`
field's region test, and `anProj` gives a `@[shared]` field no region. -/

def S6 := mem 354
def s6mk := ctr 354 0
def g6 := mem 355
def g6p := mem 356

def p6 : Prog := prog [(S6, .ind #[s6mk]),
  (s6mk, .ctor S6 0 0 #[fld .leaf, fld .leaf, fld .leaf, fld .leaf, fld .leaf, fld .val .shared]),
  (g6, body [par .borrowed] (.proj S6 5 (app (.const s6mk .val)
    [.natLit 1, .natLit 2, .natLit 3, .natLit 4, .natLit 5, v 0]) .val)),
  (g6p, body [par] (.proj S6 5 (app (.const s6mk .val)
    [.natLit 1, .natLit 2, .natLit 3, .natLit 4, .natLit 5, v 0]) .val))]

def nCases : List Case := [
  -- REPAIR N: accepted as landed (at this depth)
  { label := "N g6 = (S6.mk 1 2 3 4 5 xs).sh, xs borrowed, at checker depth 6", P := p6, seed := g6, inp := oneList,
    toCheck := [g6], verdict := .refuse "borrowEscape: a borrowed value stored in a @[shared] field",
    run := [(0, .vioOrOof .borrowEscape), (100000, .vio .borrowEscape)], lim := { depth := 6 } },
  { label := "N control: the same at the default depth", P := p6, seed := g6, inp := oneList, toCheck := [g6],
    verdict := .refuse "borrowEscape: a borrowed value stored in a @[shared] field",
    run := [(0, .vioOrOof .borrowEscape), (100000, .vio .borrowEscape)] },
  { label := "N control: xs not borrowed, at checker depth 6", P := p6, seed := g6p, inp := oneList,
    toCheck := [g6p], verdict := .accept, run := [(0, .valOrOof), (100000, .value)], lim := { depth := 6 } },
  -- the borrowed one at other depths: now a refusal from depth 4 (what the whole call needs),
  -- a decline below it
  { label := "N g6 at checker depth 3", P := p6, seed := g6, inp := oneList, toCheck := [g6], verdict := .decline,
    run := [(0, .vioOrOof .borrowEscape), (100000, .vio .borrowEscape)], lim := { depth := 3 } },
  { label := "N g6 at checker depth 5", P := p6, seed := g6, inp := oneList, toCheck := [g6],
    verdict := .refuse "borrowEscape: a borrowed value stored in a @[shared] field",
    run := [(0, .vioOrOof .borrowEscape), (100000, .vio .borrowEscape)], lim := { depth := 5 } },
  { label := "N g6 at checker depth 7", P := p6, seed := g6, inp := oneList, toCheck := [g6],
    verdict := .refuse "borrowEscape: a borrowed value stored in a @[shared] field",
    run := [(0, .vioOrOof .borrowEscape), (100000, .vio .borrowEscape)], lim := { depth := 7 } },
  { label := "N g6 at checker depth 8", P := p6, seed := g6, inp := oneList, toCheck := [g6],
    verdict := .refuse "borrowEscape: a borrowed value stored in a @[shared] field",
    run := [(0, .vioOrOof .borrowEscape), (100000, .vio .borrowEscape)], lim := { depth := 8 } }]

/-! ### Finding 17 (repair O): a unique mode on a leaf (MT's encodings (a), (b); (c), (d) MR's)

The programs are the suite's (`SuiteFindings.oDefs`), with MT's two refusal controls added: the
plain `let` (`u17ac`) and `idS` with a `shared` result (`u17bc`). -/

def u17ac := mem 421
def idS := mem 422
def u17bc := mem 423

def pO : Prog := prog (SuiteFindings.oDefs ++ [
  (u17ac, body [par .borrowed .leaf] (.letE (.value .many) .leaf (v 0 .leaf) (v 0 .leaf)) .shared .leaf),
  (idS, body [par .many .leaf] (v 0 .leaf) .shared .leaf),
  (u17bc, body [par .borrowed .leaf] (app (.const idS .val) [v 0 .leaf] .leaf) .shared .leaf)])

/-- `refused`: the checker refuses (borrowEscape). L1 W1: since `runR` confines no number, the
refused cases run a value (they ended in borrowEscape before); `violates` keeps the old table. -/
def oCase (label : String) (seed : Ref) (toCheck : List Ref) (refused : Bool) (violates : Bool := false) : Case :=
  { label, P := pO, seed, inp := oneNat, toCheck,
    verdict := if refused then .refuse "borrowEscape" else .accept,
    run := if violates then [(0, .vioOrOof .borrowEscape), (100000, .vio .borrowEscape)]
           else [(0, .valOrOof), (100000, .value)] }

def oCases : List Case := [
  -- REPAIR O: (a) to (d) accepted before
  oCase "F17a let (@[unique] m) := n, n borrowed" SuiteFindings.u17a [SuiteFindings.u17a] false,  -- L1: accepted
  oCase "F17a control: a plain let" u17ac [u17ac] false,  -- L1: accepted
  oCase "F17a control: n not borrowed" SuiteFindings.u17ap [SuiteFindings.u17ap] false,
  oCase "F17b idU n, a unique result of class leaf" SuiteFindings.u17b [SuiteFindings.u17b, SuiteFindings.idU] false,  -- L1: accepted
  oCase "F17b control: idS, a shared result" u17bc [u17bc, idS] false,  -- L1: accepted
  oCase "F17c idUP n, a polymorphic unique result (class val)" SuiteFindings.u17c
    [SuiteFindings.u17c, SuiteFindings.idUP] false,  -- L1: accepted
  oCase "F17c control: n not borrowed" SuiteFindings.u17cp [SuiteFindings.u17cp, SuiteFindings.idUP] false,
  oCase "F17d match w with | ⟨@[unique] m⟩ => m, w a borrowed wrapper" SuiteFindings.u17d [SuiteFindings.u17d] false,  -- L1: accepted
  oCase "F17d control: w not borrowed" SuiteFindings.u17dp [SuiteFindings.u17dp] false]

/-! ### Confined values reaching a place the checker treats as unconfined (repair P and after)

A borrowed list `xs` against the same program with `xs` plain (the control, accepted, runs clean).
`mkSB (x : List Nat) : SBox := SBox.mk x` (finding 18), `mkSBU` the same with a unique result,
`idSB (b : SBox) : SBox := b`, `isSB (b : SBox) : E := e0`. The other routes are covered elsewhere:
a `@[shared]` field filled directly (suite "a borrowed value stored in a @[shared] field and returned",
refused by `anCtor`), through an extern (F5), a unique binding or result of a leaf and a wrapper
(O), a closure capture (F9's control, D's F9), a partial application (F12 and its controls). -/

def mkSB := mem 430
def mkSBU := mem 431
def idSB := mem 432
def isSB := mem 441
def caseS : CaseInfo := { ind := S, arity := 2, major := 0, alts := #[{ alt := 1, args := #[.field 0] }] }

/-- Route `i`'s body over `xs`. -/
def pRoute : Nat → Term
  | 2 => .proj S 0 (app (.const mkSB .val) [v 0]) .val
  | 4 => .case caseS (app (.const mkSB .val) [v 0]) #[lam par (v 0) .shared .val] #[] .val
  | 5 => .proj S 0 (app (.const mkSBU .val) [v 0]) .val
  | 12 => .proj S 0 (app (.const idSB .val) [app (.const mkSB .val) [v 0]]) .val
  | _ => app (.const isSB .val) [app (.const mkSBU .val) [v 0]] .imm

def pRouteName : Nat → String
  | 2 => "a @[shared] field filled by a callee, projected ((mkSB xs).val, finding 18)"
  | 4 => "a @[shared] field filled by a callee, matched (match mkSB xs with | ⟨y⟩ => y)"
  | 5 => "a @[shared] field of a callee's unique result, projected ((mkSBU xs).val)"
  | 12 => "a @[shared] field passed through a second callee ((idSB (mkSB xs)).val)"
  | _ => "a callee's unique result holding a plain argument in a @[shared] field (isSB (mkSBU xs))"

def pRoutes : List Nat := [2, 4, 5, 12, 13]
def pB (i : Nat) : Ref := mem (443 + i)
def pP (i : Nat) : Ref := mem (463 + i)

def mkSBUU2 := mem 240
def pRouteU : Nat → Term
  | 5 => .proj S 0 (app (.const mkSBUU2 .val) [v 0]) .val
  | 13 => app (.const isSB .val) [app (.const mkSBUU2 .val) [v 0]] .imm
  | i => pRoute i

def pPr : Prog := prog ([
  (E2, .ind #[e0R, e1R]), (e0R, .ctor E2 0 0 #[]), (e1R, .ctor E2 1 0 #[]),
  (mkSB, body [par] (app (.const sboxR .val) [v 0])),
  (mkSBU, body [par] (app (.const sboxR .val) [v 0]) .unique),
  (mkSBUU2, body [par .unique] (app (.const sboxR .val) [v 0]) .unique),
  (idSB, body [par] (v 0)),
  (isSB, body [par] (.const e0R .imm) .shared .imm)] ++
  pRoutes.flatMap fun i =>
    let rc : Cls := if i == 13 then .imm else .val
    let ctrlMode : BinderMode := if i == 5 || i == 13 then .unique else .many
    [(pB i, body [par .borrowed] (pRoute i) .shared rc), (pP i, body [par ctrlMode] (pRouteU i) .shared rc)])

/-- After this repair: the borrowed version's verdict (`none`: open, accepted). -/
def pExpect : Nat → Option String
  | 13 => some "borrowEscape"  -- Fix 2 refuses mkSBU directly (`paramVal` caller region 1)
  | _ => some "borrowEscape"

def pCases : List Case := pRoutes.flatMap fun i =>
  let helpersB := if i == 13 then [isSB, mkSBU] else if i == 5 then [mkSBU] else if i == 12 then [idSB, mkSB] else [mkSB]
  let helpersP := if i == 13 then [isSB, mkSBUU2] else if i == 5 then [mkSBUU2] else if i == 12 then [idSB, mkSB] else [mkSB]
  [{ label := s!"confined route {i}, xs borrowed: {pRouteName i}", P := pPr, seed := pB i, inp := oneList,
     toCheck := pB i :: helpersB, verdict := (match pExpect i with | some w => .refuse w | none => .accept),
     run := [(0, .vioOrOof .borrowEscape), (100000, .vio .borrowEscape)], open_ := (pExpect i).isNone },
   { label := s!"confined route {i}, control, xs unconfined", P := pPr, seed := pP i, inp := oneList,
     toCheck := pP i :: helpersP, verdict := .accept, run := [(0, .valOrOof), (100000, .value)] }]


/-! ### Finding 19 (MU): `mkL (n : Nat) : @[unique] List Nat := [n]`, `c19 (@[borrowed] n : Nat) : List Nat :=
mkL n`. The cell mkL builds holds the borrowed number, confined, and its unique return escapes. Closed
by U (the number is retained by a call whose result is unique) and, at c19's return, by O (the unique
result carries the argument's regions); accepted on the landed code [run: MU-f19-*]. -/

def mkL := mem 480
def c19 := mem 481
def mkLs := mem 482
def c19s := mem 483
def c19p := mem 484

def listOfN : Term := app (.const consR .val) [.irr, v 0 .leaf, app (.const nilR .val) [.irr] .imm]

def p19 : Prog := prog [
  (mkL, body [par .many .leaf] listOfN .unique .val),
  (c19, body [par .borrowed .leaf] (app (.const mkL .val) [v 0 .leaf]) .shared .val),
  (mkLs, body [par .many .leaf] listOfN .shared .val),
  (c19s, body [par .borrowed .leaf] (app (.const mkLs .val) [v 0 .leaf]) .shared .val),
  (c19p, body [par .many .leaf] (app (.const mkL .val) [v 0 .leaf]) .shared .val)]

def f19Cases : List Case := [
  { label := "F19 c19 := mkL n, n borrowed, mkL's result unique", P := p19, seed := c19, inp := oneNat,
    toCheck := [c19, mkL], verdict := .accept,  -- L1: accepted
    run := [(0, .valOrOof), (100000, .value)] },  -- L1 W1: borrowEscape before
  { label := "F19 control: mkL's result shared", P := p19, seed := c19s, inp := oneNat, toCheck := [c19s, mkLs],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] },  -- L1 W1: borrowEscape before  -- L1: accepted
  { label := "F19 control: n not borrowed", P := p19, seed := c19p, inp := oneNat, toCheck := [c19p, mkL],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] }]


/-! ### Repair M: a call of a constant the program does not define is a refusal -/

def callAbsent := mem 490
def callPresent := mem 492

def pM : Prog := prog [
  (callAbsent, body [par] (app (.const (mem 491) .val) [v 0] .leaf) .shared .leaf),
  (callPresent, body [par] (app (.const lenR .val) [v 0] .leaf) .shared .leaf)]

def mCases : List Case := [
  -- REPAIR M: accepted as landed (`unknownCall`); the run is stuck
  { label := "M a call of a constant the program does not define", P := pM, seed := callAbsent, inp := oneList,
    toCheck := [callAbsent], verdict := .refuse "does not define", run := [(0, .valOrOof), (1, .stuck)] },
  { label := "M control: the same call of a constant it defines", P := pM, seed := callPresent, inp := oneList,
    toCheck := [callPresent], verdict := .accept, run := [(0, .valOrOof), (100000, .value)] }]


def findingCases : List Case :=
  f1Cases ++ f2Cases ++ f3Cases ++ f4Cases ++ f5Cases ++ f7Cases ++ f8Cases ++ f9Cases ++ dCases ++ f10Cases ++
    f11Cases ++ routeCases ++ routeGCases ++ r7Cases ++ f12Cases ++ f13Cases ++ f14Cases ++ f15Cases ++ f16Cases ++ nCases ++
    oCases ++ pCases ++ f19Cases ++ mCases

/-! ## Part 3: V5, the places that failed open (engineer MV's coverage table, engineer MW)

Each with an accepting (or answering) case and a refusing (or declining) one. -/

/-! ### V5 oracle: a level comparison out of fuel is a decline -/

/-- `imax q (imax p₁ (imax p₂ … (imax pₙ₋₁ pₙ)))`: deciding `u ≤ 0` descends two units of
`Level.defaultFuel` (10,000) per `imax` before it finds `q ≤ 0` false at the bottom, so
`Level.isEquiv u 0` is `some false` at n = 4,990 and `none` at n = 5,010 (probe MW-lvprobe). -/
def deepLevel (n : Nat) : Ix.Kernel.Level :=
  let tail := (List.range n).foldr (fun i acc => Ix.Kernel.Level.imax (.param (i + 1)) acc) (.param (n + 1))
  .imax (.param 0) tail

/-- A type variable of sort `u`, at depth 1: the oracle asks whether `u` is zero (a proposition). -/
def sortVar (u : Ix.Kernel.Level) : Ix.Kernel.Expr .anon := .fvar 0 (.sort u)

def v5oracle (t : IO.Ref Tally) : IO Unit := do
  let sh : Ix.Kernel.Key .anon → Option (List CtorShape) := fun _ => none
  let cl := oracleClassifier Ix.Kernel.Env.empty sh {}
  let show_ (c : Except String Cls) : String := match c with
    | .ok x => s!"ok {repr x}" | .error e => s!"error {e}"
  check1 t "V5 oracle: Level.isEquiv u 0 out of fuel at n = 6000 (none)"
    (Ix.Kernel.Level.isEquiv (deepLevel 6000) .zero == none) (repr (Ix.Kernel.Level.isEquiv (deepLevel 6000) .zero)).pretty
  -- answering: the comparison decides, the type variable is not a proposition's type, so `val`
  let c := cl.type 1 (sortVar (deepLevel 4990))
  check1 t "V5 oracle: a type variable of sort u, u ≤ 0 decided false (n = 4990): val"
    (match c with | .ok .val => true | _ => false) (show_ c)
  let c := cl.type 1 (sortVar .zero)
  check1 t "V5 oracle: a type variable of sort 0: irr" (match c with | .ok .irr => true | _ => false) (show_ c)
  -- REPAIR V5: `val` as landed (the comparison's `none` taken as "not zero")
  let c := cl.type 1 (sortVar (deepLevel 6000))
  check1 t "V5 oracle: a type variable of sort u, u ≤ 0 out of fuel (n = 6000): a decline"
    (match c with | .error e => e.startsWith "decline:" | _ => false) (show_ c)

/-! ### V5 Gap A: what an extern may obtain from a closure argument

`extA (f : Nat → Nat) : List Nat`, an extern. `leakA (@[borrowed] xs : List Nat) : List Nat :=
extA (fun n => n)`: the closure is formed where `xs` is bound but does not capture it, so to the
checker it holds nothing and the call's result carries no region. `runR`'s closure cell keeps its
whole environment (`formClosure` captures and confines only the `fvs`), and as landed
`Cell.vals` of a closure was that whole environment, so `ExternOk`'s "a value held by an argument
at a plain parameter" let the extern return `xs`, confined to `leakA`'s region. The controls
capture `xs`: borrowed (`capA`, refused) and plain (`capAp`, accepted). The oracle `extAOra`
returns the first binding of the closure's environment, restricted (`admissibleOnly`) to answers
`ExternVal` admits, decided with the statement's own `Cell.vals`: an answer it does not admit is
no answer (a stuck run). -/

def extA := mem 490
def leakA := mem 491
def capA := mem 492
def capAp := mem 493

def dataReachSetB (h : Heap) : Nat → Val → List Nat
  | 0, _ => []
  | _ + 1, .imm _ => []
  | n + 1, .ref loc _ _ =>
    loc :: match objAt h loc with
      | some ⟨.ctor _ fs, _⟩ => fs.toList.flatMap (dataReachSetB h n)
      | _ => []

def dataFieldOfB (h : Heap) (a v : Val) : Bool :=
  (dataReachSetB h walkFuel a).any fun l =>
    match objAt h l with
    | some ⟨.ctor _ fs, _⟩ => fs.toList.contains v
    | _ => false

/-- `ora` restricted to the answers `ExternRetVal`'s third disjunct admits (for a default result
skeleton): a plain (`.many`) argument itself (when skeletons admit) or a `.ctor` field reachable
from a plain argument through `.ctor` cells (`DataFieldOf`, never dissecting `.clo`/`.pap`). -/
def admissibleOnly (ps : Array Param) (ora : ExternOracle) (rs : Skel := .data) : ExternOracle := fun r args h =>
  match ora r args h with
  | some (h', v) =>
    if (ps.toList.zip args).any (fun (p, a) =>
        p.mode == .many && ((v == a && rs.admits p.skel) || (dataFieldOfB h a v && rs.isDefault)))
    then some (h', v) else none
  | none => none

def extAParams : Array Param := #[par .many .val arrowSk]

def extAOra : ExternOracle := admissibleOnly extAParams fun r args h =>
  if r == extA then
    match args with
    | [.ref loc _ _] => match h.objs[loc]? with
      | some ⟨.clo (b :: _) .., _⟩ => some (h, b.val)
      | _ => none
    | _ => none
  else none

def pA : Prog := prog [
  (extA, .extern extAParams .shared .val .data),
  (leakA, body [par .borrowed] (app (.const extA .val) [lam (par .many .leaf) (v 0 .leaf) .shared .leaf])),
  (capA, body [par .borrowed] (app (.const extA .val) [lam (par .many .leaf) (lenOf (v 1)) .shared .leaf])),
  (capAp, body [par] (app (.const extA .val) [lam (par .many .leaf) (lenOf (v 1)) .shared .leaf]))]

def gapACases : List Case := [
  -- REPAIR V5 (Gap A) + #90 (`DataFieldOf`): closures are opaque to externs; neither uncaptured
  -- nor captured closure-env bindings are admitted by `ExternRetVal`
  { label := "V5 Gap A: leakA, an uncaptured borrowed list returned by an extern from a closure's environment",
    P := pA, ext := extAOra, seed := leakA, inp := oneList, toCheck := [leakA], verdict := .accept,
    run := [(0, .stuck)] },
  { label := "V5 Gap A + #90, control: captured borrowed list (capA) refused by checker and rejected by DataFieldOf",
    P := pA, ext := extAOra, seed := capA, inp := oneList, toCheck := [capA], verdict := .refuse "borrowEscape",
    run := [(0, .stuck)] },
  { label := "V5 Gap A + #90, control: captured plain list (capAp) accepted by checker, opaque to DataFieldOf",
    P := pA, ext := extAOra, seed := capAp, inp := oneList, toCheck := [capAp], verdict := .accept,
    run := [(0, .stuck)] }]

/-! ### V5 `closureOf`: a walk cut at its step limit is seen, and declines

A chain of five all-default axioms (`Sort 0`), each naming the next in its `refs`. As landed
`closureOf` stopped at its step limit (2^24) and returned what it had found, silently, so the
fast path's test and the reading saw part of a larger closure. Not run before the repair: a cut
at 2^24 steps is out of a driver's reach, and the parent's `closureOf` has no flag to test. -/

/-- An all-default axiom of type `Sort 0` naming `next` in its `refs`. -/
def chainRec (next : Array Address) : Ixon.Constant :=
  { info := .axio ⟨false, 0, .sort 0⟩, sharing := #[], refs := next, univs := #[.zero] }

def chainStore (n : Nat) : Ix.Kernel.Reader.Store := fun a => Id.run do
  for k in [0:n] do
    if a == addr (210 + k) then
      return some (chainRec (if k + 1 < n then #[addr (210 + k + 1)] else #[]))
  return none

/-! The default limit, pinned (the cut at 2^24 cannot be run here): `closureFuel` is the
default of `closureOf`, `Reading.make`, `allDefault` and `Limits.walk`. Each `example` holds
by `rfl` only while the default argument is `closureFuel`, so the driver does not compile if
one is lowered without the others. -/
example : closureFuel = 1 <<< 24 := rfl
example (st : Ix.Kernel.Reader.Store) (rs : List Address) : closureOf st rs = closureOf st rs closureFuel := rfl
example (s : Subject) : Reading.make s = Reading.make s closureFuel := rfl
example (s : Subject) : allDefault s = allDefault s closureFuel := rfl
example : ({} : Limits).walk = closureFuel := rfl

def v5closure (t : IO.Ref Tally) : IO Unit := do
  check1 t "V5 closureFuel: 2^24, the default of Limits.walk"
    (closureFuel == 1 <<< 24 && ({} : Limits).walk == closureFuel) s!"{closureFuel}, {({} : Limits).walk}"
  let table : Ix.Kernel.RoleTable := { version := 0, bound := #[], evidence := #[] }
  let s : Subject := { table, store := chainStore 5, seeds := [addr 210] }
  let (c3, w3) := closureOf s.store s.seeds 3
  check1 t "V5 closureOf: a chain of five records, walked in three steps: the cut is reported"
    (c3.size == 3 && !w3) s!"{c3.size} records, walked {w3}"
  let (c, w) := closureOf s.store s.seeds
  check1 t "V5 closureOf: the same at the default limit: five records, walked" (c.size == 5 && w)
    s!"{c.size} records, walked {w}"
  -- REPAIR V5: as landed a cut walk was a part of the closure, read as if whole
  let v3 := check { walk := 3 } Ix.Kernel.Env.empty s
  check1 t "V5 check: the chain's walk cut (limit 3): a decline"
    (match v3 with | .decline r => (r.splitOn "walk reached its step limit").length > 1 | _ => false) (verdictLong v3)
  let v := check {} Ix.Kernel.Env.empty s
  check1 t "V5 check: the chain walked whole: accept on the fast path"
    (match v with | .accept 0 true => true | _ => false) (verdictLong v)
  let d3 := allDefault s 3
  check1 t "V5 allDefault: the chain's walk cut (limit 3): not known all default (false)"
    (match d3 with | .ok false => true | _ => false) (match d3 with | .ok b => s!"ok {b}" | .error e => e)
  let d := allDefault s
  check1 t "V5 allDefault: the chain walked whole: true"
    (match d with | .ok true => true | _ => false) (match d with | .ok b => s!"ok {b}" | .error e => e)

/-! ### V5 Gap B: a case's alternatives against its case shape, and a case with no alternative

`anCase` skipped an alternative its term lacked (`alts[j]? | continue`), never looked at one past
the case shape's, and returned before analysing the extra arguments of a case with no
alternative. `runR` is stuck at a missing alternative and at `select` on an inductive with no
constructor, so none of these runs violates: the checker's rule failed open, its verdicts
were not unsound on a run. `readTerm` builds only cases whose alternatives match the shape's.
`EmptyI` has no constructor. -/

def EmptyI := mem 494
def caseEmp : CaseInfo := { ind := EmptyI, arity := 1, major := 0, alts := #[] }
def gb0 := mem 495
def gb0e := mem 496
def gbL := mem 497
def gbL3 := mem 498
def gbLok := mem 499

def pGapB : Prog := prog [
  (EmptyI, .ind #[]),
  -- `gb0 (x : Empty) (n : Nat) : Nat := Empty.casesOn x n`
  (gb0, body [par, par .many .leaf] (.case caseEmp (v 1) #[] #[v 0 .leaf] .leaf) .shared .leaf),
  -- `gb0e (@[erased] e : Nat) (x : Empty) : Nat := Empty.casesOn x e`: an extra argument read erased
  (gb0e, body [par .erased .leaf, par] (.case caseEmp (v 0) #[] #[v 1 .leaf] .leaf) .shared .leaf),
  -- `gbL (xs : List) : Nat`, a case on a list with its `cons` alternative missing
  (gbL, body [par] (.case caseL (v 0) #[.natLit 0] #[] .leaf) .shared .leaf),
  -- `gbL3 (@[erased] e : Nat) (xs : List) : Nat`, three alternatives for two, the third reading `e`
  (gbL3, body [par .erased .leaf, par] (.case caseL (v 0)
    #[.natLit 0, lam (par .many .leaf) (lam (par .many .val) (.natLit 1) .shared .leaf) .shared .leaf, v 1 .leaf]
    #[] .leaf) .shared .leaf),
  -- the control: both alternatives
  (gbLok, body [par] (.case caseL (v 0)
    #[.natLit 0, lam (par .many .leaf) (lam (par .many .val) (.natLit 1) .shared .leaf) .shared .leaf]
    #[] .leaf) .shared .leaf)]

def irrAndNat : Heap × List Val := let (b, n) := ({} : HB).alloc (.num 7); (b.heap, [.imm .irr, n])
def twoIrr : Heap × List Val := (({} : HB).heap, [.imm .irr, .imm .irr])
def irrAndOneList : Heap × List Val := let (b, xs) := ({} : HB).list [1]; (b.heap, [.imm .irr, xs])

def gapBCases : List Case := [
  { label := "V5 Gap B: a case with no alternative, its extra argument a plain number (gb0)", P := pGapB,
    seed := gb0, inp := irrAndNat, toCheck := [gb0], verdict := .accept, run := [(0, .stuck)] },
  -- REPAIR V5 (Gap B): accepted before (the extra arguments not analysed)
  { label := "V5 Gap B: a case with no alternative, its extra argument erased (gb0e)", P := pGapB,
    seed := gb0e, inp := twoIrr, toCheck := [gb0e], verdict := .refuse "erasedRead", run := [(0, .stuck)] },
  -- REPAIR V5 (Gap B): accepted before (the missing alternative skipped)
  { label := "V5 Gap B: a case on a list with its cons alternative missing (gbL)", P := pGapB,
    seed := gbL, inp := oneList, toCheck := [gbL], verdict := .refuse "do not match", run := [(0, .stuck)] },
  -- REPAIR V5 (Gap B): accepted before (the third alternative never looked at)
  { label := "V5 Gap B: a case on a list with a third alternative, reading an erased binding (gbL3)", P := pGapB,
    seed := gbL3, inp := irrAndOneList, toCheck := [gbL3], verdict := .refuse "do not match", run := [(0, .value)] },
  { label := "V5 Gap B, control: both alternatives (gbLok)", P := pGapB, seed := gbLok, inp := oneList,
    toCheck := [gbLok], verdict := .accept, run := [(0, .value)] }]

/-! ## Part 3, continued: note 12's reading items (engineer MX)

Hand-made v5 records beside the prelude's (the default role table, the prelude's and evidence
records and blobs). Each subject is read with `noClasses` (`readProg`) and checked over the empty
environment (`check`, whose class oracle then answers `val` or `irr`): an accepted subject reads
and is accepted; a refused one fails to read with the witness fragment, and `check` refuses with
it. -/

/-- The prelude's and evidence records, the default role table, the evidence blobs. -/
structure Pre where
  tbl : Ix.Kernel.RoleTable
  base : Ix.Kernel.Reader.Store
  blob : Address → Option ByteArray

def loadPre : IO Pre := do
  let tbl ← must "defaultTable" Ix.Kernel.Reader.defaultTable
  let recs ← must "preludeRecords" Ix.Kernel.Reader.preludeRecords
  let evid ← must "evidenceRecords" Ix.Kernel.Reader.evidenceRecords
  let blobs ← must "evidenceBlobs" Ix.Kernel.Reader.evidenceBlobs
  let m : Std.HashMap Address Ixon.Constant := (recs ++ evid).foldl (fun m (a, c) => m.insert a c) {}
  pure { tbl, base := fun a => m[a]?, blob := fun a => blobs.lookup a }

def Pre.role (p : Pre) (r : Ix.Kernel.Role) : IO Address :=
  match p.tbl.addressOf? r with
  | some a => pure a
  | none => throw (IO.userError s!"no {repr r} role")

/-- A subject of hand-made records over the prelude, seeded at `seed`. -/
def Pre.subj (p : Pre) (extra : List (Address × Ixon.Constant)) (seed : Address) : Subject :=
  { table := p.tbl, store := fun a => (extra.lookup a) <|> p.base a, blob := p.blob, seeds := [seed] }

/-- `frag` empty: the subject reads and is accepted; else neither: the reading fails and `check`
refuses, each with `frag` in its witness. Without `viaCheck` only the reading is asserted (and
`check`'s verdict shown); with `byChecker` the refusal may be the checker's, the subject reading. -/
def readCheck (t : IO.Ref Tally) (label : String) (s : Subject) (frag : String) (viaCheck := true)
    (byChecker := false) :
    IO Unit := do
  let rp := readProg s noClasses
  let v := check {} Ix.Kernel.Env.empty s
  let has (w : String) := (w.splitOn frag).length > 1
  let ok := if frag.isEmpty then (match rp with | .ok _ => true | .error _ => false) && (v.isAccept || !viaCheck)
    else (match rp with | .error e => has e | .ok _ => byChecker) &&
      (!viaCheck || match v with | .refuse _ w => has w | _ => false)
  check1 t label ok s!"readProg: {readName rp}; check: {verdictLong v}"

def xApp (f : Ixon.Expr) (as : List Ixon.Expr) : Ixon.Expr := as.foldl .app f
def xRef (i : Nat) (us : Array UInt64 := #[]) : Ixon.Expr := .ref i.toUInt64 us
def xVar (i : Nat) : Ixon.Expr := .var i.toUInt64
def projI (b : Address) (i : Nat) : Ixon.Constant :=
  { info := .iPrj { idx := i.toUInt64, block := b }, sharing := #[], refs := #[], univs := #[] }
def projC (b : Address) (i ci : Nat) : Ixon.Constant :=
  { info := .cPrj { idx := i.toUInt64, cidx := ci.toUInt64, block := b }, sharing := #[], refs := #[], univs := #[] }
def ctorOf (ci fields : Nat) (typ : Ixon.Expr) : Ixon.Constructor :=
  { isUnsafe := false, lvls := 0, cidx := ci.toUInt64, params := 0, fields := fields.toUInt64, typ }
def indOf (ctors : Array Ixon.Constructor) : Ixon.Inductive :=
  { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := .sort 0, ctors }
def safeDef (typ value : Ixon.Expr) : Ixon.Definition :=
  { kind := Ix.DefKind.defn, safety := Ix.DefinitionSafety.safe, lvls := 0, typ, value }
/-- The mode `m` at node `o` of root block `root`, the default elsewhere. -/
def modeAt (marks : List (Nat × Nat × AllMode)) : Bool → Nat → Nat → AllMode := fun sh idx o =>
  if sh then {} else ((marks.find? fun (r, n, _) => r == idx && n == o).map (·.2.2)).getD {}
def erasedM : AllMode := { input := .erased }

/-! ### V1 (note 12 §2.1): a raw recursor's rules against its inductive's constructors

`K | mk (a : Nat) (@[erased] b : Nat) (c : Nat)` (block 270, projections 271, 272), its recursor
`K.rec.{u} (motive : K → Sort u) (minor : (a b c : Nat) → motive (K.mk a b c)) (t : K)` (273),
whose rule's body is `minor a b c` (or the variables `rhs` names), and
`useK (k : K) : Nat := K.rec.{1} (fun _ => Nat) (fun a b c => a) k` (274), a raw call. With
`prop`, `K : Prop` and its recursor a subsingleton's (`k := true`). `erases`: the minor premise's
binder of `b` is erased in the recursor's type (node 4 of root 0), and the corresponding λ of
`useK`'s minor premise (node 3 of root 1). As landed nothing compared them: a raw recursor was
read by `stuckAt`, which reads only its type's leading ∀s. `runR` is stuck at a recursor, so no
run violates: the reading failed open, toward a native run of the rule. -/

def kRecords (natA : Address) (prop erases : Bool) (rhs : List Nat := [2, 1, 0]) :
    List (Address × Ixon.Constant) :=
  let nat := xRef 0
  let kBlock : Ixon.Constant := withSection
    { info := .muts #[.indc (indOf #[ctorOf 0 3 (.all nat (.all nat (.all nat (.recur 0 #[]))))])],
      sharing := #[], refs := #[natA], univs := #[if prop then .zero else .succ .zero] }
    (modeAt [(1, 1, erasedM)])
  -- K.rec: refs natA, K, K.mk; univs u
  let motiveDom := Ixon.Expr.all (xRef 1) (.sort 0)
  let minorDom := Ixon.Expr.all nat (.all nat (.all nat (.app (xVar 3) (xApp (xRef 2) [xVar 2, xVar 1, xVar 0]))))
  let typ := Ixon.Expr.all motiveDom (.all minorDom (.all (xRef 1) (.app (xVar 2) (xVar 0))))
  let body := xApp (xVar 3) (rhs.map xVar)
  let rr : Ixon.Recursor :=
    { k := prop, isUnsafe := false, lvls := 1, params := 0, indices := 0,
      motives := 1, minors := 1, typ, rules := #[{ fields := 3, rhs := .lam motiveDom (.lam minorDom
        (.lam nat (.lam nat (.lam nat body)))) }] }
  let kRec : Ixon.Constant := withSection
    { info := .recr rr, sharing := #[], refs := #[natA, addr 271, addr 272], univs := #[.var 0] }
    (modeAt (if erases then [(0, 4, erasedM)] else []))
  -- useK: refs K, natA, K.rec; univs 1
  let useK : Ixon.Constant := withSection
    { info := .defn (safeDef (.all (xRef 0) (xRef 1))
        (.lam (xRef 0) (xApp (xRef 2 #[0]) [.lam (xRef 0) (xRef 1),
          .lam (xRef 1) (.lam (xRef 1) (.lam (xRef 1) (xVar 2))), xVar 0]))),
      sharing := #[], refs := #[addr 271, natA, addr 273], univs := #[.succ .zero] }
    (modeAt (if erases then [(1, 3, erasedM)] else []))
  [(addr 270, kBlock), (addr 271, projI (addr 270) 0), (addr 272, projC (addr 270) 0 0),
   (addr 273, kRec), (addr 274, useK)]

/-- A mutual block `A | a (x : Nat)`, `B | b0 (@[erased] x : Nat)` (280; projections 281 to 284) and
`B.rec.{u} (motA) (motB) (mA : (x : Nat) → motA (A.a x)) (mB : (x : Nat) → motB (B.b0 x)) (t : B)`
(285): two motives, minor premises for both inductives' constructors, one rule (`b0`, body
`mB x`: it dispatches minor premise 1). `useB (n : Nat) (t : B) : Nat :=
B.rec.{1} (fun _ => Nat) (fun _ => Nat) (fun x => n) (fun x => n) t` (286). `byDispatch`: `mB`'s
`x` erased (node 7), and `useB`'s λ for it (node 5); else `mA`'s (node 5, node 4), which pairing
the rule with minor premise 0 by index would let through. -/
def abRecords (natA : Address) (byDispatch : Bool) : List (Address × Ixon.Constant) :=
  let nat := xRef 0
  let block : Ixon.Constant := withSection
    { info := .muts #[.indc (indOf #[ctorOf 0 1 (.all nat (.recur 0 #[]))]),
                      .indc (indOf #[ctorOf 0 1 (.all nat (.recur 1 #[]))])],
      sharing := #[], refs := #[natA], univs := #[.succ .zero] }
    (modeAt [(3, 0, erasedM)])
  -- B.rec: refs natA, A, B, A.a, B.b0; univs u
  let motA := Ixon.Expr.all (xRef 1) (.sort 0)
  let motB := Ixon.Expr.all (xRef 2) (.sort 0)
  let mA := Ixon.Expr.all nat (.app (xVar 2) (.app (xRef 3) (xVar 0)))
  let mB := Ixon.Expr.all nat (.app (xVar 2) (.app (xRef 4) (xVar 0)))
  let typ := Ixon.Expr.all motA (.all motB (.all mA (.all mB (.all (xRef 2) (.app (xVar 3) (xVar 0))))))
  let rr : Ixon.Recursor :=
    { k := false, isUnsafe := false, lvls := 1, params := 0, indices := 0,
      motives := 2, minors := 2, typ,
      rules := #[{ fields := 1, rhs := .lam motA (.lam motB (.lam mA (.lam mB (.lam nat (.app (xVar 1) (xVar 0)))))) }] }
  let bRec : Ixon.Constant := withSection
    { info := .recr rr, sharing := #[], refs := #[natA, addr 281, addr 282, addr 283, addr 284], univs := #[.var 0] }
    (modeAt [(0, if byDispatch then 7 else 5, erasedM)])
  -- useB: refs natA, A, B, B.rec; univs 1
  let useB : Ixon.Constant := withSection
    { info := .defn (safeDef (.all nat (.all (xRef 2) nat))
        (.lam nat (.lam (xRef 2) (xApp (xRef 3 #[0]) [.lam (xRef 1) nat, .lam (xRef 2) nat,
          .lam nat (xVar 2), .lam nat (xVar 2), xVar 0])))),
      sharing := #[], refs := #[natA, addr 281, addr 282, addr 285], univs := #[.succ .zero] }
    (modeAt [(1, if byDispatch then 5 else 4, erasedM)])
  [(addr 280, block), (addr 281, projI (addr 280) 0), (addr 282, projI (addr 280) 1),
   (addr 283, projC (addr 280) 0 0), (addr 284, projC (addr 280) 1 0), (addr 285, bRec), (addr 286, useB)]

/-- `R | leaf | node (r : R)` (290; projections 291 to 293), `R.rec.{u} (motive) (mLeaf : motive
R.leaf) (mNode : (r : R) → (ih : motive r) → motive (R.node r)) (t : R)` (294), whose `node` rule
is `mNode r (R.rec motive mLeaf mNode r)`, and `useR (t : R) (n : Nat) : Nat :=
R.rec.{1} (fun _ => Nat) n (fun r ih => ih) t` (295; not a case shape, since its minor premise
reads its induction hypothesis). `ihMode`: the mode of `ih`'s binder in the recursor's type
(node 5) and in `useR`'s minor premise (node 4). `R` is recursive, and the class oracle declines
on its values (it follows `node`'s field of type `R` to its depth limit), so `check` declines
here: these cases assert the reading only. -/
def rRecords (natA : Address) (ihMode : AllMode) : List (Address × Ixon.Constant) :=
  let block : Ixon.Constant := withSection
    { info := .muts #[.indc (indOf #[ctorOf 0 0 (.recur 0 #[]), ctorOf 1 1 (.all (.recur 0 #[]) (.recur 0 #[]))])],
      sharing := #[], refs := #[], univs := #[.succ .zero] }
  -- R.rec: refs R, R.leaf, R.node; univs u
  let motive := Ixon.Expr.all (xRef 0) (.sort 0)
  let mLeaf := Ixon.Expr.app (xVar 0) (xRef 1)
  let mNode := Ixon.Expr.all (xRef 0) (.all (.app (xVar 2) (xVar 0)) (.app (xVar 3) (.app (xRef 2) (xVar 1))))
  let typ := Ixon.Expr.all motive (.all mLeaf (.all mNode (.all (xRef 0) (.app (xVar 3) (xVar 0)))))
  let rr : Ixon.Recursor :=
    { k := false, isUnsafe := false, lvls := 1, params := 0, indices := 0,
      motives := 1, minors := 2, typ,
      rules := #[{ fields := 0, rhs := .lam motive (.lam mLeaf (.lam mNode (xVar 1))) },
        { fields := 1, rhs := .lam motive (.lam mLeaf (.lam mNode (.lam (xRef 0)
            (xApp (xVar 1) [xVar 0, xApp (.recur 0 #[0]) [xVar 3, xVar 2, xVar 1, xVar 0]])))) }] }
  let rRec : Ixon.Constant := withSection
    { info := .recr rr, sharing := #[], refs := #[addr 291, addr 292, addr 293], univs := #[.var 0] }
    (modeAt [(0, 5, ihMode)])
  -- useR: refs R, natA, R.rec; univs 1
  let useR : Ixon.Constant := withSection
    { info := .defn (safeDef (.all (xRef 0) (.all (xRef 1) (xRef 1)))
        (.lam (xRef 0) (.lam (xRef 1) (xApp (xRef 2 #[0]) [.lam (xRef 0) (xRef 1), xVar 0,
          .lam (xRef 0) (.lam (xRef 1) (xVar 0)), xVar 1])))),
      sharing := #[], refs := #[addr 291, natA, addr 294], univs := #[.succ .zero] }
    (modeAt [(1, 4, ihMode)])
  [(addr 290, block), (addr 291, projI (addr 290) 0), (addr 292, projC (addr 290) 0 0),
   (addr 293, projC (addr 290) 0 1), (addr 294, rRec), (addr 295, useR)]

/-- Raw calls of the prelude's own recursors, all modes default: `Nat.rec` (two minor premises,
an induction hypothesis), `And.rec` (two fields), `Eq.rec` (a subsingleton's, `k`, an index). -/
def preludeRecUses (p : Pre) : IO (List (Address × Ixon.Constant)) := do
  let natA ← p.role .nat
  let natRecA ← p.role .natRec
  let andA ← p.role .and
  let andRecA ← p.role .andRec
  let eqA ← p.role .eq
  let eqRecA ← p.role .eqRec
  -- `fun n => Nat.rec.{1} (fun _ => Nat) n (fun k ih => ih) n`; refs natA, Nat.rec
  let useNat : Ixon.Constant := withSection
    { info := .defn (safeDef (.all (xRef 0) (xRef 0))
        (.lam (xRef 0) (xApp (xRef 1 #[0]) [.lam (xRef 0) (xRef 0), xVar 0,
          .lam (xRef 0) (.lam (xRef 0) (xVar 0)), xVar 0]))),
      sharing := #[], refs := #[natA, natRecA], univs := #[.succ .zero] }
  -- `fun (a b : Prop) (h : And a b) (n : Nat) => And.rec.{1} a b (fun _ => Nat) (fun l r => n) h`;
  -- refs And, And.rec, natA
  let andAB (i j : Nat) := xApp (xRef 0) [xVar i, xVar j]
  let useAnd : Ixon.Constant := withSection
    { info := .defn (safeDef (.all (.sort 0) (.all (.sort 0) (.all (andAB 1 0) (.all (xRef 2) (xRef 2)))))
        (.lam (.sort 0) (.lam (.sort 0) (.lam (andAB 1 0) (.lam (xRef 2)
          (xApp (xRef 1 #[1]) [xVar 3, xVar 2, .lam (andAB 3 2) (xRef 2),
            .lam (xVar 3) (.lam (xVar 3) (xVar 2)), xVar 1])))))),
      sharing := #[], refs := #[andA, andRecA, natA], univs := #[.zero, .succ .zero] }
  -- `fun (x y : Nat) (h : x = y) (n : Nat) => Eq.rec.{1,1} Nat x (fun b _ => Nat) n y h`;
  -- refs Eq, Eq.rec, natA
  let eqN (i j : Nat) := xApp (xRef 0 #[0]) [xRef 2, xVar i, xVar j]
  let useEq : Ixon.Constant := withSection
    { info := .defn (safeDef (.all (xRef 2) (.all (xRef 2) (.all (eqN 1 0) (.all (xRef 2) (xRef 2)))))
        (.lam (xRef 2) (.lam (xRef 2) (.lam (eqN 1 0) (.lam (xRef 2)
          (xApp (xRef 1 #[0, 0]) [xRef 2, xVar 3, .lam (xRef 2) (.lam (eqN 4 0) (xRef 2)), xVar 0,
            xVar 2, xVar 1])))))),
      sharing := #[], refs := #[eqA, eqRecA, natA], univs := #[.succ .zero] }
  pure [(addr 296, useNat), (addr 297, useAnd), (addr 298, useEq)]

def v1Recursors (t : IO.Ref Tally) : IO Unit := do
  let p ← loadPre
  let natA ← p.role .nat
  let honest ← preludeRecUses p
  readCheck t "V1 prelude: a raw call of Nat.rec (its minor premises, an induction hypothesis)" (p.subj honest (addr 296)) ""
  readCheck t "V1 prelude: a raw call of And.rec (two fields)" (p.subj honest (addr 297)) ""
  readCheck t "V1 prelude: a raw call of Eq.rec (a subsingleton's, k)" (p.subj honest (addr 298)) ""
  readCheck t "V1 K: field b erased in its constructor and in the minor premise: accept"
    (p.subj (kRecords natA false true) (addr 274)) ""
  -- REPAIR V1: the four refusals below were accepted before (a raw recursor read by `stuckAt`)
  readCheck t "V1 K: field b erased in its constructor, not in the minor premise: refused"
    (p.subj (kRecords natA false false) (addr 274)) "is erased in its constructor and not in minor premise 0"
  readCheck t "V1 K: the rule passes b also as c: refused"
    (p.subj (kRecords natA false true [2, 1, 1]) (addr 274)) "mentioned other than at its own position"
  readCheck t "V1 K: the rule passes c as b and b as c: refused"
    (p.subj (kRecords natA false true [2, 0, 1]) (addr 274)) "is not passed to minor premise 0 at its own position"
  readCheck t "V1 K in Prop (a subsingleton's recursor, k): b erased in the minor premise: accept"
    (p.subj (kRecords natA true true) (addr 274)) ""
  readCheck t "V1 K in Prop (a subsingleton's recursor, k): b not erased in the minor premise: refused"
    (p.subj (kRecords natA true false) (addr 274)) "is erased in its constructor and not in minor premise 0"
  readCheck t "V1 mutual B.rec: x erased in mB, the minor premise its rule dispatches: accept"
    (p.subj (abRecords natA true) (addr 286)) ""
  readCheck t "V1 mutual B.rec: x erased in mA (minor premise 0, by index), not in mB: refused"
    (p.subj (abRecords natA false) (addr 286)) "is erased in its constructor and not in minor premise 1"
  readCheck t "V1 R.rec: the induction hypothesis's binder default: reads"
    (p.subj (rRecords natA {}) (addr 295)) "" (viaCheck := false)
  readCheck t "V1 R.rec: the induction hypothesis's binder unique: does not read"
    (p.subj (rRecords natA { input := .unique }) (addr 295)) "an induction hypothesis's binder in minor premise 1 has a mode"
    (viaCheck := false)

/-! ### V2 (note 12 §2.2): telescopes through sharing references

As landed `readForalls`, `readLamNodes`, `dropAlls` and `ifaceErased` stopped at the first
sharing reference, so a binder inside a sharing entry was read as part of the codomain or the
body: `stuckAt` did not see its mode, `readCtorFields` did not read the field, `ifaceErased` did
not list it. Every record here is canonical in the sense of `bindersComplete` (`withSection`
gives each sharing entry with a binder its block). -/

/-- A quotient record outside the role table (300): `∀ (a₁ … a₆ : Nat), e₀` with the sharing
entry `e₀ = ∀ (a₇ : Nat), Nat`, `a₇` (node 0 of the entry's block) of mode `m₇`: a seventh ∀,
as on `Quot.lift`, beyond the six of the root. -/
def quotRecord (natA : Address) (m₇ : AllMode) : Ixon.Constant :=
  let nat := xRef 0
  let typ := Ixon.Expr.all nat (.all nat (.all nat (.all nat (.all nat (.all nat (.share 0))))))
  withSection
    { info := .quot { kind := .lift, lvls := 0, typ }, sharing := #[.all nat nat], refs := #[natA],
      univs := #[] }
    (fun sh idx o => if sh && idx == 0 && o == 0 then m₇ else {})

/-- An inductive (310) with one constructor `mk : ∀ (a : Nat), e₀`, `e₀ = ∀ (@[erased] b : Nat), KS`
a sharing entry, declared with `fields` fields (2 is its type's count). -/
def ksRecord (natA : Address) (fields : Nat) : Ixon.Constant :=
  withSection
    { info := .muts #[.indc (indOf #[ctorOf 0 fields (.all (xRef 0) (.share 0))])],
      sharing := #[.all (xRef 0) (.recur 0 #[])], refs := #[natA], univs := #[.succ .zero] }
    (fun sh idx o => if sh && idx == 0 && o == 0 then erasedM else {})

/-- A definition (320) `d : ∀ (a : Nat), e₀ := fun (a : Nat) => e₁`, with the sharing entries
`e₀ = ∀ (@[erased] b : Nat), Nat` and `e₁ = fun (@[erased] b : Nat) => a`: its telescopes (two
binders each) continue in sharing entries. -/
def dRecord (natA : Address) : Ixon.Constant :=
  withSection
    { info := .defn (safeDef (.all (xRef 0) (.share 0)) (.lam (xRef 0) (.share 1))),
      sharing := #[.all (xRef 0) (xRef 0), .lam (xRef 0) (xVar 1)], refs := #[natA], univs := #[] }
    (fun sh _ o => if sh && o == 0 then erasedM else {})

def v2Telescopes (t : IO.Ref Tally) : IO Unit := do
  let p ← loadPre
  let natA ← p.role .nat
  let q := addr 300
  readCheck t "V2 a quotient outside the role table, a seventh ∀ (default) in a sharing entry: accept"
    (p.subj [(q, quotRecord natA {})] q) ""
  -- REPAIR V2: accepted before (`stuckAt` read six ∀s and the entry as the codomain)
  readCheck t "V2 the same, the seventh ∀ erased: refused (interface all default)"
    (p.subj [(q, quotRecord natA erasedM)] q) "its modes are promises nothing checks"
  let es := ifaceErased (p.subj [(q, quotRecord natA erasedM)] q) (.member q 0)
  check1 t "V2 ifaceErased of that quotient: [6] (as landed [], the walk stopping at the entry)"
    (match es with | .ok l => l == [6] | .error _ => false)
    (match es with | .ok l => s!"{l}" | .error e => e)
  let ks := addr 310
  let rk := readProg (p.subj [(ks, ksRecord natA 2)] ks) noClasses
  check1 t "V2 a constructor's second field in a sharing entry: read, erased (as landed, not read)"
    (match rk with
      | .ok P => match P.find? (.ctor ks 0 0) with
        | some (.ctor _ _ 0 fs) => fs.size == 2 && (fs[1]?.map (·.mode)) == some .erased
        | _ => false
      | .error _ => false)
    (match rk with
      | .ok P => match P.find? (.ctor ks 0 0) with
        | some (.ctor _ _ np fs) => s!"{np} parameters, field modes {repr (fs.map (·.mode))}"
        | _ => "no constructor"
      | .error e => e)
  -- REPAIR V2: accepted before (nothing compared a constructor's binders with its field count)
  readCheck t "V2 the same constructor declared with three fields: refused"
    (p.subj [(ks, ksRecord natA 3)] ks) "a constructor's type's binders are not its parameters and fields"
  let d := addr 320
  let rd := readProg (p.subj [(d, dRecord natA)] d) noClasses
  check1 t "V2 a definition whose λs and ∀s continue in sharing entries: two parameters, the second erased, result Nat (as landed one, and a closure)"
    (match rd with
      | .ok P => match P.find? (.member d 0) with
        | some (.body ps _ _ rs _) => ps.size == 2 && (ps[1]?.map (·.mode)) == some .erased && rs == .data
        | _ => false
      | .error _ => false)
    (match rd with
      | .ok P => match P.find? (.member d 0) with
        | some (.body ps _ _ rs _) => s!"parameter modes {repr (ps.map (·.mode))}, result skeleton {repr rs}"
        | _ => "not a body"
      | .error e => e)
  readCheck t "V2 that definition: accept" (p.subj [(d, dRecord natA)] d) ""

/-! ### V1, follow-up (the lead's ruling): every occurrence, and the recursors a rule calls

`K.rec`'s type as `kRecords` writes it (refs `natA`, `K`, `K.mk`), and
`useKA (g : K.rec's type → Nat) : Nat := g K.rec.{1}` (345, refs `natA`, `K`, `K.mk`, `K.rec`):
the recursor passed as an argument, unapplied. `erases`: `b`'s binder in `g`'s domain (node 6 of
both roots) is erased, as in the recursor's type. -/
def kRecTyp : Ixon.Expr :=
  let nat := xRef 0
  .all (.all (xRef 1) (.sort 0))
    (.all (.all nat (.all nat (.all nat (.app (xVar 3) (xApp (xRef 2) [xVar 2, xVar 1, xVar 0])))))
      (.all (xRef 1) (.app (xVar 2) (xVar 0))))

def useKARecord (natA : Address) (erases : Bool) : Address × Ixon.Constant :=
  let gDom := Ixon.Expr.all kRecTyp (xRef 0)
  (addr 345, withSection
    { info := .defn (safeDef (.all gDom (xRef 0)) (.lam gDom (.app (xVar 0) (xRef 3 #[0])))),
      sharing := #[], refs := #[natA, addr 271, addr 272, addr 273], univs := #[.succ .zero] }
    (modeAt (if erases then [(0, 6, erasedM), (1, 6, erasedM)] else [])))

/-- A mutual block (350; projections 351 to 354) `A | a (@[erased] x : Nat)`, `B | b (y : A)`, with
`A.rec` (355) and `B.rec` (356), each over both motives and both minor premises
`mA : (x : Nat) → motA (A.a x)`, `mB : (y : A) → (ih : motA y) → motB (B.b y)`. `B.rec`'s rule
for `b` is `mB y (A.rec motA motB mA mB y)`: it dispatches `mB`, whose binders are default, so
`B.rec` meets the check by itself; `A.rec`'s rule dispatches `mA`. `good`: `mA`'s `x` erased
(node 5 of both recursors' types, and node 4 of `useB2`'s value); else `A.rec` passes the erased
field to a default binder, and only its call in `B.rec`'s rule reaches it.
`useB2 (n : Nat) (t : B) : Nat := B.rec.{1} (fun _ => Nat) (fun _ => Nat) (fun x => n) (fun y ih => ih) t`
(357) calls `B.rec` alone. -/
def abcRecords (natA : Address) (good : Bool) : List (Address × Ixon.Constant) :=
  let nat := xRef 0
  let block : Ixon.Constant := withSection
    { info := .muts #[.indc (indOf #[ctorOf 0 1 (.all nat (.recur 0 #[]))]),
                      .indc (indOf #[ctorOf 0 1 (.all (.recur 0 #[]) (.recur 1 #[]))])],
      sharing := #[], refs := #[natA], univs := #[.succ .zero] }
    (modeAt [(1, 0, erasedM)])
  -- both recursors: refs natA, A, B, A.a, B.b, A.rec, B.rec; univs u
  let motA := Ixon.Expr.all (xRef 1) (.sort 0)
  let motB := Ixon.Expr.all (xRef 2) (.sort 0)
  let mA := Ixon.Expr.all nat (.app (xVar 2) (.app (xRef 3) (xVar 0)))
  let mB := Ixon.Expr.all (xRef 1) (.all (.app (xVar 3) (xVar 0)) (.app (xVar 3) (.app (xRef 4) (xVar 1))))
  let head (major : Ixon.Expr) (mot : Nat) : Ixon.Expr :=
    .all motA (.all motB (.all mA (.all mB (.all major (.app (xVar mot) (xVar 0))))))
  let lams (body : Ixon.Expr) (fieldDom : Ixon.Expr) : Ixon.Expr :=
    .lam motA (.lam motB (.lam mA (.lam mB (.lam fieldDom body))))
  let recRecord (typ rhs : Ixon.Expr) : Ixon.Constant :=
    let rr : Ixon.Recursor :=
      { k := false, isUnsafe := false, lvls := 1, params := 0, indices := 0, motives := 2,
        minors := 2, typ, rules := #[{ fields := 1, rhs }] }
    withSection
      { info := .recr rr,
        sharing := #[], refs := #[natA, addr 351, addr 352, addr 353, addr 354, addr 355, addr 356],
        univs := #[.var 0] }
      (modeAt (if good then [(0, 5, erasedM)] else []))
  -- A.rec's rule (a): `mA x`; B.rec's rule (b): `mB y (A.rec motA motB mA mB y)`
  let aRec := recRecord (head (xRef 1) 4) (lams (.app (xVar 2) (xVar 0)) nat)
  let bRec := recRecord (head (xRef 2) 3)
    (lams (xApp (xVar 1) [xVar 0, xApp (xRef 5 #[0]) [xVar 4, xVar 3, xVar 2, xVar 1, xVar 0]]) (xRef 1))
  -- useB2: refs natA, A, B, B.rec; univs 1
  let useB2 : Ixon.Constant := withSection
    { info := .defn (safeDef (.all nat (.all (xRef 2) nat))
        (.lam nat (.lam (xRef 2) (xApp (xRef 3 #[0]) [.lam (xRef 1) nat, .lam (xRef 2) nat,
          .lam nat (xVar 2), .lam (xRef 1) (.lam nat (xVar 0)), xVar 0])))),
      sharing := #[], refs := #[natA, addr 351, addr 352, addr 356], univs := #[.succ .zero] }
    (modeAt (if good then [(1, 4, erasedM)] else []))
  [(addr 350, block), (addr 351, projI (addr 350) 0), (addr 352, projI (addr 350) 1),
   (addr 353, projC (addr 350) 0 0), (addr 354, projC (addr 350) 1 0), (addr 355, aRec), (addr 356, bRec),
   (addr 357, useB2)]

def v1FollowUp (t : IO.Ref Tally) : IO Unit := do
  let p ← loadPre
  let natA ← p.role .nat
  readCheck t "V1 follow-up: K.rec passed unapplied as an argument, its rule not erasing b: refused (found standing alone)"
    (p.subj (useKARecord natA false :: kRecords natA false false) (addr 345))
    "is erased in its constructor and not in minor premise 0"
  readCheck t "V1 follow-up: B.rec called, A.rec reached through its rule, both erasing mA's x: accept"
    (p.subj (abcRecords natA true) (addr 357)) ""
  -- REPAIR V1 (follow-up): accepted before (only the called recursor's rules were compared)
  readCheck t "V1 follow-up: B.rec called, A.rec (reached only through B.rec's rule) not erasing x: refused"
    (p.subj (abcRecords natA false) (addr 357)) "the rules of a raw recursor"

/-! ### V3 (note 12 §2.3, B.18, the lead's ruling): eliminators applied in part

A case definition is entered only as a `Term.case`, which `readTerm` builds at a full
application; called otherwise it is under-applied, and `runR` is stuck at it (`callWith` has no
case for it), while a native run would form a partial application whose alternatives arrive
later at a variable head (REPLY-2 §3.1). As landed `anCall` took it as an unknown call. A raw
recursor over an inductive with an erased constructor field is likewise refused unless its spine
is saturated. No run violates: `runR` is stuck at both. -/

def cLd := mem 500
def gUnder := mem 501

def pV3 : Prog := prog [(cLd, .caseDef caseL), (gUnder, body [par] (app (.const cLd .val) [v 0]))]

def v3Cases : List Case := [
  -- REPAIR V3: accepted before (an unknown call)
  { label := "V3 a case definition on lists applied to its major premise only (gUnder)", P := pV3,
    seed := gUnder, inp := oneList, toCheck := [gUnder], verdict := .refuse "an under-applied case definition",
    run := [(0, .stuck)] }]

/-- `kCases.{u} (motive : K → Sort u) (t : K) (m : (a b c : Nat) → motive (K.mk a b c)) : motive t :=
K.rec.{u} motive m t` (342; a case shape: its minor premise forwarded, of arity 3, major 1),
`useKC (k : K) : ((a b c : Nat) → Nat) → Nat := kCases.{1} (fun _ => Nat) k` (343, under-applied)
and `useKS (k : K) : Nat := kCases.{1} (fun _ => Nat) k (fun a b c => a)` (344, a full
application); `useKP (n : Nat) : K → Nat := K.rec.{1} (fun _ => Nat) (fun a b c => n)` (346, the
raw recursor at two of its three arguments, its minor premise's `b` erased as `K.rec`'s). -/
def v3Records (natA : Address) : List (Address × Ixon.Constant) :=
  let nat := xRef 0
  let mDom := Ixon.Expr.all nat (.all nat (.all nat (.app (xVar 4) (xApp (xRef 2) [xVar 2, xVar 1, xVar 0]))))
  let motive := Ixon.Expr.all (xRef 1) (.sort 0)
  let kcDef : Ixon.Definition :=
    { safeDef (.all motive (.all (xRef 1) (.all mDom (.app (xVar 2) (xVar 1)))))
        (.lam motive (.lam (xRef 1) (.lam mDom (xApp (xRef 3 #[0]) [xVar 2, xVar 0, xVar 1]))))
      with lvls := 1 }
  let kCases : Ixon.Constant := withSection
    { info := .defn kcDef,
      sharing := #[], refs := #[natA, addr 271, addr 272, addr 273], univs := #[.var 0] }
    (modeAt [(0, 5, erasedM), (1, 5, erasedM)])
  let three := Ixon.Expr.all nat (.all nat (.all nat nat))
  let useKC : Ixon.Constant := withSection
    { info := .defn (safeDef (.all (xRef 1) (.all three nat)) (.lam (xRef 1) (xApp (xRef 2 #[0]) [.lam (xRef 1) nat, xVar 0]))),
      sharing := #[], refs := #[natA, addr 271, addr 342], univs := #[.succ .zero] }
  let useKS : Ixon.Constant := withSection
    { info := .defn (safeDef (.all (xRef 1) nat) (.lam (xRef 1) (xApp (xRef 2 #[0])
        [.lam (xRef 1) nat, xVar 0, .lam nat (.lam nat (.lam nat (xVar 2)))]))),
      sharing := #[], refs := #[natA, addr 271, addr 342], univs := #[.succ .zero] }
  let useKP : Ixon.Constant := withSection
    { info := .defn (safeDef (.all nat (.all (xRef 1) nat)) (.lam nat (xApp (xRef 3 #[0])
        [.lam (xRef 1) nat, .lam nat (.lam nat (.lam nat (xVar 3)))]))),
      sharing := #[], refs := #[natA, addr 271, addr 272, addr 273], univs := #[.succ .zero] }
    (modeAt [(1, 3, erasedM)])
  [(addr 342, kCases), (addr 343, useKC), (addr 344, useKS), (addr 346, useKP)]

def v3Eliminators (t : IO.Ref Tally) : IO Unit := do
  let p ← loadPre
  let natA ← p.role .nat
  let ks := kRecords natA false true ++ v3Records natA
  readCheck t "V3 kCases (a case shape over K) applied in full (useKS): accept" (p.subj ks (addr 344)) ""
  -- REPAIR V3: the three refusals below were accepted before
  readCheck t "V3 kCases applied to its motive and major premise only (useKC): refused"
    (p.subj ks (addr 343)) "an under-applied case definition (2 of 3 arguments)" (byChecker := true)
  readCheck t "V3 K.rec (b erased in its constructor and its minor premise) at two of three arguments (useKP): refused"
    (p.subj ks (addr 346)) "applied to 2 of its 3 arguments"
  readCheck t "V3 K.rec passed unapplied as an argument, its rule erasing b (useKA): refused"
    (p.subj (useKARecord natA true :: ks) (addr 345)) "applied to 0 of its 3 arguments"

/-! ### V4 (note 12 §2.4, the lead's ruling): well-formed records, on both paths

As landed `allDefault` (the fast path's test of `Ix.ModeCheck`, which then accepts without typing
or reading) looked neither at a record's binder-data section nor at its assertions, `check`
(through `Reading.complete`) at the section only, and `recordDefault` not at a definition's
assertions. One record per subject (360), under the empty role table. -/

def boolOrErr : Except String Bool → String
  | .ok b => s!"ok {b}"
  | .error e => s!"error: {e}"

def v4WellFormed (t : IO.Ref Tally) : IO Unit := do
  let table : Ix.Kernel.RoleTable := { version := 0, bound := #[], evidence := #[] }
  let mk (c : Ixon.Constant) : Subject :=
    { table, store := fun a => if a == addr 360 then some c else none, seeds := [addr 360] }
  let has (w frag : String) := (w.splitOn frag).length > 1
  -- an axiom `∀ (x : Sort 0), Sort 0` with no binder-data section
  let noSection : Ixon.Constant :=
    { info := .axio ⟨false, 0, .all (.sort 0) (.sort 0)⟩, sharing := #[], refs := #[], univs := #[.zero] }
  let d1 := allDefault (mk noSection)
  let v1 := check {} Ix.Kernel.Env.empty (mk noSection)
  -- REPAIR V4: allDefault answered `ok true` (Ix.ModeCheck accepted, unread)
  check1 t "V4 a record with an incomplete binder-data section: allDefault an error, check refuses"
    ((match d1 with | .error e => has e "binder-data section is incomplete" | .ok _ => false) &&
      (match v1 with | .refuse _ w => has w "binder-data section is incomplete" | _ => false))
    s!"allDefault {boolOrErr d1}; check {verdictLong v1}"
  -- a theorem asserting a bounded stack (no binder, so a complete section)
  let thmDef : Ixon.Definition :=
    { kind := Ix.DefKind.thm, safety := Ix.DefinitionSafety.safe, asserts := { boundedStack := true },
      lvls := 0, typ := .sort 0, value := .sort 0 }
  let thm : Ixon.Constant := { info := .defn thmDef, sharing := #[], refs := #[], univs := #[.zero] }
  let d2 := allDefault (mk thm)
  let v2 := check {} Ix.Kernel.Env.empty (mk thm)
  -- REPAIR V4: allDefault `ok true`, check accepted on the fast path
  check1 t "V4 a theorem asserting something (modes not canonical): allDefault an error, check refuses"
    ((match d2 with | .error e => has e "not canonical" | .ok _ => false) &&
      (match v2 with | .refuse _ w => has w "not canonical" | _ => false))
    s!"allDefault {boolOrErr d2}; check {verdictLong v2}"
  -- a safe definition asserting a bounded stack, every mode default
  let defA : Ixon.Constant :=
    { info := .defn { thmDef with kind := Ix.DefKind.defn }, sharing := #[], refs := #[], univs := #[.zero] }
  let d3 := allDefault (mk defA)
  let v3 := check {} Ix.Kernel.Env.empty (mk defA)
  -- REPAIR V4: counted as default (allDefault `ok true`, check on the fast path)
  check1 t "V4 a definition asserting something: not default (allDefault false), checked on the slow path, accepted"
    ((match d3 with | .ok false => true | _ => false) && (match v3 with | .accept 1 false => true | _ => false))
    s!"allDefault {boolOrErr d3}; check {verdictLong v3}"
  -- the control: the same definition asserting nothing
  let defN : Ixon.Constant := { defA with info := .defn { thmDef with kind := Ix.DefKind.defn, asserts := {} } }
  let d4 := allDefault (mk defN)
  let v4 := check {} Ix.Kernel.Env.empty (mk defN)
  check1 t "V4 control: the definition asserting nothing: default, the fast path"
    ((match d4 with | .ok true => true | _ => false) && (match v4 with | .accept 0 true => true | _ => false))
    s!"allDefault {boolOrErr d4}; check {verdictLong v4}"

/-! ### V6 (note 12 §4, B.15): a static's result mode is shared

A run body with no parameter is a static: `runR` runs it once (`static`), in whatever region its
first caller has open, with no region of its own and no return rule, and shares its value; a
caller's `anCall` takes its result unconfined. `anDef` read its result mode as for any body, so
a static with a `@[borrowed]` result could return a value confined to the region it was analysed
in. `idBor (@[borrowed] x : List) : @[borrowed] List := x`; `stB : @[borrowed] List := idBor [1]`;
`useStB (n : Nat) : List := stB`: `idBor`'s return renames its region to the one enclosing the
call, which in the run is `useStB`'s, so `useStB`'s shared return finds its result confined.
The test note 12 suggests, `stX : @[borrowed] List := extP [1]` with `extP (x : List) : List` an
extern returning its argument, and `useStX`: an extern cannot return a confined value at a
borrowed result (`ExternVal`), so that run does not violate. Never from records: `readBody`
gives a body without λs the result mode `shared`. -/

def idBor := mem 502
def stB := mem 503
def useStB := mem 504
def extP := mem 506
def stX := mem 507
def useStX := mem 508
def stBs := mem 509

def oneCons : Term := app (.const consR .val) [.irr, .natLit 1, app (.const nilR .val) [.irr] .imm]

def extPOra : ExternOracle := admissibleOnly #[par] fun r args h =>
  if r == extP then match args with
    | [a] => some (h, a)
    | _ => none
  else none

def pV6 : Prog := prog [
  (idBor, body [par .borrowed] (v 0) .borrowed),
  (stB, body [] (app (.const idBor .val) [oneCons]) .borrowed),
  (useStB, body [par .many .leaf] (.const stB .val)),
  (stBs, body [] (app (.const idBor .val) [oneCons]) .shared),
  (extP, .extern #[par] .shared .val .data),
  (stX, body [] (app (.const extP .val) [oneCons]) .borrowed),
  (useStX, body [par .many .leaf] (.const stX .val))]

def v6Cases : List Case := [
  -- REPAIR V6: accepted, and the run ended in borrowEscape
  { label := "V6 a static with a borrowed result returning a call's borrowed result (stB, useStB)", P := pV6,
    seed := useStB, inp := oneNat, toCheck := [idBor, stB, useStB], verdict := .refuse "a static",
    run := [(0, .vioOrOof .borrowEscape)] },
  { label := "V6 control: the same static at a shared result (stBs): refused at its return", P := pV6,
    seed := useStB, inp := oneNat, toCheck := [stBs], verdict := .refuse "borrowEscape",
    run := [(0, .vioOrOof .borrowEscape)] },
  -- REPAIR V6: accepted before; no run violates (an extern returns no confined value)
  { label := "V6 note 12's test: an extern called in a static with a borrowed result (stX, useStX)", P := pV6,
    ext := extPOra, seed := useStX, inp := oneNat, toCheck := [stX, useStX], verdict := .refuse "a static",
    run := [(0, .valOrOof)] }]

/-! ### V7: the class oracle on recursive inductives

`oTypeClass` followed a recursive field (`keptFields` → `irrAt` → `oTypeClass` on the field's
type) into the same type one level deeper each time; since repair L its depth limit is a decline,
so every subject with a value of a recursive, mutual or nested type declined. V7: the oracle
carries the path of the inductive instances (head with levels, parameters) whose constructors it
is analysing, and an instance met again on its path answers `val`.

Hand-made records over the prelude (their own addresses, `a7`), read with the checker's class
oracle over the empty environment (whose constructor analysis reads the records, `ctorShapes`),
checked (`check`) and run (`runR` from a static, no input, fuel 100000):

* `E | c₀ | c₁`; `L | nil | cons (h : E) (t : L)`, its recursor, `Lcases` (a case shape over it),
  `headOr (d : E) (l : L) : E := Lcases (fun _ => E) l d (fun h _ => h)`, `mainL := headOr E.c₀
  [E.c₁]`: a value, `E.c₁`; the same with `l` borrowed, which `check` takes on its slow path.
* the mutual `A | a0 | a (b : B)`, `B | b (a : A)`, the nested `T | leaf | node (cs : Lst T)` (over
  `Lst (α : Type) | nil | cons (h : α) (t : Lst α)`) and the indexed `V : Nat → Type | nil : V 0 |
  cons (h : E) (n : Nat) (t : V n) : V (n + 1)`, each matched by a raw call of its recursor
  (`isA0`, `isLeaf`, `isNil`): stuck, since `runR` is stuck at a recursor (the mutual and nested
  recursors have two motives, so no definition over them is a case shape, `motives == 1`).
* the oracle alone: a cycle of trivial wrappers `W₁ | mk (b : W₂)`, `W₂ | mk (a : W₁)`, asked in
  both orders (`val` both, the same answers: the oracle keeps no memo), and the non-uniform
  `N (α : Type) | mk (x : N (Lst α))`, whose parameter grows without repeating, which still
  declines at the depth limit (and so does `check` of `idN (x : N E) : N E := x`). -/

def a7 (k : Nat) : Address := ⟨⟨#[k.toUInt8, 0x07]⟩⟩
def ctorP (ci params fields : Nat) (typ : Ixon.Expr) : Ixon.Constructor :=
  { isUnsafe := false, lvls := 0, cidx := ci.toUInt64, params := params.toUInt64,
    fields := fields.toUInt64, typ }
def indP (params indices : Nat) (typ : Ixon.Expr) (ctors : Array Ixon.Constructor) : Ixon.Inductive :=
  { isUnsafe := false, lvls := 0, params := params.toUInt64, indices := indices.toUInt64, typ, ctors }
def alls (doms : List Ixon.Expr) (body : Ixon.Expr) : Ixon.Expr := doms.foldr .all body
def lams (doms : List Ixon.Expr) (body : Ixon.Expr) : Ixon.Expr := doms.foldr .lam body
/-- A recursor at one level parameter `u`, no parameters; rules `(fields, rhs)`. -/
def recOf (motives minors indices : Nat) (typ : Ixon.Expr) (rules : List (Nat × Ixon.Expr)) :
    Ixon.Recursor :=
  { k := false, isUnsafe := false, lvls := 1, params := 0, indices := indices.toUInt64,
    motives := motives.toUInt64, minors := minors.toUInt64, typ,
    rules := (rules.map fun (f, rhs) => ({ fields := f.toUInt64, rhs } : Ixon.RecursorRule)).toArray }
def recRecord (rr : Ixon.Recursor) (refs : Array Address) : Ixon.Constant :=
  withSection { info := .recr rr, sharing := #[], refs, univs := #[.var 0] }
def defRecord (typ value : Ixon.Expr) (refs : Array Address) (univs : Array Ixon.Univ := #[])
    (mode : Bool → Nat → Nat → AllMode := fun _ _ _ => {}) : Ixon.Constant :=
  withSection { info := .defn (safeDef typ value), sharing := #[], refs, univs } mode
def blockOf (inds : Array Ixon.Inductive) (refs : Array Address := #[]) : Ixon.Constant :=
  withSection { info := .muts (inds.map .indc), sharing := #[], refs, univs := #[.succ .zero] }

/-- `E | c₀ | c₁` (block 1; `E` 2, `E.c₀` 3, `E.c₁` 4). -/
def eRecords : List (Address × Ixon.Constant) :=
  [(a7 1, blockOf #[indP 0 0 (.sort 0) #[ctorP 0 0 0 (.recur 0 #[]), ctorP 1 0 0 (.recur 0 #[])]]),
   (a7 2, projI (a7 1) 0), (a7 3, projC (a7 1) 0 0), (a7 4, projC (a7 1) 0 1)]

/-- `L` (block 10; `L` 11, `L.nil` 12, `L.cons` 13), `L.rec.{u}` (14), `Lcases.{u} (motive) (t : L)
(mnil) (mcons : (h : E) → (t : L) → motive (L.cons h t)) : motive t := L.rec motive mnil (fun h t
_ => mcons h t) t` (15), `headOr` (16) and `mainL` (17); with `borrowL` (18, 19) `headOr`'s `l` is
`@[borrowed]` (node 1 of its type and of its value). -/
def lRecords (borrowL : Bool) : List (Address × Ixon.Constant) :=
  let blk := blockOf #[indP 0 0 (.sort 0) #[ctorP 0 0 0 (.recur 0 #[]),
    ctorP 1 0 2 (alls [xRef 0, .recur 0 #[]] (.recur 0 #[]))]] #[a7 2]
  -- L.rec: refs L, L.nil, L.cons, E
  let motive := Ixon.Expr.all (xRef 0) (.sort 0)
  let mnil := Ixon.Expr.app (xVar 0) (xRef 1)
  let mcons := alls [xRef 3, xRef 0, .app (xVar 3) (xVar 0)] (.app (xVar 4) (xApp (xRef 2) [xVar 2, xVar 1]))
  let pre := [motive, mnil, mcons]
  let rr := recOf 1 2 0 (alls (pre ++ [xRef 0]) (.app (xVar 3) (xVar 0)))
    [(0, lams pre (xVar 1)),
     (2, lams (pre ++ [xRef 3, xRef 0])
       (xApp (xVar 2) [xVar 1, xVar 0, xApp (.recur 0 #[0]) [xVar 4, xVar 3, xVar 2, xVar 0]]))]
  -- Lcases: refs L, L.nil, L.cons, E, L.rec
  let cMnil := Ixon.Expr.app (xVar 1) (xRef 1)
  let cMcons := alls [xRef 3, xRef 0] (.app (xVar 4) (xApp (xRef 2) [xVar 1, xVar 0]))
  let cDoms := [motive, xRef 0, cMnil, cMcons]
  let minorCons := lams [xRef 3, xRef 0, .app (xVar 5) (xVar 0)] (xApp (xVar 3) [xVar 2, xVar 1])
  let lcases : Ixon.Constant := withSection
    { info := .defn { safeDef (alls cDoms (.app (xVar 3) (xVar 2)))
        (lams cDoms (xApp (xRef 4 #[0]) [xVar 3, xVar 1, minorCons, xVar 2])) with lvls := 1 },
      sharing := #[], refs := #[a7 11, a7 12, a7 13, a7 2, a7 14], univs := #[.var 0] }
  -- headOr (d : E) (l : L) : E; refs E, L, Lcases
  let bor : AllMode := { input := .borrowed }
  let headOr := defRecord (alls [xRef 0, xRef 1] (xRef 0))
    (lams [xRef 0, xRef 1] (xApp (xRef 2 #[0]) [.lam (xRef 1) (xRef 0), xVar 0, xVar 1,
      lams [xRef 0, xRef 1] (xVar 1)]))
    #[a7 2, a7 11, a7 15] #[.succ .zero] (modeAt (if borrowL then [(0, 1, bor), (1, 1, bor)] else []))
  let (hA, mA) := if borrowL then (a7 18, a7 19) else (a7 16, a7 17)
  -- mainL : E := headOr E.c₀ (L.cons E.c₁ L.nil); refs headOr, E.c₀, L.cons, E.c₁, L.nil, E
  let mainL := defRecord (xRef 5) (xApp (xRef 0) [xRef 1, xApp (xRef 2) [xRef 3, xRef 4]])
    #[hA, a7 3, a7 13, a7 4, a7 12, a7 2]
  eRecords ++ [(a7 10, blk), (a7 11, projI (a7 10) 0), (a7 12, projC (a7 10) 0 0), (a7 13, projC (a7 10) 0 1),
    (a7 14, recRecord rr #[a7 11, a7 12, a7 13, a7 2]), (a7 15, lcases), (hA, headOr), (mA, mainL)]

/-- The mutual `A | a0 | a (b : B)`, `B | b (a : A)` (block 30; `A` 31, `B` 32, `A.a0` 33, `A.a` 34,
`B.b` 35), `A.rec.{u}` (36) and `B.rec.{u}` (37), with two motives and three minor premises each,
`isA0 (x : A) : E := A.rec.{1} (fun _ => E) (fun _ => E) E.c₀ (fun _ _ => E.c₁) (fun _ _ => E.c₁) x`
(38) and `mainA := isA0 (A.a (B.b A.a0))` (39). -/
def abRecords7 : List (Address × Ixon.Constant) :=
  let blk := blockOf #[indP 0 0 (.sort 0) #[ctorP 0 0 0 (.recur 0 #[]), ctorP 1 0 1 (.all (.recur 1 #[]) (.recur 0 #[]))],
    indP 0 0 (.sort 0) #[ctorP 0 0 1 (.all (.recur 0 #[]) (.recur 1 #[]))]]
  -- the recursors: refs A, B, A.a0, A.a, B.b, the other recursor
  let motA := Ixon.Expr.all (xRef 0) (.sort 0)
  let motB := Ixon.Expr.all (xRef 1) (.sort 0)
  let ma0 := Ixon.Expr.app (xVar 1) (xRef 2)
  let ma := alls [xRef 1, .app (xVar 2) (xVar 0)] (.app (xVar 4) (.app (xRef 3) (xVar 1)))
  let mb := alls [xRef 0, .app (xVar 4) (xVar 0)] (.app (xVar 4) (.app (xRef 4) (xVar 1)))
  let pre := [motA, motB, ma0, ma, mb]
  let other := xApp (xRef 5 #[0]) [xVar 5, xVar 4, xVar 3, xVar 2, xVar 1, xVar 0]
  let aRec := recOf 2 3 0 (alls (pre ++ [xRef 0]) (.app (xVar 5) (xVar 0)))
    [(0, lams pre (xVar 2)), (1, lams (pre ++ [xRef 1]) (xApp (xVar 2) [xVar 0, other]))]
  let bRec := recOf 2 3 0 (alls (pre ++ [xRef 1]) (.app (xVar 4) (xVar 0)))
    [(1, lams (pre ++ [xRef 0]) (xApp (xVar 1) [xVar 0, other]))]
  let recRefs (o : Address) := #[a7 31, a7 32, a7 33, a7 34, a7 35, o]
  -- isA0: refs A, B, E, E.c₀, E.c₁, A.rec
  let isA0 := defRecord (.all (xRef 0) (xRef 2))
    (.lam (xRef 0) (xApp (xRef 5 #[0]) [.lam (xRef 0) (xRef 2), .lam (xRef 1) (xRef 2), xRef 3,
      lams [xRef 1, xRef 2] (xRef 4), lams [xRef 0, xRef 2] (xRef 4), xVar 0]))
    #[a7 31, a7 32, a7 2, a7 3, a7 4, a7 36] #[.succ .zero]
  -- mainA: refs isA0, A.a, B.b, A.a0, E
  let mainA := defRecord (xRef 4) (.app (xRef 0) (.app (xRef 1) (.app (xRef 2) (xRef 3))))
    #[a7 38, a7 34, a7 35, a7 33, a7 2]
  eRecords ++ [(a7 30, blk), (a7 31, projI (a7 30) 0), (a7 32, projI (a7 30) 1), (a7 33, projC (a7 30) 0 0),
    (a7 34, projC (a7 30) 0 1), (a7 35, projC (a7 30) 1 0), (a7 36, recRecord aRec (recRefs (a7 37))),
    (a7 37, recRecord bRec (recRefs (a7 36))), (a7 38, isA0), (a7 39, mainA)]

/-- `Lst (α : Type) | nil | cons (h : α) (t : Lst α)` (block 50; `Lst` 51, `Lst.nil` 52, `Lst.cons` 53). -/
def lstRecords : List (Address × Ixon.Constant) :=
  [(a7 50, blockOf #[indP 1 0 (.all (.sort 0) (.sort 0)) #[ctorP 0 1 0 (.all (.sort 0) (.app (.recur 0 #[]) (xVar 0))),
      ctorP 1 1 2 (alls [.sort 0, xVar 0, .app (.recur 0 #[]) (xVar 1)] (.app (.recur 0 #[]) (xVar 2)))]]),
   (a7 51, projI (a7 50) 0), (a7 52, projC (a7 50) 0 0), (a7 53, projC (a7 50) 0 1)]

/-- The nested `T | leaf | node (cs : Lst T)` (block 54; `T` 55, `T.leaf` 56, `T.node` 57), its
recursors `T.rec.{u}` (58, major `T`) and `T.rec_1.{u}` (59, major `Lst T`), each with the motives
of `T` and `Lst T` and the four minor premises, `isLeaf (x : T) : E := T.rec.{1} (fun _ => E) (fun
_ => E) E.c₀ (fun _ _ => E.c₁) E.c₀ (fun _ _ _ _ => E.c₀) x` (60) and `mainT := isLeaf (T.node
(Lst.nil T))` (61). -/
def tRecords : List (Address × Ixon.Constant) :=
  let blk := blockOf #[indP 0 0 (.sort 0) #[ctorP 0 0 0 (.recur 0 #[]),
    ctorP 1 0 1 (.all (.app (xRef 0) (.recur 0 #[])) (.recur 0 #[]))]] #[a7 51]
  -- the recursors: refs T, Lst, T.leaf, T.node, Lst.nil, Lst.cons, the other recursor
  let LT := Ixon.Expr.app (xRef 1) (xRef 0)
  let motT := Ixon.Expr.all (xRef 0) (.sort 0)
  let motL := Ixon.Expr.all LT (.sort 0)
  let mleaf := Ixon.Expr.app (xVar 1) (xRef 2)
  let mnode := alls [LT, .app (xVar 2) (xVar 0)] (.app (xVar 4) (.app (xRef 3) (xVar 1)))
  let mnil := Ixon.Expr.app (xVar 2) (.app (xRef 4) (xRef 0))
  let mcons := alls [xRef 0, LT, .app (xVar 6) (xVar 1), .app (xVar 6) (xVar 1)]
    (.app (xVar 7) (xApp (xRef 5) [xRef 0, xVar 3, xVar 2]))
  let pre := [motT, motL, mleaf, mnode, mnil, mcons]
  let tRec := recOf 2 4 0 (alls (pre ++ [xRef 0]) (.app (xVar 6) (xVar 0)))
    [(0, lams pre (xVar 3)),
     (1, lams (pre ++ [LT]) (xApp (xVar 3) [xVar 0,
       xApp (xRef 6 #[0]) [xVar 6, xVar 5, xVar 4, xVar 3, xVar 2, xVar 1, xVar 0]]))]
  let tRec1 := recOf 2 4 0 (alls (pre ++ [LT]) (.app (xVar 5) (xVar 0)))
    [(0, lams pre (xVar 1)),
     (2, lams (pre ++ [xRef 0, LT]) (xApp (xVar 2) [xVar 1, xVar 0,
       xApp (xRef 6 #[0]) [xVar 7, xVar 6, xVar 5, xVar 4, xVar 3, xVar 2, xVar 1],
       xApp (.recur 0 #[0]) [xVar 7, xVar 6, xVar 5, xVar 4, xVar 3, xVar 2, xVar 0]]))]
  let recRefs (o : Address) := #[a7 55, a7 51, a7 56, a7 57, a7 52, a7 53, o]
  -- isLeaf: refs T, Lst, E, E.c₀, E.c₁, T.rec
  let LT' := Ixon.Expr.app (xRef 1) (xRef 0)
  let isLeaf := defRecord (.all (xRef 0) (xRef 2))
    (.lam (xRef 0) (xApp (xRef 5 #[0]) [.lam (xRef 0) (xRef 2), .lam LT' (xRef 2), xRef 3,
      lams [LT', xRef 2] (xRef 4), xRef 3, lams [xRef 0, LT', xRef 2, xRef 2] (xRef 3), xVar 0]))
    #[a7 55, a7 51, a7 2, a7 3, a7 4, a7 58] #[.succ .zero]
  -- mainT: refs isLeaf, T.node, Lst.nil, T, E
  let mainT := defRecord (xRef 4) (.app (xRef 0) (.app (xRef 1) (.app (xRef 2) (xRef 3))))
    #[a7 60, a7 57, a7 52, a7 55, a7 2]
  eRecords ++ lstRecords ++ [(a7 54, blk), (a7 55, projI (a7 54) 0), (a7 56, projC (a7 54) 0 0),
    (a7 57, projC (a7 54) 0 1), (a7 58, recRecord tRec (recRefs (a7 59))), (a7 59, recRecord tRec1 (recRefs (a7 58))),
    (a7 60, isLeaf), (a7 61, mainT)]

/-- The indexed `V : Nat → Type | nil : V 0 | cons (h : E) (n : Nat) (t : V n) : V (n + 1)` (block
70; `V` 71, `V.nil` 72, `V.cons` 73; `Nat`, `Nat.zero`, `Nat.succ` the prelude's), `V.rec.{u}` (74),
`isNil (n : Nat) (x : V n) : E := V.rec.{1} (fun _ _ => E) E.c₀ (fun _ _ _ _ => E.c₁) n x` (75) and
`mainV := isNil 1 (V.cons E.c₁ 0 V.nil)` (76). -/
def vRecords (natA zeroA succA : Address) : List (Address × Ixon.Constant) :=
  let blk := blockOf #[indP 0 1 (.all (xRef 1) (.sort 0)) #[ctorP 0 0 0 (.app (.recur 0 #[]) (xRef 2)),
    ctorP 1 0 3 (alls [xRef 0, xRef 1, .app (.recur 0 #[]) (xVar 0)] (.app (.recur 0 #[]) (.app (xRef 3) (xVar 1))))]]
    #[a7 2, natA, zeroA, succA]
  -- V.rec: refs V, V.nil, V.cons, E, Nat, Nat.zero, Nat.succ
  let Vn := Ixon.Expr.app (xRef 0) (xVar 0)
  let motive := alls [xRef 4, Vn] (.sort 0)
  let mnil := xApp (xVar 0) [xRef 5, xRef 1]
  let mcons := alls [xRef 3, xRef 4, Vn, xApp (xVar 4) [xVar 1, xVar 0]]
    (xApp (xVar 5) [.app (xRef 6) (xVar 2), xApp (xRef 2) [xVar 3, xVar 2, xVar 1]])
  let pre := [motive, mnil, mcons]
  let vRec := recOf 1 2 1 (alls (pre ++ [xRef 4, Vn]) (xApp (xVar 4) [xVar 1, xVar 0]))
    [(0, lams pre (xVar 1)),
     (3, lams (pre ++ [xRef 3, xRef 4, Vn]) (xApp (xVar 3) [xVar 2, xVar 1, xVar 0,
       xApp (.recur 0 #[0]) [xVar 5, xVar 4, xVar 3, xVar 1, xVar 0]]))]
  -- isNil: refs V, E, E.c₀, E.c₁, Nat, V.rec
  let isNil := defRecord (alls [xRef 4, Vn] (xRef 1))
    (lams [xRef 4, Vn] (xApp (xRef 5 #[0]) [lams [xRef 4, Vn] (xRef 1), xRef 2,
      lams [xRef 1, xRef 4, Vn, xRef 1] (xRef 3), xVar 1, xVar 0]))
    #[a7 71, a7 2, a7 3, a7 4, natA, a7 74] #[.succ .zero]
  -- mainV: refs isNil, Nat.succ, Nat.zero, V.cons, E.c₁, V.nil, E
  let mainV := defRecord (xRef 6) (xApp (xRef 0) [.app (xRef 1) (xRef 2), xApp (xRef 3) [xRef 4, xRef 2, xRef 5]])
    #[a7 75, succA, zeroA, a7 73, a7 4, a7 72, a7 2]
  eRecords ++ [(a7 70, blk), (a7 71, projI (a7 70) 0), (a7 72, projC (a7 70) 0 0), (a7 73, projC (a7 70) 0 1),
    (a7 74, recRecord vRec #[a7 71, a7 72, a7 73, a7 2, natA, zeroA, succA]), (a7 75, isNil), (a7 76, mainV)]

/-- The wrapper cycle `W₁ | mk (b : W₂)`, `W₂ | mk (a : W₁)` (block 80; `W₁` 81, `W₂` 82, their
`mk` 83, 84) and `idW (x : W₁) (y : W₂) : W₁ := x` (85). -/
def wRecords : List (Address × Ixon.Constant) :=
  [(a7 80, blockOf #[indP 0 0 (.sort 0) #[ctorP 0 0 1 (.all (.recur 1 #[]) (.recur 0 #[]))],
      indP 0 0 (.sort 0) #[ctorP 0 0 1 (.all (.recur 0 #[]) (.recur 1 #[]))]]),
   (a7 81, projI (a7 80) 0), (a7 82, projI (a7 80) 1), (a7 83, projC (a7 80) 0 0), (a7 84, projC (a7 80) 1 0),
   (a7 85, defRecord (alls [xRef 0, xRef 1] (xRef 0)) (lams [xRef 0, xRef 1] (xVar 1)) #[a7 81, a7 82])]

/-- The non-uniform `N (α : Type) | mk (x : N (Lst α))` (block 90; `N` 91, `N.mk` 92) and
`idN (x : N E) : N E := x` (93). -/
def nRecords : List (Address × Ixon.Constant) :=
  eRecords ++ lstRecords ++
  [(a7 90, blockOf #[indP 1 0 (.all (.sort 0) (.sort 0)) #[ctorP 0 1 1
      (alls [.sort 0, .app (.recur 0 #[]) (.app (xRef 0) (xVar 0))] (.app (.recur 0 #[]) (xVar 1)))]] #[a7 51]),
   (a7 91, projI (a7 90) 0), (a7 92, projC (a7 90) 0 0),
   (a7 93, defRecord (.all (.app (xRef 0) (xRef 1)) (.app (xRef 0) (xRef 1))) (.lam (.app (xRef 0) (xRef 1)) (xVar 0))
      #[a7 91, a7 2])]

/-- The kernel expression `e` as read in the context of the record at `owner` (member 0). -/
def kOf (s : Subject) (owner : Address) (e : Ixon.Expr) : IO KExpr := do
  let x ← must "rcx" ((Reading.make s).rcx noClasses (.member owner 0))
  must "toK" (x.toK [] e)

def clsName : Except String Cls → String
  | .ok c => s!"{repr c}"
  | .error e => s!"error {e}"

/-- Read `s` with the checker's class oracle over the empty environment, check it, run `entry`
(a static: no input) at fuel 100000, and ask the oracle the class of each of `types` (a kernel
expression, its expected class): the reading and `check` accept, the run is as `run` says (and
returns the constructor `value` when given), and each class is as expected. -/
def v7Case (t : IO.Ref Tally) (label : String) (s : Subject) (entry : Address) (run : OExp)
    (types : List (String × KExpr × Cls)) (value : Option Ref := none) : IO Unit := do
  let cl := oracleClassifier Ix.Kernel.Env.empty (ctorShapes (Reading.make s)) {}
  let rp := readProg s cl
  let v := check {} Ix.Kernel.Env.empty s
  let some er := Ix.Kernel.Reader.resolve s.store entry | check1 t label false "the entry does not resolve"
  let (runOk, runStr) := match rp with
    | .ok P =>
      let o := runR P noExtern 100000 er ({} : HB).heap []
      let vOk := match value, o with
        | some r, .value (.imm (.con r')) _ => r == r'
        | some _, _ => false
        | none, _ => true
      (run.ok o && vOk, outcomeLong o)
    | .error _ => (false, "not run")
  let cs := types.map fun (n, T, c) => (n, cl.type 0 T, c)
  let clsOk := cs.all fun (_, r, c) => match r with | .ok c' => c' == c | .error _ => false
  let readOk := match rp with | .ok _ => true | .error _ => false
  check1 t label (readOk && v.isAccept && runOk && clsOk)
    s!"readProg: {readName rp}; check: {verdictLong v}; run: {runStr}; classes: {cs.map fun (n, r, _) => s!"{n} {clsName r}"}"

def v7RecursiveTypes (t : IO.Ref Tally) : IO Unit := do
  let p ← loadPre
  let natA ← p.role .nat
  let zeroA ← p.role .natZero
  let succA ← p.role .natSucc
  let c1 : Ref := .ctor (a7 1) 0 1
  -- REPAIR V7: each case below declined before ("the class oracle's depth limit")
  let sL := p.subj (lRecords false) (a7 17)
  v7Case t "V7 L | nil | cons (h : E) (t : L), matched by a case shape (mainL): accept, a value" sL (a7 17) .value
    [("L", ← kOf sL (a7 16) (xRef 1), .val), ("E", ← kOf sL (a7 16) (xRef 0), .imm)] (some c1)
  let sLB := p.subj (lRecords true) (a7 19)
  v7Case t "V7 the same, headOr's list borrowed (check's slow path): accept, a value" sLB (a7 19) .value
    [("L", ← kOf sLB (a7 18) (xRef 1), .val)] (some c1)
  let sA := p.subj abRecords7 (a7 39)
  v7Case t "V7 mutual A | a0 | a (b : B), B | b (a : A), matched by a raw A.rec (two motives): accept, stuck"
    sA (a7 39) .stuck [("A", ← kOf sA (a7 38) (xRef 0), .val), ("B", ← kOf sA (a7 38) (xRef 1), .val)]
  let sT := p.subj tRecords (a7 61)
  v7Case t "V7 nested T | leaf | node (cs : Lst T), matched by a raw T.rec (two motives): accept, stuck"
    sT (a7 61) .stuck [("T", ← kOf sT (a7 60) (xRef 0), .val),
      ("Lst T", ← kOf sT (a7 60) (.app (xRef 1) (xRef 0)), .val)]
  let sV := p.subj (vRecords natA zeroA succA) (a7 76)
  v7Case t "V7 indexed V : Nat → Type, matched by a raw V.rec: accept, stuck" sV (a7 76) .stuck
    [("V Nat.zero", ← kOf sV (a7 74) (.app (xRef 0) (xRef 5)), .val)]
  -- the wrapper cycle, asked in both orders
  let sW := p.subj wRecords (a7 85)
  let kW1 ← kOf sW (a7 85) (xRef 0)
  let kW2 ← kOf sW (a7 85) (xRef 1)
  let clW := oracleClassifier Ix.Kernel.Env.empty (ctorShapes (Reading.make sW)) {}
  let first := [clW.type 0 kW1, clW.type 0 kW2]
  let second := [clW.type 0 kW2, clW.type 0 kW1]
  let isVal (r : Except String Cls) : Bool := match r with | .ok .val => true | _ => false
  let vW := check {} Ix.Kernel.Env.empty sW
  -- REPAIR V7: declined before
  check1 t "V7 the wrapper cycle W₁ | mk (b : W₂), W₂ | mk (a : W₁): val both, in either order; idW accepted"
    (first.all isVal && second.all isVal && vW.isAccept)
    s!"W₁ then W₂: {first.map clsName}; W₂ then W₁: {second.map clsName}; check idW: {verdictLong vW}"
  -- the non-uniform N α | mk (x : N (Lst α)): unchanged, a decline at the depth limit
  let sN := p.subj nRecords (a7 93)
  let kNE ← kOf sN (a7 93) (.app (xRef 0) (xRef 1))
  let cN := (oracleClassifier Ix.Kernel.Env.empty (ctorShapes (Reading.make sN)) {}).type 0 kNE
  let vN := check {} Ix.Kernel.Env.empty sN
  let depthLimit (e : String) : Bool := (e.splitOn "the class oracle's depth limit").length > 1
  check1 t "V7 the non-uniform N α | mk (x : N (Lst α)): N E declines at the depth limit, and check of idN declines"
    ((match cN with | .error e => depthLimit e | .ok _ => false) &&
      (match vN with | .decline w => depthLimit w | _ => false))
    s!"N E: {clsName cN}; check idN: {verdictLong vN}"

/-! ### V8: `caseShape` and `forwarded` read application spines through sharing references (`ixSpineU`)

`V.casesOn` as compiled by Lean forwards `mcons h n t` with the prefix `mcons h n` behind a
sharing reference (`app (share 3) (var 1)`). Before V8, `caseShape` and `forwarded` used `ixSpine`,
which stopped at a sharing reference in function position, so `V.casesOn` read as a body and `runR`
was stuck on `mainV`. V8 uses `ixSpineU` (and `unshare` for leading λs) so shared and unshared
forms of a matcher are read identically (one positive + three negatives: non-field argument,
permutation / field duplication, erased binder's use), `motives == 1` untouched. -/

def a8 (k : Nat) : Address := ⟨⟨#[k.toUInt8, 0x08]⟩⟩

/-- Build a `V.casesOn`-shaped record at `casesAddr` over `vRecords`'s `V` (`a7 70..74`), with
minor-cons forwarding `mcons a0 a1 a2` either unshared (`shared = false`) or with `mcons a0 a1`
behind `sharing[0]` (`shared = true`, matching Lean's compiled `V.casesOn`). Optional
`outerShared`: lift `V.rec motive mnil` into `sharing[1]` as well. Optional `mode` sets binder
modes on `V.casesOn`. Also builds `isNil` (`a8 10`) calling `casesAddr` and `mainV` (`a8 11`). -/
def v8Records (natA zeroA succA : Address) (casesAddr : Address) (a0 a1 a2 : Ixon.Expr)
    (shared : Bool) (outerShared : Bool := false)
    (mode : Bool → Nat → Nat → AllMode := fun _ _ _ => {}) : List (Address × Ixon.Constant) :=
  -- V.casesOn refs: 0=V, 1=V.nil, 2=V.cons, 3=E, 4=Nat, 5=Nat.zero, 6=Nat.succ, 7=V.rec, 8=E.c₀
  let Vn := Ixon.Expr.app (xRef 0) (xVar 0)
  let motive := alls [xRef 4, Vn] (.sort 0)
  let cMnil := xApp (xVar 2) [xRef 5, xRef 1]
  let cMcons := alls [xRef 3, xRef 4, Vn]
    (xApp (xVar 6) [.app (xRef 6) (xVar 1), xApp (xRef 2) [xVar 2, xVar 1, xVar 0]])
  let cDoms := [motive, xRef 4, Vn, cMnil, cMcons]
  let ihTy := xApp (xVar 7) [xVar 1, xVar 0]
  let minorPre := xApp (xVar 4) [a0, a1]
  let minorBody := if shared then .app (.share 0) a2 else .app minorPre a2
  let minorCons := lams [xRef 3, xRef 4, Vn, ihTy] minorBody
  let outerPre := xApp (xRef 7 #[0]) [xVar 4, xVar 1]
  let outerBody := if outerShared then xApp (.share (if shared then 1 else 0)) [minorCons, xVar 3, xVar 2]
    else xApp outerPre [minorCons, xVar 3, xVar 2]
  let sharing : Array Ixon.Expr :=
    (if shared then #[minorPre] else #[]) ++ (if outerShared then #[outerPre] else #[])
  let vCases : Ixon.Constant := withSection
    { info := .defn { safeDef (alls cDoms (xApp (xVar 4) [xVar 3, xVar 2])) (lams cDoms outerBody)
                      with lvls := 1 },
      sharing,
      refs := #[a7 71, a7 72, a7 73, a7 2, natA, zeroA, succA, a7 74, a7 3],
      univs := #[.var 0] } mode
  -- isNil: refs V, E, E.c₀, E.c₁, Nat, V.casesOn
  let isNil := defRecord (alls [xRef 4, Vn] (xRef 1))
    (lams [xRef 4, Vn] (xApp (xRef 5 #[0]) [lams [xRef 4, Vn] (xRef 1), xVar 1, xVar 0, xRef 2,
      lams [xRef 1, xRef 4, Vn] (xRef 3)]))
    #[a7 71, a7 2, a7 3, a7 4, natA, casesAddr] #[.succ .zero]
  -- mainV: refs isNil, Nat.succ, Nat.zero, V.cons, E.c₁, V.nil, E
  let mainV := defRecord (xRef 6) (xApp (xRef 0) [.app (xRef 1) (xRef 2), xApp (xRef 3) [xRef 4, xRef 2, xRef 5]])
    #[a8 10, succA, zeroA, a7 73, a7 4, a7 72, a7 2]
  vRecords natA zeroA succA ++ [(casesAddr, vCases), (a8 10, isNil), (a8 11, mainV)]

/-- `kCases` over `kRecords`'s `K | mk (a : Nat) (@[erased] b : Nat) (c : Nat)` (`addr 270..273`),
forwarding `m a b c` unshared (`shared = false`) or with `m a b` behind `sharing[0]` (`shared = true`),
plus `badReadB (k : K) : Nat := kCases (fun _ => Nat) k (fun a b c => b)` reading the erased field. -/
def v8KRecords (natA : Address) (casesAddr : Address) (shared : Bool) : List (Address × Ixon.Constant) :=
  let nat := xRef 0
  let mDom := alls [nat, nat, nat] (.app (xVar 4) (xApp (xRef 2) [xVar 2, xVar 1, xVar 0]))
  let motive := Ixon.Expr.all (xRef 1) (.sort 0)
  let minorPre := xApp (xVar 3) [xVar 2, xVar 1]
  let minorBody := if shared then .app (.share 0) (xVar 0) else .app minorPre (xVar 0)
  let minor := lams [nat, nat, nat] minorBody
  let kCases : Ixon.Constant := withSection
    { info := .defn { safeDef (alls [motive, xRef 1, mDom] (.app (xVar 2) (xVar 1)))
        (lams [motive, xRef 1, mDom] (xApp (xRef 3 #[0]) [xVar 2, minor, xVar 1])) with lvls := 1 },
      sharing := if shared then #[minorPre] else #[],
      refs := #[natA, addr 271, addr 272, addr 273], univs := #[.var 0] }
    (modeAt [(0, 5, erasedM), (1, 5, erasedM)])
  let badReadB : Ixon.Constant := withSection
    { info := .defn (safeDef (.all (xRef 1) nat) (.lam (xRef 1) (xApp (xRef 2 #[0])
        [.lam (xRef 1) nat, xVar 0, lams [nat, nat, nat] (xVar 1)]))),
      sharing := #[], refs := #[natA, addr 271, casesAddr], univs := #[.succ .zero] }
  kRecords natA false true ++ [(casesAddr, kCases), (a8 20, badReadB)]

/-- Pre-V8 `caseShape` (using `ixSpine` without unsharing along the spine) for the v5 prelude census. -/
def caseShapePreV8 (s : Subject) (rt : Array (Ref × RunDef)) : Nat → Ref → Option CaseInfo
  | 0, _ => none
  | fuel + 1, r => do
    guard (!runBound rt r)
    let (c, d) ← definitionAt? s r
    guard (d.kind == .defn && d.safety == .safe)
    let owner := r.block
    let mut k := 0
    let mut body := d.value
    for _ in [0:4096] do
      match view body with
      | .ok (.lam _ b) => do k := k + 1; body := b
      | _ => break
    let (h, args) ← (ixSpine 4096 (Ix.Kernel.Reader.unshare c body)).toOption
    let hr ← headRefOf s owner c h
    let major (pos : Nat) : Option Nat := do
      let w ← varOf? c (← args[pos]?)
      guard (w < k)
      pure (k - 1 - w)
    let fwdPre (m : Nat) (map : Nat → Option FieldArg) (e : Ixon.Expr) : Option CaseAlt := do
      let b ← stripLamsU c m e
      let (fh, fargs) ← (ixSpine 4096 (Ix.Kernel.Reader.unshare c b)).toOption
      let w ← varOf? c fh
      guard (m ≤ w && w < m + k)
      let p := k - 1 - (w - m)
      let unit := roleRef? s .punitUnit
      let mut out : Array FieldArg := #[]
      for a in fargs do
        match varOf? c a with
        | some y => guard (y < m); out := out.push (← map (m - 1 - y))
        | none =>
          match view (Ix.Kernel.Reader.unshare c a) with
          | .ok (.ref i) =>
            let some ad := c.refs[i]? | none
            guard (unit.isSome && Ix.Kernel.Reader.resolve s.store ad == unit)
            out := out.push .unit
          | _ => none
      pure { alt := p, args := out }
    match recursorAt? s hr with
    | some (rc, rr) =>
      guard (rr.motives == 1 && rr.rules.size == rr.minors.toNat)
      let nP := rr.params.toNat; let nMin := rr.minors.toNat
      let arity := nP + 1 + nMin + rr.indices.toNat + 1
      guard (args.size == arity)
      let mj ← major (arity - 1)
      let (doms, rest) ← Ix.Kernel.Reader.stripAll rc (nP + 1 + nMin + rr.indices.toNat) rr.typ
      let majorTy ← match view (Ix.Kernel.Reader.unshare rc rest) with | .ok (.all ty _) => some ty | _ => none
      let ind ← Ix.Kernel.Reader.headRef s.store hr.block rc majorTy
      let mut alts : Array CaseAlt := #[]
      for j in [0:nMin] do
        let nf := rr.rules[j]!.fields.toNat
        let dom ← doms[nP + 1 + j]?
        let tele := (Ix.Kernel.Reader.stripAllFull rc 4096 dom).1.length
        guard (nf ≤ tele)
        let nih := tele - nf
        let arg ← args[nP + 1 + j]?
        match varOf? c arg with
        | some w =>
          guard (nih == 0 && w < k)
          alts := alts.push { alt := k - 1 - w, args := (List.range nf).toArray.map FieldArg.field }
        | none => alts := alts.push (← fwdPre tele (fun q => if q < nf then some (.field q) else none) arg)
      pure { ind, arity := k, major := mj, alts }
    | none =>
      let ch ← caseShapePreV8 s rt fuel hr
      guard (args.size == ch.arity)
      let mj ← major ch.major
      let mut alts : Array CaseAlt := #[]
      for ca in ch.alts do
        let arg ← args[ca.alt]?
        match varOf? c arg with
        | some w => guard (w < k); alts := alts.push { alt := k - 1 - w, args := ca.args }
        | none =>
          alts := alts.push (← fwdPre ca.args.size (fun q => do let fa ← ca.args[q]?; guard (fa != .irr); pure fa) arg)
      pure { ind := ch.ind, arity := k, major := mj, alts }

def v8CaseShape (t : IO.Ref Tally) : IO Unit := do
  let p ← loadPre
  let natA ← p.role .nat
  let zeroA ← p.role .natZero
  let succA ← p.role .natSucc
  let c1 : Ref := .ctor (a7 1) 0 1
  let want : CaseInfo :=
    { ind := .member (a7 70) 0, arity := 5, major := 2,
      alts := #[{ alt := 3, args := #[] }, { alt := 4, args := #[.field 0, .field 1, .field 2] }] }
  -- Positive: shared vs unshared V.casesOn (and outer-spine sharing)
  let sU := p.subj (v8Records natA zeroA succA (a8 1) (xVar 3) (xVar 2) (xVar 1) false) (a8 11)
  let sS := p.subj (v8Records natA zeroA succA (a8 2) (xVar 3) (xVar 2) (xVar 1) true) (a8 11)
  let sSO := p.subj (v8Records natA zeroA succA (a8 3) (xVar 3) (xVar 2) (xVar 1) true true) (a8 11)
  let kU := caseShape sU #[] 16 (.member (a8 1) 0)
  let kS := caseShape sS #[] 16 (.member (a8 2) 0)
  let kSO := caseShape sSO #[] 16 (.member (a8 3) 0)
  let kSPre := caseShapePreV8 sS #[] 16 (.member (a8 2) 0)
  -- Also test a leading λ inside a sharing entry (5th λ `mcons` lifted into sharing[1])
  let sLamS :=
    let recs := v8Records natA zeroA succA (a8 23) (xVar 3) (xVar 2) (xVar 1) true
    let recs' := recs.map fun (a, c) =>
      if a != a8 23 then (a, c)
      else match c.info with
        | .defn d =>
          -- d.value is 5 nested lams; lift the 5th lam into sharing[1]
          match d.value with
          | .lam t0 (.lam t1 (.lam t2 (.lam t3 lam4))) =>
            let val' := Ixon.Expr.lam t0 (.lam t1 (.lam t2 (.lam t3 (.share 1))))
            (a, withSection { c with info := .defn { d with value := val' }, sharing := c.sharing.push lam4 })
          | _ => (a, c)
        | _ => (a, c)
    p.subj recs' (a8 11)
  let kLamS := caseShape sLamS #[] 16 (.member (a8 23) 0)
  check1 t "V8 positive: V.casesOn unshared, minor-shared, outer+minor-shared, and lam-shared read identically as the same case shape (pre-V8 missed shared)"
    (kU == some want && kS == some want && kSO == some want && kLamS == some want && kSPre == none)
    s!"unshared={repr kU}; shared={repr kS}; outer+minor={repr kSO}; lam-shared={repr kLamS}; pre-V8 shared={repr kSPre}"
  v7Case t "V8 positive: mainV through unshared V.casesOn accepts and evaluates to E.c₁" sU (a8 11) .value [] (some c1)
  v7Case t "V8 positive: mainV through shared V.casesOn accepts and evaluates to E.c₁ (stuck before V8)" sS (a8 11) .value [] (some c1)
  v7Case t "V8 positive: mainV through outer+minor shared V.casesOn accepts and evaluates to E.c₁" sSO (a8 11) .value [] (some c1)
  -- Negative 1: non-field argument (induction hypothesis `ih` = var 0; constant `E.c₀` = ref 8)
  let sIhU := p.subj (v8Records natA zeroA succA (a8 4) (xVar 3) (xVar 2) (xVar 0) false) (a8 11)
  let sIhS := p.subj (v8Records natA zeroA succA (a8 5) (xVar 3) (xVar 2) (xVar 0) true) (a8 11)
  let sConU := p.subj (v8Records natA zeroA succA (a8 6) (xVar 3) (xVar 2) (xRef 8) false) (a8 11)
  let sConS := p.subj (v8Records natA zeroA succA (a8 7) (xVar 3) (xVar 2) (xRef 8) true) (a8 11)
  check1 t "V8 negative 1 (non-field arg): forwarding ih reads as none in both unshared and shared forms"
    (caseShape sIhU #[] 16 (.member (a8 4) 0) == none && caseShape sIhS #[] 16 (.member (a8 5) 0) == none)
    s!"unshared={repr (caseShape sIhU #[] 16 (.member (a8 4) 0))}; shared={repr (caseShape sIhS #[] 16 (.member (a8 5) 0))}"
  check1 t "V8 negative 1 (non-field arg): forwarding constant E.c₀ reads as none in both unshared and shared forms"
    (caseShape sConU #[] 16 (.member (a8 6) 0) == none && caseShape sConS #[] 16 (.member (a8 7) 0) == none)
    s!"unshared={repr (caseShape sConU #[] 16 (.member (a8 6) 0))}; shared={repr (caseShape sConS #[] 16 (.member (a8 7) 0))}"
  -- Negative 2: permutation (field/IH swap -> none; field permutation -> exact reversed order, not identity; duplicate field -> none)
  let sSwapIhU := p.subj (v8Records natA zeroA succA (a8 8) (xVar 3) (xVar 0) (xVar 1) false) (a8 11)
  let sSwapIhS := p.subj (v8Records natA zeroA succA (a8 9) (xVar 3) (xVar 0) (xVar 1) true) (a8 11)
  check1 t "V8 negative 2a (permutation with ih): mcons h ih t reads as none in both unshared and shared forms"
    (caseShape sSwapIhU #[] 16 (.member (a8 8) 0) == none && caseShape sSwapIhS #[] 16 (.member (a8 9) 0) == none)
    s!"unshared={repr (caseShape sSwapIhU #[] 16 (.member (a8 8) 0))}; shared={repr (caseShape sSwapIhS #[] 16 (.member (a8 9) 0))}"
  let wantPerm : CaseInfo :=
    { ind := .member (a7 70) 0, arity := 5, major := 2,
      alts := #[{ alt := 3, args := #[] }, { alt := 4, args := #[.field 2, .field 1, .field 0] }] }
  let sPermU := p.subj (v8Records natA zeroA succA (a8 12) (xVar 1) (xVar 2) (xVar 3) false) (a8 11)
  let sPermS := p.subj (v8Records natA zeroA succA (a8 13) (xVar 1) (xVar 2) (xVar 3) true) (a8 11)
  let kPermU := caseShape sPermU #[] 16 (.member (a8 12) 0)
  let kPermS := caseShape sPermS #[] 16 (.member (a8 13) 0)
  check1 t "V8 negative 2b (field permutation): mcons t n h reads identically in unshared and shared forms with permuted args (not [0,1,2])"
    (kPermU == some wantPerm && kPermS == some wantPerm && kPermS != some want)
    s!"unshared={repr kPermU}; shared={repr kPermS}"
  let sDupU := p.subj (v8Records natA zeroA succA (a8 14) (xVar 3) (xVar 3) (xVar 1) false) (a8 11)
  let sDupS := p.subj (v8Records natA zeroA succA (a8 15) (xVar 3) (xVar 3) (xVar 1) true) (a8 11)
  check1 t "V8 negative 2c (duplicate field): mcons h h t reads as none in both unshared and shared forms"
    (caseShape sDupU #[] 16 (.member (a8 14) 0) == none && caseShape sDupS #[] 16 (.member (a8 15) 0) == none)
    s!"unshared={repr (caseShape sDupU #[] 16 (.member (a8 14) 0))}; shared={repr (caseShape sDupS #[] 16 (.member (a8 15) 0))}"
  -- Negative 3: erased binder's use (a) erased alternative parameter refused by caseModes;
  -- (b) erased outer index `n` forwarded in minor premise -> not a case shape, refused by check as erasedRead;
  -- (c) erased constructor field `b` read in caller's alternative -> refused by check as erasedRead.
  -- In V.casesOn's root 0 (typ) and root 1 (val): node 0=motive, 1=n (inside motive: 2 ∀s! Wait: motive has 2 ∀s -> nodes 1,2; so n is node 3, t is 4, mnil is 5, mcons is 6!)
  -- Let's target `mcons` (position 4 -> node index: 0=motive(2 inner binders: 1,2), 3=n, 4=t, 5=mnil, 6=mcons)
  let eraseMcons := modeAt [(0, 6, erasedM), (1, 6, erasedM)]
  let sErAltU := p.subj (v8Records natA zeroA succA (a8 16) (xVar 3) (xVar 2) (xVar 1) false false eraseMcons) (a8 11)
  let sErAltS := p.subj (v8Records natA zeroA succA (a8 17) (xVar 3) (xVar 2) (xVar 1) true false eraseMcons) (a8 11)
  readCheck t "V8 negative 3a (erased alt, unshared): caseModes refuses erased mcons" sErAltU
    "major premise or alternative is not of the default mode"
  readCheck t "V8 negative 3a (erased alt, shared): caseModes refuses erased mcons identically" sErAltS
    "major premise or alternative is not of the default mode"
  -- Erase outer index `n` (node 3 in typ & val), and forward outer `n` (`xVar 7`) inside minorCons
  let eraseN := modeAt [(0, 3, erasedM), (1, 3, erasedM)]
  let sErUseU := p.subj (v8Records natA zeroA succA (a8 18) (xVar 3) (xVar 7) (xVar 1) false false eraseN) (a8 18)
  let sErUseS := p.subj (v8Records natA zeroA succA (a8 19) (xVar 3) (xVar 7) (xVar 1) true false eraseN) (a8 19)
  check1 t "V8 negative 3b (erased outer binder used): forwarding outer erased n reads as none in both unshared and shared forms"
    (caseShape sErUseU #[] 16 (.member (a8 18) 0) == none && caseShape sErUseS #[] 16 (.member (a8 19) 0) == none)
    s!"unshared={repr (caseShape sErUseU #[] 16 (.member (a8 18) 0))}; shared={repr (caseShape sErUseS #[] 16 (.member (a8 19) 0))}"
  readCheck t "V8 negative 3b (erased outer binder used, unshared): checker refuses erasedRead" sErUseU
    "erasedRead" (byChecker := true)
  readCheck t "V8 negative 3b (erased outer binder used, shared): checker refuses erasedRead identically" sErUseS
    "erasedRead" (byChecker := true)
  -- Constructor with erased field `b` matched via unshared vs shared `kCases`
  let sKU := p.subj (v8KRecords natA (a8 21) false) (a8 20)
  let sKS := p.subj (v8KRecords natA (a8 22) true) (a8 20)
  let kKU := caseShape sKU #[] 16 (.member (a8 21) 0)
  let kKS := caseShape sKS #[] 16 (.member (a8 22) 0)
  check1 t "V8 negative 3c (erased ctor field): kCases unshared and shared read identically as the same case shape"
    (kKU.isSome && kKU == kKS)
    s!"unshared={repr kKU}; shared={repr kKS}"
  readCheck t "V8 negative 3c (erased ctor field, unshared): reading erased field b refused" sKU
    "erasedRead" (byChecker := true)
  readCheck t "V8 negative 3c (erased ctor field, shared): reading erased field b refused identically" sKS
    "erasedRead" (byChecker := true)
  -- Census over v5 prelude (preludeRecords ++ evidenceRecords): report any constants changing
  let preRecs ← must "preludeRecords" Ix.Kernel.Reader.preludeRecords
  let preEvid ← must "evidenceRecords" Ix.Kernel.Reader.evidenceRecords
  let preSubj : Subject :=
    { table := p.tbl, store := p.base, blob := p.blob,
      seeds := (preRecs ++ preEvid).toList.map (·.1) }
  let mut gained := 0
  let mut lost := 0
  let mut total := 0
  let mut caseDefs := 0
  for (a, c) in preRecs ++ preEvid do
    for r in refsOf a c do
      total := total + 1
      let b0 := (caseShapePreV8 preSubj #[] 16 r).isSome
      let b1 := (caseShape preSubj #[] 16 r).isSome
      if b1 then caseDefs := caseDefs + 1
      if !b0 && b1 then gained := gained + 1
      if b0 && !b1 then lost := lost + 1
  check1 t "V8 census (v5 prelude): zero constants regress from caseDef to body"
    (lost == 0)
    s!"{total} refs, {caseDefs} caseDefs, +{gained} gained, -{lost} lost"

/-! ### Finalized L1 cleanup: `.leaf` consistently region-free in `Check.lean`

Tests covering the five conservative `.leaf` leftovers removed in `Check.lean`
(`callResult` dead branch, `applyValue`, `unknownCall`, `retCheck`, `anProj`). -/

def l1App := mem 230
def l1AppVal := mem 231
def l1Proj := mem 232
def l1ProjS := mem 233
def l1SN := mem 234
def l1SNc := ctr 234 0
def l1ProjVal := mem 235

def pL1 : Prog := prog [
  -- `l1App (@[borrowed] xs : List) : Nat := let f := fun _ => len xs; f 0`
  -- before L1 cleanup, `applyValue` gave the `.leaf` result `f.regs` and refused
  (l1App, body [par .borrowed]
    (.letE (.value .many) .val (lam (par .many .leaf) (lenOf (v 1)) .shared .leaf)
      (app (v 0) [.natLit 0] .leaf)) .shared .leaf),
  -- control: returning `.val` (`xs`) through the closure is still refused
  (l1AppVal, body [par .borrowed]
    (.letE (.value .many) .val (lam (par .many .leaf) (v 1) .shared .val)
      (app (v 0) [.natLit 0]))),
  -- `l1Proj (@[borrowed] k : K) : Nat := k.1` (inherited leaf field of a borrowed container)
  (l1Proj, body [par .borrowed] (.proj K 1 (v 0) .leaf) .shared .leaf),
  -- `SN` with a `@[shared]` `Nat` field and an inherited `List` field
  (l1SN, .ind #[l1SNc]), (l1SNc, .ctor l1SN 0 0 #[fld .leaf .shared, fld .val .inherited]),
  -- `l1ProjS (@[borrowed] sn : SN) : Nat := sn.0` (`@[shared]` leaf field of a borrowed container)
  (l1ProjS, body [par .borrowed] (.proj l1SN 0 (v 0) .leaf) .shared .leaf),
  -- control: projecting the `.val` field of a borrowed `SN` is still refused
  (l1ProjVal, body [par .borrowed] (.proj l1SN 1 (v 0) .val))]

def oneSN : Heap × List Val :=
  let (b, n) := ({} : HB).alloc (.num 9)
  let (b, xs) := b.list [1]
  let (b, sn) := b.alloc (.ctor l1SNc #[n, xs])
  (b.heap, [sn])

def l1CleanupCases : List Case := [
  { label := "L1 cleanup (applyValue): closure capturing borrowed list applied for a leaf result",
    P := pL1, seed := l1App, inp := oneList, toCheck := [l1App],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] },
  { label := "L1 cleanup control (applyValue): closure capturing borrowed list applied for a val result",
    P := pL1, seed := l1AppVal, inp := oneList, toCheck := [l1AppVal],
    verdict := .refuse "borrowEscape", run := [(0, .vio .borrowEscape)] },
  { label := "L1 cleanup (anProj): projecting a leaf field of a borrowed container",
    P := pL1, seed := l1Proj, inp := oneKey, toCheck := [l1Proj],
    verdict := .accept, run := [(0, .value)] },
  { label := "L1 cleanup (anProj): projecting a @[shared] leaf field of a borrowed container",
    P := pL1, seed := l1ProjS, inp := oneSN, toCheck := [l1ProjS],
    verdict := .accept, run := [(0, .value)] },
  { label := "L1 cleanup control (anProj): projecting a val field of a borrowed container",
    P := pL1, seed := l1ProjVal, inp := oneSN, toCheck := [l1ProjVal],
    verdict := .refuse "borrowEscape", run := [(0, .vio .borrowEscape)] }]

/-! ### `Subject.runTable` widened to `List Address` (per-definition `f.eq_def` records & `And` conjunctions) -/

def a9 (k : Nat) : Address := ⟨⟨#[k.toUInt8, 0x09]⟩⟩

def thmRecord (typ : Ixon.Expr) (refs : Array Address) (univs : Array Ixon.Univ := #[])
    (sharing : Array Ixon.Expr := #[]) (mode : Bool → Nat → Nat → AllMode := fun _ _ _ => {}) :
    Ixon.Constant :=
  withSection
    { info := .defn { kind := Ix.DefKind.thm, safety := Ix.DefinitionSafety.safe, lvls := 0,
                      typ, value := .sort 0 },
      sharing, refs, univs } mode

def runTableTests (t : IO.Ref Tally) : IO Unit := do
  let p ← loadPre
  let eqA ← p.role .eq
  let andA ← p.role .and
  let c0 : Ref := .ctor (a7 1) 0 0
  let c1 : Ref := .ctor (a7 1) 0 1
  -- f, g : E → E (kernel bodies return E.c₀), h (x : E) := g x, mainRT := h E.c₀
  let fDef := defRecord (.all (xRef 0) (xRef 0)) (.lam (xRef 0) (xRef 1)) #[a7 2, a7 3]
  let gDef := defRecord (.all (xRef 0) (xRef 0)) (.lam (xRef 0) (xRef 1)) #[a7 2, a7 3]
  let hDef := defRecord (.all (xRef 0) (xRef 0)) (.lam (xRef 0) (.app (xRef 1) (xVar 0))) #[a7 2, a9 2]
  let mainRT := defRecord (xRef 0) (.app (xRef 1) (xRef 2)) #[a7 2, a9 3, a7 3]
  -- f.eq_def : ∀ (x : E), Eq.{1} E (f x) E.c₁; refs: E, Eq, f, E.c₁
  let eqFExpr := Ixon.Expr.all (xRef 0) (xApp (xRef 1 #[0]) [xRef 0, .app (xRef 2) (xVar 0), xRef 3])
  let fEq := thmRecord eqFExpr #[a7 2, eqA, a9 1, a7 4] #[.succ .zero]
  -- g.eq_def : ∀ (x : E), Eq.{1} E (g x) (f x); refs: E, Eq, g, f
  let eqGExpr := Ixon.Expr.all (xRef 0) (xApp (xRef 1 #[0]) [xRef 0, .app (xRef 2) (xVar 0), .app (xRef 3) (xVar 0)])
  let gEq := thmRecord eqGExpr #[a7 2, eqA, a9 2, a9 1] #[.succ .zero]
  -- conj : And (∀ x, f x = E.c₁) (∀ x, g x = f x); refs: E, Eq, f, E.c₁, g, And
  let conjF := Ixon.Expr.all (xRef 0) (xApp (xRef 1 #[0]) [xRef 0, .app (xRef 2) (xVar 0), xRef 3])
  let conjG := Ixon.Expr.all (xRef 0) (xApp (xRef 1 #[0]) [xRef 0, .app (xRef 4) (xVar 0), .app (xRef 2) (xVar 0)])
  let conjEq := thmRecord (xApp (xRef 5) [conjF, conjG]) #[a7 2, eqA, a9 1, a7 4, a9 2, andA] #[.succ .zero]
  -- conj with shared left conjunct `And (f eq)` in sharing[0]
  let conjShared := thmRecord (.app (.share 0) conjG) #[a7 2, eqA, a9 1, a7 4, a9 2, andA] #[.succ .zero]
    #[.app (xRef 5) conjF]
  -- f.eq_def with sharing: sharing[0] = Eq E (f x), sharing[1] = ∀ x, (share 0) E.c₁
  let eqFPre := xApp (xRef 1 #[0]) [xRef 0, .app (xRef 2) (xVar 0)]
  let fEqShared := thmRecord (.share 1) #[a7 2, eqA, a9 1, a7 4] #[.succ .zero]
    #[eqFPre, .all (xRef 0) (.app (.share 0) (xRef 3))]
  -- duplicate f.eq_def, non-theorem f.eq_def, moded binder f.eq_def
  let fEqDup := thmRecord eqFExpr #[a7 2, eqA, a9 1, a7 4] #[.succ .zero]
  let fNotThm := defRecord eqFExpr (.sort 0) #[a7 2, eqA, a9 1, a7 4] #[.succ .zero]
  let fModedEq := thmRecord eqFExpr #[a7 2, eqA, a9 1, a7 4] #[.succ .zero] #[] (modeAt [(0, 0, erasedM)])
  -- L-returning borrowed function `fBor (@[borrowed] l : L) : L := L.nil`, with bad eq_def returning `l` and ok eq_def returning `L.nil`
  let bor : AllMode := { input := .borrowed }
  let fBor := defRecord (.all (xRef 0) (xRef 0)) (.lam (xRef 0) (xRef 1)) #[a7 11, a7 12] #[]
    (modeAt [(0, 0, bor), (1, 0, bor)])
  let fBorBadEq := thmRecord (.all (xRef 0) (xApp (xRef 1 #[0]) [xRef 0, .app (xRef 2) (xVar 0), xVar 0]))
    #[a7 11, eqA, a9 20] #[.succ .zero]
  let fBorOkEq := thmRecord (.all (xRef 0) (xApp (xRef 1 #[0]) [xRef 0, .app (xRef 2) (xVar 0), xRef 3]))
    #[a7 11, eqA, a9 20, a7 12] #[.succ .zero]
  let extra : List (Address × Ixon.Constant) :=
    lRecords false ++
    [(a9 1, fDef), (a9 2, gDef), (a9 3, hDef), (a9 4, mainRT),
     (a9 10, fEq), (a9 11, gEq), (a9 12, conjEq), (a9 13, fEqShared),
     (a9 14, fEqDup), (a9 15, fNotThm), (a9 16, fModedEq), (a9 17, conjShared),
     (a9 20, fBor), (a9 21, fBorBadEq), (a9 22, fBorOkEq)]
  let mkRT (seed : Address) (rt : List Address) : Subject :=
    { p.subj extra seed with runTable := rt }
  -- Control: without runTable, mainRT runs to E.c₀ (from gDef's kernel value)
  v7Case t "runTable control: without runTable, mainRT evaluates to E.c₀" (mkRT (a9 4) []) (a9 4) .value [] (some c0)
  -- Multiple per-definition f.eq_def records: [fEq, gEq]
  let sMulti := mkRT (a9 4) [a9 10, a9 11]
  let adMulti := allDefault sMulti
  let vMulti := check {} Ix.Kernel.Env.empty sMulti
  check1 t "runTable multiple f.eq_def records: allDefault false, check accepts on slow path"
    ((match adMulti with | .ok false => true | _ => false) &&
      (match vMulti with | .accept n false => n ≥ 2 | _ => false))
    s!"allDefault={boolOrErr adMulti}; check={verdictLong vMulti}"
  v7Case t "runTable multiple f.eq_def records [f.eq_def, g.eq_def]: mainRT evaluates to E.c₁" sMulti (a9 4) .value [] (some c1)
  -- Single synthetic And-conjunction record
  v7Case t "runTable synthetic And conjunction: mainRT evaluates to E.c₁" (mkRT (a9 4) [a9 12]) (a9 4) .value [] (some c1)
  -- Shared And-conjunction record
  v7Case t "runTable And conjunction with shared left conjunct: mainRT evaluates to E.c₁" (mkRT (a9 4) [a9 17]) (a9 4) .value [] (some c1)
  -- Sharing inside f.eq_def (Eq prefix and leading ∀ in sharing)
  v7Case t "runTable f.eq_def with sharing references: mainRT evaluates to E.c₁" (mkRT (a9 4) [a9 13, a9 11]) (a9 4) .value [] (some c1)
  -- Modes from f's own type enforced on f.eq_def RHS
  readCheck t "runTable f.eq_def with borrowed parameter returning it: checker refuses borrowEscape"
    (mkRT (a9 20) [a9 21]) "borrowEscape" (byChecker := true)
  readCheck t "runTable f.eq_def with borrowed parameter returning L.nil: checker accepts"
    (mkRT (a9 20) [a9 22]) ""
  -- Negatives
  readCheck t "runTable duplicate binding across two f.eq_def records: refused"
    (mkRT (a9 4) [a9 10, a9 14]) "a definition bound twice by the run table"
  readCheck t "runTable duplicate binding between And conjunction and standalone f.eq_def: refused"
    (mkRT (a9 4) [a9 12, a9 10]) "a definition bound twice by the run table"
  readCheck t "runTable non-theorem record: refused"
    (mkRT (a9 4) [a9 15]) "the run table is not a theorem"
  readCheck t "runTable moded binder in equation theorem: refused"
    (mkRT (a9 4) [a9 16]) "a moded binder in the run table"

/-! ### Pre-proof soundness audit Fixes 1-6 (CheckSound formal prep) -/

def pfInner6 := mem 241
def pfEvil6 := mem 242
def pfMakeSB := mem 243
def pfEvil10 := mem 244
def pfOk10 := mem 245
def pfG3 := mem 246
def pfStepOnce := mem 247
def pfGOnce := mem 248
def pfStepOnceF := mem 249
def pfPrimPap := mem 250
def pfWeirdI := mem 251
def pfWeirdC := ctr 251 0
def pfEvil8b := mem 252
def pfMem (k : Nat) : Ref := .member ⟨⟨#[k.toUInt8, 0x5b]⟩⟩ 0
def pfCtr (k j : Nat) : Ref := .ctor ⟨⟨#[k.toUInt8, 0x5b]⟩⟩ 0 j
def pfMkWeird := pfMem 1
def pfLeakWeird := pfMem 2
def pfOkWeird := pfMem 3
def pfBoolI := pfMem 4
def pfTrueC := pfCtr 4 0
def pfFalseC := pfCtr 4 1
def pfEvilCaseOnce := pfMem 5
def pfOkCaseOnce := pfMem 6
def pfPairI := pfMem 7
def pfPairC := pfCtr 7 0
def pfEvilAltBor := pfMem 8
def pfOkAltBor := pfMem 9
def pfMkId2 := pfMem 10
def pfEvil9a := pfMem 11
def pfF0Curried := pfMem 12
def pfEvil9aPap := pfMem 13
def pfBorUniq := pfMem 14
def pfEvil9b := pfMem 15
def pfPlainUniq := pfMem 16
def pfEvil9bLend := pfMem 17
def pfOk9b := pfMem 18
def pfNullary := pfMem 19
def pfG2_11 := pfMem 20
def pfEvil11b := pfMem 21
def pfEvil11 := pfMem 22
def pfSeed11 := pfMem 23
def pfG3_10 := pfMem 24
def pfEvil10b := pfMem 25
def pfEvil10a := pfMem 26
def pfSeed10 := pfMem 27
def pfHop2_12 := pfMem 28
def pfHop1_12 := pfMem 29
def pfSeed12 := pfMem 30
def pfOkOnce10 := pfMem 31
def pfWeird13I := pfMem 32
def pfWeird13C := pfCtr 32 0
def pfEvil13 := pfMem 33
def pfOk13 := pfMem 34
def pfOkAltUniq := pfMem 35
def pfSW14I := pfMem 36
def pfSW14C := pfCtr 36 0
def pfMkWrap14 := pfMem 37
def pfWrap14 := pfMem 38
def pfEvil14Proj := pfMem 39
def pfEvil14Case := pfMem 40
def pfOk14Consume := pfMem 41
def pfBox15I := pfMem 42
def pfBox15C := pfCtr 42 0
def pfEvil15 := pfMem 43
def pfOk15 := pfMem 44
def pfInBoolTrue : Heap × List Val := (({} : HB).heap, [.imm (.con pfTrueC)])
def pfSkNatArr : Skel := .arrow .many .data .shared .data
def pfSkNat2Arr : Skel := .arrow .many .data .shared pfSkNatArr
def pfSkNatUnk : Skel := .arrow .many .data .shared .unknown
def pfCaseBool : CaseInfo :=
  { ind := pfBoolI, arity := 3, major := 0, alts := #[{ alt := 1, args := #[] }, { alt := 2, args := #[] }] }
def pfCasePair : CaseInfo :=
  { ind := pfPairI, arity := 2, major := 0, alts := #[{ alt := 1, args := #[.field 0, .field 1] }] }
def pfCaseSW14 : CaseInfo :=
  { ind := pfSW14I, arity := 2, major := 0, alts := #[{ alt := 1, args := #[.field 0, .field 1] }] }
def pfSkG3 : Skel := .arrow .unique .data .shared (.arrow .many .data .shared (.arrow .many .data .shared .data))
def pfSkGOnce : Skel := .arrow .once arrowSk .shared (.arrow .many .data .shared .data)

def pfInG3 : Heap × List Val :=
  let (b, xs) := ({} : HB).list [1, 2]
  let (b, f) := b.alloc (.pap pfG3 #[])
  (b.heap, [f, xs])

def pfInGOnce : Heap × List Val :=
  let (b, inc) := ({} : HB).alloc (.pap incR #[])
  let (b, k) := b.alloc (.pap pfGOnce #[])
  (b.heap, [k, inc])

def pfInCaseOnce : Heap × List Val :=
  let (b, xs) := ({} : HB).list [1, 2]
  (b.heap, [xs, .imm (.con pfTrueC)])

def pfExtWeird : ExternOracle := fun r args h =>
  if r == pfMkWeird then
    match args with
    | [a] => some ({ h with objs := h.objs.push ⟨.ctor sboxR #[a], h.nextCap⟩, nextCap := h.nextCap + 1 },
        .ref h.objs.size h.nextCap [])
    | _ => none
  else none

def pfAltBorTerm : Term :=
  .case pfCasePair
    (app (.const pfPairC .val)
      [app (.const consR .val) [.irr, v 0 .leaf, app (.const nilR .val) [.irr] .imm], .natLit 0])
    #[lam (par .borrowed) (lam (par .many .leaf) (v 1) .shared .val) .borrowed .val] #[] .val

def pfProg : Prog := prog [
  -- Fix 2 (`evil6`): plain param wrapped in `@[shared]` field and transferred uniquely
  (pfInner6, body [par] (app (.const consumeSR .val) [app (.const sboxR .val) [v 0]] .leaf) .shared .leaf),
  (pfEvil6, body [par .borrowed] (app (.const pfInner6 .val) [v 0] .leaf) .shared .leaf),
  (pfMakeSB, body [par] (app (.const sboxR .val) [v 0])),
  -- Repair U preserved for `.unique`-returning externs (`#87`): extern embeds plain arg in `@[shared]` field of fresh `@[unique] SBox`
  (pfMkWeird, .extern #[par] .unique .val .data),
  (pfLeakWeird, body [par .borrowed] (.proj S 0 (app (.const pfMkWeird .val) [v 0]) .val)),
  (pfOkWeird, body [par .unique] (.proj S 0 (app (.const pfMkWeird .val) [v 0]) .val)),
  -- Fix 3 (`evil10`): closure returning captured unique binding at `.unique` called twice
  (pfEvil10, body [par .unique]
    (.letE (.value .many) .val (lam (par .many .leaf) (v 1) .unique .val)
      (add (app (.const consumeR .val) [app (v 0) [.natLit 0]] .leaf)
           (app (.const consumeR .val) [app (v 0) [.natLit 1]] .leaf))) .shared .leaf),
  (pfOk10, body [par .unique]
    (app (.const consumeR .val) [app (lam (par .many .leaf) (v 1) .unique .val) [.natLit 0]] .leaf)
    .shared .leaf),
  -- Fix 4 (`evil5d`, `evil5j`): multi-arg PAP applied through `applyValue` retains `onceOnly`
  (pfG3, body [par .unique, par .many .leaf, par .many .leaf] (app (.const consumeR .val) [v 2] .leaf) .shared .leaf),
  (pfStepOnce, body [par .many .val pfSkG3, par .unique]
    (.letE (.value .many) .val (app (v 1) [v 0] .val)
      (add (app (v 0) [.natLit 0, .natLit 1] .leaf) (app (v 0) [.natLit 2, .natLit 3] .leaf))) .shared .leaf),
  (pfGOnce, body [par .once .val arrowSk, par .many .leaf] (app (v 1) [v 0 .leaf] .leaf) .shared .leaf),
  (pfStepOnceF, body [par .many .val pfSkGOnce, par .once .val arrowSk]
    (.letE (.value .many) .val (app (v 1) [v 0] .val)
      (add (app (v 0) [.natLit 0] .leaf) (app (v 0) [.natLit 1] .leaf))) .shared .leaf),
  -- Fix 5 (`evil8b`): `Weird | mk (@[shared] s : List) (inh : List)`
  (pfWeirdI, .ind #[pfWeirdC]),
  (pfWeirdC, .ctor pfWeirdI 0 0 #[fld .val .shared, fld .val .inherited]),
  (pfEvil8b, body [par .unique] (lenOf (.proj pfWeirdI 0 (v 0) .val)) .shared .leaf),
  -- Fix 6a: `.prim` PAP on a borrowed `.val` argument
  (pfPrimPap, body [par .borrowed] (app (.const addR .val) [v 0] .val) .shared .val .unknown),
  -- Fix 7 (`anCase` `killSrc`): once-only closure returned from a case alternative kills its source binding
  (pfBoolI, .ind #[pfTrueC, pfFalseC]),
  (pfTrueC, .ctor pfBoolI 0 0 #[]),
  (pfFalseC, .ctor pfBoolI 1 0 #[]),
  (pfEvilCaseOnce, body [par .unique, par .many .imm]
    (.letE (.value .many) .val (lam (par .many .leaf) (app (.const consumeR .val) [v 2] .leaf) .shared .leaf)
      (add (app (.case pfCaseBool (v 1 .imm) #[v 0, v 0] #[] .val) [.natLit 0] .leaf)
           (app (v 0) [.natLit 1] .leaf))) .shared .leaf),
  (pfOkCaseOnce, body [par .unique, par .many .imm]
    (.case pfCaseBool (v 0 .imm)
      #[app (lam (par .many .leaf) (app (.const consumeR .val) [v 2] .leaf) .shared .leaf) [.natLit 0] .leaf,
        app (lam (par .many .leaf) (app (.const consumeR .val) [v 2] .leaf) .shared .leaf) [.natLit 0] .leaf]
      #[] .leaf) .shared .leaf),
  -- Fix 8 (`anAlt` borrowed region rename): alt `.lam` returning `.borrowed` renames `s` to `innermost`
  (pfPairI, .ind #[pfPairC]),
  (pfPairC, .ctor pfPairI 0 0 #[fld .val, fld .leaf]),
  (pfEvilAltBor, body [par .many .leaf] pfAltBorTerm .shared .val),
  (pfOkAltBor, body [par .many .leaf] pfAltBorTerm .borrowed .val),
  -- Fix 9a (`applyValue` re-checks `valid f` after `callResult`): borrowed capture/PAP arg revoked by `@[unique]` arg
  (pfMkId2, body [par .borrowed] (lam (par .unique) (lenOf (v 1)) .shared .leaf)
    .borrowed .val (.arrow .unique .data .shared .data)),
  (pfEvil9a, body [par .unique]
    (app (app (.const pfMkId2 .val) [v 0] .val) [v 0] .leaf) .shared .leaf),
  (pfF0Curried, body [par .many .leaf, par .borrowed, par .unique]
    (add (lenOf (v 1)) (app (.const consumeR .val) [v 0] .leaf)) .shared .leaf),
  (pfEvil9aPap, body [par .unique]
    (.letE (.value .many) .val (app (.const pfF0Curried .val) [.natLit 0] .val)
      (.letE (.value .many) .val (app (v 0) [v 1] .val)
        (app (v 0) [v 2] .leaf))) .shared .leaf),
  -- Fix 9b (`callResult` post-loop `valid` on `.lend` args): `.borrowed` / `lendPlain` precedes `.unique`
  (pfBorUniq, body [par .borrowed, par .unique]
    (add (lenOf (v 1)) (app (.const consumeR .val) [v 0] .leaf)) .shared .leaf),
  (pfEvil9b, body [par .unique] (app (.const pfBorUniq .val) [v 0, v 0] .leaf) .shared .leaf),
  (pfPlainUniq, body [par, par .unique]
    (add (lenOf (v 1)) (app (.const consumeR .val) [v 0] .leaf)) .shared .leaf),
  (pfEvil9bLend, body [par .unique] (app (.const pfPlainUniq .val) [v 0, v 0] .leaf) .shared .leaf),
  (pfOk9b, body [par .unique, par .unique] (app (.const pfPlainUniq .val) [v 1, v 0] .leaf) .shared .leaf),
  (pfNullary, body [] (.natLit 0) .shared .leaf),
  -- Fix 10 (`admitsNA`): 2-hop `.arrow → .unknown → .data` hiding under `@[unique]` (`evil11`),
  -- `@[once]` (`evil10`), and contravariant `@[once]` domain (`evil12`)
  (pfG2_11, body [par .unique, par .many .leaf] (app (.const consumeR .val) [v 1] .leaf) .shared .leaf),
  (pfEvil11b, body [par .many .val (.arrow .unique .data .shared .data), par .unique]
    (app (v 1) [v 0]) .shared .val .data),
  (pfEvil11, body [par .many .val (.arrow .unique .data .shared .unknown), par .unique]
    (app (.const pfEvil11b .val) [v 1, v 0]) .shared .val .unknown),
  (pfSeed11, body [par .unique]
    (.letE (.value .many) .val (app (.const pfEvil11 .val) [.const pfG2_11 .val, v 0])
      (add (app (v 0) [.natLit 0] .leaf) (app (v 0) [.natLit 1] .leaf))) .shared .leaf),
  (pfG3_10, body [par .unique, par .many .leaf, par .many .leaf]
    (app (.const consumeR .val) [v 2] .leaf) .shared .leaf),
  (pfEvil10b, body [par .once .val pfSkNatArr] (app (v 0) [.natLit 0]) .shared .val .data),
  (pfEvil10a, body [par .once .val pfSkNatUnk] (app (.const pfEvil10b .val) [v 0]) .shared .val .unknown),
  (pfSeed10, body [par .unique]
    (.letE (.value .many) .val (app (.const pfEvil10a .val) [app (.const pfG3_10 .val) [v 0]])
      (add (app (v 0) [.natLit 0] .leaf) (app (v 0) [.natLit 1] .leaf))) .shared .leaf),
  (pfHop2_12, body [par .many .val (.arrow .once pfSkNat2Arr .shared .data), par .unique]
    (app (v 1) [app (.const pfG3_10 .val) [v 0]]) .shared .val .unknown),
  (pfHop1_12, body [par .many .val (.arrow .once pfSkNatUnk .shared .data), par .unique]
    (app (.const pfHop2_12 .val) [v 1, v 0]) .shared .val .unknown),
  (pfSeed12, body [par .unique]
    (.letE (.value .many) .val (app (.const pfHop1_12 .val) [.const pfEvil10b .val, v 0])
      (add (app (v 0) [.natLit 0] .leaf) (app (v 0) [.natLit 1] .leaf))) .shared .leaf),
  (pfOkOnce10, body [par .unique]
    (app (.const pfEvil10b .val)
      [lam (par .many .leaf)
        (app (.const consR .val) [.irr, app (.const consumeR .val) [v 1] .leaf, app (.const nilR .val) [.irr] .imm])
        .shared .val]) .shared .val .data),
  -- Fix 11 (`anCase` `valid`/`isUniq` before `deps.filter` + `anAlt` clears `deps`/`src` on `.unique` return)
  (pfWeird13I, .ind #[pfWeird13C]),
  (pfWeird13C, .ctor pfWeird13I 0 0 #[fld .val .inherited, fld .val .shared]),
  (pfEvil13, body [par .many .imm]
    (.letE (.value .unique) .val
      (.case pfCaseBool (v 0 .imm)
        #[.letE (.value .unique) .val (app (.const consR .val) [.irr, .natLit 1, app (.const nilR .val) [.irr] .imm])
            (app (.const pfWeird13C .val) [v 0, v 0]),
          app (.const pfWeird13C .val)
            [app (.const consR .val) [.irr, .natLit 2, app (.const nilR .val) [.irr] .imm],
             app (.const consR .val) [.irr, .natLit 3, app (.const nilR .val) [.irr] .imm]]]
        #[] .val)
      (lenOf (.proj pfWeird13I 1 (v 0) .val))) .shared .leaf),
  (pfOk13, body [par .many .imm]
    (.letE (.value .unique) .val
      (.case pfCaseBool (v 0 .imm)
        #[.letE (.value .unique) .val (app (.const consR .val) [.irr, .natLit 1, app (.const nilR .val) [.irr] .imm])
            (.letE (.value .unique) .val (app (.const consR .val) [.irr, .natLit 4, app (.const nilR .val) [.irr] .imm])
              (app (.const pfWeird13C .val) [v 1, v 0])),
          app (.const pfWeird13C .val)
            [app (.const consR .val) [.irr, .natLit 2, app (.const nilR .val) [.irr] .imm],
             app (.const consR .val) [.irr, .natLit 3, app (.const nilR .val) [.irr] .imm]]]
        #[] .val)
      (lenOf (.proj pfWeird13I 1 (v 0) .val))) .shared .leaf),
  (pfOkAltUniq, body [par .unique]
    (.letE (.value .unique) .val (app (.const pfPairC .val) [v 0, .natLit 0])
      (.case pfCasePair (v 0)
        #[lam (par .unique) (lam (par .many .leaf) (v 1) .shared .val) .unique .val] #[] .val))
    .unique .val),
  -- Fix 12 (`anProj`/`caseField` preserve `deps` on `@[shared]` fields)
  (pfSW14I, .ind #[pfSW14C]),
  (pfSW14C, .ctor pfSW14I 0 0 #[fld .val .shared, fld .leaf .inherited]),
  (pfMkWrap14, body [par] (app (.const pfSW14C .val) [v 0, .natLit 0])),
  (pfWrap14, body [par .borrowed] (app (.const pfMkWrap14 .val) [v 0]) .borrowed .val),
  (pfEvil14Proj, body [par .unique]
    (.letE (.value .many) .val (.proj pfSW14I 0 (app (.const pfWrap14 .val) [v 0]) .val)
      (.letE (.value .many) .leaf (app (.const consumeR .val) [v 1] .leaf)
        (lenOf (v 1)))) .shared .leaf),
  (pfEvil14Case, body [par .unique]
    (.case pfCaseSW14 (app (.const pfWrap14 .val) [v 0])
      #[lam (par .many .val)
          (lam (par .many .leaf)
            (.letE (.value .many) .leaf (app (.const consumeR .val) [v 2] .leaf) (lenOf (v 2)))
            .shared .leaf)
          .shared .leaf]
      #[] .leaf) .shared .leaf),
  (pfOk14Consume, body [par .unique]
    (.letE (.value .unique) .val (app (.const pfSW14C .val) [v 0, .natLit 0])
      (.case pfCaseSW14 (v 0)
        #[lam (par .many .val) (lam (par .many .leaf) (v 1) .shared .val) .shared .val]
        #[] .val)) .shared .val),
  -- Fix 13 (`anCtor` `.ctor`-allocation branch always returns `cls := .val`, not outer `c`)
  (pfBox15I, .ind #[pfBox15C]),
  (pfBox15C, .ctor pfBox15I 0 0 #[fld .val .inherited, fld .val .inherited]),
  (pfEvil15, body [par .borrowed]
    (.letE (.value .unique) .val (app (.const pfBox15C .val) [v 0, v 0] .imm) (.natLit 0))
    .shared .leaf),
  (pfOk15, body [par .unique, par .unique]
    (.letE (.value .unique) .val (app (.const pfBox15C .val) [v 1, v 0] .val) (.natLit 0))
    .shared .leaf)]

def pfCases : List Case := [
  { label := "Fix 2 (evil6): plain param stored in @[shared] field and consumed uniquely",
    P := pfProg, seed := pfEvil6, inp := oneList, toCheck := [pfEvil6, pfInner6],
    verdict := .refuse "borrowEscape", run := [(0, .vioOrOof .borrowEscape), (100000, .vio .borrowEscape)] },
  { label := "Fix 2 control (makeSB): plain param stored in @[shared] field and returned .shared",
    P := pfProg, seed := pfMakeSB, inp := oneList, toCheck := [pfMakeSB],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] },
  { label := "Repair U + extern (mkWeird): borrowed arg passed to .unique extern with @[shared] field",
    P := pfProg, ext := pfExtWeird, seed := pfLeakWeird, inp := oneList, toCheck := [pfLeakWeird],
    verdict := .refuse "borrowEscape", run := [(0, .vioOrOof .borrowEscape), (100000, .vio .borrowEscape)] },
  { label := "Repair U + extern control (mkWeird on @[unique] arg): accepted and clean",
    P := pfProg, ext := pfExtWeird, seed := pfOkWeird, inp := oneList, toCheck := [pfOkWeird],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] },
  { label := "Fix 3 (evil10): closure returning unique capture at .unique called twice",
    P := pfProg, seed := pfEvil10, inp := oneList, toCheck := [pfEvil10],
    verdict := .refuse, run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  { label := "Fix 3 control (ok10): closure returning unique capture at .unique called once",
    P := pfProg, seed := pfOk10, inp := oneList, toCheck := [pfOk10],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] },
  { label := "Fix 4 (evil5d): multi-arg PAP via applyValue preserves onceOnly",
    P := pfProg, seed := pfStepOnce, inp := pfInG3, toCheck := [pfStepOnce, pfG3],
    verdict := .refuse, run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  { label := "Fix 4 (evil5j): multi-arg @[once] PAP via applyValue preserves onceOnly",
    P := pfProg, seed := pfStepOnceF, inp := pfInGOnce, toCheck := [pfStepOnceF, pfGOnce],
    verdict := .refuse, run := [(0, .vioOrOof .onceReentry), (100000, .vio .onceReentry)] },
  { label := "Fix 6a: .prim PAP on borrowed .val argument refused as borrowEscape",
    P := pfProg, seed := pfPrimPap, inp := oneList, toCheck := [pfPrimPap],
    verdict := .refuse "borrowEscape", run := [(0, .vioOrOof .borrowEscape), (100000, .vio .borrowEscape)] },
  { label := "Fix 7/10 (anCase onceOnly): once-only closure cannot leave a case alternative",
    P := pfProg, seed := pfEvilCaseOnce, inp := pfInCaseOnce, toCheck := [pfEvilCaseOnce],
    verdict := .refuse "onceReentry", run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  { label := "Fix 7/10 control: once-only closure called inside each case alternative",
    P := pfProg, seed := pfOkCaseOnce, inp := pfInCaseOnce, toCheck := [pfOkCaseOnce],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] },
  { label := "Fix 8 (anAlt borrowed rename): .borrowed alt lambda renames closing region to enclosing region",
    P := pfProg, seed := pfEvilAltBor, inp := oneNat, toCheck := [pfEvilAltBor],
    verdict := .refuse "borrowEscape", run := [(0, .vioOrOof .borrowEscape), (100000, .vio .borrowEscape)] },
  { label := "Fix 8 control: .borrowed alt lambda returned @[borrowed]",
    P := pfProg, seed := pfOkAltBor, inp := oneNat, toCheck := [pfOkAltBor],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] },
  { label := "Fix 9a (applyValue valid after callResult): borrowed capture revoked by @[unique] arg",
    P := pfProg, seed := pfEvil9a, inp := oneList, toCheck := [pfEvil9a, pfMkId2],
    verdict := .refuse "revokedUse", run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  { label := "Fix 9a (curried PAP): ((f0 0) u) u revoked by @[unique] arg",
    P := pfProg, seed := pfEvil9aPap, inp := oneList, toCheck := [pfEvil9aPap, pfF0Curried],
    verdict := .refuse "revokedUse", run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  { label := "Fix 9b (callResult post-loop valid): @[borrowed] precedes @[unique] on same binding",
    P := pfProg, seed := pfEvil9b, inp := oneList, toCheck := [pfEvil9b, pfBorUniq],
    verdict := .refuse "revokedUse", run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  { label := "Fix 9b (lendPlain): plain param precedes @[unique] on same binding (leaf result)",
    P := pfProg, seed := pfEvil9bLend, inp := oneList, toCheck := [pfEvil9bLend, pfPlainUniq],
    verdict := .refuse "revokedUse", run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  { label := "Fix 9b control: distinct bindings at plain + @[unique] params",
    P := pfProg, seed := pfOk9b, inp := twoLists, toCheck := [pfOk9b, pfPlainUniq],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] },
  { label := "Fix 10 (evil11): 2-hop .arrow -> .unknown -> .data under @[unique] arrow refused",
    P := pfProg, seed := pfSeed11, inp := oneList, toCheck := [pfSeed11, pfEvil11, pfEvil11b, pfG2_11],
    verdict := .refuse "mode skeletons differ", run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  { label := "Fix 10 (evil10): 2-hop .arrow -> .unknown -> .data through @[once] param refused",
    P := pfProg, seed := pfSeed10, inp := oneList, toCheck := [pfSeed10, pfEvil10a, pfEvil10b, pfG3_10],
    verdict := .refuse "mode skeletons differ", run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  { label := "Fix 10 (evil12): contravariant 2-hop .arrow -> .unknown -> .data in @[once] arrow domain refused",
    P := pfProg, seed := pfSeed12, inp := oneList, toCheck := [pfSeed12, pfHop1_12, pfHop2_12, pfEvil10b, pfG3_10],
    verdict := .refuse "mode skeletons differ", run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  { label := "Fix 10 control: @[once] (Nat -> List) called with non-arrow-returning onceOnly closure",
    P := pfProg, seed := pfOkOnce10, inp := oneList, toCheck := [pfOkOnce10, pfEvil10b],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] },
  { label := "Fix 11 (evil13): local shared dep dropped by anCase deps.filter demotes own to .shared",
    P := pfProg, seed := pfEvil13, inp := pfInBoolTrue, toCheck := [pfEvil13],
    verdict := .refuse "revokedUse", run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  { label := "Fix 11 control (distinct local bindings in Weird.mk): accepted and clean",
    P := pfProg, seed := pfOk13, inp := pfInBoolTrue, toCheck := [pfOk13],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] },
  { label := "Fix 11 control (anAlt @[unique] return clears killed deps): accepted and clean",
    P := pfProg, seed := pfOkAltUniq, inp := oneList, toCheck := [pfOkAltUniq],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] },
  { label := "Fix 12 (exploitProj): @[shared] projection keeps container deps across borrow lend",
    P := pfProg, seed := pfEvil14Proj, inp := oneList, toCheck := [pfEvil14Proj, pfWrap14, pfMkWrap14],
    verdict := .refuse "revokedUse", run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  { label := "Fix 12 (exploitCase): @[shared] caseField keeps container deps across borrow lend",
    P := pfProg, seed := pfEvil14Case, inp := oneList, toCheck := [pfEvil14Case, pfWrap14, pfMkWrap14],
    verdict := .refuse "revokedUse", run := [(0, .vioOrOof .revokedUse), (100000, .vio .revokedUse)] },
  { label := "Fix 12 control (consuming match on @[unique] @[shared]-field struct): accepted and clean",
    P := pfProg, seed := pfOk14Consume, inp := oneList, toCheck := [pfOk14Consume, pfWrap14, pfMkWrap14],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] },
  { label := "Fix 13 (evil15): multi-field anCtor with outer .imm cls still returns .val",
    P := pfProg, seed := pfEvil15, inp := oneList, toCheck := [pfEvil15],
    verdict := .refuse, run := [(0, .vioOrOof .borrowEscape), (100000, .vio .borrowEscape)] },
  { label := "Fix 13 control (distinct @[unique] fields in multi-field ctor): accepted and clean",
    P := pfProg, seed := pfOk15, inp := twoLists, toCheck := [pfOk15],
    verdict := .accept, run := [(0, .valOrOof), (100000, .value)] }]

def a10 (k : Nat) : Address := ⟨⟨#[k.toUInt8, 0x0a]⟩⟩

def preProofExtraTests (t : IO.Ref Tally) : IO Unit := do
  -- Fix 1 (record-level): default-mode body matching non-default inductive K via default-mode
  -- `kCasesDef` + `kAlias` (so caller's `c.refs` mentions NO non-default record!)
  let p ← loadPre
  let natA ← p.role .nat
  let nat := xRef 0
  let kAlias := defRecord (.sort 0) (xRef 0) #[addr 271] #[.succ .zero]
  let mDom := alls [nat, nat, nat] (.app (xVar 4) (xApp (xRef 2) [xVar 2, xVar 1, xVar 0]))
  let motive := Ixon.Expr.all (xRef 1) (.sort 0)
  let minor := lams [nat, nat, nat] (xApp (xVar 3) [xVar 2, xVar 1, xVar 0])
  let kCasesDef : Ixon.Constant := withSection
    { info := .defn { safeDef (alls [motive, xRef 1, mDom] (.app (xVar 2) (xVar 1)))
        (lams [motive, xRef 1, mDom] (xApp (xRef 3 #[0]) [xVar 2, minor, xVar 1])) with lvls := 1 },
      sharing := #[], refs := #[natA, addr 271, addr 272, addr 273], univs := #[.var 0] }
  let badViaAlias : Ixon.Constant := withSection
    { info := .defn (safeDef (.all (xRef 1) nat) (.lam (xRef 1) (xApp (xRef 2 #[0])
        [.lam (xRef 1) nat, xVar 0, lams [nat, nat, nat] (xVar 1)]))),
      sharing := #[], refs := #[natA, a10 1, a10 2], univs := #[.succ .zero] }
  let fix1Recs := kRecords natA false true ++ [(a10 1, kAlias), (a10 2, kCasesDef), (a10 3, badViaAlias)]
  let sFix1 := p.subj fix1Recs (a10 3)
  let isDef (c : Ixon.Constant) : Bool := match recordDefault c with | .ok true => true | _ => false
  let defOk := isDef kAlias && isDef kCasesDef && isDef badViaAlias
  check1 t "Fix 1 setup: kAlias, kCasesDef, badViaAlias are all default-mode records" defOk ""
  readCheck t "Fix 1 (toCheck Term.case): default-mode caller matching non-default K via default caseDef refused as erasedRead"
    sFix1 "erasedRead" (byChecker := true)
  -- Fix 4b (`Skel.admits`): `.arrow` never admits `.data`/`.dataApp` and vice versa
  let arr := Skel.arrow .many .data .shared .data
  check1 t "Fix 4b (Skel.admits): data does not admit arrow, arrow does not admit data, unknown admits default arrow"
    (!Skel.data.admits arr && !arr.admits .data && !(Skel.dataApp .data .data).admits arr &&
      !arr.admits (Skel.dataApp .data .data) && Skel.unknown.admits arr && arr.admits .unknown)
    ""
  -- Fix 5 (`evil8b` `OwnTree`): self-aliased `@[shared]` + `inherited` slot triggers revokedUse in runR
  -- and is excluded by `OwnTree`'s non-owned-slot disjointness
  let (b0, xs) := ({} : HB).list [1]
  let (bSelf, wSelf) := b0.alloc (.ctor pfWeirdC #[xs, xs])
  let (b1, xs2) := b0.list [2]
  let (bDisj, wDisj) := b1.alloc (.ctor pfWeirdC #[xs, xs2])
  let runSelf := runR pfProg noExtern 1000 pfEvil8b bSelf.heap [wSelf]
  let runDisj := runR pfProg noExtern 1000 pfEvil8b bDisj.heap [wDisj]
  let hasNonOwnedAlias (h : Heap) (v : Val) : Bool :=
    let own := ownSet pfProg h 256 v
    own.any fun p => match h.objs[p]? with
      | some o =>
        let os := ownedSlots pfProg o.cell
        match o.cell with
        | .ctor _ fs => (List.range fs.size).any fun i =>
            !os.contains i && match o.cell.slot? i with
              | some w => o.cell.vals.contains w && own.any (fun l => (reachSet h 256 w).contains l)
              | none => false
        | _ => false
      | none => false
  check1 t "Fix 5 (evil8b): self-aliased @[shared]+inherited hits revokedUse and is rejected by OwnTree; disjoint passes"
    (match runSelf, runDisj with
      | .violation .revokedUse, .value .. => hasNonOwnedAlias bSelf.heap wSelf && !hasNonOwnedAlias bDisj.heap wDisj
      | _, _ => false)
    s!"self={outcomeName runSelf} alias={hasNonOwnedAlias bSelf.heap wSelf}; disj={outcomeName runDisj} alias={hasNonOwnedAlias bDisj.heap wDisj}"
  -- Fix 6b (`Eval.select`): non-kept (erased) field in raw heap cell yields `.imm .irr`
  let (bk, n0) := ({} : HB).alloc (.num 5)
  let (bk, rawK) := bk.alloc (.ctor keyR #[n0, n0])
  let caseK : CaseInfo := { ind := K, arity := 2, major := 0, alts := #[{ alt := 1, args := #[.field 0, .field 1] }] }
  let selRes := (select pfProg caseK rawK).run { heap := bk.heap }
  check1 t "Fix 6b (Eval.select): non-kept field yields .imm .irr even if raw cell holds a ref"
    (match selRes with
      | .ok ((0, fs), _) => fs[0]? == some (.imm .irr, true)
      | _ => false)
    ""
  -- #90 item 1 (`papSkel`): strictly under-applied (`n < ps.size`) only
  check1 t "#90 (papSkel): n < ps.size returns some arrow; n >= ps.size and nullary static return none"
    ((papSkel pfProg pfF0Curried 0).isSome && (papSkel pfProg pfF0Curried 2).isSome &&
      (papSkel pfProg pfF0Curried 3).isNone && (papSkel pfProg pfF0Curried 4).isNone &&
      (papSkel pfProg pfMkWeird 0).isSome && (papSkel pfProg pfMkWeird 1).isNone &&
      (papSkel pfProg pfNullary 0).isNone)
    ""
  -- #90 item 3d (`DataFieldOf`): extracts `.ctor` fields, rejects `.clo`/`.pap` internals
  let (bd, n1) := ({} : HB).alloc (.num 9)
  let (bd, c1) := bd.alloc (.ctor sboxR #[n1])
  let (bd, clo1) := bd.alloc (.clo [⟨n1, .many⟩] (par .many .leaf) .shared .leaf #[0] (.var 0 .leaf))
  let (bd, pap1) := bd.alloc (.pap pfF0Curried #[n1])
  check1 t "#90 (DataFieldOf): reads .ctor fields, does not dissect .clo or .pap internals"
    (dataFieldOfB bd.heap c1 n1 && !dataFieldOfB bd.heap clo1 n1 && !dataFieldOfB bd.heap pap1 n1)
    ""

def run : IO UInt32 := do
  let t ← IO.mkRef ({} : Tally)
  IO.println "== Part 1: the suite's cases without a record fixture"
  for c in suiteCases do runCase t c
  limitCase t
  fastPathCase t
  IO.println "== Part 1b: the finding cases as added to the suite"
  for c in SuiteFindings.findingCases do runCase t c
  IO.println "== Part 2: the findings"
  for c in findingCases do runCase t c
  try finding1b t false catch e => check1 t "F1b" false s!"error: {e}"
  try finding6 t false catch e => check1 t "F6" false s!"error: {e}"  -- REPAIR M: true as landed
  finding14ext t
  finding4oracle t
  IO.println "== Part 3: V5, the places that failed open"
  v5oracle t
  for c in gapACases do runCase t c
  v5closure t
  for c in gapBCases do runCase t c
  IO.println "== Part 3, continued: note 12's reading items"
  try v1Recursors t catch e => check1 t "V1" false s!"error: {e}"
  try v2Telescopes t catch e => check1 t "V2" false s!"error: {e}"
  try v1FollowUp t catch e => check1 t "V1 follow-up" false s!"error: {e}"
  for c in v3Cases do runCase t c
  try v3Eliminators t catch e => check1 t "V3" false s!"error: {e}"
  try v4WellFormed t catch e => check1 t "V4" false s!"error: {e}"
  for c in v6Cases do runCase t c
  IO.println "== Part 3, continued: V7, the class oracle on recursive inductives"
  try v7RecursiveTypes t catch e => check1 t "V7" false s!"error: {e}"
  IO.println "== Part 3, continued: V8, caseShape/forwarded through sharing references"
  try v8CaseShape t catch e => check1 t "V8" false s!"error: {e}"
  IO.println "== Part 3, continued: Finalized L1 cleanup"
  for c in l1CleanupCases do runCase t c
  IO.println "== Part 3, continued: Subject.runTable widening (f.eq_def records)"
  try runTableTests t catch e => check1 t "runTable" false s!"error: {e}"
  IO.println "== Part 3, continued: Pre-proof soundness fixes (CheckSound Fixes 1-6)"
  for c in pfCases do runCase t c
  try preProofExtraTests t catch e => check1 t "Pre-proof Fixes 1-6" false s!"error: {e}"
  let s ← t.get
  IO.println s!"== {s.pass} passed, {s.fail} failed"
  for l in s.failed do IO.println s!"   failed: {l}"
  return if s.fail == 0 then 0 else 1

end ModeRepair

def main : IO UInt32 := ModeRepair.run
