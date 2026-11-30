module

public import IxCK.Resource
public import LSpec
public import Ix.CompileCertified
public import Ix.Typing
public import Ix.EnvScope
public import Ix.Meta
import Ix.ModeCheck
import Tests.Ix.SourceContract.SyntaxFixture

/-! # The resource-mode model and checker on small run programs (`resource-modes`)

Each case is a run program built by hand, with an entry and inputs meeting its
declared modes: the reference evaluator `runR` must end as stated (a value, or
the named violation), and the uncertified checker (`IxCK.Resource.checkBodies`)
must accept or refuse as stated. Every case the checker accepts runs without a
violation (`consistent`), which is what its soundness would give on these
inputs. The cases follow the mode rules: erased binders and fields; unique
transfer, consuming match, deep uniqueness, `@shared` fields, leaves; borrows of
parameters, of `let`s and of leaves, leaves read out of a borrowed container;
once binders; capture and partial-application transfers; mode skeletons;
statics; limits; the fast path.

The must-reject cases are records whose interface erases a position that a run
behaviour supplied other than by a checked body reads: a case definition's
alternative, a primitive's argument, a recursor's minor premise, a quotient's
element, a parameter past a run body's λs, and an erased field passed to an
alternative that is not a λ for it. The record cases compile a small fixture
(`Tests/Ix/ResourceModesFixture.lean`), write the mode into one record as a
producer of records could, and read, run and check the result. -/

namespace Tests.ResourceModes

open IxCK.Resource Ixon

/-! ## A small library -/

def addr (k : Nat) : Address := ⟨⟨#[k.toUInt8, 0x5a]⟩⟩
def mem (k : Nat) : Ref := .member (addr k) 0
def ctr (k j : Nat) : Ref := .ctor (addr k) 0 j

/-- A list, `Nat`, a box with an inherited field, a box with a `@shared` field,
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

/-! ## Cases -/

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

/-- Run `entry` on `input` and check `toCheck`: the run ends as `run` says (a
value, or the violation), and the checker accepts exactly when `accept`. -/
def runCase (label : String) (defs : List (Ref × RunDef)) (entry : Ref) (input : Heap × List Val)
    (run : Option Violation) (accept : Bool) (toCheck : List Ref := [entry]) : LSpec.TestSeq :=
  .individualIO label none (do
    let P := prog defs
    let o := runR P noExtern 100000 entry input.1 input.2
    let runOk := match o, run with
      | .value .., none => true
      | .violation k, some k' => k == k'
      | _, _ => false
    let verdict := checkBodies {} P toCheck
    let checkOk := verdict.isAccept == accept
    -- what soundness gives on these inputs: accepted runs do not violate
    let consistent := !verdict.isAccept || match o with
      | .violation _ => false
      | _ => true
    let msg := s!"run: {outcomeName o}; checker: {verdictName verdict}"
    return (runOk && checkOk && consistent, 0, 0, if runOk && checkOk && consistent then none else some msg)) .done

/-! ### Erased binders and fields -/

-- `useErased (@erased n : Nat) : Nat := n + 1`
def useErased := mem 100
-- `keep (@erased n : Nat) (b : List) : List := b`
def keepE := mem 101
-- `leak (k : Key) : Nat := k.ghost`; `idOf (k : Key) : Nat := k.id`
def leak := mem 102
def idOf := mem 103
-- `let (@erased x) := xs; len x`
def eraseLet := mem 104

def erasedCases : List LSpec.TestSeq := [
  runCase "erased: reading an erased parameter" [(useErased, body [par .erased .leaf]
    (add (v 0 .leaf) (.natLit 1)) .shared .leaf)] useErased irrArg (some .erasedRead) false,
  runCase "erased: an erased parameter never read" [(keepE, body [par .erased .leaf, par]
    (v 0))] keepE irrAndList none true,
  runCase "erased: projecting an erased field" [(leak, body [par] (.proj K 0 (v 0) .leaf) .shared .leaf)]
    leak oneKey (some .erasedRead) false,
  runCase "erased: projecting a kept field" [(idOf, body [par] (.proj K 1 (v 0) .leaf) .shared .leaf)]
    idOf oneKey none true,
  runCase "erased: reading an erased let" [(eraseLet, body [par]
    (.letE (.value .erased) .val (v 0) (lenOf (v 0))) .shared .leaf)] eraseLet oneList
    (some .erasedRead) false
]

/-! ### Unique transfer -/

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

def uniqueCases : List LSpec.TestSeq := [
  -- `twice (@unique xs) := consume xs + consume xs`
  runCase "unique: a binding transferred twice" [(twice, body [par .unique]
    (add (app (.const consumeR .val) [v 0] .leaf) (app (.const consumeR .val) [v 0] .leaf)) .shared .leaf)]
    twice oneList (some .revokedUse) false,
  runCase "unique: a binding transferred once" [(once1, body [par .unique]
    (app (.const consumeR .val) [v 0] .leaf) .shared .leaf)] once1 oneList none true,
  -- `share1 (xs : List) := consume xs`; `caller (xs) := share1 xs + len xs`
  runCase "unique: a shared parameter given away, then read by its caller"
    [(share1, body [par] (app (.const consumeR .val) [v 0] .leaf) .shared .leaf),
     (caller, body [par] (add (app (.const share1 .val) [v 0] .leaf) (lenOf (v 0))) .shared .leaf)]
    caller oneList (some .revokedUse) false [share1, caller],
  -- `headU (@unique xs) := match xs with | [] => 0 | _ :: t => len t`
  runCase "unique: a consuming match, the fields used" [(headU, body [par .unique]
    (onList (v 0) (.natLit 0) (lenOf (v 0)) .val .leaf) .shared .leaf)] headU oneList none true,
  -- `headBad (@unique xs) := match xs with | [] => 0 | _ :: _ => len xs`
  runCase "unique: a consumed major read in an alternative" [(headBad, body [par .unique]
    (onList (v 0) (.natLit 0) (lenOf (v 2)) .val .leaf) .shared .leaf)] headBad oneList
    (some .revokedUse) false,
  -- `deep (@unique xs) := match xs with | [] => 0 | h :: t => consume (h :: t) + len t`
  runCase "unique: deep transfer revokes the fields" [(deep, body [par .unique]
    (onList (v 0) (.natLit 0)
      (add (app (.const consumeR .val) [app (.const consR .val) [.irr, v 1, v 0]] .leaf) (lenOf (v 0))) .val .leaf)
    .shared .leaf)] deep oneList (some .revokedUse) false,
  -- `boxS (x : List) := let s := ⟨x⟩ : S; consumeS s + len x` (a `@shared` field)
  runCase "unique: a @shared field stops deep uniqueness" [(boxS, body [par]
    (.letE (.value .many) .val (app (.const sboxR .val) [v 0])
      (add (app (.const consumeSR .val) [v 0] .leaf) (lenOf (v 1)))) .shared .leaf)] boxS oneList none true,
  -- `boxI (x : List) := let s := ⟨x⟩ : B; consumeB s + len x` (an inherited field)
  runCase "unique: an inherited field is transferred with its box" [(boxI, body [par]
    (.letE (.value .many) .val (app (.const boxR .val) [v 0])
      (add (app (.const consumeBR .val) [v 0] .leaf) (lenOf (v 1)))) .shared .leaf)] boxI oneList
    (some .revokedUse) false,
  -- `twiceN (@unique n : Nat) := consumeN n + consumeN n` (a leaf is never unique)
  runCase "unique: a leaf transferred twice" [(twiceN, body [par .unique .leaf]
    (add (app (.const consumeNR .val) [v 0 .leaf] .leaf) (app (.const consumeNR .val) [v 0 .leaf] .leaf))
    .shared .leaf)] twiceN oneNat none true
]

/-! ### Borrows -/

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

def borrowCases : List LSpec.TestSeq := [
  runCase "borrow: a borrowed parameter returned" [(esc, body [par .borrowed] (v 0))] esc oneList
    (some .borrowEscape) false,
  runCase "borrow: a borrowed parameter read" [(peek, body [par .borrowed] (lenOf (v 0)) .shared .leaf)]
    peek oneList none true,
  runCase "borrow: a borrowed parameter returned borrowed" [(same, body [par .borrowed] (v 0) .borrowed)]
    same oneList none true,
  -- `stash (@borrowed b : List) : List := [b]`
  runCase "borrow: a borrowed parameter stored in a cell" [(stash, body [par .borrowed]
    (app (.const consR .val) [.irr, v 0, app (.const nilR .val) [.irr] .imm]))] stash oneList
    (some .borrowEscape) false,
  runCase "borrow: a borrowed parameter given away" [(give, body [par .borrowed]
    (app (.const consumeR .val) [v 0] .leaf) .shared .leaf)] give oneList (some .borrowEscape) false,
  runCase "borrow: a let's loan returned" [(letEsc, body [par] (.letE .borrow .val (v 0) (v 0)))]
    letEsc oneList (some .borrowEscape) false,
  runCase "borrow: a let's loan read" [(letOk, body [par] (.letE .borrow .val (v 0) (lenOf (v 0)))
    .shared .leaf)] letOk oneList none true,
  runCase "borrow: a borrowed leaf returned" [(escN, body [par .borrowed .leaf] (v 0 .leaf) .shared .leaf)]
    escN oneNat (some .borrowEscape) false,
  runCase "borrow: arithmetic on a borrowed leaf" [(addN, body [par .borrowed .leaf]
    (add (v 0 .leaf) (.natLit 1)) .shared .leaf)] addN oneNat none true,
  -- `headN (@borrowed xs : List Nat) : Nat := match xs with | [] => 0 | h :: _ => h`
  runCase "borrow: a leaf read out of a borrowed container is not confined" [(headN, body [par .borrowed]
    (onList (v 0) (.natLit 0) (v 1 .leaf) .leaf .leaf) .shared .leaf)] headN oneList none true,
  -- `storeN (@borrowed n : Nat) : Nat := match [n] with | [] => 0 | h :: _ => h`
  runCase "borrow: a borrowed leaf stored in a cell and read back is a counted value" [(storeN,
    body [par .borrowed .leaf]
      (onList (app (.const consR .val) [.irr, v 0 .leaf, app (.const nilR .val) [.irr] .imm])
        (.natLit 0) (v 1 .leaf) .leaf .leaf) .shared .leaf)] storeN oneNat none true,
  -- `shf (@borrowed b : List) : List := (⟨b⟩ : S).1` (a borrowed value in a `@shared` field)
  runCase "borrow: a borrowed value stored in a @shared field and returned" [(shf,
    body [par .borrowed] (.proj S 0 (app (.const sboxR .val) [v 0]) .val))] shf oneList
    (some .borrowEscape) false
]

/-! ### Once -/

def twiceCall := mem 130
def onceCall := mem 131

def onceCases : List LSpec.TestSeq := [
  runCase "once: a once parameter called twice" [(twiceCall, body [par .once .val arrowSk]
    (add (app (v 0) [.natLit 1] .leaf) (app (v 0) [.natLit 2] .leaf)) .shared .leaf)] twiceCall oneFun
    (some .onceReentry) false,
  runCase "once: a once parameter called once" [(onceCall, body [par .once .val arrowSk]
    (app (v 0) [.natLit 1] .leaf) .shared .leaf)] onceCall oneFun none true
]

/-! ### Captures and partial applications -/

def capOnce := mem 140
def capOuter := mem 141
def capPlain := mem 142
def papT := mem 143

def captureCases : List LSpec.TestSeq := [
  -- `capOnce (@unique xs) := let g := fun u => consume xs; g 0 + g 1`
  runCase "capture: a closure consuming its capture called twice" [(capOnce, body [par .unique]
    (.letE (.value .many) .val (lam (par .many .leaf) (app (.const consumeR .val) [v 1] .leaf) .shared .leaf)
      (add (app (v 0) [.natLit 0] .leaf) (app (v 0) [.natLit 1] .leaf))) .shared .leaf)] capOnce oneList
    (some .revokedUse) false,
  -- `capOuter (@unique xs) := let g := fun u => len xs; len xs`
  runCase "capture: a unique binding captured, then read outside" [(capOuter, body [par .unique]
    (.letE (.value .many) .val (lam (par .many .leaf) (lenOf (v 1)) .shared .leaf) (lenOf (v 1)))
    .shared .leaf)] capOuter oneList (some .revokedUse) false,
  -- `capPlain (xs : List) := let g := fun u => len xs; g 0 + len xs`
  runCase "capture: a shared binding captured and read" [(capPlain, body [par]
    (.letE (.value .many) .val (lam (par .many .leaf) (lenOf (v 1)) .shared .leaf)
      (add (app (v 0) [.natLit 0] .leaf) (lenOf (v 1)))) .shared .leaf)] capPlain oneList none true,
  -- `papT (@unique xs) := let g := consume2 xs; len xs`
  runCase "capture: a partial application transfers its unique argument" [(papT, body [par .unique]
    (.letE (.value .many) .val (app (.const consume2R .val) [v 0]) (lenOf (v 1))) .shared .leaf)] papT oneList
    (some .revokedUse) false
]

/-! ### Skeletons and statics -/

def callUse := mem 150
def callUseOk := mem 151
def badStatic := mem 152
def okStatic := mem 153

def skeletonCases : List LSpec.TestSeq := [
  -- `callUse (xs) := use (fun (@unique y) => consume y) xs`
  runCase "skeleton: a closure with a unique binder at a plain arrow" [(callUse, body [par]
    (app (.const useR .val) [lam (par .unique) (app (.const consumeR .val) [v 0] .leaf) .shared .leaf, v 0] .leaf)
    .shared .leaf)] callUse oneList (some .revokedUse) false,
  runCase "skeleton: a closure with a plain binder at a plain arrow" [(callUseOk, body [par]
    (app (.const useR .val) [lam (par .many) (lenOf (v 0)) .shared .leaf, v 0] .leaf) .shared .leaf)]
    callUseOk oneList none true,
  -- `badStatic := consume tbl + len tbl`
  runCase "static: a static given away, then read" [(badStatic, body []
    (add (app (.const consumeR .val) [.const tblR .val] .leaf) (lenOf (.const tblR .val))) .shared .leaf)] badStatic
    noArgs (some .revokedUse) false,
  runCase "static: a static read twice" [(okStatic, body []
    (add (lenOf (.const tblR .val)) (lenOf (.const tblR .val))) .shared .leaf)] okStatic noArgs none true
]

/-! ### Limits and the fast path -/

/-- A step limit declines. -/
def limitCase : LSpec.TestSeq :=
  .individualIO "limits: the step limit declines" none (do
    let verdict := checkBodies { steps := 3 } (prog []) [lenR]
    let ok := match verdict with
      | .decline _ => true
      | _ => false
    return (ok, 0, 0, if ok then none else some (verdictName verdict))) .done

/-- A closure of default records is accepted without reading; an annotated axiom
is read and refused outside the extern set, accepted inside it. -/
def fastPathCase : LSpec.TestSeq :=
  .individualIO "fast path and externs: default records unread; an annotated axiom only as an extern" none (do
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
    return (ok, 0, 0, if ok then none else
      some s!"{verdictName v1}; {verdictName v2}; {verdictName v3}")) .done

/-! ### Must-reject cases: an erased field at an alternative -/

/-- A case on `Key`: `key g n => alt g n`. -/
def caseK : CaseInfo :=
  { ind := K, arity := 2, major := 0, alts := #[{ alt := 1, args := #[.field 0, .field 1] }] }

def firstOf := mem 160
def altConst := mem 161
def secondOf := mem 162
def altLam := mem 163

def alternativeCases : List LSpec.TestSeq := [
  -- `firstOf (a : List) (b : Nat) : List := a`; `altConst (k : Key) := Key.casesOn k firstOf`
  runCase "must-reject: an erased field passed to an alternative that is not a λ" [
    (firstOf, body [par, par .many .leaf] (v 1)),
    (altConst, body [par] (.case caseK (v 0) #[.const firstOf .val] #[] .val))]
    altConst oneKey (some .erasedRead) false,
  -- `secondOf (b : Nat) : Nat := b`; `altLam (k : Key) := Key.casesOn k (fun (@erased g) => secondOf)`
  runCase "erased: a λ alternative binds the erased field, the rest passed on" [
    (secondOf, body [par .many .leaf] (v 0 .leaf) .shared .leaf),
    (altLam, body [par] (.case caseK (v 0) #[lam (par .erased) (.const secondOf .val) .shared .leaf] #[]
      .leaf) .shared .leaf)]
    altLam oneKey none true
]

/-! ### Must-reject cases from records -/

/-- The fixture compiled: its records and the prelude's, its literal blobs, the
kernel environment its typing installs, its role table, its names' addresses. -/
structure Built where
  env : Ix.Kernel.Env .anon
  table : Ix.Kernel.RoleTable
  store : Ix.Kernel.Reader.Store
  blob : Address → Option ByteArray
  named : Lean.Name → Option Address

def fixtureSeeds : List Lean.Name :=
  [`ModeFixture.main, `ModeFixture.mainRec, `ModeFixture.callF, `ModeFixture.callAdd, `ModeFixture.mkQ]

initialize fixtureFileEnvCache : IO.Ref (Option Lean.Environment) ← IO.mkRef none

def fixtureFileEnv : IO Lean.Environment := do
  if let some env ← fixtureFileEnvCache.get then return env
  let env ← getFileEnv "Tests/Ix/ResourceModesFixture.lean"
  fixtureFileEnvCache.set (some env)
  return env

initialize builtFixtureCache : IO.Ref (Option (Except String Built)) ← IO.mkRef none

def buildFixtureUncached : IO (Except String Built) := do
  let lenv ← fixtureFileEnv
  let consts := Ix.EnvScope.collectSelectedDeps lenv fixtureSeeds
  let (prepared, annotated) ← match Ix.Compile.prepareSourceConstants consts >>= fun p =>
      (Ix.CompileM.checkPreparedSource p).map (p, ·) with
    | .ok p => pure p
    | .error e => return .error s!"preparing: {e}"
  let out ← match ← Ix.CompileM.compileCertifiedPrepared prepared annotated 1 (binderData := true) with
    | .ok o => pure o
    | .error e => return .error s!"compiling: {e}"
  unless out.failures.isEmpty do return .error "compiling: some constants failed"
  let input ← match Ix.Typing.typingInput out.env with
    | .ok i => pure i
    | .error e => return .error s!"typing input: {e}"
  let env ← match Ix.Typing.checkCertified input (Ix.Typing.splitOf input) with
    | .ok env => pure env
    | .error (e, _) => return .error s!"typing: {e}"
  let records : Std.HashMap Address Ixon.Constant :=
    input.ordered.foldl (fun m (a, c, _) => m.insert a c) {}
  let prelude : Std.HashMap Address Ixon.Constant :=
    (input.pre.records ++ input.pre.evidence).foldl (fun m (a, c) => m.insert a c) {}
  let blobs : Std.HashMap Address ByteArray :=
    (input.blobs ++ input.pre.blobs).foldl (fun m (a, b) => m.insert a b) {}
  let named := out.env.named
  let store : Ix.Kernel.Reader.Store := fun a => records[a]? <|> prelude[a]?
  let blob : Address → Option ByteArray := fun a => blobs[a]?
  let addrOf : Lean.Name → Option Address := fun n => (named.get? (Ix.Name.fromLeanName n)).map (·.addr)
  let built : Built := { env := env, table := input.table, store := store, blob := blob, named := addrOf }
  return .ok built

def buildFixture : IO (Except String Built) := do
  if let some cached ← builtFixtureCache.get then return cached
  let built ← buildFixtureUncached
  builtFixtureCache.set (some built)
  return built

/-- Erase the `i`-th leading binder of root `root` of `c` (whose expression is `e`; its
λs with `lam`, else its ∀s): its input mode, in the record's binder-data section, becomes
`erased`. -/
def eraseBinder (c : Ixon.Constant) (root : Nat) (e : Ixon.Expr) (lam : Bool) (i : Nat) :
    Option Ixon.Constant := do
  let full := IxCK.Resource.binderfulEntries c.sharing
  let pos ← (IxCK.Resource.leadingBinders full (!lam) (i + 1) e 0).toOption
  let p ← pos[i]?
  let bi ← c.binders.findIdx? fun b => !b.shared && b.index == root.toUInt64 && b.variant == 0
  let b ← c.binders[bi]?
  let node ← b.nodes[p]?
  let node' : Ixon.BinderNode ← match node with
    | .never m => some (.never { m with input := .erased })
    | .zero m => some (.zero { m with input := .erased })
    | .ifAllZero ps m => some (.ifAllZero ps { m with input := .erased })
    | .undecided m => some (.undecided { m with input := .erased })
    | .share _ => none
  pure { c with binders := c.binders.set! bi { b with nodes := b.nodes.set! p node' } }

/-- Erase parameter `i` of the constant `r` in its record `c`: its type's ∀, and
its value's λ with `inValue`. -/
def eraseParam (c : Ixon.Constant) (r : Ref) (i : Nat) (inValue : Bool) : Option Ixon.Constant :=
  let onDef (base : Nat) (d : Ixon.Definition) : Option Ixon.Constant := do
    let c' ← eraseBinder c base d.typ false i
    if inValue then eraseBinder c' (base + 1) d.value true i else pure c'
  match r, c.info with
  | .member _ 0, .defn d => onDef 0 d
  | .member _ 0, .recr rr => eraseBinder c 0 rr.typ false i
  | .member _ 0, .quot q => eraseBinder c 0 q.typ false i
  | .member _ j, .muts ms => do
    match ← ms[j]? with
    | .defn d => onDef (IxCK.Resource.rootBase c j) d
    | .recr rr => eraseBinder c (IxCK.Resource.rootBase c j) rr.typ false i
    | .indc _ => none
  | _, _ => none

/-- A record case: an entry, the parameter erased in one constant's record (in
its type, and in its value with the flag), the constant the role `natAdd` is
bound to; what the reading, the run and the checker must do. -/
structure RecCase where
  label : String
  entry : Lean.Name
  erase : Option (Lean.Name × Nat × Bool) := none
  prim : Option Lean.Name := none
  reads : Bool
  accept : Bool
  /-- the constructor the run must return, when it reads -/
  value : Option Lean.Name := none

def recordCases : List RecCase := [
  { label := "the fixture as compiled", entry := `ModeFixture.main, reads := true, accept := true,
    value := some `ModeFixture.E.c₂ },
  { label := "must-reject: a case definition's alternative erased, the alternative its case rule selects",
    entry := `ModeFixture.main, erase := some (`ModeFixture.cases', 3, true), reads := false, accept := false },
  { label := "case definition: its motive erased, which its case rule does not read",
    entry := `ModeFixture.main, erase := some (`ModeFixture.cases', 0, true), reads := true, accept := true,
    value := some `ModeFixture.E.c₂ },
  { label := "primitive: a role-bound operation with default modes",
    entry := `ModeFixture.callAdd, prim := some `ModeFixture.myAdd, reads := true, accept := true },
  { label := "must-reject: a role-bound operation with an erased parameter",
    entry := `ModeFixture.callAdd, erase := some (`ModeFixture.myAdd, 0, true), prim := some `ModeFixture.myAdd,
    reads := false, accept := false },
  { label := "must-reject: a recursor's minor premise erased",
    entry := `ModeFixture.mainRec, erase := some (`ModeFixture.E.rec, 2, false), reads := false, accept := false },
  { label := "must-reject: a quotient's element erased",
    entry := `ModeFixture.mkQ, erase := some (`Quot.mk, 2, false), reads := false, accept := false },
  { label := "η-short: an erased parameter past a run body's λs",
    entry := `ModeFixture.callF, erase := some (`ModeFixture.f, 0, false), reads := false, accept := false }
]

/-- `RespectsErasure`, decided over a program's constants. -/
def respectsErasure (s : Subject) (P : Prog) : Bool :=
  P.defs.all fun (r, d) =>
    match d.suppliedReads with
    | none => true
    | some reads =>
      match ifaceErased s r with
      | .ok es => es.all fun i => !reads i
      | .error _ => false

/-- Change the fixture's records as the case says, then read (and decide
`RespectsErasure` of what reads), run and check. -/
def runRecCase (b : Built) (c : RecCase) : Except String (Bool × String) := do
  let refOf (n : Lean.Name) : Except String (Address × Ref) := do
    let some a := b.named n | throw s!"{n} has no address"
    let some r := Ix.Kernel.Reader.resolve b.store a | throw s!"{n} does not resolve"
    pure (a, r)
  let (entryA, entryR) ← refOf c.entry
  let mut store := b.store
  let mut table := b.table
  if let some (n, i, inValue) := c.erase then
    let (_, r) ← refOf n
    let some rc := b.store r.block | throw s!"{n}: no record"
    let some rc' := eraseParam rc r i inValue | throw s!"{n}: the record is not of the expected shape"
    let prev := store
    store := fun x => if x == r.block then some rc' else prev x
  if let some n := c.prim then
    let (a, _) ← refOf n
    table := { table with bound := table.bound.map fun (role, x) =>
      if role == .natAdd then (role, a) else (role, x) }
  let s : Subject := { table, store, blob := b.blob, seeds := [entryA] }
  let cl := oracleClassifier b.env (ctorShapes (Reading.make s)) {}
  let expected ← match c.value with
    | some n => do pure (some (← refOf n).2)
    | none => pure none
  let (readOk, readStr, runStr, valueOk) := match readProg s cl with
    | .error e => (false, s!"the reading fails ({e})", "not run", true)
    | .ok P =>
      let o := runR P noExtern 100000 entryR ({} : HB).heap []
      let valueOk := match expected, o with
        | none, _ => true
        | some r, .value (.imm (.con r')) _ => r == r'
        | some _, _ => false
      let erasureOk := respectsErasure s P
      (true, s!"reads (supplied behaviours respect erasure: {erasureOk})", outcomeName o,
        valueOk && erasureOk)
  let v := check {} b.env s
  let ok := readOk == c.reads && v.isAccept == c.accept && valueOk
  pure (ok, s!"{c.label}: {readStr}; run: {runStr}; checker: {verdictName v}")

def recordCasesTest : LSpec.TestSeq :=
  .individualIO "must-reject cases from records: case definitions, primitives, recursors, quotients, \
    η-short interfaces" none (do
    match ← buildFixture with
    | .error e => return (false, 0, 0, some s!"the fixture: {e}")
    | .ok b =>
      let mut allOk := true
      let mut failed : Array String := #[]
      for c in recordCases do
        let (ok, line) := match runRecCase b c with
          | .ok r => r
          | .error e => (false, s!"{c.label}: {e}")
        IO.println s!"    {if ok then "ok" else "FAIL"} {line}"
        unless ok do
          allOk := false
          failed := failed.push line
      return (allOk, 0, 0, if allOk then none else some ("; ".intercalate failed.toList))) .done

/-! ### Annotated Lean source compile, closure completeness, `DefAsserts`, and `0x04` diagnostics -/

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def collectLamSites (root : Ix.Compile.SourceRoot) (path : List Ix.Compile.SourceStep) :
    Lean.Expr → Array Ix.Compile.BinderSite
  | .app f a =>
    collectLamSites root (path ++ [.appFn]) f ++ collectLamSites root (path ++ [.appArg]) a
  | .lam _ t b _ =>
    #[{ root, path }] ++ collectLamSites root (path ++ [.binderType]) t ++
      collectLamSites root (path ++ [.binderBody]) b
  | .forallE _ t b _ =>
    collectLamSites root (path ++ [.binderType]) t ++ collectLamSites root (path ++ [.binderBody]) b
  | .letE _ t v b _ =>
    collectLamSites root (path ++ [.letType]) t ++ collectLamSites root (path ++ [.letValue]) v ++
      collectLamSites root (path ++ [.letBody]) b
  | .mdata _ e => collectLamSites root (path ++ [.metadata]) e
  | .proj _ _ e => collectLamSites root (path ++ [.projection]) e
  | _ => #[]

private def collectLetSites (root : Ix.Compile.SourceRoot) (path : List Ix.Compile.SourceStep) :
    Lean.Expr → Array Ix.Compile.BinderSite
  | .app f a =>
    collectLetSites root (path ++ [.appFn]) f ++ collectLetSites root (path ++ [.appArg]) a
  | .lam _ t b _ | .forallE _ t b _ =>
    collectLetSites root (path ++ [.binderType]) t ++ collectLetSites root (path ++ [.binderBody]) b
  | .letE _ t v b _ =>
    #[{ root, path }] ++ collectLetSites root (path ++ [.letType]) t ++
      collectLetSites root (path ++ [.letValue]) v ++ collectLetSites root (path ++ [.letBody]) b
  | .mdata _ e => collectLetSites root (path ++ [.metadata]) e
  | .proj _ _ e => collectLetSites root (path ++ [.projection]) e
  | _ => #[]

private def compileWithContracts (consts : List (Lean.Name × Lean.ConstantInfo))
    (contracts : Array Ix.Compile.SourceContract) : IO (Except String Ix.CompileM.CertifiedOut) := do
  let input : Ix.Compile.CompileInput := { constants := consts, contracts }
  match input.prepare >>= fun p => (Ix.CompileM.checkPreparedSource p).map (p, ·) with
  | .error e => return .error e
  | .ok (prepared, annotated) =>
    Ix.CompileM.compileCertifiedPrepared prepared annotated 1 (binderData := true)
      (modeCheck := Ix.ModeCheck.checkArtifact)

private def ownerConst? (ixe : Ixon.Env) (n : Lean.Name) : Option Ixon.Constant := do
  let nd ← ixe.named.get? (Ix.Name.fromLeanName n)
  let c ← ixe.getConst? nd.addr
  let owner := Ixon.CheckOrder.owner nd.addr c
  ixe.getConst? owner

private def envOfSingleConst (c : Ixon.Constant) : Address × Ixon.Env :=
  let bytes := Ixon.serConstant c
  let a := Address.admissionHash bytes
  let lc : Ixon.LazyConstant := { buf := bytes, len := bytes.size, cache := some c }
  (a, { consts := ({} : Std.HashMap Address Ixon.LazyConstant).insert a lc })

def runAnnotatedCompileSuite : IO (Array String) := do
  let mut errs : Array String := #[]
  -- 1. Surface-annotated Lean declarations from `SyntaxFixture`: positive, post-binder-data, and strip/apply
  let senv ← getCompileEnv #[`Tests.Ix.SourceContract.SyntaxFixture]
  let posNames : List Lean.Name := [
    ``Tests.Ix.SourceContract.SyntaxFixture.linear,
    ``Tests.Ix.SourceContract.SyntaxFixture.unique,
    ``Tests.Ix.SourceContract.SyntaxFixture.erased,
    ``Tests.Ix.SourceContract.SyntaxFixture.localResult,
    ``Tests.Ix.SourceContract.SyntaxFixture.localUniqueResult]
  let posConsts := Ix.EnvScope.collectSelectedDeps senv posNames
  match ← Ix.CompileM.compileCertified senv posConsts 2 with
  | .ok _ => errs := errs.push "surface contracts: compileCertified without ModeChecker accepted"
  | .error e =>
    unless hasSubstr e "annotated source is refused" do
      errs := errs.push s!"surface contracts: unexpected noModeChecker message: {e}"
  match ← Ix.CompileM.compileCertified senv posConsts 2 (modeCheck := Ix.ModeCheck.checkArtifact) with
  | .error e => errs := errs.push s!"surface contracts (positive): compileCertified failed: {e}"
  | .ok out =>
    unless out.annotated do errs := errs.push "surface contracts: annotated flag was false"
    for n in posNames do
      match ownerConst? out.env n with
      | none => errs := errs.push s!"surface contracts: missing record for {n}"
      | some c =>
        unless Ix.Compile.BinderData.hasModes c && c.bindersComplete && c.modesCanonical do
          errs := errs.push s!"surface contracts: invalid mode/binder invariants on {n}"
  match ← Ix.CompileM.compileAndFinalize senv posConsts 2 false
      (binderData := .post) (modeCheck := Ix.ModeCheck.checkArtifact) with
  | .error e => errs := errs.push s!"surface contracts (.post): compileAndFinalize failed: {e}"
  | .ok (_, .done postEnv postBytes) =>
    match Ix.Compile.BinderData.strip postEnv with
    | .error e => errs := errs.push s!"surface contracts: BinderData.strip failed: {e}"
    | .ok stripped =>
      for n in posNames do
        match ownerConst? stripped n with
        | none => errs := errs.push s!"surface contracts: stripped env missing {n}"
        | some c =>
          unless Ix.Compile.BinderData.hasModes c && c.bindersComplete do
            errs := errs.push s!"surface contracts: strip lost modes or completeness on {n}"
      match Ix.Compile.BinderData.apply stripped with
      | .error e => errs := errs.push s!"surface contracts: BinderData.apply failed: {e}"
      | .ok (restored, _) =>
        match Ixon.serEnv restored with
        | .error e => errs := errs.push s!"surface contracts: serEnv restored failed: {e}"
        | .ok restoredBytes =>
          unless restoredBytes == postBytes do
            errs := errs.push "surface contracts: strip/apply roundtrip changed serialized bytes"
  | .ok _ => errs := errs.push "surface contracts (.post): finalization did not complete"

  -- 2. Must-reject surface-annotated declarations (`borrowEscape` on return and on `let borrow`)
  for bad in [``Tests.Ix.SourceContract.SyntaxFixture.localShared,
              ``Tests.Ix.SourceContract.SyntaxFixture.sharedLoan] do
    let badConsts := Ix.EnvScope.collectSelectedDeps senv [bad]
    match ← Ix.CompileM.compileCertified senv badConsts 2 (modeCheck := Ix.ModeCheck.checkArtifact) with
    | .ok _ => errs := errs.push s!"surface must-reject {bad}: accepted"
    | .error e =>
      unless hasSubstr e "borrowEscape" do
        errs := errs.push s!"surface must-reject {bad}: expected borrowEscape, got: {e}"

  -- 3. `ModeFixture` source contracts: `let borrow`, 2-variant shared `lam`, tier retry, and must-rejects
  let fenv ← fixtureFileEnv
  -- 3a. Valid `let borrow` + borrowed parameter on heap cell `BoxE`
  let borrowConsts := Ix.EnvScope.collectSelectedDeps fenv [`ModeFixture.letBorrowBox]
  match fenv.find? `ModeFixture.inspectBox, fenv.find? `ModeFixture.letBorrowBox with
  | some inspectCi, some lbCi =>
    let some lbBody := Ix.Compile.sourceBody? lbCi
      | errs := errs.push "letBorrowBox: missing source body"
    let letSites := collectLetSites .body [] lbBody
    match Ix.Compile.SourceContract.ofTelescope inspectCi
        #[{ binder := .position 0, uses := .many, value := .localShared }],
      Ix.Compile.SourceContract.ofTelescope lbCi
        #[{ binder := .position 0, uses := .many, value := .unique }],
      letSites[0]? with
    | .ok cInspect, .ok cLbOuter, some letSite =>
      let cLb : Ix.Compile.SourceContract := {
        source := lbCi
        binders := cLbOuter.binders.push
          { site := letSite, uses := .many, value := .localShared, letKind := .borrowShared } }
      match ← compileWithContracts borrowConsts #[cInspect, cLb] with
      | .error e => errs := errs.push s!"letBorrowBox: failed: {e}"
      | .ok out =>
        match ownerConst? out.env `ModeFixture.letBorrowBox with
        | none => errs := errs.push "letBorrowBox: missing compiled record"
        | some c =>
          let hasLetMode := c.info.binderRoots.any Ix.Compile.BinderData.exprHasLetModes ||
            c.sharing.any Ix.Compile.BinderData.exprHasLetModes
          unless hasLetMode && c.bindersComplete do
            errs := errs.push "letBorrowBox: compiled record lacks LetMode or complete binders"
    | _, _, _ => errs := errs.push "letBorrowBox: contract setup failed"
  | _, _ => errs := errs.push "letBorrowBox: missing fixture declarations"

  -- 3b. Shared `lam` subexpression with two distinct `ix.contract` binder modes (`once` vs `borrowed`)
  let sharedConsts := Ix.EnvScope.collectSelectedDeps fenv [`ModeFixture.sharedLams]
  match fenv.find? `ModeFixture.sharedLams with
  | none => errs := errs.push "sharedLams: missing fixture declaration"
  | some slCi =>
    let some slBody := Ix.Compile.sourceBody? slCi
      | errs := errs.push "sharedLams: missing source body"
    let lamSites := collectLamSites .body [] slBody
    if lamSites.size < 2 then
      errs := errs.push s!"sharedLams: expected 2 lam sites, found {lamSites.size}"
    else
      let cSl : Ix.Compile.SourceContract := {
        source := slCi
        binders := #[
          { site := lamSites[0]!, uses := .linear, value := .shared },
          { site := lamSites[1]!, uses := .many, value := .localShared }] }
      match ← compileWithContracts sharedConsts #[cSl] with
      | .error e => errs := errs.push s!"sharedLams: failed: {e}"
      | .ok out =>
        match ownerConst? out.env `ModeFixture.sharedLams with
        | none => errs := errs.push "sharedLams: missing compiled record"
        | some c =>
          let sharedBlocks := c.binders.filter (·.shared)
          let hasTwoVariants := (List.range c.sharing.size).any fun idx =>
            let vs := sharedBlocks.filter (·.index == idx.toUInt64)
            vs.size == 2 &&
              vs.any (fun b => b.variant == 0 && b.nodes.any (·.mode? == some { input := .once, result := .shared })) &&
              vs.any (fun b => b.variant == 1 && b.nodes.any (·.mode? == some { input := .borrowed, result := .shared }))
          unless c.sharing.size ≥ 1 && hasTwoVariants && c.bindersComplete && c.modesCanonical do
            errs := errs.push s!"sharedLams: expected 2 sharing variants (once/borrowed), got {repr c.binders}"
      -- Also test `BinderData.strip` + `BinderData.apply` on finalized 2-variant `sharedLams`
      let slEnv := Ix.Compile.sourceContractExtension.addEntry fenv cSl
      match ← Ix.CompileM.compileAndFinalize slEnv sharedConsts 2 false
          (modeCheck := Ix.ModeCheck.checkArtifact) with
      | .error e => errs := errs.push s!"sharedLams finalize: failed: {e}"
      | .ok (_, .done slArt slBytes) =>
        match Ix.Compile.BinderData.strip slArt with
        | .error e => errs := errs.push s!"sharedLams strip: failed: {e}"
        | .ok slStripped =>
          match ownerConst? slStripped `ModeFixture.sharedLams with
          | none => errs := errs.push "sharedLams strip: missing owner record"
          | some sc =>
            let sVariants := sc.binders.filter (·.shared)
            unless sVariants.size ≥ 2 && sc.bindersComplete &&
                sVariants.all (·.nodes.all (·.isUndecided)) do
              errs := errs.push s!"sharedLams strip: did not keep 2 undecided variants: {repr sc.binders}"
          match Ix.Compile.BinderData.apply slStripped >>= fun (r, _) => Ixon.serEnv r with
          | .error e => errs := errs.push s!"sharedLams apply: failed: {e}"
          | .ok rBytes =>
            unless rBytes == slBytes do
              errs := errs.push "sharedLams strip/apply: bytes differed after roundtrip"
      | .ok _ => errs := errs.push "sharedLams finalize: incomplete"

  -- 3c. Tier-owner retry (`isTier == true` + `partial def`) in `ModeCheck.checkArtifact`
  let tierConsts := Ix.EnvScope.collectSelectedDeps fenv
    [`ModeFixture.tierUse, `ModeFixture.spinE, `ModeFixture.inspectBox]
  match fenv.find? `ModeFixture.inspectBox with
  | none => errs := errs.push "tier retry: missing inspectBox"
  | some inspectCi =>
    match Ix.Compile.SourceContract.ofTelescope inspectCi
        #[{ binder := .position 0, uses := .many, value := .localShared }] with
    | .error e => errs := errs.push s!"tier retry: telescope failed: {e}"
    | .ok cInspect =>
      match ← compileWithContracts tierConsts #[cInspect] with
      | .error e => errs := errs.push s!"tier retry: ModeCheck failed on tier module: {e}"
      | .ok out =>
        match Ix.Typing.typingInput out.env with
        | .error e => errs := errs.push s!"tier retry: typingInput failed: {e}"
        | .ok tInput =>
          match Ix.Typing.checkCertified tInput (Ix.Typing.splitOf tInput) with
          | .error (_, true) => pure ()
          | other =>
            errs := errs.push s!"tier retry: expected initial checkCertified to trigger isTier=true, got {repr (other.map (fun _ => ()))}"

  -- 3d. Must-reject `once` called twice (`callTwice`), `unique` transferred twice (`useBoxTwice`), and `erased` read (`readErased`)
  match fenv.find? `ModeFixture.callTwice with
  | none => errs := errs.push "callTwice: missing"
  | some ctCi =>
    let ctConsts := Ix.EnvScope.collectSelectedDeps fenv [`ModeFixture.callTwice]
    match Ix.Compile.SourceContract.ofTelescope ctCi #[{ binder := .position 0, uses := .linear }] with
    | .error e => errs := errs.push s!"callTwice contract: {e}"
    | .ok cCt =>
      match ← compileWithContracts ctConsts #[cCt] with
      | .ok _ => errs := errs.push "callTwice (once called twice): accepted"
      | .error e =>
        unless hasSubstr e "onceReentry" do
          errs := errs.push s!"callTwice: expected onceReentry, got: {e}"
  match fenv.find? `ModeFixture.dropBox, fenv.find? `ModeFixture.useBoxTwice with
  | some dbCi, some ubtCi =>
    let ubtConsts := Ix.EnvScope.collectSelectedDeps fenv [`ModeFixture.useBoxTwice]
    match Ix.Compile.SourceContract.ofTelescope dbCi
            #[{ binder := .position 0, uses := .many, value := .unique }],
          Ix.Compile.SourceContract.ofTelescope ubtCi
            #[{ binder := .position 0, uses := .many, value := .unique }] with
    | .ok cDb, .ok cUbt =>
      match ← compileWithContracts ubtConsts #[cDb, cUbt] with
      | .ok _ => errs := errs.push "useBoxTwice (unique transferred twice): accepted"
      | .error e =>
        unless hasSubstr e "revokedUse" do
          errs := errs.push s!"useBoxTwice: expected revokedUse, got: {e}"
    | e1, e2 => errs := errs.push s!"useBoxTwice contracts: {repr e1} / {repr e2}"
  | _, _ => errs := errs.push "dropBox/useBoxTwice: missing"
  match fenv.find? `ModeFixture.readErased with
  | none => errs := errs.push "readErased: missing"
  | some reCi =>
    let reConsts := Ix.EnvScope.collectSelectedDeps fenv [`ModeFixture.readErased]
    match Ix.Compile.SourceContract.ofTelescope reCi #[{ binder := .position 0, uses := .erased }] with
    | .error e => errs := errs.push s!"readErased contract: {e}"
    | .ok cRe =>
      match ← compileWithContracts reConsts #[cRe] with
      | .ok _ => errs := errs.push "readErased (erased parameter read): accepted"
      | .error e =>
        unless hasSubstr e "erasedRead" do
          errs := errs.push s!"readErased: expected erasedRead, got: {e}"
  return errs

def annotatedCompileCasesTest : LSpec.TestSeq :=
  .individualIO "annotated Lean source compile: positive modes, 2-variant shared λ, strip/apply, tier retry, must-rejects"
    none (do
      let errs ← runAnnotatedCompileSuite
      return (errs.isEmpty, 0, 0,
        if errs.isEmpty then none else some ("; ".intercalate errs.toList))) .done

def runCompletenessAndAssertsSuite : IO (Array String) := do
  let mut errs : Array String := #[]
  let b ← match ← buildFixture with
    | .ok b => pure b
    | .error e => return #[s!"buildFixture: {e}"]
  let some mainAddr := b.named `ModeFixture.main | return #["missing ModeFixture.main"]
  let some callFAddr := b.named `ModeFixture.callF | return #["missing ModeFixture.callF"]
  let some kAddr := b.named `ModeFixture.k | return #["missing ModeFixture.k"]
  let some kRef := Ix.Kernel.Reader.resolve b.store kAddr | return #["ModeFixture.k did not resolve"]
  let some kRec := b.store kRef.block | return #["missing ModeFixture.k record"]

  -- 1. Closure record with empty binder section (`c.binders = #[]`, all-default modes) must fail `Reads` & `ModeCheck`
  let kEmpty := { kRec with binders := #[] }
  if kEmpty.bindersComplete then
    errs := errs.push "kEmpty unexpectedly satisfied bindersComplete"
  let sEmpty : Subject := {
    table := b.table
    store := fun x => if x == kRef.block then some kEmpty else b.store x
    blob := b.blob
    seeds := [callFAddr] }
  let cl := oracleClassifier b.env (ctorShapes (Reading.make sEmpty)) {}
  match readProg sEmpty cl with
  | .ok _ => errs := errs.push "empty binder section: readProg accepted"
  | .error e =>
    unless hasSubstr e "binder-data section is incomplete" do
      errs := errs.push s!"empty binder section: readProg unexpected error: {e}"
  match Ix.ModeCheck.checkSubject sEmpty with
  | .ok _ => errs := errs.push "empty binder section: ModeCheck.checkSubject accepted"
  | .error e =>
    unless hasSubstr e "binder-data section is incomplete" do
      errs := errs.push s!"empty binder section: checkSubject unexpected error: {e}"
  -- Truncated `0x04` undecided section inside the closure (`kTrunc`) must also fail `Reads` & `ModeCheck`
  let kTrunc := {
    kRec with
    binders := #[{ shared := false, index := 0, variant := 0, nodes := #[.undecided {}] }] }
  let sTrunc : Subject := {
    table := b.table
    store := fun x => if x == kRef.block then some kTrunc else b.store x
    blob := b.blob
    seeds := [callFAddr] }
  match readProg sTrunc cl with
  | .ok _ => errs := errs.push "truncated 0x04 in closure: readProg accepted"
  | .error e =>
    unless hasSubstr e "binder-data section is incomplete" do
      errs := errs.push s!"truncated 0x04 in closure: readProg unexpected error: {e}"
  match Ix.ModeCheck.checkSubject sTrunc with
  | .ok _ => errs := errs.push "truncated 0x04 in closure: checkSubject accepted"
  | .error e =>
    unless hasSubstr e "binder-data section is incomplete" do
      errs := errs.push s!"truncated 0x04 in closure: checkSubject unexpected error: {e}"
  -- Standalone binderful record with `binders = #[]` must also be rejected by `ModeCheck.checkArtifact`
  let standalone : Ixon.Constant := {
    info := .defn {
      kind := .defn, safety := .safe, lvls := 0
      typ := .all (.sort 0) (.var 0)
      value := .lam (.sort 0) (.var 0) }
    sharing := #[], refs := #[]
    univs := #[.zero]
    binders := #[] }
  let (_, incEnv) := envOfSingleConst standalone
  match Ix.ModeCheck.checkArtifact incEnv with
  | .ok msg => errs := errs.push s!"checkArtifact fast-path bypass on empty binders: {msg}"
  | .error e =>
    unless hasSubstr e "binder-data section is incomplete" do
      errs := errs.push s!"checkArtifact on empty binders unexpected error: {e}"
  -- Truncated `0x04` undecided section (`nodes` missing a binder) must also be rejected
  let standaloneTrunc : Ixon.Constant := {
    standalone with
    binders := #[{ shared := false, index := 0, variant := 0, nodes := #[.undecided {}] }] }
  let (_, truncEnv) := envOfSingleConst standaloneTrunc
  match Ix.ModeCheck.checkArtifact truncEnv with
  | .ok msg => errs := errs.push s!"checkArtifact accepted truncated 0x04 section: {msg}"
  | .error e =>
    unless hasSubstr e "binder-data section is incomplete" do
      errs := errs.push s!"checkArtifact on truncated 0x04 unexpected error: {e}"

  -- 2. Theorem carrying non-default `DefAsserts` fails `modesCanonical` (`checkSubject`) and wire decoding (`checkArtifact`)
  let thmBad : Ixon.Constant := {
    info := .defn {
      kind := .thm, safety := .safe, lvls := 0
      typ := .all (.sort 0) (.var 0)
      value := .lam (.sort 0) (.var 0)
      asserts := { alloc := .noAlloc } }
    sharing := #[], refs := #[]
    univs := #[.zero]
    binders := #[
      { shared := false, index := 0, variant := 0, nodes := #[.never {}] },
      { shared := false, index := 1, variant := 0, nodes := #[.never {}] }] }
  let sThm : Subject := {
    table := { b.table with bound := #[] }
    store := fun x => if x == addr 210 then some thmBad else none
    blob := fun _ => none
    seeds := [addr 210] }
  match Ix.ModeCheck.checkSubject sThm with
  | .ok _ => errs := errs.push "theorem with DefAsserts: checkSubject accepted"
  | .error e =>
    unless hasSubstr e "theorem carries definition assertions" do
      errs := errs.push s!"theorem with DefAsserts checkSubject unexpected error: {e}"
  let (_, thmEnv) := envOfSingleConst thmBad
  match Ix.ModeCheck.checkArtifact thmEnv with
  | .ok msg => errs := errs.push s!"theorem with DefAsserts accepted: {msg}"
  | .error e =>
    unless hasSubstr e "theorem with assertions" || hasSubstr e "theorem carries definition assertions" do
      errs := errs.push s!"theorem with DefAsserts unexpected error: {e}"

  -- 3. Role-bound record carrying `DefAsserts` is refused
  match kRec.info with
  | .defn d =>
    let kAsserts : Ixon.Constant := {
      kRec with info := .defn { d with asserts := { alloc := .noRc } } }
    let tableRole : Ix.Kernel.RoleTable := {
      b.table with bound := b.table.bound.map fun (role, x) =>
        if role == .natAdd then (role, kAddr) else (role, x) }
    let sRole : Subject := {
      table := tableRole
      store := fun x => if x == kRef.block then some kAsserts else b.store x
      blob := b.blob
      seeds := [mainAddr, kRef.block] }
    match Ix.ModeCheck.checkSubject sRole with
    | .ok _ => errs := errs.push "role-bound DefAsserts: accepted"
    | .error e =>
      unless hasSubstr e "a constant the role table binds sits in a record that carries modes" do
        errs := errs.push s!"role-bound DefAsserts unexpected error: {e}"

    -- 4. Opaque constant with `DefAsserts` outside `externs` refused; inside `externs` skips fast path
    let kOpaq : Ixon.Constant := {
      kRec with info := .defn { d with kind := .opaq, asserts := { boundedStack := true } } }
    let sOpaqOut : Subject := {
      table := b.table
      store := fun x => if x == kRef.block then some kOpaq else b.store x
      blob := b.blob
      seeds := [kRef.block] }
    match Ix.ModeCheck.checkSubject sOpaqOut with
    | .ok _ => errs := errs.push "opaque DefAsserts outside externs: accepted"
    | .error e =>
      unless hasSubstr e "not in the extern set" do
        errs := errs.push s!"opaque DefAsserts outside externs unexpected error: {e}"
    let sOpaqExt : Subject := { sOpaqOut with externs := [kRef.block] }
    match Ix.ModeCheck.checkSubject sOpaqExt with
    | .ok false => pure ()
    | other => errs := errs.push s!"opaque DefAsserts in externs expected .ok false, got {repr other}"

    -- 5. Safe runnable definition with `DefAsserts` skips untyped fast path (`.ok false`) and passes check
    let kSafeAsserts : Ixon.Constant := {
      kRec with info := .defn { d with asserts := { alloc := .noAlloc, boundedStack := true } } }
    let sSafe : Subject := {
      table := b.table
      store := fun x => if x == kRef.block then some kSafeAsserts else b.store x
      blob := b.blob
      seeds := [callFAddr] }
    match Ix.ModeCheck.checkSubject sSafe with
    | .ok false =>
      unless (check {} b.env sSafe).isAccept do
        errs := errs.push s!"safe DefAsserts check refused: {verdictName (check {} b.env sSafe)}"
    | other => errs := errs.push s!"safe DefAsserts checkSubject expected .ok false, got {repr other}"
  | _ => errs := errs.push "ModeFixture.k was not a standalone .defn"
  return errs

def completenessAndAssertsTest : LSpec.TestSeq :=
  .individualIO "closure completeness (`bindersComplete`, `modesCanonical`) and `DefAsserts` placement"
    none (do
      let errs ← runCompletenessAndAssertsSuite
      return (errs.isEmpty, 0, 0,
        if errs.isEmpty then none else some ("; ".intercalate errs.toList))) .done

def runUndecidedRoleDiagnosticSuite : IO (Array String) := do
  let mut errs : Array String := #[]
  let fenv ← fixtureFileEnv
  let consts := Ix.EnvScope.collectSelectedDeps fenv [`ModeFixture.callAdd]
  -- Compile with `binderData := false, defaultRoles := false`: safe records carry `0x04` undecided sections
  match ← Ix.CompileM.compileCertified fenv consts 2 (defaultRoles := false) (binderData := false) with
  | .error e => errs := errs.push s!"compileCertified (binderData := false) failed: {e}"
  | .ok out =>
    unless Ix.Typing.envHasUndecidedSafe out.env do
      errs := errs.push "expected envHasUndecidedSafe on binderData := false output"
    match Ix.Typing.typeCheck out.env with
    | .ok () => errs := errs.push "typeCheck accepted 0x04 undecided records against default role table"
    | .error e =>
      unless hasSubstr e "role " && hasSubstr e "undecided (0x04) binder sections" do
        errs := errs.push s!"typeCheck 0x04 diagnostic missing role or 0x04 note: {e}"
    -- Also attach a non-default mode record so `ModeCheck.checkArtifact` enters typing and reports the 0x04 note
    let modedRec : Ixon.Constant := {
      info := .defn {
        kind := .defn, safety := .safe, lvls := 0
        typ := .all (.sort 0) (.var 0)
        value := .lam (.sort 0) (.var 0) }
      sharing := #[], refs := #[]
      univs := #[.zero]
      binders := #[
        { shared := false, index := 0, variant := 0, nodes := #[.never { input := .once }] },
        { shared := false, index := 1, variant := 0, nodes := #[.never { input := .once }] }] }
    let (ma, single) := envOfSingleConst modedRec
    let envWithMode : Ixon.Env := {
      out.env with consts := out.env.consts.insert ma (single.consts[ma]!) }
    match Ix.ModeCheck.checkArtifact envWithMode with
    | .ok msg => errs := errs.push s!"ModeCheck.checkArtifact accepted 0x04 against default table: {msg}"
    | .error e =>
      unless hasSubstr e "undecided (0x04) binder sections" do
        errs := errs.push s!"ModeCheck.checkArtifact missing 0x04 note: {e}"
  -- Also check bound artifact whose records are replaced by 0x04 stripped records without updating its binding
  match ← Ix.CompileM.compileAndFinalize fenv consts 2 false with
  | .ok (_, .done boundEnv _) =>
    match Ix.Compile.BinderData.strip boundEnv with
    | .error e => errs := errs.push s!"strip boundEnv failed: {e}"
    | .ok strippedEnv =>
      let staleBound : Ixon.Env := { strippedEnv with roleBinding := boundEnv.roleBinding }
      match Ix.Typing.typeCheck staleBound with
      | .ok () => errs := errs.push "typeCheck accepted stale role binding over 0x04 stripped records"
      | .error e =>
        unless hasSubstr e "undecided (0x04) binder sections" do
          errs := errs.push s!"stale role binding over 0x04 missing diagnostic note: {e}"
  | _ => errs := errs.push "compileAndFinalize for bound diagnostic fixture failed"
  return errs

def undecidedRoleDiagnosticTest : LSpec.TestSeq :=
  .individualIO "diagnostic when unannotated (`0x04`) records meet the role table (`Ix.Typing`, `Ix.ModeCheck`)"
    none (do
      let errs ← runUndecidedRoleDiagnosticSuite
      return (errs.isEmpty, 0, 0,
        if errs.isEmpty then none else some ("; ".intercalate errs.toList))) .done

public def suite : List LSpec.TestSeq :=
  erasedCases ++ uniqueCases ++ borrowCases ++ onceCases ++ captureCases ++ skeletonCases ++
    alternativeCases ++ [limitCase, fastPathCase, recordCasesTest,
      annotatedCompileCasesTest, completenessAndAssertsTest, undecidedRoleDiagnosticTest]

end Tests.ResourceModes
