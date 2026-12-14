import IxCC.Recheck.NatLib

/-! The `Nat` library's identification rule on synthetic programs: `Src.Table.checkNatEntry`
accepts an entry exactly when a safe level-monomorphic theorem states its canonical equation over
the pinned constants, with a standard axiom closure, and refuses each one-point mutation (another
constant, another operation, a level-polymorphic or unsafe theorem, a partial, opaque or
mistyped entry, one binder changed, a proof through a user axiom, a theorem read by its statement
only); `Recheck.NatLib.check` selects one entry per operation independently of the order of its
candidates, and never a root. `Recheck.NatLib.libraryOf` collects what the entries reach through
definition values, and `Recheck.NatLib.libraryProposals` withdraws an unfolding proposal that
would replace the code of one of those functions, and keeps the rest;
`Recheck.NatLib.natRepMissing` names the representation equations a table binding
`toLimbs`/`ofLimbs` lacks. -/

namespace IxCCTests.Recheck.NatLibTests

open IxCC IxCC.Src IxCC.Ixon

/-- A constant at the address `n`. -/
def ent (n : Nat) (decl : Decl) : ConstEntry :=
  { ref := .member (Pinned.addrOfNat n) 0, addr := Pinned.addrOfNat n, decl }

def pin (f : Pins → Option Nat) : Nat := (f Pins.fixed).getD 0
def primPin (o : PrimOp) : Nat := (Pins.fixed.prim? o).getD 0

def natC : CId := 0
def boolC : CId := 1
def eqC : CId := 2
def succC : CId := 3
def addC : CId := 4
def subC : CId := 5
def bleC : CId := 6
def predC : CId := 7

def natT : Term := .const natC []
def boolT : Term := .const boolC []
def ap (f a : Term) : Term := .app f a .strict .rel
def ap2 (f a b : Term) : Term := ap (ap f a) b
def fn2 (r : Term) : Term := .pi {} natT (.pi {} natT r)
def eqn (T l r : Term) : Term := ap2 (ap (.const eqC [.succ .zero]) T) l r

/-- `∀ a b, @Eq T (c a b) (P a b)`. -/
def stmt2 (T : Term) (c p : CId) : Term :=
  fn2 (eqn T (ap2 (.const c []) (.var 1) (.var 0)) (ap2 (.const p []) (.var 1) (.var 0)))

def prim (n : Nat) (ty : Term) : ConstEntry := ent n (.defn .defn .safe 0 ty (.sort .zero))

/-- The pinned constants, then: 8 `myAdd`, 9 its equation, 10 `myBlt`, 11 its equation,
12 `myPred`, 13 its equation, 14 a user axiom, 15 `myAdd'` (a second entry of `natAdd`),
16 its equation. -/
def base : List ConstEntry :=
  [ ent (pin (·.nat)) (.induct true 0 0 0 (.sort (.succ .zero)) []),
    ent (pin (·.bool)) (.induct true 0 0 0 (.sort (.succ .zero)) []),
    ent (pin (·.eq)) (.induct true 1 2 0 (.sort .zero) []),
    ent (pin (·.natSucc)) (.ctor true 0 natC 1 0 1 (.pi {} natT natT)),
    prim (primPin .add) (fn2 natT), prim (primPin .sub) (fn2 natT),
    prim (primPin .ble) (fn2 boolT), prim (primPin .pred) (.pi {} natT natT),
    ent 1008 (.defn .defn .safe 0 (fn2 natT) (.sort .zero)),
    ent 1009 (.thm .safe 0 (stmt2 natT 8 addC) (Shared.ofTerm (.const 8 []))),
    ent 1010 (.defn .defn .safe 0 (fn2 boolT) (.sort .zero)),
    ent 1011 (.thm .safe 0
      (fn2 (eqn boolT (ap2 (.const 10 []) (.var 1) (.var 0))
        (ap2 (.const bleC []) (ap (.const succC []) (.var 1)) (.var 0))))
      (Shared.ofTerm (.const 10 []))),
    ent 1012 (.defn .defn .safe 0 (.pi {} natT natT) (.sort .zero)),
    ent 1013 (.thm .safe 0
      (.pi {} natT (eqn natT (ap (.const 12 []) (.var 0)) (ap (.const predC []) (.var 0))))
      (Shared.ofTerm (.const 12 []))),
    ent 1014 (.axio true 0 (.sort .zero)),
    ent 1015 (.defn .defn .safe 0 (fn2 natT) (.sort .zero)),
    ent 1016 (.thm .safe 0 (stmt2 natT 15 addC) (Shared.ofTerm (.const 15 []))) ]

def mk (cs : List ConstEntry) : Program :=
  let p := { Program.ofConsts cs with known := { pins := Pins.fixed } }
  { p with known := Pinned.known p }

def P : Program := mk base

/-- A proof that mentions the constant `c` only. -/
def pf (c : CId) : Shared := Shared.ofTerm (.const c [])

def ok (p : Program) (op : Lam.Prim) (c t : CId) : Bool :=
  (Src.Table.checkNatEntry p op c t).isOk

/-- `base` with the constant `i` replaced. -/
def with_ (i : Nat) (e : ConstEntry) : Program := mk (base.set i e)

-- the canonical entries
#guard ok P .natAdd 8 9 && ok P .natBlt 10 11 && ok P .natPred 12 13 && ok P .natAdd 15 16
#guard Src.Table.natEntryOp? P 8 9 == some .natAdd && Src.Table.natEntryOp? P 10 11 == some .natBlt
#guard Src.Table.natEntryOp? P 12 13 == some .natPred
-- the operations the lowering takes slow edges for are those with a canonical equation
#guard Src.Table.natEntryOps == Rt.NatCells.natPrims

-- another operation, another constant
#guard !ok P .natSub 8 9 && !ok P .natBle 10 11 && !ok P .natAdd 10 9 && !ok P .natAdd 15 9
#guard Src.Table.natEntryOp? P 15 9 == none
-- a theorem about `Nat.sub` offered for `natAdd`
#guard !ok (with_ 9 (ent 1009 (.thm .safe 0 (stmt2 natT 8 subC) (pf 8)))) .natAdd 8 9
-- a level-polymorphic, an unsafe and a partial theorem
#guard !ok (with_ 9 (ent 1009 (.thm .safe 1 (stmt2 natT 8 addC) (pf 8)))) .natAdd 8 9
#guard !ok (with_ 9 (ent 1009 (.thm .unsaf 0 (stmt2 natT 8 addC) (pf 8)))) .natAdd 8 9
#guard !ok (with_ 9 (ent 1009 (.thm .part 0 (stmt2 natT 8 addC) (pf 8)))) .natAdd 8 9
-- a partial, unsafe, opaque, level-polymorphic or mistyped entry
#guard !ok (with_ 8 (ent 1008 (.defn .defn .part 0 (fn2 natT) (.sort .zero)))) .natAdd 8 9
#guard !ok (with_ 8 (ent 1008 (.defn .defn .unsaf 0 (fn2 natT) (.sort .zero)))) .natAdd 8 9
#guard !ok (with_ 8 (ent 1008 (.defn .opaq .safe 0 (fn2 natT) (.sort .zero)))) .natAdd 8 9
#guard !ok (with_ 8 (ent 1008 (.defn .defn .safe 1 (fn2 natT) (.sort .zero)))) .natAdd 8 9
#guard !ok (with_ 8 (ent 1008 (.defn .defn .safe 0 (fn2 boolT) (.sort .zero)))) .natAdd 8 9
#guard !ok (with_ 8 (ent 1008 (.axio true 0 (fn2 natT)))) .natAdd 8 9
-- one binder changed: a `Bool` binder, swapped arguments, `Eq` at another level, `Bool` result
#guard !ok (with_ 9 (ent 1009 (.thm .safe 0 (.pi {} boolT (.pi {} natT
    (eqn natT (ap2 (.const 8 []) (.var 1) (.var 0)) (ap2 (.const addC []) (.var 1) (.var 0)))))
    (pf 8)))) .natAdd 8 9
#guard !ok (with_ 9 (ent 1009 (.thm .safe 0 (fn2
    (eqn natT (ap2 (.const 8 []) (.var 0) (.var 1)) (ap2 (.const addC []) (.var 1) (.var 0))))
    (pf 8)))) .natAdd 8 9
#guard !ok (with_ 9 (ent 1009 (.thm .safe 0 (fn2 (ap2 (ap (.const eqC [.zero]) natT)
    (ap2 (.const 8 []) (.var 1) (.var 0)) (ap2 (.const addC []) (.var 1) (.var 0))))
    (pf 8)))) .natAdd 8 9
#guard !ok (with_ 9 (ent 1009 (.thm .safe 0 (stmt2 boolT 8 addC) (pf 8)))) .natAdd 8 9
-- `natBlt` stated without the successor
#guard !ok (with_ 11 (ent 1011 (.thm .safe 0 (stmt2 boolT 10 bleC) (pf 10)))) .natBlt 10 11
-- a proof through a user axiom, and a theorem read by its statement only
#guard !ok (with_ 9 (ent 1009 (.thm .safe 0 (stmt2 natT 8 addC) (pf 14)))) .natAdd 8 9
#guard !ok { P with byStatement := NatSet.ofList [9] } .natAdd 8 9

def cands : List (Ixon.Address × Ixon.Address) :=
  [(1015, 1016), (1008, 1009), (1010, 1011), (1012, 1013), (1008, 1013), (1014, 1009)].map
    fun (e, t) => (Pinned.addrOfNat e, Pinned.addrOfNat t)

def sel (p : Program) (cs : List (Ixon.Address × Ixon.Address)) : List Recheck.NatLib.Entry :=
  (Recheck.NatLib.check p cs).1

-- one entry per operation, the least passing candidate by address, whatever the order
#guard sel P cands == [⟨.natAdd, 8, 9⟩, ⟨.natBlt, 10, 11⟩, ⟨.natPred, 12, 13⟩]
#guard sel P cands.reverse == sel P cands
#guard sel P (cands.drop 2 ++ cands.take 2) == sel P cands
-- a refused least candidate leaves the next passing one
#guard sel { P with byStatement := NatSet.ofList [9] } cands ==
  [⟨.natBlt, 10, 11⟩, ⟨.natPred, 12, 13⟩, ⟨.natAdd, 15, 16⟩]
-- an entry that is a root of the program is never selected
#guard sel { P with roots := [(Pinned.addrOfNat 1008, 8)] } cands ==
  [⟨.natBlt, 10, 11⟩, ⟨.natPred, 12, 13⟩, ⟨.natAdd, 15, 16⟩]
#guard (Recheck.NatLib.attach P (sel P cands)).roots.map (·.2) == [8, 10, 12]

/-- `base` with `myAdd` (8) calling 17, then: 17 a helper `h` calling 18, 18 a helper, 19 a user
function `u` calling 18, and equations: 20 `h a b = Nat.add a b` (a closed form of `h`), 21
`myAdd a b = fun x => myAdd x x` and 22 `h a b = fun x => h x x` (recursive unfoldings), 23
`u a b = Nat.add a b` (a closed form of the user function), 24 `h a b = fun x => h x (Nat.add x x)`
(recursive, through `Nat.add`, outside the library), 25 `h a b = fun x => h x h2` (another
recursive unfolding of `h`). -/
def Pl : Program :=
  let fn (v : Term) := Decl.defn .defn .safe 0 (fn2 natT) v
  let thm (c : CId) (rhs : Term) := Decl.thm .safe 0
    (fn2 (eqn natT (ap2 (.const c []) (.var 1) (.var 0)) rhs)) (pf c)
  let rec_ (c : CId) (arg : Term) : Term := .lam {} natT (ap2 (.const c []) (.var 0) arg)
  mk (base.set 8 (ent 1008 (fn (.const 17 []))) ++
    [ent 1017 (fn (.const 18 [])), ent 1018 (fn (.sort .zero)), ent 1019 (fn (.const 18 [])),
     ent 1020 (thm 17 (ap2 (.const addC []) (.var 1) (.var 0))),
     ent 1021 (thm 8 (rec_ 8 (.var 0))), ent 1022 (thm 17 (rec_ 17 (.var 0))),
     ent 1023 (thm 19 (ap2 (.const addC []) (.var 1) (.var 0))),
     ent 1024 (thm 17 (rec_ 17 (ap2 (.const addC []) (.var 0) (.var 0)))),
     ent 1025 (thm 17 (rec_ 17 (.const 18 [])))])

def lib : NatSet := Recheck.NatLib.libraryOf Pl (sel Pl cands)

-- the library: the entries and what their values reach, not the user function nor `myAdd'`
#guard sel Pl cands == sel P cands
#guard [8, 10, 12, 17, 18].all lib.contains && ![15, 19, 20].any lib.contains

def mkProp (k : ProposalKind) (s t : Nat) : Proposal :=
  { kind := k, subject := Pinned.addrOfNat s, theorem? := some (Pinned.addrOfNat t) }

def kept (ps : List (Nat × Nat)) : List (Option Ixon.Address) :=
  (Recheck.NatLib.libraryProposals Pl lib (ps.map fun (s, t) => mkProp .eqn s t).toArray).toList.map
    (·.theorem?)

def drops (s t : Nat) : Bool := kept [(s, t)] == []

-- withdrawn: an entry's own equation, any other equation about an entry that is no recursive
-- unfolding, a helper's closed form, a recursive equation through a constant outside the library,
-- and a theorem the program does not read
#guard drops 1008 1009 && drops 1010 1011 && drops 1012 1013 && drops 1008 1013
#guard drops 1017 1020 && drops 1017 1024 && drops 1008 2000
-- kept: recursive unfoldings of an entry and of a helper, the closed form of a user function, an
-- equation about an entry that is not selected
#guard !drops 1008 1021 && !drops 1017 1022 && !drops 1017 1025
#guard !drops 1019 1023 && !drops 1015 1016 && !drops 2000 1009
-- among an entry's proposals, its own unfolding stays
#guard kept [(1008, 1009), (1008, 1021)] == [some (Pinned.addrOfNat 1021)]
-- two own unfoldings of one function stating different equations withdraw both, in either
-- order; two stating the same equation stay
#guard kept [(1017, 1022), (1017, 1025)] == [] && kept [(1017, 1025), (1017, 1022)] == []
#guard (kept [(1017, 1022), (1017, 1022)]).length == 2
-- other kinds are kept
#guard (Recheck.NatLib.libraryProposals Pl lib
  #[mkProp .word 1008 1009, mkProp .array 1008 1009]).size == 2

/-- `P` with the table binding `toLimbs` at 8 (`thm` its table theorem; 8 itself in primitive
mode) and `ofLimbs` at 10 in primitive mode. -/
def Prep (thm : CId) : Program :=
  { P with table := { resolve := (NatMap.leaf.insert 8 (.array .toLimbs thm)).insert 10
                        (.array .ofLimbs 10) } }

-- no representation primitive bound (the table before `Table.build`): nothing is missing
#guard Recheck.NatLib.natRepMissing P (fun _ => []) == []
-- primitive mode lacks the table theorem; the unquantified equations come from the environment
#guard Recheck.NatLib.natRepMissing (Prep 8) (fun _ => []) ==
  ["IxCC.NatRep.toLimbs_succ_eqn", "IxCC.NatRep.ofLimbs_cons_eqn",
   "IxCC.NatRep.toLimbs_zero_eqn", "IxCC.NatRep.ofLimbs_nil_eqn"]
#guard Recheck.NatLib.natRepMissing (Prep 9) (fun _ => [(.toLimbs, 0), (.ofLimbs, 0)]) ==
  ["IxCC.NatRep.ofLimbs_cons_eqn"]
#guard Recheck.NatLib.natRepMissing (Prep 9) (fun _ => [(.toLimbs, 1), (.ofLimbs, 0)]) ==
  ["IxCC.NatRep.ofLimbs_cons_eqn", "IxCC.NatRep.toLimbs_zero_eqn"]

end IxCCTests.Recheck.NatLibTests
