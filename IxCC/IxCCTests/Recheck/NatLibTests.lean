import IxCC.Recheck.NatLib
import IxCCTests.GuardRunner

/-! The `Nat` library's identification rule on synthetic programs: `Src.Table.checkNatEntry`
accepts an entry exactly when a safe level-monomorphic theorem states its canonical equation over
the pinned constants, with a standard axiom closure, and refuses each one-point mutation (another
constant, another operation, a level-polymorphic or unsafe theorem, a partial, opaque or
mistyped entry, one binder changed, a proof through a user axiom, a theorem read by its statement
only); `Recheck.NatLib.check` selects one entry per operation independently of the order of its
candidates, and never a root. `Recheck.NatLib.libraryOf` collects what the entries reach through
definition values, and `Recheck.NatLib.libraryProposals` withdraws an unfolding proposal that
would replace the code of one of those functions, and keeps the rest, keeping recursive
unfoldings only of functions recursive by their value (`Recheck.NatLib.recursiveByValue`);
`Recheck.NatLib.natRepMissing` names the representation equations a table binding
`toLimbs`/`ofLimbs` lacks. -/

set_option compiler.extract_closed false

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
private def _guard_1 (_ : Unit) : Bool :=
  ok P .natAdd 8 9 && ok P .natBlt 10 11 && ok P .natPred 12 13 && ok P .natAdd 15 16
private def _guard_2 (_ : Unit) : Bool :=
  Src.Table.natEntryOp? P 8 9 == some .natAdd && Src.Table.natEntryOp? P 10 11 == some .natBlt
private def _guard_3 (_ : Unit) : Bool :=
  Src.Table.natEntryOp? P 12 13 == some .natPred
-- the operations the lowering takes slow edges for are those with a canonical equation
private def _guard_4 (_ : Unit) : Bool :=
  Src.Table.natEntryOps == Rt.NatCells.natPrims

-- another operation, another constant
private def _guard_5 (_ : Unit) : Bool :=
  !ok P .natSub 8 9 && !ok P .natBle 10 11 && !ok P .natAdd 10 9 && !ok P .natAdd 15 9
private def _guard_6 (_ : Unit) : Bool :=
  Src.Table.natEntryOp? P 15 9 == none
-- a theorem about `Nat.sub` offered for `natAdd`
private def _guard_7 (_ : Unit) : Bool :=
  !ok (with_ 9 (ent 1009 (.thm .safe 0 (stmt2 natT 8 subC) (pf 8)))) .natAdd 8 9
-- a level-polymorphic, an unsafe and a partial theorem
private def _guard_8 (_ : Unit) : Bool :=
  !ok (with_ 9 (ent 1009 (.thm .safe 1 (stmt2 natT 8 addC) (pf 8)))) .natAdd 8 9
private def _guard_9 (_ : Unit) : Bool :=
  !ok (with_ 9 (ent 1009 (.thm .unsaf 0 (stmt2 natT 8 addC) (pf 8)))) .natAdd 8 9
private def _guard_10 (_ : Unit) : Bool :=
  !ok (with_ 9 (ent 1009 (.thm .part 0 (stmt2 natT 8 addC) (pf 8)))) .natAdd 8 9
-- a partial, unsafe, opaque, level-polymorphic or mistyped entry
private def _guard_11 (_ : Unit) : Bool :=
  !ok (with_ 8 (ent 1008 (.defn .defn .part 0 (fn2 natT) (.sort .zero)))) .natAdd 8 9
private def _guard_12 (_ : Unit) : Bool :=
  !ok (with_ 8 (ent 1008 (.defn .defn .unsaf 0 (fn2 natT) (.sort .zero)))) .natAdd 8 9
private def _guard_13 (_ : Unit) : Bool :=
  !ok (with_ 8 (ent 1008 (.defn .opaq .safe 0 (fn2 natT) (.sort .zero)))) .natAdd 8 9
private def _guard_14 (_ : Unit) : Bool :=
  !ok (with_ 8 (ent 1008 (.defn .defn .safe 1 (fn2 natT) (.sort .zero)))) .natAdd 8 9
private def _guard_15 (_ : Unit) : Bool :=
  !ok (with_ 8 (ent 1008 (.defn .defn .safe 0 (fn2 boolT) (.sort .zero)))) .natAdd 8 9
private def _guard_16 (_ : Unit) : Bool :=
  !ok (with_ 8 (ent 1008 (.axio true 0 (fn2 natT)))) .natAdd 8 9
-- one binder changed: a `Bool` binder, swapped arguments, `Eq` at another level, `Bool` result
private def _guard_17 (_ : Unit) : Bool :=
  !ok (with_ 9 (ent 1009 (.thm .safe 0 (.pi {} boolT (.pi {} natT
      (eqn natT (ap2 (.const 8 []) (.var 1) (.var 0)) (ap2 (.const addC []) (.var 1) (.var 0)))))
      (pf 8)))) .natAdd 8 9
private def _guard_18 (_ : Unit) : Bool :=
  !ok (with_ 9 (ent 1009 (.thm .safe 0 (fn2
      (eqn natT (ap2 (.const 8 []) (.var 0) (.var 1)) (ap2 (.const addC []) (.var 1) (.var 0))))
      (pf 8)))) .natAdd 8 9
private def _guard_19 (_ : Unit) : Bool :=
  !ok (with_ 9 (ent 1009 (.thm .safe 0 (fn2 (ap2 (ap (.const eqC [.zero]) natT)
      (ap2 (.const 8 []) (.var 1) (.var 0)) (ap2 (.const addC []) (.var 1) (.var 0))))
      (pf 8)))) .natAdd 8 9
private def _guard_20 (_ : Unit) : Bool :=
  !ok (with_ 9 (ent 1009 (.thm .safe 0 (stmt2 boolT 8 addC) (pf 8)))) .natAdd 8 9
-- `natBlt` stated without the successor
private def _guard_21 (_ : Unit) : Bool :=
  !ok (with_ 11 (ent 1011 (.thm .safe 0 (stmt2 boolT 10 bleC) (pf 10)))) .natBlt 10 11
-- a proof through a user axiom, and a theorem read by its statement only
private def _guard_22 (_ : Unit) : Bool :=
  !ok (with_ 9 (ent 1009 (.thm .safe 0 (stmt2 natT 8 addC) (pf 14)))) .natAdd 8 9
private def _guard_23 (_ : Unit) : Bool :=
  !ok { P with byStatement := NatSet.ofList [9] } .natAdd 8 9

def cands : List (Ixon.Address × Ixon.Address) :=
  [(1015, 1016), (1008, 1009), (1010, 1011), (1012, 1013), (1008, 1013), (1014, 1009)].map
    fun (e, t) => (Pinned.addrOfNat e, Pinned.addrOfNat t)

def sel (p : Program) (cs : List (Ixon.Address × Ixon.Address)) : List Recheck.NatLib.Entry :=
  (Recheck.NatLib.check p cs).1

-- one entry per operation, the least passing candidate by address, whatever the order
private def _guard_24 (_ : Unit) : Bool :=
  sel P cands == [⟨.natAdd, 8, 9⟩, ⟨.natBlt, 10, 11⟩, ⟨.natPred, 12, 13⟩]
private def _guard_25 (_ : Unit) : Bool :=
  sel P cands.reverse == sel P cands
private def _guard_26 (_ : Unit) : Bool :=
  sel P (cands.drop 2 ++ cands.take 2) == sel P cands
-- a refused least candidate leaves the next passing one
private def _guard_27 (_ : Unit) : Bool :=
  sel { P with byStatement := NatSet.ofList [9] } cands ==
    [⟨.natBlt, 10, 11⟩, ⟨.natPred, 12, 13⟩, ⟨.natAdd, 15, 16⟩]
-- an entry that is a root of the program is never selected
private def _guard_28 (_ : Unit) : Bool :=
  sel { P with roots := [(Pinned.addrOfNat 1008, 8)] } cands ==
    [⟨.natBlt, 10, 11⟩, ⟨.natPred, 12, 13⟩, ⟨.natAdd, 15, 16⟩]
private def _guard_29 (_ : Unit) : Bool :=
  (Recheck.NatLib.attach P (sel P cands)).roots.map (·.2) == [8, 10, 12]

/-- `base` with `myAdd` (8) passing its arguments on to 17 and `myPred` (12) calling 28, 33, 35,
37, 41 and 43, then: 17 a helper `h` handing the function `fun x => h2 x x` to the combinator 27,
18 a helper `h2`, 19 a user function `u` calling 18, and equations: 20 `h a b = Nat.add a b` (a
closed form of `h`), 21 `myAdd a b = fun x => myAdd x x` and 22 `h a b = fun x => h x x`
(recursive unfoldings), 23 `u a b = Nat.add a b` (a closed form of the user function), 24
`h a b = fun x => h x (Nat.add x x)` (recursive, through `Nat.add`, outside the library), 25
`h a b = fun x => h x h2` (another recursive unfolding of `h`). Then the recursion machinery: 26 a
recursor, 27 `brec F x`, a combinator running it; 28 `nrm a b = h a (h2 b b)`, not recursive
(it calls a recursive function with a computed argument), with 29 a recursive lemma about it;
30 `fixC F x = go F x (h2 x x)`, a fuelled fixpoint that forwards its variable `F`, over 31 `go`,
a loop running the recursor, with 32 `fixC F x = fun y => fixC F y` (its fixpoint equation);
33 `w a b = fixC (fun y => h2 y a) b`, a client of `fixC`, with 34 its recursive unfolding;
35 `front a b = w (succ a) b`, which only packs its arguments for `w`, with 36 its recursive
unfolding; 37 `fold a b = brec (fun x => h2 x b) a`, not defined by recursion of its own but
handing a function with code to a recursive combinator, with 38 a recursive lemma about it;
39 a 1-motive, 1-minor recursor with a function-typed minor premise, 40 `casesC`, a `casesOn`-
shaped definition calling 39, 41 `directRec` calling 39 directly with code (unfolding 42), and
43 `viaCases` handing code to `casesC` (recursive lemma 44). -/
def Pl : Program :=
  let fnT := Term.pi {} natT natT
  let fn (v : Term) := Decl.defn .defn .safe 0 (fn2 natT) v
  let fn2v (v : Term) := fn (.lam {} natT (.lam {} natT v))
  let thm (c : CId) (rhs : Term) := Decl.thm .safe 0
    (fn2 (eqn natT (ap2 (.const c []) (.var 1) (.var 0)) rhs)) (pf c)
  let rec_ (c : CId) (arg : Term) : Term := .lam {} natT (ap2 (.const c []) (.var 0) arg)
  let comb (v : Term) := Decl.defn .defn .safe 0 (.pi {} fnT (.pi {} natT natT)) v
  let h2 (a b : Term) := ap2 (.const 18 []) a b
  let rec39T := Term.pi {} fnT (.pi {} natT (.pi {} fnT natT))
  let ap3 (f a b c : Term) := ap (ap2 f a b) c
  mk (((base.set 8 (ent 1008 (fn2v (ap2 (.const 17 []) (.var 1) (.var 0))))).set 12
      (ent 1012 (.defn .defn .safe 0 (.pi {} natT natT) (.lam {} natT
        (ap2 (.const 28 []) (ap2 (.const 33 []) (.var 0) (ap2 (.const 41 []) (.var 0) (.var 0)))
          (ap2 (.const 35 []) (ap2 (.const 43 []) (.var 0) (.var 0))
            (ap2 (.const 37 []) (.var 0) (.var 0)))))))) ++
    [ent 1017 (fn2v (ap2 (.const 27 []) (.lam {} natT (h2 (.var 0) (.var 0))) (.var 0))),
     ent 1018 (fn (.sort .zero)), ent 1019 (fn (.const 18 [])),
     ent 1020 (thm 17 (ap2 (.const addC []) (.var 1) (.var 0))),
     ent 1021 (thm 8 (rec_ 8 (.var 0))), ent 1022 (thm 17 (rec_ 17 (.var 0))),
     ent 1023 (thm 19 (ap2 (.const addC []) (.var 1) (.var 0))),
     ent 1024 (thm 17 (rec_ 17 (ap2 (.const addC []) (.var 0) (.var 0)))),
     ent 1025 (thm 17 (rec_ 17 (.const 18 []))),
     ent 1026 (.recr true false 0 0 1 0 0 natC [] (.sort .zero)),
     ent 1027 (comb (.lam {} fnT (.lam {} natT (ap (.const 26 []) (.var 0))))),
     ent 1028 (fn2v (ap2 (.const 17 []) (.var 1) (h2 (.var 0) (.var 0)))),
     ent 1029 (thm 28 (rec_ 28 (.var 0))),
     ent 1030 (comb (.lam {} fnT (.lam {} natT
       (ap (ap2 (.const 31 []) (.var 1) (.var 0)) (h2 (.var 0) (.var 0)))))),
     ent 1031 (.defn .defn .safe 0 (.pi {} fnT (.pi {} natT (.pi {} natT natT)))
       (.lam {} fnT (.lam {} natT (.lam {} natT (ap (.const 26 []) (.var 0)))))),
     ent 1032 (.thm .safe 0 (.pi {} fnT (.pi {} natT
       (eqn natT (ap2 (.const 30 []) (.var 1) (.var 0))
         (.lam {} natT (ap2 (.const 30 []) (.var 2) (.var 0)))))) (pf 30)),
     ent 1033 (fn2v (ap2 (.const 30 []) (.lam {} natT (h2 (.var 0) (.var 2))) (.var 0))),
     ent 1034 (thm 33 (rec_ 33 (.var 0))),
     ent 1035 (fn2v (ap2 (.const 33 []) (ap (.const succC []) (.var 1)) (.var 0))),
     ent 1036 (thm 35 (rec_ 35 (.var 0))),
     ent 1037 (fn2v (ap2 (.const 27 []) (.lam {} natT (h2 (.var 0) (.var 1))) (.var 1))),
     ent 1038 (thm 37 (rec_ 37 (.var 0))),
     ent 1039 (.recr true false 0 0 1 1 0 natC [⟨succC, 0, .sort .zero⟩] rec39T),
     ent 1040 (.defn .defn .safe 0 rec39T
       (.lam {} fnT (.lam {} natT (.lam {} fnT (ap3 (.const 39 []) (.var 2) (.var 1) (.var 0)))))),
     ent 1041 (fn2v (ap3 (.const 39 []) (.lam {} natT natT) (.var 1)
       (.lam {} natT (h2 (.var 0) (.var 1))))),
     ent 1042 (thm 41 (rec_ 41 (.var 0))),
     ent 1043 (fn2v (ap3 (.const 40 []) (.lam {} natT natT) (.var 1)
       (.lam {} natT (h2 (.var 0) (.var 1))))),
     ent 1044 (thm 43 (rec_ 43 (.var 0)))])

def lib : NatSet := Recheck.NatLib.libraryOf Pl (sel Pl cands)

-- the library: the entries and what their values reach, not the user function nor `myAdd'`
private def _guard_30 (_ : Unit) : Bool :=
  sel Pl cands == sel P cands
private def _guard_31 (_ : Unit) : Bool :=
  [8, 10, 12, 17, 18].all lib.contains && ![15, 19, 20].any lib.contains

def mkProp (k : ProposalKind) (s t : Nat) : Proposal :=
  { kind := k, subject := Pinned.addrOfNat s, theorem? := some (Pinned.addrOfNat t) }

def kept (ps : List (Nat × Nat)) : List (Option Ixon.Address) :=
  (Recheck.NatLib.libraryProposals Pl lib (ps.map fun (s, t) => mkProp .eqn s t).toArray).toList.map
    (·.theorem?)

def drops (s t : Nat) : Bool := kept [(s, t)] == []

-- withdrawn: an entry's own equation, any other equation about an entry that is no recursive
-- unfolding, a helper's closed form, a recursive equation through a constant outside the library,
-- and a theorem the program does not read
private def _guard_32 (_ : Unit) : Bool :=
  drops 1008 1009 && drops 1010 1011 && drops 1012 1013 && drops 1008 1013
private def _guard_33 (_ : Unit) : Bool :=
  drops 1017 1020 && drops 1017 1024 && drops 1008 2000
-- kept: recursive unfoldings of an entry and of a helper, the closed form of a user function, an
-- equation about an entry that is not selected
private def _guard_34 (_ : Unit) : Bool :=
  !drops 1008 1021 && !drops 1017 1022 && !drops 1017 1025
private def _guard_35 (_ : Unit) : Bool :=
  !drops 1019 1023 && !drops 1015 1016 && !drops 2000 1009
-- among an entry's proposals, its own unfolding stays
private def _guard_36 (_ : Unit) : Bool :=
  kept [(1008, 1009), (1008, 1021)] == [some (Pinned.addrOfNat 1021)]
-- two own unfoldings of one function stating different equations withdraw both, in either
-- order; two stating the same equation stay
private def _guard_37 (_ : Unit) : Bool :=
  kept [(1017, 1022), (1017, 1025)] == [] && kept [(1017, 1025), (1017, 1022)] == []
private def _guard_38 (_ : Unit) : Bool :=
  (kept [(1017, 1022), (1017, 1022)]).length == 2
-- other kinds are kept
private def _guard_39 (_ : Unit) : Bool :=
  (Recheck.NatLib.libraryProposals Pl lib
    #[mkProp .word 1008 1009, mkProp .array 1008 1009]).size == 2

def recByValue (c : CId) : Bool := Recheck.NatLib.recursiveByValue Pl (Pl.size + 1) c

private def _guard_40 (_ : Unit) : Bool :=
  [27, 28, 30, 31, 33, 35, 37, 40, 41, 43].all lib.contains
-- recursive by value: handing code to a recursor (41) or a combinator that runs one (17, 33, 37),
-- passing the arguments on to such a function (8, 35); not: calling a recursive function with a
-- computed argument (28), forwarding a variable function to a loop (30), the machinery itself
-- (27, 31, 40), or handing code to a `casesOn`-shaped definition (43)
private def _guard_41 (_ : Unit) : Bool :=
  [8, 17, 33, 35, 37, 41].all recByValue && ![18, 19, 27, 28, 30, 31, 40, 43].any recByValue
private def _guard_42 (_ : Unit) : Bool :=
  Recheck.NatLib.casesShaped Pl 40 && !Recheck.NatLib.runsRecursor Pl 40
-- a recursive lemma about a definition that is not recursive is withdrawn, though `checkEqn`
-- accepts it and its right side calls only the library
private def _guard_43 (_ : Unit) : Bool :=
  (Src.Table.checkEqn Pl 28 29).isOk && drops 1028 1029
-- a fixpoint combinator's equation is withdrawn; its client's unfolding is kept
private def _guard_44 (_ : Unit) : Bool :=
  (Src.Table.checkEqn Pl 30 32).isOk && drops 1030 1032 && !drops 1033 1034
-- a front that only packs its arguments for a recursive function keeps its unfolding
private def _guard_45 (_ : Unit) : Bool :=
  !drops 1035 1036
-- a definition handing a function with code to a recursive combinator counts as recursive by its
-- value, so a recursive lemma about it is kept
private def _guard_46 (_ : Unit) : Bool :=
  !drops 1037 1038
-- a direct recursor call keeps its unfolding; a `casesOn` client's recursive lemma is withdrawn
private def _guard_47 (_ : Unit) : Bool :=
  !drops 1041 1042 && (Src.Table.checkEqn Pl 43 44).isOk && drops 1043 1044

/-- `P` with the table binding `toLimbs` at 8 (`thm` its table theorem; 8 itself in primitive
mode) and `ofLimbs` at 10 in primitive mode. -/
def Prep (thm : CId) : Program :=
  { P with table := { resolve := (NatMap.leaf.insert 8 (.array .toLimbs thm)).insert 10
                        (.array .ofLimbs 10) } }

-- no representation primitive bound (the table before `Table.build`): nothing is missing
private def _guard_48 (_ : Unit) : Bool :=
  Recheck.NatLib.natRepMissing P (fun _ => []) == []
-- primitive mode lacks the table theorem; the unquantified equations come from the environment
private def _guard_49 (_ : Unit) : Bool :=
  Recheck.NatLib.natRepMissing (Prep 8) (fun _ => []) ==
    ["IxCC.NatRep.toLimbs_succ_eqn", "IxCC.NatRep.ofLimbs_cons_eqn",
     "IxCC.NatRep.toLimbs_zero_eqn", "IxCC.NatRep.ofLimbs_nil_eqn"]
private def _guard_50 (_ : Unit) : Bool :=
  Recheck.NatLib.natRepMissing (Prep 9) (fun _ => [(.toLimbs, 0), (.ofLimbs, 0)]) ==
    ["IxCC.NatRep.ofLimbs_cons_eqn"]
private def _guard_51 (_ : Unit) : Bool :=
  Recheck.NatLib.natRepMissing (Prep 9) (fun _ => [(.toLimbs, 1), (.ofLimbs, 0)]) ==
    ["IxCC.NatRep.ofLimbs_cons_eqn", "IxCC.NatRep.toLimbs_zero_eqn"]


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Recheck.NatLibTests"
  r.check "L90" (_guard_1 ())
  r.check "L91" (_guard_2 ())
  r.check "L92" (_guard_3 ())
  r.check "L94" (_guard_4 ())
  r.check "L97" (_guard_5 ())
  r.check "L98" (_guard_6 ())
  r.check "L100" (_guard_7 ())
  r.check "L102" (_guard_8 ())
  r.check "L103" (_guard_9 ())
  r.check "L104" (_guard_10 ())
  r.check "L106" (_guard_11 ())
  r.check "L107" (_guard_12 ())
  r.check "L108" (_guard_13 ())
  r.check "L109" (_guard_14 ())
  r.check "L110" (_guard_15 ())
  r.check "L111" (_guard_16 ())
  r.check "L113" (_guard_17 ())
  r.check "L116" (_guard_18 ())
  r.check "L119" (_guard_19 ())
  r.check "L122" (_guard_20 ())
  r.check "L124" (_guard_21 ())
  r.check "L126" (_guard_22 ())
  r.check "L127" (_guard_23 ())
  r.check "L137" (_guard_24 ())
  r.check "L138" (_guard_25 ())
  r.check "L139" (_guard_26 ())
  r.check "L141" (_guard_27 ())
  r.check "L144" (_guard_28 ())
  r.check "L146" (_guard_29 ())
  r.check "L219" (_guard_30 ())
  r.check "L220" (_guard_31 ())
  r.check "L234" (_guard_32 ())
  r.check "L235" (_guard_33 ())
  r.check "L238" (_guard_34 ())
  r.check "L239" (_guard_35 ())
  r.check "L241" (_guard_36 ())
  r.check "L244" (_guard_37 ())
  r.check "L245" (_guard_38 ())
  r.check "L247" (_guard_39 ())
  r.check "L252" (_guard_40 ())
  r.check "L257" (_guard_41 ())
  r.check "L258" (_guard_42 ())
  r.check "L261" (_guard_43 ())
  r.check "L263" (_guard_44 ())
  r.check "L265" (_guard_45 ())
  r.check "L268" (_guard_46 ())
  r.check "L270" (_guard_47 ())
  r.check "L279" (_guard_48 ())
  r.check "L281" (_guard_49 ())
  r.check "L284" (_guard_50 ())
  r.check "L286" (_guard_51 ())
  r.finish

end IxCCTests.Recheck.NatLibTests
