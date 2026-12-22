import IxCC.Src.Proof.Shared
import IxCC.Src.Table.Guess

/-! Shared terms (`Src.Shared`): expansion builds each entry once from the entries below it, the
enumeration of constants visits each stored node once whatever the expanded size, and a reference
to an entry at or above its own index is detected (`wellScoped`) and expands to no constant. -/

namespace IxCCTests.Src.SharedTerms

open IxCC.Src

def c5 : STerm := .const 5 []

def app (f a : STerm) : STerm := .app f a .strict .rel

/-- `(c5 c5) (c5 c5)` with `c5 c5` shared. -/
def small : Shared := { entries := [c5, app (.ref 0) (.ref 0)], root := app (.ref 1) (.ref 1) }

def c5T : Term := .const 5 []

def appT (f a : Term) : Term := .app f a .strict .rel

#guard small.expand == appT (appT c5T c5T) (appT c5T c5T)
#guard small.consts == [5]
#guard small.wellScoped

/-- A table of depth `n` over constant `7`: entry `k + 1` applies entry `k` to itself, the root
is the last entry, so the expansion has `2 ^ (n + 1) - 1` nodes. -/
def tower (n : Nat) : Shared :=
  { entries := .const 7 [] :: (List.range n).map (fun k => app (.ref k) (.ref k)),
    root := .ref n }

#guard (tower 40).consts == [7]
#guard (tower 40).wellScoped
#guard (tower 3).expand.nodes == 15
#guard (tower 3).expand.mentions 7

-- a constant reached only through a projection's structure is enumerated
#guard ({ entries := [.proj 9 0 (.var 0)], root := app c5 (.ref 0) } : Shared).consts.length == 2

/-- Forward and self references: refused by `wellScoped`, expanded to no constant. -/
def selfRef : Shared := { entries := [app c5 (.ref 0)], root := .ref 0 }
def rootPastEnd : Shared := { entries := [c5], root := .ref 1 }
def forward : Shared := { entries := [app c5 (.ref 1), c5], root := .ref 0 }

#guard !selfRef.wellScoped
#guard !rootPastEnd.wellScoped
#guard !forward.wellScoped
#guard rootPastEnd.expand == Term.unreadProof
#guard selfRef.expand == appT c5T Term.unreadProof
#guard forward.expand == appT c5T Term.unreadProof

/-- A term without sharing round-trips. -/
def plain : Term := .lam {} (.sort .zero) (.proj 3 1 (appT c5T (.natLit 4)))

#guard (Shared.ofTerm plain).expand == plain
#guard (Shared.ofTerm plain).wellScoped

/-! The axiom-closure walk (`Table.checkAxiomClosure`) and the FE-3 reach walk
(`Table.Guess.checkDoesNotReach`) enumerate a theorem's proof from its shared form. -/

section Walk

open IxCC.Src.Table

/-- `tower n` with constant `c` at its leaf. -/
def towerOf (c : CId) (n : Nat) : Shared :=
  { entries := .const c [] :: (List.range n).map (fun k => app (.ref k) (.ref k)),
    root := .ref n }

def axAddr : IxCC.Ixon.Address := IxCC.Ixon.Address.replicate 7

/-- Constant `0` is an axiom, a standard one when `std`; `1` a theorem whose proof is `big`
(by default `towerOf 0 40`, `2 ^ 41 - 1` nodes expanded); `2` an equation theorem whose proof
names `1`; and, when `extra`, `3` an unrelated theorem read by its statement. -/
def walkProgram (std extra : Bool) (big : Shared := towerOf 0 40) : Program :=
  let e := fun (b : UInt8) (d : Decl) =>
    ({ ref := .member (IxCC.Ixon.Address.replicate b) 0, addr := IxCC.Ixon.Address.replicate b,
       decl := d } : ConstEntry)
  let consts := [e 7 (.axio true 0 (.sort .zero)), e 1 (.thm .safe 0 (.sort .zero) big),
    e 2 (.thm .safe 0 (.sort .zero) (Shared.ofTerm (.const 1 [])))] ++
    (if extra then [e 3 (.thm .safe 0 (.sort .zero) (Shared.ofTerm Term.unreadProof))] else [])
  let pins := if std then { Pins.fixed with stdAxioms := [Pinned.addrNat axAddr] } else Pins.fixed
  { Program.ofConsts consts with
    known := { pins }, byStatement := NatSet.ofList (if extra then [3] else []) }

/-- The constant the axiom-closure walk from `thm` refuses, if any. -/
def refusal (p : Program) (thm : CId) : Option CId :=
  match axiomWalk p (p.size * 2 + 16) [thm] [] with
  | .ok () => none
  | .error (c, _) => some c

-- a non-standard axiom at the leaf of a proof of `2 ^ 41 - 1` expanded nodes is found and named
#guard refusal (walkProgram false false) 2 == some 0
#guard match checkAxiomClosure (walkProgram false false) 2 with
  | .error msg => (msg.splitOn "constant 0 (").length == 2
  | .ok () => false
-- the same proof over a pinned standard axiom is accepted
#guard (checkAxiomClosure (walkProgram true false) 2).isOk
-- an unrelated theorem read by its statement changes neither verdict
#guard (checkAxiomClosure (walkProgram true true) 2).isOk
#guard refusal (walkProgram false true) 2 == some 0
-- a proof table with a self, forward or past-the-end reference is refused at its theorem
#guard refusal (walkProgram true false selfRef) 2 == some 1
#guard refusal (walkProgram true false forward) 2 == some 1
#guard refusal (walkProgram true false rootPastEnd) 2 == some 1
-- the FE-3 reach walk follows the same references
#guard !(Guess.checkDoesNotReach (walkProgram true false) 2 0).isOk
#guard (Guess.checkDoesNotReach (walkProgram true false) 0 2).isOk
#guard !(Guess.checkDoesNotReach (walkProgram true false forward) 2 3).isOk

end Walk
/-- info: 'IxCC.Src.Shared.consts_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Shared.consts_expand

/-- info: 'IxCC.Src.Shared.mentions_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Shared.mentions_expand

/-- info: 'IxCC.Src.Shared.expand_ofTerm' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.Shared.expand_ofTerm

/-- info: 'IxCC.Src.Shared.wellScoped_ofTerm' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.Shared.wellScoped_ofTerm

/-! Statement pin: fails to elaborate if `consts_expand` loses its hypothesis-free form. -/
example {s : Shared} {c : CId} (h : s.expand.mentions c = true) : c ∈ s.consts :=
  Shared.consts_expand h

end IxCCTests.Src.SharedTerms
