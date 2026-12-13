import IxCC.Src.Proof.Shared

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

/-- info: 'IxCC.Src.Shared.consts_expand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Shared.consts_expand

/-- info: 'IxCC.Src.Shared.mentions_expand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Shared.mentions_expand

/-- info: 'IxCC.Src.Shared.expand_ofTerm' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.Shared.expand_ofTerm

/-- info: 'IxCC.Src.Shared.wellScoped_ofTerm' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.Shared.wellScoped_ofTerm

/-! Statement pin: fails to elaborate if `consts_expand` loses its hypothesis-free form. -/
example {s : Shared} {c : CId} (h : s.expand.mentions c = true) : c ∈ s.consts :=
  Shared.consts_expand h

end IxCCTests.Src.SharedTerms
