import IxCC.Recheck.Codec.Prim
import IxCC.Src.Hints

/-! # Binary codec for the equations sidecar

The on-disk form of `Src.Hints`, the typed reading of an `ixcc/k1-equations/1` sidecar
(`Src.Hints.ofK1Json`). The layout follows the sidecar's: the roots, then the `equations`, the
`theorems` and the `guesses` lists, each entry its fields in the sidecar's order; an address is
its 32 hash bytes, a name its UTF-8 bytes behind a length. The decoder builds proposals exactly
as `ofK1Json` does (equations first, then theorems, then guesses; a theorem's kind is `word`,
`array` or `limb`), so it reads no sidecar the text reader could not have produced. -/

set_option autoImplicit false

namespace IxCC.Recheck.Codec

open IxCC.Src (Hints Proposal ProposalKind)

def putAddress (a : Ixon.Address) : List UInt8 := a.hash.data.toList

def getAddress : Dec Ixon.Address := fun bs =>
  let h : ByteArray := ⟨(bs.take 32).toArray⟩
  if hs : h.size = 32 then some (⟨h, hs⟩, bs.drop 32) else none

def putName (s : String) : List UInt8 := putList (fun b => [b]) s.toUTF8.data.toList

def getName : Dec String := fun bs => do
  let (b, bs) ← getList (fun | b :: r => some (b, r) | [] => none) bs
  let s ← String.fromUTF8? ⟨b.toArray⟩
  pure (s, bs)

def putTheoremKind : ProposalKind → List UInt8
  | .array => [1]
  | .limb => [2]
  | _ => [0]

def getTheoremKind : Dec ProposalKind
  | 0 :: r => some (.word, r)
  | 1 :: r => some (.array, r)
  | 2 :: r => some (.limb, r)
  | _ => none

def putRoot (r : Ixon.Address × Option String) : List UInt8 :=
  putAddress r.1 ++ putOption putName r.2

def getRoot : Dec (Ixon.Address × Option String) := getPair getAddress (getOption getName)

def putEquation (p : Proposal) : List UInt8 :=
  putAddress p.subject ++ putAddress (p.theorem?.getD p.subject) ++ putOption putName p.name?

def getEquation : Dec Proposal := fun bs => do
  let (subject, bs) ← getAddress bs
  let (thm, bs) ← getAddress bs
  let (name?, bs) ← getOption getName bs
  pure ({ kind := .eqn, subject, theorem? := some thm, name? }, bs)

def putTheorem (p : Proposal) : List UInt8 :=
  putTheoremKind p.kind ++ putAddress p.subject ++ putAddress (p.theorem?.getD p.subject) ++
    putOption putName p.name?

def getTheorem : Dec Proposal := fun bs => do
  let (kind, bs) ← getTheoremKind bs
  let (subject, bs) ← getAddress bs
  let (thm, bs) ← getAddress bs
  let (name?, bs) ← getOption getName bs
  pure ({ kind, subject, theorem? := some thm, name? }, bs)

def putGuess (p : Proposal) : List UInt8 :=
  putAddress p.subject ++ putAddress (p.checker?.getD p.subject) ++
    putAddress (p.theorem?.getD p.subject) ++ putOption putAddress p.comp? ++
    putOption putName p.name?

def getGuess : Dec Proposal := fun bs => do
  let (subject, bs) ← getAddress bs
  let (checker, bs) ← getAddress bs
  let (thm, bs) ← getAddress bs
  let (comp?, bs) ← getOption getAddress bs
  let (name?, bs) ← getOption getName bs
  pure ({ kind := .guess, subject, checker? := some checker, theorem? := some thm, comp?, name? },
    bs)

private def isTheoremKind (k : ProposalKind) : Bool := k == .word || k == .array || k == .limb

def putHints (h : Hints) : List UInt8 :=
  let ps := h.proposals.toList
  putList putRoot h.roots.toList ++ putList putEquation (ps.filter (·.kind == .eqn)) ++
    putList putTheorem (ps.filter (isTheoremKind ·.kind)) ++
    putList putGuess (ps.filter (·.kind == .guess))

def getHints : Dec Hints := fun bs => do
  let (roots, bs) ← getList getRoot bs
  let (eqns, bs) ← getList getEquation bs
  let (thms, bs) ← getList getTheorem bs
  let (guesses, bs) ← getList getGuess bs
  pure ({ roots := roots.toArray, proposals := (eqns ++ thms ++ guesses).toArray }, bs)

/-- The sidecar's bytes. -/
def _root_.IxCC.Src.Hints.encode (h : Hints) : ByteArray := ⟨(putHints h).toArray⟩

/-- Read a sidecar from its bytes, refusing trailing bytes. -/
def _root_.IxCC.Src.Hints.decode (bs : ByteArray) : Option Hints := decodeAll getHints bs

private def addr (b : UInt8) : Ixon.Address :=
  ⟨⟨(List.replicate 32 b).toArray⟩, by simp [ByteArray.size]⟩

private def sample : Hints :=
  { roots := #[(addr 1, some "main"), (addr 2, none)]
    proposals := #[
      { kind := .eqn, subject := addr 3, theorem? := some (addr 4), name? := some "f" },
      { kind := .limb, subject := addr 5, theorem? := some (addr 6) },
      { kind := .guess, subject := addr 7, checker? := some (addr 8), theorem? := some (addr 9),
        comp? := some (addr 10), name? := some "g" }] }

#guard (Src.Hints.decode (Src.Hints.encode sample)).map (putHints ·) == some (putHints sample)
#guard (Src.Hints.decode (Src.Hints.encode sample)).map (·.proposals.size) == some 3
#guard (Src.Hints.decode (Src.Hints.encode {})).map (·.roots.size) == some 0
#guard (Src.Hints.decode ⟨(Src.Hints.encode sample).data.push 0⟩).isNone
#guard (Src.Hints.decode ⟨(Src.Hints.encode sample).data.pop⟩).isNone
#guard (getAddress (List.replicate 31 0)).isNone
#guard (getTheoremKind [3]).isNone
#guard (getName [2, 0xC3, 0x28]).isNone
#guard (getName [2, 0x68, 0x69]).map (·.1) == some "hi"

end IxCC.Recheck.Codec
