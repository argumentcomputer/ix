import IxCC.Src.Semantics

/-! F6a at the `limbs` family (bignat lane `nat-src`): the representation primitives of
arbitrary-precision `Nat` (`IxCC.NatRep.toLimbs`/`ofLimbs`) at SrcEval, on a program whose only
content is the pins of the two towers (`Array.mk.{0} UInt64` over the `List` spine, and the
64-bit word tower `UInt64.ofBitVec (BitVec.ofFin (Fin.mk n _))`). Checked when `tests-src` is
built.

* `toLimbs` reads its operand as a literal and returns the tower of the canonical little-endian
  limbs, each a **word tower** (not a literal), so that a later `UInt64` operation (F6w, which
  reads towers) applies to it.
* `ofLimbs` reads each limb as a word tower below `2^64` and returns a literal; it is stuck on a
  literal element (a `Nat` is not a `UInt64` at SrcEval), on a marker, and where the word tower's
  constructors are absent. -/

namespace IxCCTests.Src.LimbRules

open IxCC IxCC.Src

/-- Constructors at `CId`s 1–6: the word tower (`UInt64.ofBitVec`, `BitVec.ofFin`, `Fin.mk`) and
the array tower (`List.nil`, `List.cons`, `Array.mk`). -/
def p0 : Program :=
  { known := { wordCtors := [(.w64, 1)], bitVecOfFin := some 2, finMk := some 3,
               listNil := some 4, listCons := some 5, arrayMk := some 6 } }

/-- The same without the word tower. -/
def pNoWord : Program :=
  { known := { listNil := some 4, listCons := some 5, arrayMk := some 6 } }

/-- An array tower of `xs`, as F6a builds it at this family. -/
def tower (xs : List Value) : Value := (arrayModel 4 5 6 [0] (Slot.irrNone [])).arr xs

/-- `toLimbs n` at SrcEval, its elements read back as words. -/
def toL (p : Program) (n : Nat) : Option (List Nat) :=
  match p.arrValue .natToLimbs [] [.val (.lit n)] [.lit n] with
  | .ok v => (asArrayTower 4 5 6 v).bind fun xs => xs.mapM (p0.asWord? .w64)
  | _ => none

/-- `toLimbs n`'s elements read as literals (none: they are towers). -/
def toLLits (n : Nat) : Option (List Nat) :=
  match p0.arrValue .natToLimbs [] [.val (.lit n)] [.lit n] with
  | .ok v => (asArrayTower 4 5 6 v).bind fun xs => xs.mapM natOf?
  | _ => none

/-- `ofLimbs` at SrcEval on an array tower of `xs`. -/
def ofL (p : Program) (xs : List Value) : Option Nat :=
  match p.arrValue .natOfLimbs [] [.val (tower xs)] [tower xs] with
  | .ok (.lit n) => some n
  | _ => none

def big : Nat := 3 * 2 ^ 128 + 7 * 2 ^ 64 + 5

#guard toL p0 0 == some []
#guard toL p0 5 == some [5]
#guard toL p0 (2 ^ 64) == some [0, 1]
#guard toL p0 big == some [5, 7, 3]
#guard toLLits big == none
#guard toL pNoWord big == none
#guard ofL p0 [] == some 0
#guard ofL p0 ([5, 7, 3].map (Program.limbTower 1 2 3)) == some big
-- not canonical: a high zero limb
#guard ofL p0 ([5, 0].map (Program.limbTower 1 2 3)) == some 5
-- round trip through the two primitives
#guard (match p0.arrValue .natToLimbs [] [.val (.lit big)] [.lit big] with
  | .ok v => (match p0.arrValue .natOfLimbs [] [.val v] [v] with
    | .ok (.lit n) => n == big
    | _ => false)
  | _ => false)
-- a literal element, an out-of-range tower, a marker: stuck
#guard ofL p0 [.lit 5] == none
#guard ofL p0 [Program.limbTower 1 2 3 (2 ^ 64)] == none
#guard ofL p0 [.irr none [] []] == none
#guard ofL pNoWord ([5].map (Program.limbTower 1 2 3)) == none

end IxCCTests.Src.LimbRules
