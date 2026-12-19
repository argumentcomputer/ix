import IxMP.Nat.Basic
import IxMP.Word

/-!
# Straight-line paths for small operands (`IxMP.Nat.Small`)

Results of one or two limbs computed without a loop, for the dispatch of `Natural.add`, `sub` and
`mul` (the general paths have fixed costs that dominate at one and two limbs: a copy or a fresh
accumulator, a loop's setup, run-time bounds tests):

* `add11 a b` (one limb each): `a + b`, two limbs (the carry the second);
* `sub11 a b` (one limb each): `a - b` truncated at `0`, one limb;
* `sub22 a b`, `sub21 a b` (`a` of two limbs, `b` of two or one): `a - b` truncated at `0`, two limbs;
* `mul11 a b` (one limb each): `a * b`, two limbs.

The truncation multiplies by `1 - borrow` (no branch, no join over a limb). Each loaded limb is read
by the binding right after it or followed by another load (lane M finding 8); no limb is the value of
an `if` (an earlier `sub2x` read `b`'s second limb through `if h : 1 < b.size then b[1] else 0`, a join over a full
limb, and in `ixmp-nat` it stopped with `natOverflow` when that limb was at least
`2^63`: lane S's R1 (b)).
Results are pushed from computed words into a fresh array (lane S's R5). Values in
`IxMP.Nat.Proof.Small`; on other sizes the functions return their first operand (never used).
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- `a + b` for one-limb `a`, `b`: two limbs. -/
def add11 (a b : Array UInt64) : Array UInt64 :=
  if ha : 0 < a.size then
    if hb : 0 < b.size then
      let x := a[0]
      let y := b[0]
      let s := IxMP.Word.addCarryLo x y 0
      let c := IxMP.Word.addCarryOut x y 0
      ((Array.emptyWithCapacity 2).push s).push c
    else a
  else a

/-- `a - b` (truncated at `0`) for one-limb `a`, `b`: one limb. -/
def sub11 (a b : Array UInt64) : Array UInt64 :=
  if ha : 0 < a.size then
    if hb : 0 < b.size then
      let x := a[0]
      let y := b[0]
      let d := IxMP.Word.subBorrowLo x y 0
      let br := IxMP.Word.subBorrowOut x y 0
      (Array.emptyWithCapacity 1).push (d * (1 - br))
    else a
  else a

/-- `a - b` (truncated at `0`) for two-limb `a`, `b`: two limbs. -/
def sub22 (a b : Array UInt64) : Array UInt64 :=
  if ha : 1 < a.size then
    if hb : 1 < b.size then
      let x0 := a[0]
      let y0 := b[0]
      let d0 := IxMP.Word.subBorrowLo x0 y0 0
      let b0 := IxMP.Word.subBorrowOut x0 y0 0
      let x1 := a[1]
      let y1 := b[1]
      let d1 := IxMP.Word.subBorrowLo x1 y1 b0
      let br := IxMP.Word.subBorrowOut x1 y1 b0
      let m := 1 - br
      ((Array.emptyWithCapacity 2).push (d0 * m)).push (d1 * m)
    else a
  else a

/-- `a - b` (truncated at `0`) for a two-limb `a` and a one-limb `b`: two limbs. -/
def sub21 (a b : Array UInt64) : Array UInt64 :=
  if ha : 1 < a.size then
    if hb : 0 < b.size then
      let x0 := a[0]
      let y0 := b[0]
      let d0 := IxMP.Word.subBorrowLo x0 y0 0
      let b0 := IxMP.Word.subBorrowOut x0 y0 0
      let x1 := a[1]
      let d1 := IxMP.Word.subBorrowLo x1 0 b0
      let br := IxMP.Word.subBorrowOut x1 0 b0
      let m := 1 - br
      ((Array.emptyWithCapacity 2).push (d0 * m)).push (d1 * m)
    else a
  else a

/-- `a * b` for one-limb `a`, `b`: two limbs. -/
def mul11 (a b : Array UInt64) : Array UInt64 :=
  if ha : 0 < a.size then
    if hb : 0 < b.size then
      let x := a[0]
      let y := b[0]
      let hw := IxMP.Word.mulWideHi x y
      let lw := IxMP.Word.mulWideLo x y
      ((Array.emptyWithCapacity 2).push lw).push hw
    else a
  else a

end IxMP.Natural
