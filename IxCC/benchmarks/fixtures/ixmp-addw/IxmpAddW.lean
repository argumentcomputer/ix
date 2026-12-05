import IxMP.Word

/-! # IxMP fixture `ixmp-addw` (lane W): the subject program

`ixmp-add`'s multi-limb addition and truncating subtraction (`IxmpAdd.lean`, same operands, same
output, same `Nat` twin), with each limb's sum and carry from lane P's word layer:
`IxMP.Word.addCarryLo`/`addCarryOut` and `subBorrowLo`/`subBorrowOut`, the carry a `0`/`1` word.
These are limb components IxCC names by statement (`IxCC.Src.Table.statementWordOps`, lane W stage
W-b): with `ix compile` proposing their `_eqn` theorems, IxCC makes them word primitives, and the low
word and the carry out of one limb share one `.limb addCarry64` (`sbb` for subtraction); without
the pins their bodies run (compares and selects), with the same results.

`entry op na nb shape reps`, `shape = seed * 64 + ka * 8 + kb`, and the shapes (rules R1 to R5 of the
IxMP slice notes) as in `IxmpAdd.lean`. Programs built from it are accepted by `verify-exe` under
`CorrectToday`, relative to the source evaluator. This program is a measurement fixture, not an IxMP
operation: it has no theorem. -/
namespace IxmpAddW

/-- `2^63` and the all-ones limb, built without a `Nat` literal at or above `2^63`. -/
def top : UInt64 := (1 : UInt64) <<< 63
def ones : UInt64 := (0 : UInt64) - 1

/-! ## The operand generator (identical in `IxmpAddNat.lean` and `ixmp_add_gmp.c`) -/

/-- A 64-bit mixing function: two odd multipliers below 2^63 and xor-shifts. -/
@[inline] def mix (x : UInt64) : UInt64 :=
  let z := x * 6364136223846793005
  let z := z ^^^ (z >>> 29)
  let z := z * 1442695040888963407
  z ^^^ (z >>> 32)

/-- The generator state of operand `which` (0: `a`, 1: `a2`, 2: `b`) for `seed`. -/
def stateOf (seed which : Nat) : UInt64 := mix (UInt64.ofNat (seed * 3 + which + 1))

/-- `1` if `c`, else `0`. -/
@[inline] def bit (c : Bool) : UInt64 := if c then 1 else 0

/-- Limb `i` of an `n`-limb operand of limb kind `kind` from state `s`. The limb value never
passes through a join point: the kind is applied with masks. -/
def limbAt (kind n : Nat) (s : UInt64) (i : Nat) : UInt64 :=
  let r := mix (s + UInt64.ofNat i * 2685821657736338717)
  let kTop := bit (kind == 1)
  let kOnes := bit (kind == 2)
  let kSmall := bit (kind == 3)
  let kSparse := bit (kind == 4)
  let kOne := bit (kind == 5)
  let keep := (r &&& 1) ||| (1 - kSparse)
  let v := (r >>> (kSmall + kSmall)) &&& (0 - keep) &&& (0 - (1 - kOne))
  let v := v ||| (kTop <<< 63) ||| (0 - kOnes) ||| (kOne &&& bit (i == 0))
  let nz := (v ||| (0 - v)) >>> 63
  v ||| (bit (i + 1 == n) &&& (nz ^^^ 1))

def mkLoop (kind n : Nat) (s : UInt64) : Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, acc => acc
  | k + 1, i, acc => mkLoop kind n s k (i + 1) (acc.push (limbAt kind n s i))

/-- The `n`-limb operand of limb kind `kind` from state `s`. -/
def mk (kind n : Nat) (s : UInt64) : Array UInt64 :=
  mkLoop kind n s n 0 (Array.emptyWithCapacity n)

/-! ## The observation (identical in the twins) -/

/-- Drop trailing zero limbs (at most `fuel`). -/
def trim : Nat → Array UInt64 → Array UInt64
  | 0, a => a
  | k + 1, a =>
    if h : 0 < a.size then
      if a[a.size - 1] == 0 then trim k a.pop else a
    else a

def sumLoop (a : Array UInt64) : Nat → Nat → UInt64 → UInt64
  | 0, _, h => h
  | k + 1, i, h =>
    if hi : i < a.size then sumLoop a k (i + 1) ((h ^^^ a[i]) * 1099511628211) else h

/-- A 63-bit hash of the canonical form of `a`, its length included. -/
def checksum (a : Array UInt64) : Nat :=
  let a := trim a.size a
  let h := sumLoop a a.size 0 (1469598103934665603 ^^^ a.size.toUInt64)
  (h >>> 1).toNat

/-- The low 16 bits of the least significant limb (`0` for zero). -/
def low16 (r : Array UInt64) : Nat :=
  if h : 0 < r.size then (r[0] &&& 65535).toNat else 0

/-! ## Addition -/

/-- Propagate carry `c` through `a[i..]`, then push a final carry limb. -/
def carryLoop (a : Array UInt64) : Nat → Nat → UInt64 → Array UInt64 → Array UInt64
  | 0, _, c, acc => if c == 0 then acc else acc.push c
  | k + 1, i, c, acc =>
    if h : i < a.size then
      let x := a[i]
      let r := IxMP.Word.addCarryLo x 0 c
      let c' := IxMP.Word.addCarryOut x 0 c
      carryLoop a k (i + 1) c' (acc.push r)
    else if c == 0 then acc else acc.push c

/-- `a + b` limb by limb on the common prefix (`b.size ≤ a.size`), then `carryLoop`. -/
def addLoop (a b : Array UInt64) : Nat → Nat → UInt64 → Array UInt64 → Array UInt64
  | 0, i, c, acc => carryLoop a (a.size - i) i c acc
  | k + 1, i, c, acc =>
    if h : i < a.size then
      if h' : i < b.size then
        let x := a[i]
        let y := b[i]
        let r := IxMP.Word.addCarryLo x y c
        let c' := IxMP.Word.addCarryOut x y c
        addLoop a b k (i + 1) c' (acc.push r)
      else carryLoop a (a.size - i) i c acc
    else carryLoop a (a.size - i) i c acc

/-- Multi-limb addition, any lengths. -/
def add (a b : Array UInt64) : Array UInt64 :=
  if b.size ≤ a.size then addLoop a b b.size 0 0 (Array.emptyWithCapacity (a.size + 1))
  else addLoop b a a.size 0 0 (Array.emptyWithCapacity (b.size + 1))

/-! ## Truncating subtraction -/

/-- Propagate borrow `c` through `a[i..]`; `#[]` if a borrow is left. -/
def borrowLoop (a : Array UInt64) : Nat → Nat → UInt64 → Array UInt64 → Array UInt64
  | 0, _, c, acc => if c == 0 then acc else #[]
  | k + 1, i, c, acc =>
    if h : i < a.size then
      let x := a[i]
      let r := IxMP.Word.subBorrowLo x 0 c
      let c' := IxMP.Word.subBorrowOut x 0 c
      borrowLoop a k (i + 1) c' (acc.push r)
    else if c == 0 then acc else #[]

/-- `a - b` limb by limb on the common prefix (`b.size ≤ a.size`), then `borrowLoop`. -/
def subLoop (a b : Array UInt64) : Nat → Nat → UInt64 → Array UInt64 → Array UInt64
  | 0, i, c, acc => borrowLoop a (a.size - i) i c acc
  | k + 1, i, c, acc =>
    if h : i < a.size then
      if h' : i < b.size then
        let x := a[i]
        let y := b[i]
        let r := IxMP.Word.subBorrowLo x y c
        let c' := IxMP.Word.subBorrowOut x y c
        subLoop a b k (i + 1) c' (acc.push r)
      else borrowLoop a (a.size - i) i c acc
    else if c == 0 then acc else #[]

/-- Truncating subtraction on canonical operands (most significant limb nonzero): `a - b`, or
`#[]` (zero) when `a < b`. -/
def sub (a b : Array UInt64) : Array UInt64 :=
  if a.size < b.size then #[]
  else subLoop a b b.size 0 0 (Array.emptyWithCapacity a.size)

/-! ## The driver -/

def run (op : Nat) (a b : Array UInt64) : Array UInt64 :=
  if op == 0 then add a b else if op == 1 then sub a b else #[]

def benchLoop (op : Nat) (a a2 b : Array UInt64) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let x := if k % 2 == 0 then a else a2
    benchLoop op a a2 b k (acc + low16 (run op x b))

end IxmpAddW

/-- The harness entry (module docstring). -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let a := IxmpAddW.mk (kind / 8) na (IxmpAddW.stateOf seed 0)
  let b := IxmpAddW.mk (kind % 8) nb (IxmpAddW.stateOf seed 2)
  if reps == 0 then IxmpAddW.checksum (IxmpAddW.run op a b)
  else IxmpAddW.benchLoop op a (IxmpAddW.mk (kind / 8) na (IxmpAddW.stateOf seed 1)) b reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-addw OP NA NB SHAPE REPS"; pure 1
