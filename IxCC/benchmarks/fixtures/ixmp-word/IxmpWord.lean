import IxMP.Word

/-! # IxMP fixture `ixmp-word`: the subject program

Lane P's word layer `IxMP.Word` on IxCC's certified route, with full 64-bit limbs. `entry op na nb
shape reps` (`shape = seed * 64 + ka * 8 + kb`) generates operands `a` (`na` limbs of kind `ka`) and
`b` (`nb` limbs of kind `kb`) as `IxmpAdd.lean` does, applies word function `op` to each of the
`min na nb` pairs `(a[i], b[i])`, and folds the results into a hash:

* `reps = 0` returns the 63-bit hash;
* `reps > 0` repeats the fold `reps` times, alternating `a` with `a2`, and returns the sum of the
  low 16 bits of the hashes.

`op`: 0 `addCarryLo x y c`, 1 `addCarryOut x y c`, 2 `subBorrowLo x y c`, 3 `subBorrowOut x y c`
(carry in `c`: `0`, `1` or the full word `x ^^^ y`, by `i % 3`), 4 `mulWideLo x y`, 5 `mulWideHi x y`,
6 `divWideQ (x % d) (x ^^^ y) d`, 7 `divWideR` of the same (`d = y ||| 1`), 8 `clz (x >>> (y % 64))`.

The `Nat` twin (`IxmpWordNat.lean`) computes each function's meaning with Lean's `Nat` from the same
operands, and the IxMP harness (`tests-ixmp`) compares the two. The driver follows the slice rules
(R1 to R4): proof-indexed loads, no limb through a join point of the driver's own, no limb in a
constructor field. -/
namespace IxmpWord

def top : UInt64 := (1 : UInt64) <<< 63
def ones : UInt64 := (0 : UInt64) - 1

/-! ## The operand generator (as in `IxmpAdd.lean`) -/

@[inline] def mix (x : UInt64) : UInt64 :=
  let z := x * 6364136223846793005
  let z := z ^^^ (z >>> 29)
  let z := z * 1442695040888963407
  z ^^^ (z >>> 32)

def stateOf (seed which : Nat) : UInt64 := mix (UInt64.ofNat (seed * 3 + which + 1))

@[inline] def bit (c : Bool) : UInt64 := if c then 1 else 0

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

def mk (kind n : Nat) (s : UInt64) : Array UInt64 :=
  mkLoop kind n s n 0 (Array.emptyWithCapacity n)

/-! ## The word functions under test -/

/-- The carry in of pair `i`: `0`, `1` or the full word `z = x ^^^ y`, by `i % 3`, without a
branch. -/
@[inline] def carryIn (z : UInt64) (i : Nat) : UInt64 :=
  let t := UInt64.ofNat (i % 3)
  (z &&& ((0 : UInt64) - (t >>> 1))) ||| (t &&& 1)

/-- Word function `op` on pair `i` (`z = x ^^^ y`). -/
def apply (op : Nat) (x y z : UInt64) (i : Nat) : UInt64 :=
  let c := carryIn z i
  if op == 0 then IxMP.Word.addCarryLo x y c
  else if op == 1 then IxMP.Word.addCarryOut x y c
  else if op == 2 then IxMP.Word.subBorrowLo x y c
  else if op == 3 then IxMP.Word.subBorrowOut x y c
  else if op == 4 then IxMP.Word.mulWideLo x y
  else if op == 5 then IxMP.Word.mulWideHi x y
  else if op == 8 then IxMP.Word.clz (x >>> (y &&& 63))
  else
    let d := y ||| 1
    let hi := x % d
    if h : hi < d then
      if op == 6 then IxMP.Word.divWideQ hi z d h else IxMP.Word.divWideR hi z d h
    else 0

/-- Fold word function `op` over the pairs `(a[i], b[i])`, `i < k`. Each load is read by the very
next binding (rule R1: `y` by `x ^^^ y`; `x` is followed by the load of `y`). -/
def foldLoop (op : Nat) (a b : Array UInt64) : Nat → Nat → UInt64 → UInt64
  | 0, _, h => h
  | k + 1, i, h =>
    if ha : i < a.size then
      if hb : i < b.size then
        let x := a[i]
        let y := b[i]
        let z := x ^^^ y
        foldLoop op a b k (i + 1) ((h ^^^ apply op x y z i) * 1099511628211)
      else h
    else h

def fold (op : Nat) (a b : Array UInt64) : UInt64 :=
  let n := if a.size ≤ b.size then a.size else b.size
  foldLoop op a b n 0 (1469598103934665603 ^^^ UInt64.ofNat n)

def benchLoop (op : Nat) (a a2 b : Array UInt64) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let x := if k % 2 == 0 then a else a2
    benchLoop op a a2 b k (acc + (fold op x b &&& 65535).toNat)

end IxmpWord

/-- The harness entry (module docstring). -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let a := IxmpWord.mk (kind / 8) na (IxmpWord.stateOf seed 0)
  let b := IxmpWord.mk (kind % 8) nb (IxmpWord.stateOf seed 2)
  if reps == 0 then (IxmpWord.fold op a b >>> 1).toNat
  else IxmpWord.benchLoop op a (IxmpWord.mk (kind / 8) na (IxmpWord.stateOf seed 1)) b reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-word OP NA NB SHAPE REPS"; pure 1
