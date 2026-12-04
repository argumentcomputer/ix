/-! # IxMP fixture `ixmp-word`: the `Nat` twin

The same computation as `IxmpWord.lean` (same `entry`, same operands, same output), with each word
function replaced by its meaning computed with Lean's `Nat` (`IxMP.Spec.WordFn.sem`, written out
here so that the oracle imports nothing): the IxMP harness's independent oracle for `IxMP.Word`.
The operand generator, the carry in, the divisor and the fold are copied from `IxmpWord.lean`. -/
namespace IxmpWordNat

def top : UInt64 := (1 : UInt64) <<< 63
def ones : UInt64 := (0 : UInt64) - 1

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

@[inline] def carryIn (x y : UInt64) (i : Nat) : UInt64 :=
  let t := UInt64.ofNat (i % 3)
  ((x ^^^ y) &&& ((0 : UInt64) - (t >>> 1))) ||| (t &&& 1)

/-- The meaning of word function `op` on pair `i`, computed with `Nat`. -/
def apply (op : Nat) (x y : UInt64) (i : Nat) : UInt64 :=
  let c := carryIn x y i
  let cn : Nat := if c.toNat = 0 then 0 else 1
  let a := x.toNat
  let b := y.toNat
  if op == 0 then UInt64.ofNat ((a + b + cn) % 2 ^ 64)
  else if op == 1 then UInt64.ofNat ((a + b + cn) / 2 ^ 64)
  else if op == 2 then UInt64.ofNat ((2 ^ 64 + a - (b + cn)) % 2 ^ 64)
  else if op == 3 then (if a < b + cn then 1 else 0)
  else if op == 4 then UInt64.ofNat (a * b % 2 ^ 64)
  else if op == 5 then UInt64.ofNat (a * b / 2 ^ 64)
  else if op == 8 then
    let v := (x >>> (y &&& 63)).toNat
    UInt64.ofNat (if v = 0 then 64 else 63 - Nat.log2 v)
  else
    let d := y ||| 1
    let hi := x % d
    let num := hi.toNat * 2 ^ 64 + (x ^^^ y).toNat
    if op == 6 then UInt64.ofNat (num / d.toNat) else UInt64.ofNat (num % d.toNat)

def foldLoop (op : Nat) (a b : Array UInt64) : Nat → Nat → UInt64 → UInt64
  | 0, _, h => h
  | k + 1, i, h =>
    if ha : i < a.size then
      if hb : i < b.size then
        foldLoop op a b k (i + 1) ((h ^^^ apply op a[i] b[i] i) * 1099511628211)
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

end IxmpWordNat

def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let a := IxmpWordNat.mk (kind / 8) na (IxmpWordNat.stateOf seed 0)
  let b := IxmpWordNat.mk (kind % 8) nb (IxmpWordNat.stateOf seed 2)
  if reps == 0 then (IxmpWordNat.fold op a b >>> 1).toNat
  else IxmpWordNat.benchLoop op a (IxmpWordNat.mk (kind / 8) na (IxmpWordNat.stateOf seed 1)) b reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-word-nat OP NA NB SHAPE REPS"; pure 1
