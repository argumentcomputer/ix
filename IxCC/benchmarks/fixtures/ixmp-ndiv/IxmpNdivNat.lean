/-! # IxMP fixture `ixmp-ndiv`: the `Nat` twin

The same computation as `IxmpNdiv.lean` (same `entry` signature, same operands, same output) with
the arithmetic done by Lean's `Nat` (`/`, `%`, `Nat.toDigits`, `+`, truncated `-`) instead of limb
loops: the IxMP harness's independent oracle and its `lean` timing row (`lean -c`, `leanc`, GMP), and
the side-path baseline row under `ixcc --rc off --bignat` (diagnostic). Generator and checksum copied
from `IxmpNmulNat.lean`. -/
namespace IxmpNdivNat

def top : UInt64 := (1 : UInt64) <<< 63
def ones : UInt64 := (0 : UInt64) - 1

/-! ## The operand generator (identical in `IxmpNmul.lean` and `ixmp_nmul_gmp.c`) -/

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

/-- The value of limbs `[lo, lo + len)` of the operand, scaled down by `2^(64 lo)`. -/
def natRange (kind n : Nat) (s : UInt64) : Nat → Nat → Nat → Nat
  | 0, lo, _ => (limbAt kind n s lo).toNat
  | fuel + 1, lo, len =>
    if len == 0 then 0
    else if len == 1 then (limbAt kind n s lo).toNat
    else
      let h := len / 2
      (natRange kind n s fuel (lo + h) (len - h) <<< (64 * h)) + natRange kind n s fuel lo h

/-- The `n`-limb operand of limb kind `kind` from state `s`, as a `Nat`. -/
def mkNat (kind n : Nat) (s : UInt64) : Nat := natRange kind n s 64 0 n

/-! ## The observation (identical in `IxmpNmul.lean` and `ixmp_nmul_gmp.c`) -/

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

def checksum (a : Array UInt64) : Nat :=
  let a := trim a.size a
  let h := sumLoop a a.size 0 (1469598103934665603 ^^^ a.size.toUInt64)
  (h >>> 1).toNat

/-- Push the `k` low limbs of `x` onto `acc`, least significant first, by halving. -/
def limbsInto : Nat → Nat → Nat → Array UInt64 → Array UInt64
  | 0, x, _, acc => acc.push (UInt64.ofNat x)
  | fuel + 1, x, k, acc =>
    if k == 0 then acc
    else if k == 1 then acc.push (UInt64.ofNat x)
    else
      let h := k / 2
      limbsInto fuel (x >>> (64 * h)) (k - h) (limbsInto fuel (x % 2 ^ (64 * h)) h acc)

/-- The canonical limbs of `x`. -/
def limbsOf (x : Nat) : Array UInt64 :=
  if x == 0 then #[] else limbsInto 64 x (x.log2 / 64 + 1) #[]

/-! ## The driver -/

def charHashLoop : List Char → UInt64 → UInt64
  | [], h => h
  | c :: cs, h => charHashLoop cs ((h ^^^ c.val.toUInt64) * 1099511628211)

def charHash (cs : List Char) : Nat :=
  (charHashLoop cs (1469598103934665603 ^^^ cs.length.toUInt64) >>> 1).toNat

def charLow (cs : List Char) : Nat := cs.length + (cs.getLastD '0').toNat

/-- The divisor of op 0: `b mod 2^64` with bit 63 set. -/
def divisor (b : Nat) : Nat := (b % 2 ^ 64) ||| 2 ^ 63

/-- The observed array of op 0: the `na` limbs of the quotient, then the remainder. -/
def divArray (a b na : Nat) : Array UInt64 :=
  let d := divisor b
  (limbsInto 64 (a / d) na #[]).push (UInt64.ofNat (a % d))

def run (op a b : Nat) : Nat :=
  if op == 2 || op == 3 || op == 6 then a + b
  else if op == 4 || op == 5 || op == 7 then a - b else 0

def benchLoop (op a a2 b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let x := if k % 2 == 0 then a else a2
    let v := if op == 0 then x / divisor b % 65536
      else if op == 1 then charLow (Nat.toDigits 10 x)
      else run op x b % 65536
    benchLoop op a a2 b k (acc + v)

end IxmpNdivNat

/-- The harness entry: as `IxmpAdd.entry`, over `Nat`. -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let a := IxmpNdivNat.mkNat (kind / 8) na (IxmpNdivNat.stateOf seed 0)
  let b := IxmpNdivNat.mkNat (kind % 8) nb (IxmpNdivNat.stateOf seed 2)
  if reps == 0 then
    if op == 0 then IxmpNdivNat.checksum (IxmpNdivNat.divArray a b na)
    else if op == 1 then IxmpNdivNat.charHash (Nat.toDigits 10 a)
    else IxmpNdivNat.checksum (IxmpNdivNat.limbsOf (IxmpNdivNat.run op a b))
  else IxmpNdivNat.benchLoop op a (IxmpNdivNat.mkNat (kind / 8) na (IxmpNdivNat.stateOf seed 1)) b
    reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-ndiv-nat OP NA NB SHAPE REPS"; pure 1
