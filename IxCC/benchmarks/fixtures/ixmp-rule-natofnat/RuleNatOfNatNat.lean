/-! # IxMP fixture `ixmp-nat`: the `Nat` twin

The same computation as `IxmpNat.lean` (same `entry` signature, same operands, same output) with
the arithmetic done by Lean's `Nat` (`+`, truncated `-`) instead of limb loops. Compiled by Lean
(`lean -c`, `leanc`), whose `Nat` is GMP, it is the IxMP harness's independent oracle and its `lean`
timing row; compiled by `ixcc --rc off --bignat`, it is the side-path baseline row (diagnostic: that
route has no source-to-object theorem). The generator and the checksum are copied from
`IxmpNat.lean` character for character; the operands become `Nat`s by halving, and the result
becomes limbs by halving, so both conversions are `O(n log n)`. -/
namespace RuleNatOfNatNat

def top : UInt64 := (1 : UInt64) <<< 63
def ones : UInt64 := (0 : UInt64) - 1

/-! ## The operand generator (identical in `IxmpNat.lean` and `ixmp_nat_gmp.c`) -/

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

/-! ## The observation (identical in `IxmpNat.lean` and `ixmp_nat_gmp.c`) -/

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

/-- The code of an `Ordering` (0 lt, 1 eq, 2 gt). -/
def code (o : Ordering) : Nat :=
  match o with
  | .lt => 0
  | .eq => 1
  | .gt => 2

/-- `a` with bit 0 flipped (zero stays zero, as the subject's `flipLow` of an empty array). -/
def flipLow (a : Nat) : Nat := if a == 0 then 0 else a ^^^ 1


/-- The number of limbs of a generated operand (its top limb is never zero). -/
def limbCount (x : Nat) : Nat := if x == 0 then 0 else x.log2 / 64 + 1

/-- Ops 4 and 5: the low `n = min` limbs of `a` and `b`; their sum, or their difference modulo
`2^(64n)` plus the borrow times `2^(64n)`. -/
def kernelOp (sub : Bool) (a b : Nat) : Nat :=
  let n := min (limbCount a) (limbCount b)
  let m := 2 ^ (64 * n)
  let an := a % m
  let bn := b % m
  if sub then (if bn ≤ an then an - bn else an + 2 * m - bn) else an + bn
def run (op a b : Nat) : Nat :=
  if op == 0 then a + b else if op == 1 then a - b
  else if op == 2 then code (compare a b) else if op == 3 then code (compare a (flipLow a))
  else if op == 4 then kernelOp false a b else if op == 5 then kernelOp true a b
  else if op == 6 then (if a == b then 1 else 0) else if op == 7 then (if a < b then 1 else 0)
  else if op == 8 then (if a ≤ b then 1 else 0)
  else if op == 9 then (limbsOf a).size * 1000003 else if op == 10 then Nat.log2 a else 0

def benchLoop (op a a2 b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let x := if k % 2 == 0 then a else a2
    benchLoop op a a2 b k (acc + (run op x b &&& 65535))

end RuleNatOfNatNat

/-- The harness entry: as `IxmpAdd.entry`, over `Nat`. -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let a := RuleNatOfNatNat.mkNat (kind / 8) na (RuleNatOfNatNat.stateOf seed 0)
  let b := RuleNatOfNatNat.mkNat (kind % 8) nb (RuleNatOfNatNat.stateOf seed 2)
  if reps == 0 then RuleNatOfNatNat.checksum (RuleNatOfNatNat.limbsOf (RuleNatOfNatNat.run op a b))
  else RuleNatOfNatNat.benchLoop op a (RuleNatOfNatNat.mkNat (kind / 8) na (RuleNatOfNatNat.stateOf seed 1)) b reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-nat-nat OP NA NB SHAPE REPS"; pure 1
