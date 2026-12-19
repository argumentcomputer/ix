/-! # IxMP fixture `ixmp-int`: the `Int` twin (oracle; lane A)

The same computation as `IxmpInt.lean` over Lean's own `Int` (the meaning of every operation,
`IxMP.Spec.Int`), with the same operands, signs and observation. Imports nothing. -/
namespace IxmpIntNat

def top : UInt64 := (1 : UInt64) <<< 63
def ones : UInt64 := (0 : UInt64) - 1

/-! ## The operand generator (identical in `IxmpAlgs.lean` and `ixmp_algs_gmp.c`) -/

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

/-! ## The observation (identical in `IxmpAlgs.lean` and `ixmp_algs_gmp.c`) -/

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

def checksumInt (x : Int) : Nat :=
  let a := limbsOf x.natAbs
  let a := trim a.size a
  let h := sumLoop a a.size 0 (1469598103934665603 ^^^ a.size.toUInt64)
  (((h >>> 2) <<< 1) ||| bit (decide (x < 0))).toNat

def low16Int (x : Int) : Nat :=
  let l := x.natAbs % 65536
  if x < 0 then l + 65536 else l

def obsI (obs : Bool) (r : Int) : Nat := if obs then checksumInt r else low16Int r

/-- The observation of a pair: the two observations, each below `2^62`. -/
def obsP (obs : Bool) (q r : Int) : Nat := obsI obs q % 4611686018427387904 + obsI obs r % 4611686018427387904

def ordNat (o : Ordering) : Nat :=
  match o with
  | .lt => 0
  | .eq => 1
  | .gt => 2

def boolNat (b : Bool) : Nat := if b then 1 else 0

/-- The small natural of the subject: the low limb of `|a|` shifted right by two. -/
def small (a : Int) : Nat := (a.natAbs % 2 ^ 64) / 4

/-- The operation `base` on `x`, `y` (Lean's `Int`). -/
def run (obs : Bool) (base : Nat) (x y : Int) : Nat :=
  if base == 0 then obsI obs (x + y)
  else if base == 1 then obsI obs (x - y)
  else if base == 2 then obsI obs (x * y)
  else if base == 3 then obsI obs (-x)
  else if base == 4 then obsI obs (x.natAbs : Int)
  else if base == 5 then ordNat (compare x y)
  else if base == 6 then boolNat (decide (x = y))
  else if base == 7 then boolNat (decide (x < y))
  else if base == 8 then boolNat (decide (x ≤ y))
  else if base == 9 then obsI obs (Int.ofNat (small x))
  else if base == 10 then obsI obs (Int.negSucc (small x))
  else if base == 11 then obsI obs (x.toNat : Int)
  else if base == 12 then boolNat (decide (0 ≤ x))
  else if base == 13 then obsI obs ((x.natAbs + y.natAbs : Nat) : Int)
  else if base == 15 then obsI obs (x + y)
  else if base == 16 then obsI obs (x - y)
  else if base == 17 then obsI obs (x * y)
  else if base == 18 then obsI obs (x ^ (small y % 5))
  else if base == 19 then obsI obs (x / y)
  else if base == 20 then obsI obs (x % y)
  else if base == 21 then obsI obs (x.tdiv y)
  else if base == 22 then obsI obs (x.tmod y)
  else if base == 23 then obsI obs (x.fdiv y)
  else if base == 24 then obsI obs (x.fmod y)
  else if base == 25 then obsI obs (x.bdiv y.natAbs)
  else if base == 26 then obsI obs (x.bmod y.natAbs)
  else if base == 36 then obsP obs (x.tdiv y) (x.tmod y)
  else if base == 37 then obsP obs (x / y) (x % y)
  else if base == 38 then obsP obs (x.fdiv y) (x.fmod y)
  else if base == 39 then obsP obs (x.bdiv y.natAbs) (x.bmod y.natAbs)
  else if base == 27 then obsI obs x.sign
  else if base == 28 then obsI obs (~~~x)
  else if base == 29 then obsI obs (x >>> (small y % 130))
  else if base == 30 then obsI obs (x <<< (small y % 130))
  else if base == 31 then obsI obs ((Int.gcd x y : Nat) : Int)
  else if base == 32 then obsI obs ((Int.lcm x y : Nat) : Int)
  else if base == 33 then (match x.toNat? with
    | none => 1
    | some n => obsI obs (n : Int))
  else if base == 34 then (if obs then charHash x.repr.toList else charLow x.repr.toList)
  else if base == 35 then obsI obs ((x * y) / y)
  else obsI obs ((x.natAbs * y.natAbs : Nat) : Int)

def benchLoop (base : Nat) (x x2 y : Int) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then run false base x y else run false base x2 y
    benchLoop base x x2 y k (acc + r)

def signA (s ka na : Nat) : Bool := if s == 0 then (ka + na) % 2 == 1 else s == 3 || s == 4
def signB (s kb nb : Nat) : Bool := if s == 0 then (kb + nb) % 2 == 0 else s == 2 || s == 4

def signed (neg : Bool) (m : Nat) : Int := if neg then -(m : Int) else (m : Int)

end IxmpIntNat

def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let s := op / 64
  let base := op % 64
  let sa := IxmpIntNat.signA s (kind / 8) na
  let sb := IxmpIntNat.signB s (kind % 8) nb
  let x := IxmpIntNat.signed sa (IxmpIntNat.mkNat (kind / 8) na (IxmpIntNat.stateOf seed 0))
  let y := IxmpIntNat.signed sb (IxmpIntNat.mkNat (kind % 8) nb (IxmpIntNat.stateOf seed 2))
  if reps == 0 then IxmpIntNat.run true base x y
  else
    let x2 := IxmpIntNat.signed sa (IxmpIntNat.mkNat (kind / 8) na (IxmpIntNat.stateOf seed 1))
    IxmpIntNat.benchLoop base x x2 y reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-int-nat OP NA NB SHAPE REPS"; pure 1
