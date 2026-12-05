import IxMP.Nat

/-! # IxMP fixture `ixmp-nsmall`: the subject program (lane M)

The live forms of `Natural.add`, `sub`, `mul` (straight-line `add11`, `sub11`, `sub2x`, `mul11` for
results of one or two limbs) against their general paths (`ofLimbs (addLimbsIn …)`,
`ofLimbs (subLimbsIn …)`, `ofLimbs (mulLimbs …)`), fenced in `IxCCTests.Fences.IxMPMpn`. Harness
interface, operand generator and checksum as in `ixmp-add`. Each operation is timed in its own loop
(lane S's R8: one loop that also calls a consuming form copies the kept operand for every operation).

`entry op na nb shape reps`: 0 `add`, 1 `add` (general path), 2 `sub`, 3 `sub` (general path),
4 `mul`, 5 `mul` (general path), 6 `add` (borrowed push form `addLimbsPush`), 7 `sub`
(borrowed push form `subLimbsPush`), 8 `div` (live: `divW` for a one-limb divisor), 9 `div` by a one-limb
divisor through `divLimb` (the general path), 10 `mod` (live, `modW`), 11 `mod` through `modLimb`,
12 `div` (live; timed at n by n limbs), 13 `div` through the long division `divLimbsN`, 14 `mod` (live;
timed at n by n limbs), 15 `mod` through the long division `modLimbsN`, 16 `x / y + x % y` from one
long division (`divMod`, a pair of naturals), 17 the same from `div` and `mod` (timed at 2n by n),
18 `log2` (live), 19 `log2` in lane M's first form, 20 `ofNat` (live) of half the low limb, 21 the same
by the first `ofNat` (rules R1, R6 lifted). -/
namespace IxmpNsmall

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


/-! ## The operations -/

def addGen (x y : IxMP.Natural) : IxMP.Natural := IxMP.Natural.ofLimbs (IxMP.Natural.addLimbsIn x.limbs y.limbs)
def subGen (x y : IxMP.Natural) : IxMP.Natural := IxMP.Natural.ofLimbs (IxMP.Natural.subLimbsIn x.limbs y.limbs)
def mulGen (x y : IxMP.Natural) : IxMP.Natural :=
  if y.limbs.size ≤ x.limbs.size then IxMP.Natural.ofLimbs (IxMP.Natural.mulLimbs x.limbs y.limbs)
  else IxMP.Natural.ofLimbs (IxMP.Natural.mulLimbs y.limbs x.limbs)
def addPush (x y : IxMP.Natural) : IxMP.Natural := IxMP.Natural.ofLimbs (IxMP.Natural.addLimbsPush x.limbs y.limbs)
def subPush (x y : IxMP.Natural) : IxMP.Natural := IxMP.Natural.ofLimbs (IxMP.Natural.subLimbsPush x.limbs y.limbs)
/-- The general path for a one-limb divisor (`divLimb`), as `div` took it before `divW`. -/
def divLG (x y : IxMP.Natural) : IxMP.Natural :=
  if h : y.limbs.size = 1 then IxMP.Natural.divLimb x y.limbs[0] else IxMP.Natural.div x y
/-- The general path for a one-limb divisor (`modLimb`). -/
def modLG (x y : IxMP.Natural) : IxMP.Natural :=
  if h : y.limbs.size = 1 then IxMP.Natural.modLimb x y.limbs[0] else IxMP.Natural.mod x y
/-- The general long division (`divLimbsN`) for a divisor of two or more limbs. -/
def divNG (x y : IxMP.Natural) : IxMP.Natural :=
  if h : 2 ≤ y.limbs.size then
    if h2 : y.limbs.size ≤ x.limbs.size then IxMP.Natural.ofLimbs (IxMP.Natural.divLimbsN x.limbs y.limbs)
    else IxMP.Natural.div x y
  else IxMP.Natural.div x y
/-- The general long division's remainder (`modLimbsN`) for a divisor of two or more limbs. -/
def modNG (x y : IxMP.Natural) : IxMP.Natural :=
  if h : 2 ≤ y.limbs.size then
    if h2 : y.limbs.size ≤ x.limbs.size then IxMP.Natural.ofLimbs (IxMP.Natural.modLimbsN x.limbs y.limbs)
    else IxMP.Natural.mod x y
  else IxMP.Natural.mod x y
/-- Lane M's first `natLimbsPush` (before `a1b92f824d`): a limb straight from `UInt64.ofNat`. -/
def natLimbsPushOld (acc : Array UInt64) (v : Nat) : Array UInt64 :=
  if _h : v = 0 then acc else natLimbsPushOld (acc.push (UInt64.ofNat v)) (v >>> 64)
termination_by v
decreasing_by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)
/-- Lane M's first `ofNat`. -/
def ofNatOld (v : Nat) : IxMP.Natural := IxMP.Natural.ofLimbs (natLimbsPushOld #[] v)
/-- Lane M's first `log2`: the top limb loaded before `64 * (n - 1)`, then `ofNatOld`. -/
def log2Old (x : IxMP.Natural) : IxMP.Natural :=
  if h : 0 < x.limbs.size then
    let t := x.limbs[x.limbs.size - 1]
    ofNatOld (64 * (x.limbs.size - 1) + (63 - (IxMP.Word.clz t).toNat))
  else x
/-- The `ofNat` operand of ops 20, 21: half the low limb (below `2^63`). -/
def halfLow (x : IxMP.Natural) : Nat :=
  if h : 0 < x.limbs.size then (x.limbs[0] >>> 1).toNat else 0
/-- Quotient plus remainder from one long division (`divMod`, a pair of naturals). -/
def divModSum (x y : IxMP.Natural) : IxMP.Natural :=
  let p := IxMP.Natural.divMod x y
  IxMP.Natural.add p.1 p.2
/-- Quotient plus remainder from two long divisions (`div`, then `mod`). -/
def divModSumSep (x y : IxMP.Natural) : IxMP.Natural :=
  IxMP.Natural.add (IxMP.Natural.div x y) (IxMP.Natural.mod x y)

def run (op : Nat) (x y : IxMP.Natural) : Array UInt64 :=
  if op == 0 then (IxMP.Natural.add x y).limbs
  else if op == 1 then (addGen x y).limbs
  else if op == 2 then (IxMP.Natural.sub x y).limbs
  else if op == 3 then (subGen x y).limbs
  else if op == 4 then (IxMP.Natural.mul x y).limbs
  else if op == 5 then (mulGen x y).limbs
  else if op == 6 then (addPush x y).limbs
  else if op == 7 then (subPush x y).limbs
  else if op == 8 then (IxMP.Natural.div x y).limbs
  else if op == 9 then (divLG x y).limbs
  else if op == 10 then (IxMP.Natural.mod x y).limbs
  else if op == 11 then (modLG x y).limbs
  else if op == 12 then (IxMP.Natural.div x y).limbs
  else if op == 13 then (divNG x y).limbs
  else if op == 14 then (IxMP.Natural.mod x y).limbs
  else if op == 15 then (modNG x y).limbs
  else if op == 16 then (divModSum x y).limbs
  else if op == 17 then (divModSumSep x y).limbs
  else if op == 18 then (IxMP.Natural.log2 x).limbs
  else if op == 19 then (log2Old x).limbs
  else if op == 20 then (IxMP.Natural.ofNat (halfLow x)).limbs
  else if op == 21 then (ofNatOld (halfLow x)).limbs
  else #[]

def bench0 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then IxMP.Natural.add x y else IxMP.Natural.add x2 y
    bench0 x x2 y k (acc + low16 r.limbs)

def bench1 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then addGen x y else addGen x2 y
    bench1 x x2 y k (acc + low16 r.limbs)

def bench2 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then IxMP.Natural.sub x y else IxMP.Natural.sub x2 y
    bench2 x x2 y k (acc + low16 r.limbs)

def bench3 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then subGen x y else subGen x2 y
    bench3 x x2 y k (acc + low16 r.limbs)

def bench4 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then IxMP.Natural.mul x y else IxMP.Natural.mul x2 y
    bench4 x x2 y k (acc + low16 r.limbs)

def bench5 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then mulGen x y else mulGen x2 y
    bench5 x x2 y k (acc + low16 r.limbs)

def bench6 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then addPush x y else addPush x2 y
    bench6 x x2 y k (acc + low16 r.limbs)

def bench7 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then subPush x y else subPush x2 y
    bench7 x x2 y k (acc + low16 r.limbs)

def bench8 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then IxMP.Natural.div x y else IxMP.Natural.div x2 y
    bench8 x x2 y k (acc + low16 r.limbs)

def bench9 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then divLG x y else divLG x2 y
    bench9 x x2 y k (acc + low16 r.limbs)

def bench10 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then IxMP.Natural.mod x y else IxMP.Natural.mod x2 y
    bench10 x x2 y k (acc + low16 r.limbs)

def bench11 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then modLG x y else modLG x2 y
    bench11 x x2 y k (acc + low16 r.limbs)

def bench13 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then divNG x y else divNG x2 y
    bench13 x x2 y k (acc + low16 r.limbs)

def bench15 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then modNG x y else modNG x2 y
    bench15 x x2 y k (acc + low16 r.limbs)

def bench16 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then divModSum x y else divModSum x2 y
    bench16 x x2 y k (acc + low16 r.limbs)

def bench17 (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then divModSumSep x y else divModSumSep x2 y
    bench17 x x2 y k (acc + low16 r.limbs)

def bench18 (x x2 : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then IxMP.Natural.log2 x else IxMP.Natural.log2 x2
    bench18 x x2 k (acc + low16 r.limbs)

def bench19 (x x2 : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then log2Old x else log2Old x2
    bench19 x x2 k (acc + low16 r.limbs)

def bench20 (x x2 : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then IxMP.Natural.ofNat (halfLow x) else IxMP.Natural.ofNat (halfLow x2)
    bench20 x x2 k (acc + low16 r.limbs)

def bench21 (x x2 : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then ofNatOld (halfLow x) else ofNatOld (halfLow x2)
    bench21 x x2 k (acc + low16 r.limbs)

def benchLoop (op : Nat) (x x2 y : IxMP.Natural) (reps : Nat) : Nat :=
  if op == 0 then bench0 x x2 y reps 0
  else if op == 1 then bench1 x x2 y reps 0
  else if op == 2 then bench2 x x2 y reps 0
  else if op == 3 then bench3 x x2 y reps 0
  else if op == 4 then bench4 x x2 y reps 0
  else if op == 5 then bench5 x x2 y reps 0
  else if op == 6 then bench6 x x2 y reps 0
  else if op == 7 then bench7 x x2 y reps 0
  else if op == 8 then bench8 x x2 y reps 0
  else if op == 9 then bench9 x x2 y reps 0
  else if op == 10 then bench10 x x2 y reps 0
  else if op == 11 then bench11 x x2 y reps 0
  else if op == 12 then bench8 x x2 y reps 0
  else if op == 13 then bench13 x x2 y reps 0
  else if op == 14 then bench10 x x2 y reps 0
  else if op == 15 then bench15 x x2 y reps 0
  else if op == 16 then bench16 x x2 y reps 0
  else if op == 17 then bench17 x x2 y reps 0
  else if op == 18 then bench18 x x2 reps 0
  else if op == 19 then bench19 x x2 reps 0
  else if op == 20 then bench20 x x2 reps 0
  else bench21 x x2 reps 0

end IxmpNsmall

/-- The harness entry (module docstring). -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let x := IxMP.Natural.ofLimbs (IxmpNsmall.mk (kind / 8) na (IxmpNsmall.stateOf seed 0))
  let y := IxMP.Natural.ofLimbs (IxmpNsmall.mk (kind % 8) nb (IxmpNsmall.stateOf seed 2))
  if reps == 0 then IxmpNsmall.checksum (IxmpNsmall.run op x y)
  else
    let x2 := IxMP.Natural.ofLimbs (IxmpNsmall.mk (kind / 8) na (IxmpNsmall.stateOf seed 1))
    IxmpNsmall.benchLoop op x x2 y reps

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-nsmall OP NA NB SHAPE REPS"; pure 1
