import IxMP.Nat

/-! # IxMP fixture `ixmp-nbits`: the subject program (lane M)

Lean's `Nat` primitives on `IxMP.Natural` beyond the arithmetic: `shiftLeft`, `shiftRight`, `land`,
`lor`, `xor`, `pred`, `log2`, `divLimb`, `modLimb` (`toNat_shiftLeft`, …, `divLimb_modLimb`), fenced in
`IxCCTests.Fences.IxMPMpn`. Harness interface, operand generator and checksum as in `ixmp-add`.

`entry op na nb shape reps`; with `k = b mod 4096` (the low limb of `b` masked) and `d = b mod 2^64`:
0 `a <<< k`, 1 `a >>> k`, 2 `a &&& b`, 3 `a ||| b`, 4 `a ^^^ b`, 5 `a - 1`, 6 `Nat.log2 a`, 7 `a / d`,
8 `a % d` (Lean's convention for `d = 0`), 9 `ofNat ((a mod 2^64) / 2)` (lane S: `IxMP.Natural.ofNat`
on the whole range a `Nat` has on the certified route, below `2^63`; `toNat_ofNat`). -/
namespace IxmpNbits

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

/-- The shift count: the low limb of `b` masked to 12 bits. -/
def countOf (b : Array UInt64) : Nat := if h : 0 < b.size then (b[0] &&& 4095).toNat else 0

def run (op : Nat) (x y : IxMP.Natural) : Array UInt64 :=
  if op == 0 then (IxMP.Natural.shiftLeft x (countOf y.limbs)).limbs
  else if op == 1 then (IxMP.Natural.shiftRight x (countOf y.limbs)).limbs
  else if op == 2 then (IxMP.Natural.land x y).limbs
  else if op == 3 then (IxMP.Natural.lor x y).limbs
  else if op == 4 then (IxMP.Natural.xor x y).limbs
  else if op == 5 then (IxMP.Natural.pred x).limbs
  else if op == 6 then (IxMP.Natural.log2 x).limbs
  else if op == 7 then
    if h : 0 < y.limbs.size then (IxMP.Natural.divLimb x y.limbs[0]).limbs
    else (IxMP.Natural.divLimb x 0).limbs
  else if op == 8 then
    if h : 0 < y.limbs.size then (IxMP.Natural.modLimb x y.limbs[0]).limbs
    else (IxMP.Natural.modLimb x 0).limbs
  else if op == 9 then
    if h : 0 < x.limbs.size then
      let t := x.limbs[0]
      let v := (t >>> 1).toNat
      (IxMP.Natural.ofNat v).limbs
    else (IxMP.Natural.ofNat 0).limbs
  else #[]

def benchLoop (op : Nat) (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then run op x y else run op x2 y
    benchLoop op x x2 y k (acc + low16 r)

end IxmpNbits

/-- The harness entry (module docstring). -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let x := IxMP.Natural.ofLimbs (IxmpNbits.mk (kind / 8) na (IxmpNbits.stateOf seed 0))
  let y := IxMP.Natural.ofLimbs (IxmpNbits.mk (kind % 8) nb (IxmpNbits.stateOf seed 2))
  if reps == 0 then IxmpNbits.checksum (IxmpNbits.run op x y)
  else
    let x2 := IxMP.Natural.ofLimbs (IxmpNbits.mk (kind / 8) na (IxmpNbits.stateOf seed 1))
    IxmpNbits.benchLoop op x x2 y reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-nbits OP NA NB SHAPE REPS"; pure 1
