import IxMP.Nat

/-! # IxMP fixture `ixmp-ndivmod`: the subject program (lane M)

Division with remainder by a natural of any size (`IxMP.Natural.div`, `mod`: `div_mod_ok`,
`IxMP.Spec.DivModOk`), `gcd` (Euclid on `mod`: `toNat_gcd`) and `pow` (binary powering on `mul`:
`toNat_pow`), fenced in `IxCCTests.Fences.IxMPMpn`. Harness interface, operand generator and checksum
as in `ixmp-add`.

`entry op na nb shape reps`; with `e = b mod 8` (the low limb of `b` masked):
0 `a / b`, 1 `a % b` (Lean's convention for `b = 0`), 2 `Nat.gcd a b`, 3 `a ^ e`. -/
namespace IxmpNdivmod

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

/-- The exponent: the low limb of `b` masked to 3 bits. -/
def expOf (b : Array UInt64) : Nat := if h : 0 < b.size then (b[0] &&& 7).toNat else 0

def run (op : Nat) (x y : IxMP.Natural) : Array UInt64 :=
  if op == 0 then (IxMP.Natural.div x y).limbs
  else if op == 1 then (IxMP.Natural.mod x y).limbs
  else if op == 2 then (IxMP.Natural.gcd x y).limbs
  else if op == 3 then (IxMP.Natural.pow x (expOf y.limbs)).limbs
  else #[]

def benchLoop (op : Nat) (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then run op x y else run op x2 y
    benchLoop op x x2 y k (acc + low16 r)

end IxmpNdivmod

/-- The harness entry (module docstring). -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let x := IxMP.Natural.ofLimbs (IxmpNdivmod.mk (kind / 8) na (IxmpNdivmod.stateOf seed 0))
  let y := IxMP.Natural.ofLimbs (IxmpNdivmod.mk (kind % 8) nb (IxmpNdivmod.stateOf seed 2))
  if reps == 0 then IxmpNdivmod.checksum (IxmpNdivmod.run op x y)
  else
    let x2 := IxMP.Natural.ofLimbs (IxmpNdivmod.mk (kind / 8) na (IxmpNdivmod.stateOf seed 1))
    IxmpNdivmod.benchLoop op x x2 y reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-ndivmod OP NA NB SHAPE REPS"; pure 1
