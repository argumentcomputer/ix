import IxMP.Nat.MulFast

/-! # IxMP fixture `ixmp-algs`: the subject program (lane A)

IxMP's subquadratic multiplication `IxMP.Natural.mulFast` (Toom-3 and Karatsuba, `toNat_mulFast`),
`mulFastWith top thr`, `mulFastWith3 top thr t3` (all constants, `toNat_mulFastWith`,
`toNat_mulFastWith3`) and the squarings `sqrFast`, `sqrFastWith top thr` (`toNat_sqrFast`,
`toNat_sqrFastWith`), fenced in `IxCCTests.Fences.IxMPAlgs`; lane M's schoolbook `IxMP.Natural.mul`
(`toNat_mul`) beside them for timing. Harness interface, operand generator and checksum as in
`ixmp-add`.

`entry op na nb shape reps`; ops 5, 6, `2000 + t` and `4000 + t` compute `a * a`, op 8 computes
`a + B^na b`, the others `a * b`: 0, 2, 3, 4 `mulFast` (2–4 only differ in the harness's timing
shapes); 1 `Natural.mul` (schoolbook); `1000 + t` `mulFastWith 0 t` (the work buffer from two limbs,
recursion threshold `t`: the threshold scan; `t = 2, 3, 5` take Karatsuba down to two, three, five
limbs); 5 `sqrFast`; 6 `Natural.mul a a` (schoolbook); `2000 + t` `sqrFastWith 0 t`; `3000 + t`,
`4000 + t` `mulFastWith t K`, `sqrFastWith t S` (the work buffer from `t` limbs with the committed
recursion thresholds: the buffer scan); `5000 + t` `mulFastWith3 0 t t` (Toom-3 and Karatsuba down to
`t` limbs: coverage of every Toom node shape); `7000 + t` `mulFastWith3 0 K t` (the Toom-3 threshold
scan); 7 the schoolbook product in the work buffer (`IxMP.Mpn.mulBaseW`), 8 the work buffer's setup
alone (built from `a`, `b` and popped back): timing only. -/
namespace IxmpAlgs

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

/-! ## The operations (all read their operands only: lane S's R8) -/

/-- The schoolbook product of the work buffer, for timing (`IxMP.Mpn.mulBaseW`; its `n × m` window
product, popped and normalized like `mulFast`'s). -/
def baseBuffer (a b : Array UInt64) : Array UInt64 :=
  if b.size == 0 then #[]
  else
    let n := a.size
    let m := b.size
    IxMP.Natural.popTo (IxMP.Mpn.mulBaseW (IxMP.Natural.workBuffer a b) 0 (n + m) n (2 * n + m) m)
      (n + m)

/-- The work buffer's setup alone, for timing (op 8): the buffer of `a * b` built and popped back to
its first `n + m` limbs, which hold `a ++ b`, i.e. `a + B^n b`. -/
def setupOnly (a b : Array UInt64) : Array UInt64 :=
  IxMP.Natural.popTo (IxMP.Natural.workBuffer a b) (a.size + b.size)

/-- Schoolbook product (`IxMP.Natural.mulLimbs` over the shorter operand), kept beside `mulFast` for
timing now that `IxMP.Natural.mul` dispatches to `mulFast`. -/
def mulSchool (x y : IxMP.Natural) : IxMP.Natural :=
  if y.limbs.size ≤ x.limbs.size then IxMP.Natural.ofLimbs (IxMP.Natural.mulLimbs x.limbs y.limbs)
  else IxMP.Natural.ofLimbs (IxMP.Natural.mulLimbs y.limbs x.limbs)

def run (op : Nat) (x y : IxMP.Natural) : Array UInt64 :=
  if op == 1 then (mulSchool x y).limbs
  else if op == 5 then (IxMP.Natural.sqrFast x).limbs
  else if op == 6 then (mulSchool x x).limbs
  else if op == 7 then (IxMP.Natural.ofLimbs (baseBuffer x.limbs y.limbs)).limbs
  else if op == 8 then (IxMP.Natural.ofLimbs (setupOnly x.limbs y.limbs)).limbs
  else if op < 1000 then (IxMP.Natural.mulFast x y).limbs
  else if op < 2000 then (IxMP.Natural.mulFastWith 0 (op - 1000) x y).limbs
  else if op < 3000 then (IxMP.Natural.sqrFastWith 0 (op - 2000) x).limbs
  else if op < 4000 then
    (IxMP.Natural.mulFastWith (op - 3000) IxMP.Natural.karatsubaThreshold x y).limbs
  else if op < 5000 then
    (IxMP.Natural.sqrFastWith (op - 4000) IxMP.Natural.karatsubaSqrThreshold x).limbs
  else if op < 6000 then (IxMP.Natural.mulFastWith3 0 (op - 5000) (op - 5000) x y).limbs
  else (IxMP.Natural.mulFastWith3 0 IxMP.Natural.karatsubaThreshold (op - 7000) x y).limbs

def benchLoop (op : Nat) (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then run op x y else run op x2 y
    benchLoop op x x2 y k (acc + low16 r)

end IxmpAlgs

/-- The harness entry (module docstring). -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let x := IxMP.Natural.ofLimbs (IxmpAlgs.mk (kind / 8) na (IxmpAlgs.stateOf seed 0))
  let y := IxMP.Natural.ofLimbs (IxmpAlgs.mk (kind % 8) nb (IxmpAlgs.stateOf seed 2))
  if reps == 0 then IxmpAlgs.checksum (IxmpAlgs.run op x y)
  else
    let x2 := IxMP.Natural.ofLimbs (IxmpAlgs.mk (kind / 8) na (IxmpAlgs.stateOf seed 1))
    IxmpAlgs.benchLoop op x x2 y reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-algs OP NA NB SHAPE REPS"; pure 1
