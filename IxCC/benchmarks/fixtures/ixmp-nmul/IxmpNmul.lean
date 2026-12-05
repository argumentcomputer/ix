import IxMP.Nat

/-! # IxMP fixture `ixmp-nmul`: the subject program (lane M)

IxMP's multiplication: `IxMP.Natural.mul` (schoolbook, `toNat_mul`) and the kernels `IxMP.Mpn.mul1`,
`addMul1`, `subMul1` (`mul1_spec`, `addMul1_spec`, `subMul1_spec`), all fenced in
`IxCCTests.Fences.IxMPMpn`. Harness interface, operand generator and checksum as in `ixmp-add`.

`entry op na nb shape reps`; `op`: 0 `a * b`; with `m = b[0]` (or no operation when `b` is zero):
1 `mul1` (`a * m`), 2 `addMul1` (`a + a * m`), 3 `subMul1` (the window `a - a * m` modulo
`2^(64 na)` with the borrow limb on top, i.e. `a + 2 β 2^(64 na) - a * m`). The kernels' destination
is `a` with `m` pushed (`na + 1` limbs, every one overwritten or read as the window). -/
namespace IxmpNmul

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

/-- The kernels on `a` and `m = b[0]`, into `a` with `m` pushed (rule R5: no literal-only array). -/
def kernelOp (op : Nat) (a b : Array UInt64) : Array UInt64 :=
  if hb : 0 < b.size then
    let m := b[0]
    let d := a.push m
    if h : 0 + a.size < d.size then
      if op == 1 then IxMP.Mpn.mul1 d 0 a 0 a.size m h (by omega)
      else if op == 2 then IxMP.Mpn.addMul1 d 0 a 0 a.size m h (by omega)
      else IxMP.Mpn.subMul1 d 0 a 0 a.size m h (by omega)
    else #[]
  else #[]

def run (op : Nat) (x y : IxMP.Natural) : Array UInt64 :=
  if op == 0 then (IxMP.Natural.mul x y).limbs
  else if op ≤ 3 then kernelOp op x.limbs y.limbs
  else #[]

/-- `Natural.mul` in its own loop: it only reads its operands, while the kernels consume `a` (the
destination is `a` with one limb pushed), and one loop calling both would copy the operand it keeps
on every repetition for `mul` too (lane S's rule R8). -/
def benchMul (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then (IxMP.Natural.mul x y).limbs else (IxMP.Natural.mul x2 y).limbs
    benchMul x x2 y k (acc + low16 r)

def benchLoop (op : Nat) (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then run op x y else run op x2 y
    benchLoop op x x2 y k (acc + low16 r)

end IxmpNmul

/-- The harness entry (module docstring). -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let x := IxMP.Natural.ofLimbs (IxmpNmul.mk (kind / 8) na (IxmpNmul.stateOf seed 0))
  let y := IxMP.Natural.ofLimbs (IxmpNmul.mk (kind % 8) nb (IxmpNmul.stateOf seed 2))
  if reps == 0 then IxmpNmul.checksum (IxmpNmul.run op x y)
  else
    let x2 := IxMP.Natural.ofLimbs (IxmpNmul.mk (kind / 8) na (IxmpNmul.stateOf seed 1))
    if op == 0 then IxmpNmul.benchMul x x2 y reps 0 else IxmpNmul.benchLoop op x x2 y reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-nmul OP NA NB SHAPE REPS"; pure 1
