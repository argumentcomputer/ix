import IxMP.Word

/-! # Rule probe `ixmp-rule-zeros` (lane W): allocate zeros, then store limbs

R5: `ixmp-mul` with its result array filled by pushing the literal `0` (`zerosLoop`), then written limb by limb
with `set`. Before lane W's packing fix the array was not packed and `mul` stopped with `natOverflow` on full
limbs (probes `PinsMul2`/`PinsMul3`, gate W-a). Otherwise as `ixmp-mul`:


Schoolbook multiplication of little-endian `Array UInt64` limb arrays with full 64-bit limbs on
IxCC's certified route, its 64 × 64 → 128-bit products from lane P's `IxMP.Word.mulWideHi` (the high
word) and `UInt64.mul` (the low word). `IxMP.Word.mulWideHi` is a limb component named by its
statement (`IxCC.Src.Table.statementWordOps`, lane W stage W-a): with `ix compile` proposing
`IxMP.Word.mulWideHi_eqn`, IxCC makes it the word primitive `mulWideHi` and the loop has one `mul`
per limb product; without the pin (an older `ix` or `ixcc`), its body runs (four 32 × 32 products),
with the same result. The two additions of a limb product take their sums and carries from
`IxMP.Word.addCarryLo`/`addCarryOut` (carry in `0`), limb components named by statement in stage W-b:
pinned, each pair is one `.limb addCarry64`, with no compare or branch for the carry.

`entry op na nb shape reps` is the IxMP harness's interface (`IxmpAdd.lean`): operands `a` (`na`
limbs of kind `ka`) and `b` (`nb` limbs of kind `kb`) from `seed`, with `shape = seed * 64 + ka * 8 +
kb`; `reps = 0` returns the checksum of the result's canonical limbs, `reps > 0` the sum of the low
16 bits of `reps` results, alternating `a` with `a2`. `op`: 0 is `a * b`; 1 is `a * b[0]` (one row,
`a` times the least significant limb of `b`, `0` when `b` is zero).

The shapes follow the slice rules (R1 to R5 of the IxMP notes): proof-indexed loads read by the
next binding, no limb array in a constructor field (a row writes its carry into the result array),
no full limb in a tagged position, and the result array starts from zero limbs computed by a word
operation, not pushed as literals (R5). This program is a measurement fixture, not an IxMP
operation: it has no theorem. The `Nat` twin is `IxmpMulNat.lean`. Programs built from it are
accepted by `verify-exe` under `CorrectToday`, relative to the source evaluator. -/
namespace RuleZeros

/-- `2^63` and the all-ones limb, built without a `Nat` literal at or above `2^63`. -/
def top : UInt64 := (1 : UInt64) <<< 63
def ones : UInt64 := (0 : UInt64) - 1

/-! ## The operand generator (identical in `IxmpMulNat.lean`) -/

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

/-! ## The observation (identical in `IxmpMulNat.lean`) -/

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


/-! ## Multiplication -/

/-- `n` zero limbs, each pushed as the literal `0` (the shape rule R5 forbade before the packing fix). -/
def zerosLoop : Nat → Array UInt64 → Array UInt64
  | 0, acc => acc
  | k + 1, acc => zerosLoop k (acc.push 0)

def zeros (n : Nat) : Array UInt64 := zerosLoop n (Array.emptyWithCapacity n)

/-- One row: `r[off + i] += a[i] * m + carry` for `i < a.size`, then `r[off + a.size] := carry`
(zero before the row in a schoolbook product). The high word first, so that value numbering gives
the low word from the same `mul`. -/
def addMulRow (a : Array UInt64) (m : UInt64) (off : Nat) :
    Nat → Nat → UInt64 → Array UInt64 → Array UInt64
  | 0, i, c, r => if h : off + i < r.size then r.set (off + i) c h else r
  | k + 1, i, c, r =>
    if ha : i < a.size then
      if hr : off + i < r.size then
        let x := a[i]
        let hi := IxMP.Word.mulWideHi x m
        let lo := x * m
        let t := r[off + i]
        let s1 := IxMP.Word.addCarryLo lo t 0
        let c1 := IxMP.Word.addCarryOut lo t 0
        let s2 := IxMP.Word.addCarryLo s1 c 0
        let c2 := IxMP.Word.addCarryOut s1 c 0
        let c' := hi + c1 + c2
        addMulRow a m off k (i + 1) c' (r.set (off + i) s2 hr)
      else r
    else if h : off + i < r.size then r.set (off + i) c h else r

/-- The rows of `a * b`, one per limb of `b`. -/
def mulLoop (a b : Array UInt64) : Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, r => r
  | k + 1, j, r =>
    if hb : j < b.size then mulLoop a b k (j + 1) (addMulRow a b[j] j a.size 0 0 r) else r

/-- `a * b`, `a.size + b.size` limbs before trimming. -/
def mul (a b : Array UInt64) : Array UInt64 :=
  mulLoop a b b.size 0 (zeros (a.size + b.size))

/-- `a * b[0]` (one row), or zero when `b` is empty. -/
def mul1 (a b : Array UInt64) : Array UInt64 :=
  if hb : 0 < b.size then addMulRow a b[0] 0 a.size 0 0 (zeros (a.size + 1)) else #[]

/-! ## The driver -/

def run (op : Nat) (a b : Array UInt64) : Array UInt64 :=
  if op == 0 then mul a b else if op == 1 then mul1 a b else #[]

def benchLoop (op : Nat) (a a2 b : Array UInt64) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let x := if k % 2 == 0 then a else a2
    benchLoop op a a2 b k (acc + low16 (run op x b))

end RuleZeros

/-- The harness entry (module docstring). -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let a := RuleZeros.mk (kind / 8) na (RuleZeros.stateOf seed 0)
  let b := RuleZeros.mk (kind % 8) nb (RuleZeros.stateOf seed 2)
  if reps == 0 then RuleZeros.checksum (RuleZeros.run op a b)
  else RuleZeros.benchLoop op a (RuleZeros.mk (kind / 8) na (RuleZeros.stateOf seed 1)) b reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-mul OP NA NB SHAPE REPS"; pure 1
