/-! # Rule probe `ixmp-rule-pairbool` (kept as a harness test by lane W)

R2: a second loop returning `Array UInt64 × Bool`, reached only by an operation the test never runs (lane S's `RulePairBool`). Before lane W's fixes the program compiles and passes `verify-exe` but stops with `natOverflow` on full limbs in `add` (and, for the whole-program rules R2 and R5, in `sub`); the harness's differential test shows it as coverage failures. Otherwise as `ixmp-add`:


Multi-limb addition and truncating subtraction of little-endian `Array UInt64` limb arrays with
full 64-bit limbs, written in Lean's own `UInt64` operations only, in the code shapes that run on
IxCC's certified reference-counted route (`ixcc compile --rc on --opt --embed-cert`). The IxMP
harness (`IxCCTests.IxMP`, executable `tests-ixmp`) compiles it there, runs `ixcc verify-exe` on it,
tests it against the `Nat` twin (`IxmpAddNat.lean`, compiled by Lean, whose arithmetic is Lean's
`Nat`, i.e. GMP) and the GMP twin (`ixmp_add_gmp.c`), and times it against GMP.

`entry op na nb shape reps`, with `shape = seed * 64 + ka * 8 + kb` (an executable's root takes at
most five parameters):

* operand `a` has `na` limbs of limb kind `ka`, operand `b` has `nb` limbs of kind `kb`, both
  generated from `seed` by `limbAt` (the twins carry the same generator);
* `reps = 0` returns `checksum (op a b)`, a 63-bit hash of the result's canonical limbs;
* `reps > 0` applies the operation `reps` times, alternating `a` with a second operand `a2` of the
  same shape, and returns the sum of the low 16 bits of each result's least significant limb.

`op`: 0 is `a + b`, 1 is `a - b` truncated at zero. Limb kinds: 0 random, 1 top bit set, 2 all
ones, 3 below 2^62, 4 sparse (each limb zero or random), 5 the value one in limb 0 (then zeros).
The most significant limb of an operand is never zero.

The shapes follow the rules of the IxMP slice notes (R1 to R4): limbs are loaded proof-indexed
(`a[i]` under `h : i < a.size`, never through a default value), no limb array is stored in a
constructor field (the carry is pushed as the last limb, or passed to the next loop by a tail call),
no limb at or above 2^63 reaches a tagged position, and nothing calls `IxCC.BigNat`'s limb
primitives. A shape that breaks them still compiles and passes `verify-exe`, but stops with
`natOverflow` on large limbs; the harness reports that as a coverage failure. This program is the
harness's reference operation, not an IxMP operation: it has no theorem. -/
namespace RulePairBool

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

/-! ## Addition -/

/-- Propagate carry `c` through `a[i..]`, then push a final carry limb. -/
def carryLoop (a : Array UInt64) : Nat → Nat → UInt64 → Array UInt64 → Array UInt64
  | 0, _, c, acc => if c == 0 then acc else acc.push c
  | k + 1, i, c, acc =>
    if h : i < a.size then
      let x := a[i]
      let r := x + c
      let c' : UInt64 := if r < x then 1 else 0
      carryLoop a k (i + 1) c' (acc.push r)
    else if c == 0 then acc else acc.push c

/-- `a + b` limb by limb on the common prefix (`b.size ≤ a.size`), then `carryLoop`. -/
def addLoop (a b : Array UInt64) : Nat → Nat → UInt64 → Array UInt64 → Array UInt64
  | 0, i, c, acc => carryLoop a (a.size - i) i c acc
  | k + 1, i, c, acc =>
    if h : i < a.size then
      if h' : i < b.size then
        let x := a[i]
        let y := b[i]
        let s := x + y
        let r := s + c
        let c' : UInt64 := (if s < x then 1 else 0) + (if r < s then 1 else 0)
        addLoop a b k (i + 1) c' (acc.push r)
      else carryLoop a (a.size - i) i c acc
    else carryLoop a (a.size - i) i c acc

/-- B3 probe: the add loop returning its accumulator and carry as a pair (`Array UInt64 × UInt64`). -/
def addLoopP (a b : Array UInt64) : Nat → Nat → UInt64 → Array UInt64 → Array UInt64 × UInt64
  | 0, _, c, acc => (acc, c)
  | k + 1, i, c, acc =>
    if h : i < a.size then
      if h' : i < b.size then
        let x := a[i]
        let y := b[i]
        let s := x + y
        let r := s + c
        let c' : UInt64 := (if s < x then 1 else 0) + (if r < s then 1 else 0)
        addLoopP a b k (i + 1) c' (acc.push r)
      else (acc, c)
    else (acc, c)

def addPair (a b : Array UInt64) : Array UInt64 :=
  let (acc, c) := addLoopP a b b.size 0 0 (Array.emptyWithCapacity (a.size + 1))
  carryLoop a (a.size - b.size) b.size c acc

/-- Multi-limb addition, any lengths. -/
def add (a b : Array UInt64) : Array UInt64 :=
  if b.size ≤ a.size then addPair a b else addPair b a

/-! ## Truncating subtraction -/

/-- Propagate borrow `c` through `a[i..]`; `#[]` if a borrow is left. -/
def borrowLoop (a : Array UInt64) : Nat → Nat → UInt64 → Array UInt64 → Array UInt64
  | 0, _, c, acc => if c == 0 then acc else #[]
  | k + 1, i, c, acc =>
    if h : i < a.size then
      let x := a[i]
      let r := x - c
      let c' : UInt64 := if x < c then 1 else 0
      borrowLoop a k (i + 1) c' (acc.push r)
    else if c == 0 then acc else #[]

/-- `a - b` limb by limb on the common prefix (`b.size ≤ a.size`), then `borrowLoop`. -/
def subLoop (a b : Array UInt64) : Nat → Nat → UInt64 → Array UInt64 → Array UInt64
  | 0, i, c, acc => borrowLoop a (a.size - i) i c acc
  | k + 1, i, c, acc =>
    if h : i < a.size then
      if h' : i < b.size then
        let x := a[i]
        let y := b[i]
        let d := x - y
        let r := d - c
        let c' : UInt64 := (if x < y then 1 else 0) + (if d < c then 1 else 0)
        subLoop a b k (i + 1) c' (acc.push r)
      else borrowLoop a (a.size - i) i c acc
    else if c == 0 then acc else #[]

/-- Truncating subtraction on canonical operands (most significant limb nonzero): `a - b`, or
`#[]` (zero) when `a < b`. -/
def sub (a b : Array UInt64) : Array UInt64 :=
  if a.size < b.size then #[]
  else subLoop a b b.size 0 0 (Array.emptyWithCapacity a.size)

/-- B3 probe: a second pair-returning loop whose second component is a `Bool`. -/
def addLoopQ (a b : Array UInt64) : Nat → Nat → Bool → Array UInt64 → Array UInt64 × Bool
  | 0, _, c, acc => (acc, c)
  | k + 1, i, c, acc =>
    if h : i < a.size then
      if h' : i < b.size then
        let x := a[i]
        let y := b[i]
        let s := x + y
        let r := s + (if c then 1 else 0)
        addLoopQ a b k (i + 1) (s < x || r < s) (acc.push r)
      else (acc, c)
    else (acc, c)

def addQ (a b : Array UInt64) : Array UInt64 :=
  let (acc, c) := addLoopQ a b b.size 0 false (Array.emptyWithCapacity (a.size + 1))
  carryLoop a (a.size - b.size) b.size (if c then 1 else 0) acc

/-! ## The driver -/

def run (op : Nat) (a b : Array UInt64) : Array UInt64 :=
  if op == 0 then add a b else if op == 1 then sub a b
  else if op == 2 then addQ a b else #[]

def benchLoop (op : Nat) (a a2 b : Array UInt64) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let x := if k % 2 == 0 then a else a2
    benchLoop op a a2 b k (acc + low16 (run op x b))

end RulePairBool

/-- The harness entry (module docstring). -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let a := RulePairBool.mk (kind / 8) na (RulePairBool.stateOf seed 0)
  let b := RulePairBool.mk (kind % 8) nb (RulePairBool.stateOf seed 2)
  if reps == 0 then RulePairBool.checksum (RulePairBool.run op a b)
  else RulePairBool.benchLoop op a (RulePairBool.mk (kind / 8) na (RulePairBool.stateOf seed 1)) b reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-add OP NA NB SHAPE REPS"; pure 1
