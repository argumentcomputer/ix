import IxMP.Nat

/-! # Rule probe `ixmp-rule-option-nat` (R14, lane S): `ixmp-nat`'s subject plus an `Option IxMP.Natural`

Op 9, never run by the test, passes the operand through an `Option IxMP.Natural` returned by a recursive function
(lane A's `toNatOpt` shape). The rest of this docstring is `ixmp-nat`'s.

# IxMP fixture `ixmp-nat`: the subject program (lane M)

IxMP's explicit natural `IxMP.Natural` (`IxMP.Nat`): addition, truncating subtraction and comparison,
each proved by an equation on `toNat` with no side condition (`IxMP.Natural.toNat_add`, `toNat_sub`,
`cmp_eq`, fenced in `IxCCTests.Fences.IxMPMpn`). The harness interface and the operand generator and
checksum are those of `ixmp-add` (`IxmpAdd.lean`), copied character for character.

`entry op na nb shape reps`; `op`: 0 `a + b`, 1 `a - b` (truncated at zero), 2 `compare a b`, 3
`compare a a'` where `a'` is `a` with bit 0 flipped (equal above limb 0: a full scan), 4 the kernel `IxMP.Mpn.addN` and 5 `IxMP.Mpn.subN` on the low `min(na, nb)` limbs into a fresh destination whose extra top limb takes the carry (borrow), 6 `IxMP.Natural.beq a b`, 7 `blt`, 8 `ble` (the result `#[0]` or `#[1]`). A comparison's
result is the one-limb array `#[code]` (0 lt, 1 eq, 2 gt). Operands are made `Natural` once
(`ofLimbs`); `reps > 0` alternates `a` with `a2` as in `ixmp-add`. -/
namespace RuleOptionNat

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

/-- The code of an `Ordering` (0 lt, 1 eq, 2 gt). -/
def code (o : Ordering) : UInt64 :=
  match o with
  | .lt => 0
  | .eq => 1
  | .gt => 2

/-- `a` with bit 0 flipped. -/
def flipLow (a : Array UInt64) : Array UInt64 :=
  if h : 0 < a.size then a.set 0 (a[0] ^^^ 1) h else a

def one (v : UInt64) : Array UInt64 := (Array.emptyWithCapacity 1).push v

/-- `n` zero limbs pushed onto `acc`. The zero is computed (`k - k`), not the literal `0`: an array
built only from literal limbs is given a non-word element shape, and through the shared result of
`run` every limb array of the program becomes boxed (each op then stops with `natOverflow`;
lane M notes, finding 7). -/
def zeros : Nat → Array UInt64 → Array UInt64
  | 0, acc => acc
  | k + 1, acc => zeros k (acc.push (k.toUInt64 - k.toUInt64))

/-- The kernels themselves on the low `n = min(na, nb)` limbs: `addN` (or `subN`) into a fresh
destination of `n + 1` limbs, whose top limb receives the carry (borrow). -/
def kernelOp (sub : Bool) (a b : Array UInt64) : Array UInt64 :=
  let n := if a.size ≤ b.size then a.size else b.size
  let d := zeros (n + 1) (Array.emptyWithCapacity (n + 1))
  if h : n < d.size ∧ n ≤ a.size ∧ n ≤ b.size then
    if sub then IxMP.Mpn.subN d 0 a 0 b 0 n false (by omega) (by omega) (by omega)
    else IxMP.Mpn.addN d 0 a 0 b 0 n false (by omega) (by omega) (by omega)
  else #[]

/-- The operations that only read their operands: the comparisons, and the kernels into a fresh
destination. They have their own bench loop (`benchLoopRead`): a loop that also calls `add` or `sub`,
which consume their operands, copies the operand it keeps on every repetition
(`rt_rc_arr_ensure_uniq_u64`), and would charge the reading operations that `O(n)` copy (lane S,
2026-12-05: `cmp` measured linear in `n` before this split). -/
def runRead (op : Nat) (x y xf : IxMP.Natural) : Array UInt64 :=
  if op == 2 then one (code (IxMP.Natural.cmp x y))
  else if op == 3 then one (code (IxMP.Natural.cmp x xf))
  else if op == 4 then kernelOp false x.limbs y.limbs
  else if op == 5 then kernelOp true x.limbs y.limbs
  else if op == 6 then one (bit (IxMP.Natural.beq x y))
  else if op == 7 then one (bit (IxMP.Natural.blt x y))
  else if op == 8 then one (bit (IxMP.Natural.ble x y))
  else #[]

/-- Rule probe R14 (lane S): `some x` after `k` additions of `x` to itself, `none` for zero. Recursive, so the
`Option IxMP.Natural` it returns reaches the compiled program (lane A's `toNatOpt` shape). -/
def natOptAfter : Nat → IxMP.Natural → Option IxMP.Natural
  | 0, x => if x.limbs.size = 0 then none else some x
  | k + 1, x => natOptAfter k (IxMP.Natural.add x x)

/-- Op 9 (never run by the test): the operand through an `Option IxMP.Natural`, taken back out by a `match`. -/
def optionNatOp (x : IxMP.Natural) : Array UInt64 :=
  match natOptAfter (x.limbs.size % 3) x with
  | some y => y.limbs
  | none => #[]

def run (op : Nat) (x y xf : IxMP.Natural) : Array UInt64 :=
  if op == 0 then (IxMP.Natural.add x y).limbs
  else if op == 1 then (IxMP.Natural.sub x y).limbs
  else if op == 9 then optionNatOp x
  else runRead op x y xf

def benchLoop (op : Nat) (x x2 y xf x2f : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then run op x y xf else run op x2 y x2f
    benchLoop op x x2 y xf x2f k (acc + low16 r)

def benchLoopRead (op : Nat) (x x2 y xf x2f : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then runRead op x y xf else runRead op x2 y x2f
    benchLoopRead op x x2 y xf x2f k (acc + low16 r)

end RuleOptionNat

/-- The harness entry (module docstring). -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let a := RuleOptionNat.mk (kind / 8) na (RuleOptionNat.stateOf seed 0)
  let b := RuleOptionNat.mk (kind % 8) nb (RuleOptionNat.stateOf seed 2)
  let x := IxMP.Natural.ofLimbs a
  let y := IxMP.Natural.ofLimbs b
  let xf := IxMP.Natural.ofLimbs (RuleOptionNat.flipLow a)
  if reps == 0 then RuleOptionNat.checksum (RuleOptionNat.run op x y xf)
  else
    let a2 := RuleOptionNat.mk (kind / 8) na (RuleOptionNat.stateOf seed 1)
    let x2 := IxMP.Natural.ofLimbs a2
    let x2f := IxMP.Natural.ofLimbs (RuleOptionNat.flipLow a2)
    if op ≤ 1 then RuleOptionNat.benchLoop op x x2 y xf x2f reps 0
    else RuleOptionNat.benchLoopRead op x x2 y xf x2f reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-nat OP NA NB SHAPE REPS"; pure 1
