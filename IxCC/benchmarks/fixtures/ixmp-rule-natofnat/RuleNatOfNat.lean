import IxMP.Nat

/-! # Rule probe `ixmp-rule-natofnat` (lane W; lane M's finding 10)

R5 and R1, lane M's finding 10: its first `IxMP.Natural.ofNat` (limbs pushed straight from
`UInt64.ofNat` of a `Nat` onto `#[]`) and `log2` (the top limb loaded before `64 * (n - 1)` is
computed, then that `ofNat`), copied as they were before lane M's fix `a1b92f824d`, as operations 9
(`ofNat` of the operand's limb count times 1000003) and 10 (`log2`), which the test runs against the
`Nat` twin (`Nat.log2`). Otherwise as `ixmp-nat`:


IxMP's explicit natural `IxMP.Natural` (`IxMP.Nat`): addition, truncating subtraction and comparison,
each proved by an equation on `toNat` with no side condition (`IxMP.Natural.toNat_add`, `toNat_sub`,
`cmp_eq`, fenced in `IxCCTests.Fences.IxMPMpn`). The harness interface and the operand generator and
checksum are those of `ixmp-add` (`IxmpAdd.lean`), copied character for character.

`entry op na nb shape reps`; `op`: 0 `a + b`, 1 `a - b` (truncated at zero), 2 `compare a b`, 3
`compare a a'` where `a'` is `a` with bit 0 flipped (equal above limb 0: a full scan), 4 the kernel `IxMP.Mpn.addN` and 5 `IxMP.Mpn.subN` on the low `min(na, nb)` limbs into a fresh destination whose extra top limb takes the carry (borrow), 6 `IxMP.Natural.beq a b`, 7 `blt`, 8 `ble` (the result `#[0]` or `#[1]`). A comparison's
result is the one-limb array `#[code]` (0 lt, 1 eq, 2 gt). Operands are made `Natural` once
(`ofLimbs`); `reps > 0` alternates `a` with `a2` as in `ixmp-add`. -/
namespace RuleNatOfNat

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

/-- Lane M's `natLimbsPush` before `a1b92f824d`: each limb pushed straight from `UInt64.ofNat`. -/
def natLimbsPushOld (acc : Array UInt64) (v : Nat) : Array UInt64 :=
  if _h : v = 0 then acc else natLimbsPushOld (acc.push (UInt64.ofNat v)) (v >>> 64)
termination_by v
decreasing_by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

/-- Lane M's `IxMP.Natural.ofNat` before `a1b92f824d`. -/
def ofNatOld (v : Nat) : IxMP.Natural := IxMP.Natural.ofLimbs (natLimbsPushOld #[] v)

/-- Lane M's `IxMP.Natural.log2` before `a1b92f824d`: the top limb loaded before `64 * (n - 1)`, then
`ofNatOld`. -/
def log2Old (x : IxMP.Natural) : IxMP.Natural :=
  if h : 0 < x.limbs.size then
    let t := x.limbs[x.limbs.size - 1]
    ofNatOld (64 * (x.limbs.size - 1) + (63 - (IxMP.Word.clz t).toNat))
  else IxMP.Natural.zero

def run (op : Nat) (x y xf : IxMP.Natural) : Array UInt64 :=
  if op == 0 then (IxMP.Natural.add x y).limbs
  else if op == 1 then (IxMP.Natural.sub x y).limbs
  else if op == 9 then (ofNatOld (x.limbs.size * 1000003)).limbs
  else if op == 10 then (log2Old x).limbs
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

end RuleNatOfNat

/-- The harness entry (module docstring). -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let a := RuleNatOfNat.mk (kind / 8) na (RuleNatOfNat.stateOf seed 0)
  let b := RuleNatOfNat.mk (kind % 8) nb (RuleNatOfNat.stateOf seed 2)
  let x := IxMP.Natural.ofLimbs a
  let y := IxMP.Natural.ofLimbs b
  let xf := IxMP.Natural.ofLimbs (RuleNatOfNat.flipLow a)
  if reps == 0 then RuleNatOfNat.checksum (RuleNatOfNat.run op x y xf)
  else
    let a2 := RuleNatOfNat.mk (kind / 8) na (RuleNatOfNat.stateOf seed 1)
    let x2 := IxMP.Natural.ofLimbs a2
    let x2f := IxMP.Natural.ofLimbs (RuleNatOfNat.flipLow a2)
    if op ≤ 1 then RuleNatOfNat.benchLoop op x x2 y xf x2f reps 0
    else RuleNatOfNat.benchLoopRead op x x2 y xf x2f reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-nat OP NA NB SHAPE REPS"; pure 1
