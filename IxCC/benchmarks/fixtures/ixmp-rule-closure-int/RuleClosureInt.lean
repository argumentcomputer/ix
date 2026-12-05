import IxMP.Int.Pow
import IxMP.Int.Div
import IxMP.Nat.Div

/-! # Rule probe `ixmp-rule-closure-int` (rule R11, lane S): `ixmp-int`'s subject, the divisions in lane A's
first concrete form

The R11 probe: `ixmp-int`'s program (`IxmpInt.lean`) with the eight divisions in lane A's first concrete form
(`41064aaabe`: each the generic `…With` definition applied to `Natural.div`, `Natural.mod`), under `IxmpIntDiv`.
At `149cdcc614` `ixmp-int` was this program with only `bdiv` first-order, and passed: so `bdiv`, i.e. `bdivWith
Natural.div Natural.mod x m` (the generic definition applied to two function values), is the one that boxes. `bdivWith` is not recursive and is
not inlined into its caller (in the Fir of lane A's closure it is a function of its own, with `edivWith` and
`emodWith` inlined into it; P3 inlines non-recursive callees of at most 128 nodes, `Anf.Inline.Budgets.size`);
P4's default oracle specialises only self-recursive callees (`Anf.Specialize.fixedMask`), so `div` and `mod`
stay function values, and P8 defunctionalises them: closure
cells `clo Natural.div 0`, `clo Natural.mod 0` and a dispatcher of arity 1 whose partial-application cells hold
a `Natural` (a limb array) in a field of shape `fn any any`. That array joins every limb array's flow class,
which then loses the packed kind (at `5a31d9ff9d`, and at `5764864ffb` with lane A's frozen closure: about 91% of
the cases of every op stop with `natOverflow`, no mismatch). The other seven divisions (`ediv` … `fmod`,
`bmod`) are the same generic forms, inlined, and do not box. The twin is `ixmp-int`'s. Expected result while
R11 stands: coverage stops in every op; registered in `ruleProbesOpen`.

The rest of this docstring is `ixmp-int`'s.

IxMP's integers `IxMP.Integer` (sign and magnitude over `IxMP.Natural`): `add`, `sub`, `mul`, `neg`,
`natAbs`, `cmp`, `beq`, `blt`, `ble`, `ofNat`, `negSucc`, `toNatural`, `nonneg`, each proved in
`IxMP.Int.Proof.Ops` against Lean's `Int` and fenced in `IxCCTests.Fences.IxMPInt`. Harness interface,
operand generator and checksum as in `ixmp-add`.

`entry op na nb shape reps`; `op = 32 * s + base`. The magnitudes are `ixmp-add`'s operands `a`, `b`;
their signs are given by `s`: `0` derives them from the shape (`a` negative when `ka + na` is odd, `b`
when `kb + nb` is even, so the test matrix meets every sign pair), `1` to `4` fix them (`++`, `+-`, `-+`,
`--`; for timing). Bases: 0 `add`, 1 `sub`, 2 `mul`, 3 `neg a`, 4 `natAbs a`, 5 `cmp` (0, 1, 2 for
lt, eq, gt), 6 `beq`, 7 `blt`, 8 `ble` (0, 1), 9 `ofNat v`, 10 `negSucc v` (`v` = the low limb of `a`
shifted right by two: a small natural), 11 `toNatural a`, 12 `nonneg a`, 13 `Natural.add` and 14
`Natural.mulFast` of the magnitudes (timing baselines), 15, 16, 17 `addGen`, `subGen`, `mulGen` (the
general paths without the one-limb fast path), 18 `pow a k` (`k` the small natural of `b`, mod 5), 19–24
`ediv`, `emod`, `tdiv`, `tmod`, `fdiv`, `fmod` of `a`, `b`, 25, 26 `bdiv`, `bmod` of `a` by `|b|`.
An integer result prints the hash of its magnitude's limbs with the sign in the low bit.

**The divisions (ops 19–26) at `jcb/ixmp` `5764864ffb`** (lane S, 2026-12-05). On that head the integer
divisions exist only in their generic form (`IxMP.Integer.edivWith div mod`, …, proved for every `div`, `mod`
with `NatDivModOk`, fenced in `IxMPInt`); the concrete first-order `IxMP.Integer.ediv`, … are lane A's
`a38ab02430`, not yet integrated. So `IxmpIntDiv` below holds lane A's first concrete form (`41064aaabe`,
`IxMP/Int/Div.lean`) verbatim, under this namespace: each division is the generic form applied to lane M's
`Natural.div`, `Natural.mod`, covered by `toInt_…With` and `Natural.div_mod_ok`. That form is also the shape of
lane A's closure finding (rule R11 in `notes/slice.md`): at `5a31d9ff9d` it stopped with `natOverflow` on about
91% of the cases of every op. In this probe all eight are in that form; `ixmp-int` writes `bdiv` first-order. -/
namespace IxmpIntDiv

/-- **Euclidean division** `x / y` (Lean's `Int.ediv`). -/
def ediv (x y : IxMP.Integer) : IxMP.Integer :=
  IxMP.Integer.edivWith IxMP.Natural.div IxMP.Natural.mod x y

/-- **Euclidean remainder** `x % y` (Lean's `Int.emod`). -/
def emod (x y : IxMP.Integer) : IxMP.Integer := IxMP.Integer.emodWith IxMP.Natural.mod x y

/-- **Truncating division** (Lean's `Int.tdiv`). -/
def tdiv (x y : IxMP.Integer) : IxMP.Integer := IxMP.Integer.tdivWith IxMP.Natural.div x y

/-- **Truncating remainder** (Lean's `Int.tmod`). -/
def tmod (x y : IxMP.Integer) : IxMP.Integer := IxMP.Integer.tmodWith IxMP.Natural.mod x y

/-- **Floor division** (Lean's `Int.fdiv`). -/
def fdiv (x y : IxMP.Integer) : IxMP.Integer :=
  IxMP.Integer.fdivWith IxMP.Natural.div IxMP.Natural.mod x y

/-- **Floor remainder** (Lean's `Int.fmod`). -/
def fmod (x y : IxMP.Integer) : IxMP.Integer := IxMP.Integer.fmodWith IxMP.Natural.mod x y

/-- **Balanced division** (Lean's `Int.bdiv`, the modulus a natural). -/
def bdiv (x : IxMP.Integer) (m : IxMP.Natural) : IxMP.Integer :=
  IxMP.Integer.bdivWith IxMP.Natural.div IxMP.Natural.mod x m

/-- **Balanced remainder** (Lean's `Int.bmod`). -/
def bmod (x : IxMP.Integer) (m : IxMP.Natural) : IxMP.Integer :=
  IxMP.Integer.bmodWith IxMP.Natural.mod x m

end IxmpIntDiv

namespace IxmpInt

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

/-- The hash of an integer: the magnitude's 63-bit hash with its low bit replaced by the sign. -/
def checksumInt (a : Array UInt64) (neg : Bool) : Nat :=
  let a := trim a.size a
  let h := sumLoop a a.size 0 (1469598103934665603 ^^^ a.size.toUInt64)
  (((h >>> 2) <<< 1) ||| bit neg).toNat

/-- The timing observation of an integer: the low 16 bits of the magnitude, plus `65536` if
negative. -/
def low16Int (a : Array UInt64) (neg : Bool) : Nat :=
  let l := if h : 0 < a.size then (a[0] &&& 65535).toNat else 0
  if neg then l + 65536 else l

/-- An `Integer` from limbs and a sign. -/
def int (a : Array UInt64) (neg : Bool) : IxMP.Integer :=
  IxMP.Integer.mk' neg (IxMP.Natural.ofLimbs a)

def ordNat (o : Ordering) : Nat :=
  match o with
  | .lt => 0
  | .eq => 1
  | .gt => 2

def boolNat (b : Bool) : Nat := if b then 1 else 0

/-- A small natural from `a`: its low limb shifted right by two (below `2^62`). -/
def small (x : IxMP.Integer) : Nat :=
  let a := x.mag.limbs
  if h : 0 < a.size then (a[0] >>> 2).toNat else 0

/-- The observation of an integer result (`obs`: the hash, else the timing observation). -/
def obsI (obs : Bool) (r : IxMP.Integer) : Nat :=
  if obs then checksumInt r.mag.limbs r.isNeg else low16Int r.mag.limbs r.isNeg

/-- The observation of a natural result. -/
def obsN (obs : Bool) (r : IxMP.Natural) : Nat :=
  if obs then checksumInt r.limbs false else low16Int r.limbs false

/-- The operation `base` on `x`, `y`. -/
def run (obs : Bool) (base : Nat) (x y : IxMP.Integer) : Nat :=
  if base == 0 then obsI obs (IxMP.Integer.add x y)
  else if base == 1 then obsI obs (IxMP.Integer.sub x y)
  else if base == 2 then obsI obs (IxMP.Integer.mul x y)
  else if base == 3 then obsI obs (IxMP.Integer.neg x)
  else if base == 4 then obsN obs (IxMP.Integer.natAbs x)
  else if base == 5 then ordNat (IxMP.Integer.cmp x y)
  else if base == 6 then boolNat (IxMP.Integer.beq x y)
  else if base == 7 then boolNat (IxMP.Integer.blt x y)
  else if base == 8 then boolNat (IxMP.Integer.ble x y)
  else if base == 9 then obsI obs (IxMP.Integer.ofNat (small x))
  else if base == 10 then obsI obs (IxMP.Integer.negSucc (small x))
  else if base == 11 then obsN obs (IxMP.Integer.toNatural x)
  else if base == 12 then boolNat (IxMP.Integer.nonneg x)
  else if base == 13 then obsN obs (IxMP.Natural.add x.mag y.mag)
  else if base == 15 then obsI obs (IxMP.Integer.addGen x y)
  else if base == 16 then obsI obs (IxMP.Integer.subGen x y)
  else if base == 17 then obsI obs (IxMP.Integer.mulGen x y)
  else if base == 18 then obsI obs (IxMP.Integer.pow x (small y % 5))
  else if base == 19 then obsI obs (IxmpIntDiv.ediv x y)
  else if base == 20 then obsI obs (IxmpIntDiv.emod x y)
  else if base == 21 then obsI obs (IxmpIntDiv.tdiv x y)
  else if base == 22 then obsI obs (IxmpIntDiv.tmod x y)
  else if base == 23 then obsI obs (IxmpIntDiv.fdiv x y)
  else if base == 24 then obsI obs (IxmpIntDiv.fmod x y)
  else if base == 25 then obsI obs (IxmpIntDiv.bdiv x y.mag)
  else if base == 26 then obsI obs (IxmpIntDiv.bmod x y.mag)
  else obsN obs (IxMP.Natural.mulFast x.mag y.mag)

def benchLoop (base : Nat) (x x2 y : IxMP.Integer) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let r := if k % 2 == 0 then run false base x y else run false base x2 y
    benchLoop base x x2 y k (acc + r)

/-- The signs of `a` and `b` for sign code `s` (`0`: from the shape). -/
def signA (s ka na : Nat) : Bool := if s == 0 then (ka + na) % 2 == 1 else s == 3 || s == 4
def signB (s kb nb : Nat) : Bool := if s == 0 then (kb + nb) % 2 == 0 else s == 2 || s == 4

end IxmpInt

/-- The harness entry (module docstring). -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let s := op / 32
  let base := op % 32
  let sa := IxmpInt.signA s (kind / 8) na
  let sb := IxmpInt.signB s (kind % 8) nb
  let x := IxmpInt.int (IxmpInt.mk (kind / 8) na (IxmpInt.stateOf seed 0)) sa
  let y := IxmpInt.int (IxmpInt.mk (kind % 8) nb (IxmpInt.stateOf seed 2)) sb
  if reps == 0 then IxmpInt.run true base x y
  else
    let x2 := IxmpInt.int (IxmpInt.mk (kind / 8) na (IxmpInt.stateOf seed 1)) sa
    IxmpInt.benchLoop base x x2 y reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-int OP NA NB SHAPE REPS"; pure 1
