import IxMP.Nat

/-! # IxMP fixture `ixmp-ndiv`: the subject program (lane M)

IxMP's division by a limb, decimal printing, and the borrowed and in-place additions and
subtractions: `IxMP.Mpn.divRem1N` (`divRem1N_spec`), `IxMP.Natural.toDecimalChars`
(`toDecimalChars_eq`: `Nat.toDigits 10`; `toDecimal` is `String.ofList` of it, `toDecimal_eq_repr`),
`IxMP.Natural.add`, `addIn`, `sub`, `subIn` (`toNat_add`, `toNat_addIn`, `toNat_sub`, `toNat_subIn`),
all fenced in `IxCCTests.Fences.IxMPMpn`. Harness interface, operand generator and checksum as in
`ixmp-add`.

`entry op na nb shape reps`; `op`: 0 `divRem1N` of `a` by `d = b[0] ||| 2^63` (`2^63` when `b` is
zero) into `a` with one limb pushed: the `na` quotient limbs, then the remainder; 1 the decimal digits
of `a` (observed as a 63-bit hash of the character codes, and per repetition as the number of
digits plus the code of the last one); 2 `a + b`, 3 `addIn a b`, 4 `a - b` (truncating), 5
`subIn a b`, 6 `a + b` by `addLimbsPush`, 7 `a - b` by `subLimbsPush` (lane S: the borrowed forms,
`natOfLimbs_addLimbsPush`, `natOfLimbs_subLimbsPush`, which `Natural.add`/`sub` no longer use since
`024520ee4f`). Ops 2–7 keep their operands across repetitions (lane S's R8: `addIn` and `subIn`, and
since `024520ee4f` `add` and `sub` (copy-on-share), consume one, so each repetition copies it; ops 6
and 7 only read them and have their own loop). -/
namespace IxmpNdiv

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

def charHashLoop : List Char → UInt64 → UInt64
  | [], h => h
  | c :: cs, h => charHashLoop cs ((h ^^^ c.val.toUInt64) * 1099511628211)

/-- A 63-bit hash of a list of characters, its length included. -/
def charHash (cs : List Char) : Nat :=
  (charHashLoop cs (1469598103934665603 ^^^ cs.length.toUInt64) >>> 1).toNat

/-- The number of characters plus the code of the last one. -/
def charLow (cs : List Char) : Nat := cs.length + (cs.getLastD '0').toNat

/-- `divRem1N` of `a` by `d = b[0] ||| 2^63` into `a` with one limb pushed. The loaded limb is read by
the next binding (a limb passed through a join into `|||` is guarded: lane M finding 8). -/
def divOp (a b : Array UInt64) : Array UInt64 :=
  if h : 0 < b.size then
    let d := b[0] ||| top
    IxMP.Mpn.divRem1N (a.push d) a.size d
  else IxMP.Mpn.divRem1N (a.push top) a.size top

/-- The operations that only read their operands: `add`, `sub` (and `toDecimal`, in the loop below). -/
def runRead (op : Nat) (x y : IxMP.Natural) : Array UInt64 :=
  if op == 2 then (IxMP.Natural.add x y).limbs
  else if op == 4 then (IxMP.Natural.sub x y).limbs
  else #[]

/-- The operations that consume an operand: `divRem1N` (into `a` with a limb pushed), `addIn`,
`subIn`. A loop that keeps the operand copies it on every repetition (rule R8), which is what `addIn`
against `add` measures. -/
def runConsume (op : Nat) (x y : IxMP.Natural) : Array UInt64 :=
  if op == 0 then divOp x.limbs y.limbs
  else if op == 3 then (IxMP.Natural.addIn x y).limbs
  else if op == 5 then (IxMP.Natural.subIn x y).limbs
  else #[]

/-- The borrowed forms (lane S): `addLimbsPush` and `subLimbsPush` only read their operands, so they
are timed in their own loop (`Natural.add`/`sub` are copy-on-share since `024520ee4f`). -/
def runPush (op : Nat) (x y : IxMP.Natural) : Array UInt64 :=
  if op == 6 then (IxMP.Natural.ofLimbs (IxMP.Natural.addLimbsPush x.limbs y.limbs)).limbs
  else if op == 7 then (IxMP.Natural.ofLimbs (IxMP.Natural.subLimbsPush x.limbs y.limbs)).limbs
  else #[]

def run (op : Nat) (x y : IxMP.Natural) : Array UInt64 :=
  if op == 6 || op == 7 then runPush op x y
  else if op == 2 || op == 4 then runRead op x y else runConsume op x y

def benchPush (op : Nat) (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    benchPush op x x2 y k (acc + low16 (if k % 2 == 0 then runPush op x y else runPush op x2 y))

/-- The reading operations' loop; kept apart from `runConsume`, which would make the loop copy its
operand on every repetition for these too (rule R8, lane S). -/
def benchRead (op : Nat) (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let v := if op == 1 then charLow (IxMP.Natural.toDecimalChars (if k % 2 == 0 then x else x2))
      else low16 (if k % 2 == 0 then runRead op x y else runRead op x2 y)
    benchRead op x x2 y k (acc + v)

def benchConsume (op : Nat) (x x2 y : IxMP.Natural) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    benchConsume op x x2 y k (acc + low16 (if k % 2 == 0 then runConsume op x y else runConsume op x2 y))

end IxmpNdiv

/-- The harness entry (module docstring). -/
def entry (op na nb shape reps : Nat) : Nat :=
  let seed := shape / 64
  let kind := shape % 64
  let x := IxMP.Natural.ofLimbs (IxmpNdiv.mk (kind / 8) na (IxmpNdiv.stateOf seed 0))
  let y := IxMP.Natural.ofLimbs (IxmpNdiv.mk (kind % 8) nb (IxmpNdiv.stateOf seed 2))
  if reps == 0 then
    if op == 1 then IxmpNdiv.charHash (IxMP.Natural.toDecimalChars x)
    else IxmpNdiv.checksum (IxmpNdiv.run op x y)
  else
    let x2 := IxMP.Natural.ofLimbs (IxmpNdiv.mk (kind / 8) na (IxmpNdiv.stateOf seed 1))
    if op == 0 || op == 3 || op == 5 then IxmpNdiv.benchConsume op x x2 y reps 0
    else if op == 6 || op == 7 then IxmpNdiv.benchPush op x x2 y reps 0
    else IxmpNdiv.benchRead op x x2 y reps 0

def main : List String → IO UInt32
  | [op, na, nb, shape, reps] => do
    IO.println (toString (entry op.toNat! na.toNat! nb.toNat! shape.toNat! reps.toNat!))
    pure 0
  | _ => do IO.eprintln "usage: ixmp-ndiv OP NA NB SHAPE REPS"; pure 1
