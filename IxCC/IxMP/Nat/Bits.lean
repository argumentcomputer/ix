import IxMP.Nat.Mul
import IxMP.Mpn.Shift
import IxMP.Mpn.Sub

/-!
# Shifts, predecessor and `log2` of naturals (`IxMP.Nat.Bits`)

* `shiftLeft x k` (`x * 2^k`): `k / 64` zero limbs, then `IxMP.Mpn.lshiftPush` of `x` by `k % 64`.
* `shiftRight x k` (`x / 2^k`): the limbs of `x` from `k / 64` on, then `IxMP.Mpn.rshiftPush` by
  `k % 64`.
* `pred x` (`x - 1`, `0` for `0`): the borrow of `IxMP.Mpn.subNIn` with no subtrahend.
* `log2 x` (`Nat.log2`, `0` for `0`): `64 (n - 1) + 63 - clz` of the top limb, as a natural by
  `ofNat` (the limbs of a `Nat`, each pushed from `UInt64.ofNat`).

The zero limbs of `shiftLeft` are a computed zero (`s - s`), pushed by a loop that takes it as a
parameter (lane S's R5). `pred` passes its own limbs as the (unread) subtrahend (lane M finding 10,
from before R12 was lifted). `log2` and `ofNat` are in their first forms again (R1, R12 lifted at
`5764864ffb`; both measured faster). Proved in `IxMP.Nat.Proof.Bits`, each an equation on `toNat` with
no side condition.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- `dst` with `q` more limbs `z`. -/
def zeroPush (dst : Array UInt64) (z : UInt64) : Nat → Array UInt64
  | 0 => dst
  | q + 1 => zeroPush (dst.push z) z q

/-- **`x * 2^k`**. -/
def shiftLeft (x : Natural) (k : Nat) : Natural :=
  let s := UInt64.ofNat (k % 64)
  let sh := Mpn.lshiftPush x.limbs s
  ofLimbs (appendFrom (zeroPush (Array.emptyWithCapacity (k / 64 + sh.size)) (s - s) (k / 64)) sh 0)

/-- **`x / 2^k`**. -/
def shiftRight (x : Natural) (k : Nat) : Natural :=
  let d := appendFrom (Array.emptyWithCapacity (x.limbs.size - k / 64)) x.limbs (k / 64)
  ofLimbs (Mpn.rshiftPush d (UInt64.ofNat (k % 64)))

/-- **`x - 1`** (`0` for `0`). -/
def pred (x : Natural) : Natural :=
  if h : x.limbs.size = 0 then x
  else ofLimbs (Mpn.subNIn x.limbs 0 x.limbs 0 0 x.limbs.size true (Nat.zero_le _) (by omega)
    (Nat.zero_le _))

/-- Structural helper for `natLimbsPush` driven by `fuel` (`v ≤ fuel` suffices). -/
def natLimbsPushFuel (acc : Array UInt64) (v : Nat) : Nat → Array UInt64
  | 0 => acc
  | fuel + 1 => if v = 0 then acc else natLimbsPushFuel (acc.push (UInt64.ofNat v)) (v >>> 64) fuel

/-- The limbs of `v`, least significant first, pushed onto `acc` (`v >>> 64` is `v / 2^64`; no `Nat`
literal at or above `2^63`, which stops with `natOverflow`). -/
def natLimbsPush (acc : Array UInt64) (v : Nat) : Array UInt64 :=
  natLimbsPushFuel acc v v

/-- **The natural `v`**. -/
def ofNat (v : Nat) : Natural := ofLimbs (natLimbsPush #[] v)

/-- **`Nat.log2 x`** as a `Nat` (`0` for `0`). Narrowing `clz` (`≤ 63`) through `UInt8` keeps
64-bit word values out of `Nat` addition. -/
def log2Nat (x : Natural) : Nat :=
  if h : 0 < x.limbs.size then
    let t := x.limbs[x.limbs.size - 1]
    64 * (x.limbs.size - 1) + (63 - (IxMP.Word.clz t).toUInt8.toNat)
  else 0

/-- **`Nat.log2 x`** (`0` for `0`). -/
def log2 (x : Natural) : Natural :=
  if 0 < x.limbs.size then ofNat (log2Nat x) else x

end IxMP.Natural
