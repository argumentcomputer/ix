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
  `ofNat` (the limbs of a `Nat`). The top limb is loaded right before `clz` reads it (lane M finding 8).

The zero limbs of `shiftLeft` are a computed zero (`s - s`), pushed by a loop that takes it as a
parameter (lane S's R5). No array that is never pushed a word (`#[]`, an `Array.emptyWithCapacity` left empty)
flows into a kernel or `ofLimbs`, and no limb is pushed straight from `UInt64.ofNat` of a `Nat`: either
made every limb array of the program boxed (`natOverflow` on limbs at or above `2^63`; lane M finding
10). `pred` passes its own limbs as the (unread) subtrahend; `ofNat` builds each limb from two
32-bit halves with word operations. Proved in `IxMP.Nat.Proof.Bits`, each an equation on `toNat` with no side
condition.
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

/-- The limbs of `v`, least significant first, pushed onto `acc` (`v >>> 32 >>> 32` is `v / 2^64`; no `Nat`
literal at or above `2^63`, which stops with `natOverflow`). -/
def natLimbsPush (acc : Array UInt64) (v : Nat) : Array UInt64 :=
  if _h : v = 0 then acc
  else
    let w := (UInt64.ofNat (v / 4294967296 % 4294967296) <<< 32) + UInt64.ofNat (v % 4294967296)
    natLimbsPush (acc.push w) (v >>> 32 >>> 32)
termination_by v
decreasing_by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

/-- **The natural `v`**. -/
def ofNat (v : Nat) : Natural := ofLimbs (natLimbsPush (Array.emptyWithCapacity (v % 2 + 1)) v)

/-- **`Nat.log2 x`** (`0` for `0`). -/
def log2 (x : Natural) : Natural :=
  if h : 0 < x.limbs.size then
    let base := 64 * (x.limbs.size - 1)
    let t := x.limbs[x.limbs.size - 1]
    let c := IxMP.Word.clz t
    ofNat (base + (63 - c.toNat))
  else x

end IxMP.Natural
