import IxMP.Word

/-!
# Shifts by fewer than 64 bits (`IxMP.Mpn.Shift`)

Out-of-place kernels (the operand is only read; the result is pushed into a fresh array) for a shift
count `s < 64`. Values in `IxMP.Mpn.Proof.Shift`.

* `lshiftPush a s`: the `a.size + 1` limbs of `a * 2^s`.
* `rshiftPush a s`: the `a.size` limbs of `a / 2^s`.

The bits crossing a limb boundary are `(x >>> 1) >>> (63 - s)` (`x / 2^(64 - s)`, and `0` for `s = 0`)
and `(y <<< 1) <<< (63 - s)` (`y * 2^(64 - s)` modulo `2^64`, and `0` for `s = 0`), so no shift count
reaches 64 (Lean's `UInt64` shifts take the count modulo 64). They occupy bits disjoint from the other
part, so the two parts are added (`add` or `lea`, no carry). Loops of five parameters; each loaded
limb is read by the next binding (lane M finding 8: `rshiftLoop` computes the bits of `y` first), and
the empty case returns its operand rather than a closed `#[]` (finding 10).
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- Push `a[i ..] * 2^s + c` (with `c < 2^s`) onto `dst`, then the bits shifted out of the top. -/
def lshiftLoop (dst a : Array UInt64) (s : UInt64) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < a.size then
    let x := a[i]
    let r := (x <<< s) + c
    let c' := (x >>> 1) >>> (63 - s)
    lshiftLoop (dst.push r) a s (i + 1) c'
  else dst.push c
termination_by a.size - i

/-- Proof-indexed fast loop of `lshiftPush` for `n ≤ a.size`:
hoists invariant loop bound `n`, eliminating per-limb `[a+8]` header reloads. -/
def lshiftFast (dst a : Array UInt64) (n : Nat) (s : UInt64) (ha : n ≤ a.size) (i : Nat)
    (c : UInt64) : Array UInt64 :=
  if hi : i < n then
    let x := a[i]'(by omega)
    let r := (x <<< s) + c
    let c' := (x >>> 1) >>> (63 - s)
    lshiftFast (dst.push r) a n s ha (i + 1) c'
  else dst.push c
termination_by n - i

/-- **`lshiftPush a s`**: the `a.size + 1` limbs of `a * 2^s`, for `s < 64`. -/
def lshiftPush (a : Array UInt64) (s : UInt64) : Array UInt64 :=
  if s = 0 then a.push s
  else lshiftFast (Array.emptyWithCapacity (a.size + 1)) a a.size s (Nat.le_refl _) 0 0

/-- Push the limbs `i ..` of `a / 2^s` onto `dst` up to index `last`, where `x = a[i]`. -/
def rshiftLoopN (dst a : Array UInt64) (last : Nat) (s : UInt64) (i : Nat) (x : UInt64) :
    Array UInt64 :=
  if _hi : i < last then
    if h1 : i + 1 < a.size then
      let y := a[i + 1]
      let yh := (y <<< 1) <<< (63 - s)
      let r := (x >>> s) + yh
      rshiftLoopN (dst.push r) a last s (i + 1) y
    else dst.push (x >>> s)
  else dst.push (x >>> s)
termination_by last - i

/-- Push the limbs `i ..` of `a / 2^s` onto `dst`, where `x = a[i]`. -/
def rshiftLoop (dst a : Array UInt64) (s : UInt64) (i : Nat) (x : UInt64) : Array UInt64 :=
  rshiftLoopN dst a (a.size - 1) s i x

/-- Proof-indexed fast loop of `rshiftPush` for `last < a.size` (`i < last`). -/
def rshiftFastN (dst a : Array UInt64) (last : Nat) (s : UInt64) (ha : last < a.size) (i : Nat)
    (x : UInt64) : Array UInt64 :=
  if hi : i < last then
    let y := a[i + 1]'(by omega)
    let yh := (y <<< 1) <<< (63 - s)
    let r := (x >>> s) + yh
    rshiftFastN (dst.push r) a last s ha (i + 1) y
  else dst.push (x >>> s)
termination_by last - i

/-- Proof-indexed fast loop of `rshiftPush` for `n ≤ a.size`. -/
def rshiftFast (dst a : Array UInt64) (n : Nat) (s : UInt64) (ha : n ≤ a.size) (i : Nat)
    (x : UInt64) : Array UInt64 :=
  if hn : 0 < n then rshiftFastN dst a (n - 1) s (by omega) i x
  else dst.push (x >>> s)

/-- **`rshiftPush a s`**: the `a.size` limbs of `a / 2^s`, for `s < 64`. -/
def rshiftPush (a : Array UInt64) (s : UInt64) : Array UInt64 :=
  if s = 0 then a
  else if h : 0 < a.size then
    rshiftFast (Array.emptyWithCapacity a.size) a a.size s (Nat.le_refl _) 0 a[0]
  else a

end IxMP.Mpn
