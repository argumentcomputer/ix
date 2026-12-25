import IxMP.Nat.Basic
import IxMP.Nat.Small
import IxMP.Mpn.Add
import IxMP.Mpn.Push

/-!
# Addition of naturals (`IxMP.Nat.Add`)

* `addLimbsPush a b`: the limbs of `a + b` in a fresh array (`IxMP.Mpn.addPush` over the longer
  operand). The operands are only read, so a caller that keeps them pays no copy (lane S's R8).
* `addLimbsIn a b`: the in-place variant, the shorter operand added into the longer one extended by
  one zero limb (`IxMP.Mpn.addNIn`; the carry stops as soon as it is absorbed). It consumes the longer
  operand: cheaper when the caller gives it up, a full copy when the caller keeps it.

**Live form** (`addLimbs`, used by `Natural.add`): `addLimbsIn`, copy-on-share then in place: 40
instructions and 6.8 cycles per limb against the push form's 52 and 8.1 with kept operands (1,000
limbs, `ee4cc0a3`, `notes/mpn.md`); to be re-measured at each compiler gate (lane L's B1, lane W's
packing fix). Any arrays (canonical or not). `Natural.add x y := ofLimbs (addLimbs x.limbs y.limbs)`;
`Natural.addIn` on `addLimbsIn`. Proved in `IxMP.Nat.Proof.Add`.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- The limbs of `a + b` in a fresh array (the operands only read), for any limb arrays. -/
def addLimbsPush (a b : Array UInt64) : Array UInt64 :=
  if b.size ≤ a.size then Mpn.addPush a b else Mpn.addPush b a

/-- `a + b` into `a` extended by one zero limb, for `b.size ≤ a.size`. -/
def addCore (a b : Array UInt64) (h : b.size ≤ a.size) : Array UInt64 :=
  Mpn.addNIn (a.push 0) 0 b 0 b.size (a.size + 1) false (by omega)
    (by rw [Array.size_push]; omega) (by omega)

/-- **The limbs of `a + b`, in place** in the longer operand, for any limb arrays. -/
def addLimbsIn (a b : Array UInt64) : Array UInt64 :=
  if h : b.size ≤ a.size then addCore a b h else addCore b a (by omega)

/-- Proof-indexed carry propagation pushing `a[i ..< m) + c` onto `dst` with hoisted `ha : m ≤ a.size`. -/
def carryPushFast (dst a : Array UInt64) (m : Nat) (ha : m ≤ a.size) (i : Nat) (c : UInt64) :
    Array UInt64 :=
  if hi : i < m then
    let x := a[i]'(by omega)
    let r := IxMP.Word.addCarryLo x 0 c
    let c' := IxMP.Word.addCarryOut x 0 c
    carryPushFast (dst.push r) a m ha (i + 1) c'
  else dst.push c
termination_by m - i

/-- Proof-indexed single-pass addition pushing `a[i ..< n) + b[i ..< n) + c` onto `dst`, then
propagating the carry through `a[n ..< m)`, with hoisted bounds (`n ≤ m`, `m ≤ a.size`,
`n ≤ b.size`). Reads both operands once without copying a shared operand. -/
def addPushFast (dst a b : Array UInt64) (n m : Nat)
    (hnm : n ≤ m) (ha : m ≤ a.size) (hb : n ≤ b.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < n then
    let x := a[i]'(by omega)
    let y := b[i]'(by omega)
    let r := IxMP.Word.addCarryLo x y c
    let c' := IxMP.Word.addCarryOut x y c
    addPushFast (dst.push r) a b n m hnm ha hb (i + 1) c'
  else carryPushFast dst a m ha i c
termination_by n - i

/-- Single-pass addition of `a` and `b` (`b.size ≤ a.size`) into a fresh array via 4×-unrolled
`Mpn.addPushFast4`. -/
def addCorePush (a b : Array UInt64) (h : b.size ≤ a.size) : Array UInt64 :=
  Mpn.addPushFast4 (Array.emptyWithCapacity (a.size + 1)) a b b.size a.size h (Nat.le_refl _) (Nat.le_refl _) 0 0

/-- **The limbs of `a + b`**, single-pass out-of-place addition over shared operands (no `a.push 0`
pre-copy of a shared operand). -/
def addLimbs (a b : Array UInt64) : Array UInt64 :=
  if h : b.size ≤ a.size then addCorePush a b h else addCorePush b a (by omega)

/-- **Addition** (the operands are only read). -/
def add (x y : Natural) : Natural := ofLimbs (addLimbs x.limbs y.limbs)

/-- **Addition in place**: as `add`, but the longer operand's limbs are updated in place (consumed). -/
def addIn (x y : Natural) : Natural := ofLimbs (addLimbsIn x.limbs y.limbs)

instance : Add Natural := ⟨add⟩

end IxMP.Natural
