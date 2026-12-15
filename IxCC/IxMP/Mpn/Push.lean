import IxMP.Word

/-!
# Out-of-place addition and subtraction (`IxMP.Mpn.Push`)

Kernels that only read their operands and build the result in a fresh array by `push`, for the
`IxMP.Natural` operations whose operands the caller keeps (lane S's R8: a call that consumes an array
its caller keeps copies it on every call). Values in `IxMP.Mpn.Proof.Push`.

* `addPush a b` (`b.size ≤ a.size`): the `a.size + 1` limbs of `a + b` (the last one the carry).
* `subPush a b` (`b.size ≤ a.size`): the `a.size` limbs of `a - b` modulo `(2^64)^a.size` (the borrow
  out is dropped; it is `0` when `b ≤ a`).

**Code shape.** Loops of at most six parameters (lane M finding 9); the result starts as
`Array.emptyWithCapacity` of its final size, so no `push` reallocates; carries and borrows through
`IxMP.Word.addCarryLo/Out`, `subBorrowLo/Out`; each loaded limb is read by the next binding or followed
by another load (finding 8, lane S's R1). The bounds tests on the operands are run-time tests (the
loops have no proof parameter); they always pass under the specifications' hypotheses.
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- Push `a[i ..] + c` (carry `c` of 0 or 1) onto `dst`, then the carry out. -/
def carryPushLoop (dst a : Array UInt64) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < a.size then
    let x := a[i]
    let r := IxMP.Word.addCarryLo x 0 c
    let c' := IxMP.Word.addCarryOut x 0 c
    carryPushLoop (dst.push r) a (i + 1) c'
  else dst.push c
termination_by a.size - i

/-- Push `a[i ..] + b[i ..] + c` onto `dst`, then the carry out, for `b.size ≤ a.size`. -/
def addPushLoop (dst a b : Array UInt64) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < b.size then
    if ha : i < a.size then
      let x := a[i]
      let y := b[i]
      let r := IxMP.Word.addCarryLo x y c
      let c' := IxMP.Word.addCarryOut x y c
      addPushLoop (dst.push r) a b (i + 1) c'
    else dst
  else carryPushLoop dst a i c
termination_by b.size - i

/-- Proof-indexed fast loop of `carryPushLoop` for `m ≤ a.size`:
hoists invariant loop bound `m`, eliminating per-limb `[a+8]` header reloads. -/
def carryPushFast (dst a : Array UInt64) (m : Nat) (ha : m ≤ a.size) (i : Nat) (c : UInt64) :
    Array UInt64 :=
  if hi : i < m then
    let x := a[i]'(by omega)
    let r := IxMP.Word.addCarryLo x 0 c
    let c' := IxMP.Word.addCarryOut x 0 c
    carryPushFast (dst.push r) a m ha (i + 1) c'
  else dst.push c
termination_by m - i

/-- Proof-indexed fast loop of `addPushLoop` for `n ≤ m`, `m ≤ a.size`, `n ≤ b.size`:
single invariant loop bound `n`, eliminating per-limb `[b+8]`/`[a+8]` reloads and nested
`i < a.size` exit branch. -/
def addPushFast (dst a b : Array UInt64) (n m : Nat) (hnm : n ≤ m) (ha : m ≤ a.size)
    (hb : n ≤ b.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < n then
    let x := a[i]'(by omega)
    let y := b[i]'(by omega)
    let r := IxMP.Word.addCarryLo x y c
    let c' := IxMP.Word.addCarryOut x y c
    addPushFast (dst.push r) a b n m hnm ha hb (i + 1) c'
  else carryPushFast dst a m ha i c
termination_by n - i

/-- **`addPush a b`**: the limbs of `a + b` in a fresh array of `a.size + 1` limbs, for
`b.size ≤ a.size`. -/
def addPush (a b : Array UInt64) : Array UInt64 :=
  if h : b.size ≤ a.size then
    addPushFast (Array.emptyWithCapacity (a.size + 1)) a b b.size a.size h (Nat.le_refl _)
      (Nat.le_refl _) 0 0
  else addPushLoop (Array.emptyWithCapacity (a.size + 1)) a b 0 0

/-- Push `a[i ..] - c` (borrow `c` of 0 or 1) onto `dst`, modulo `(2^64)^(a.size - i)`. -/
def borrowPushLoop (dst a : Array UInt64) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < a.size then
    let x := a[i]
    let r := IxMP.Word.subBorrowLo x 0 c
    let c' := IxMP.Word.subBorrowOut x 0 c
    borrowPushLoop (dst.push r) a (i + 1) c'
  else dst
termination_by a.size - i

/-- Push `a[i ..] - b[i ..] - c` onto `dst`, modulo `(2^64)^(a.size - i)`, for `b.size ≤ a.size`. -/
def subPushLoop (dst a b : Array UInt64) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < b.size then
    if ha : i < a.size then
      let x := a[i]
      let y := b[i]
      let r := IxMP.Word.subBorrowLo x y c
      let c' := IxMP.Word.subBorrowOut x y c
      subPushLoop (dst.push r) a b (i + 1) c'
    else dst
  else borrowPushLoop dst a i c
termination_by b.size - i

/-- Proof-indexed fast loop of `borrowPushLoop` for `m ≤ a.size`:
hoists invariant loop bound `m`, eliminating per-limb `[a+8]` header reloads. -/
def borrowPushFast (dst a : Array UInt64) (m : Nat) (ha : m ≤ a.size) (i : Nat) (c : UInt64) :
    Array UInt64 :=
  if hi : i < m then
    let x := a[i]'(by omega)
    let r := IxMP.Word.subBorrowLo x 0 c
    let c' := IxMP.Word.subBorrowOut x 0 c
    borrowPushFast (dst.push r) a m ha (i + 1) c'
  else dst
termination_by m - i

/-- Proof-indexed fast loop of `subPushLoop` for `n ≤ m`, `m ≤ a.size`, `n ≤ b.size`:
single invariant loop bound `n`, eliminating per-limb `[b+8]`/`[a+8]` reloads and nested
`i < a.size` exit branch. -/
def subPushFast (dst a b : Array UInt64) (n m : Nat) (hnm : n ≤ m) (ha : m ≤ a.size)
    (hb : n ≤ b.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < n then
    let x := a[i]'(by omega)
    let y := b[i]'(by omega)
    let r := IxMP.Word.subBorrowLo x y c
    let c' := IxMP.Word.subBorrowOut x y c
    subPushFast (dst.push r) a b n m hnm ha hb (i + 1) c'
  else borrowPushFast dst a m ha i c
termination_by n - i

/-- **`subPush a b`**: the limbs of `a - b` modulo `(2^64)^a.size` in a fresh array of `a.size` limbs,
for `b.size ≤ a.size`. -/
def subPush (a b : Array UInt64) : Array UInt64 :=
  if h : b.size ≤ a.size then
    subPushFast (Array.emptyWithCapacity a.size) a b b.size a.size h (Nat.le_refl _)
      (Nat.le_refl _) 0 0
  else subPushLoop (Array.emptyWithCapacity a.size) a b 0 0

end IxMP.Mpn
