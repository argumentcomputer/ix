import IxCC.BigNat.Basic
import IxCC.Nat.Rep
import IxMP.Nat.Add
import IxMP.Nat.Sub
import IxMP.Nat.Cmp
import IxMP.Nat.MulFast
import IxMP.Nat.Div
import IxMP.Nat.Gcd
import IxMP.Nat.Pow
import IxMP.Nat.Logic
import IxMP.Nat.Bits
import IxMP.Nat.Decimal

/-! # The library's entries over `Nat` (`IxCC.BigNat.NatEntry`)

Design note: `plans/ONE-PIPELINE.md`, section 4.3 (decision D4).

Each entry is a plain function over `Nat`: it reaches limbs through the two representation
primitives of `IxCC.Nat.Rep` (`toLimbs`, `ofLimbs`) and otherwise only calls the limb-level
algorithm of `IxCC.BigNat`. Nothing here mentions a cell, a tag or a small/big case split: an
entry is the slow path of one `Nat` primitive, called natively when an operand is a limb cell or
a result leaves the tagged range, and its contract is the equation with the `Nat` operation
(`IxCC.BigNat.Proof.NatEntry`: `add a b = a + b`, and so on, without side condition).

An entry applies no `Nat` operation to an operand except through `toLimbs`; the exponent of
`pow` and the count of the shifts are passed to the limb-level algorithm as the naturals they
are, so those algorithms' arithmetic on the count is ordinary `Nat` arithmetic and is exact for
every count.

## Internal quantities

Compiled through the pipeline, the library's functions (every function an entry reaches) take no
slow-path call: each `Nat` primitive inside them has its fast path and, when a value leaves the
tagged range, the resource stop `.heap` (`IxCC.Rt.NatCells.NatSlow.library`), never a call back
into an entry. What keeps that stop to operands that cannot be in memory is enforced as follows.

* Limb arithmetic is word arithmetic: `IxCC.BigNat.LimbOps` is defined over `IxMP.Word`, so no
  limb, carry, product or quotient passes through a `Nat` operation.
* No limb read as a natural feeds growing arithmetic: the native lowering refuses a program in
  which a library function applies `Nat` addition, multiplication, power or left shift to a value
  derived from `UInt64.toNat` (`IxCC.Cfg.Rc.NatCells.libraryWordRefusal`, diagnostic
  `natRep.libraryOverflow`), and one in which a function is reached both from an entry and from
  the program's other roots (`librarySharing`).
* Counts are clamped: `pow` and `shiftRight` decide a count of at least `2^63` on its limbs
  (`countBig`) and answer without the limb algorithm when the result is determined (`pow` of `0`
  or `1`, `shiftRight` of any operand of at most `2^57` limbs). `shiftLeft` of `0` uses no count;
  any other `pow` or `shiftLeft` by such a count has a result that cannot be allocated.

What remains is index and loop arithmetic (indices, lengths, `s / 64`, decimal fuels), whose
values are at most a limb count times `64` plus a constant, below `2^63` for any operand of fewer
than `2^57` limbs (`IxCC.NatRep.size_toLimbs_le_iff`). That bound is a statement about the
library's code, not a proved lemma: it would need a semantics that records each executed `Nat`
primitive. Nothing in `NatLib.Spec` depends on it; it is what makes `.heap` the only outcome of an
overflow inside the library.
-/

set_option autoImplicit false

namespace IxCC.BigNat.NatEntry

open IxCC.NatRep (toLimbs ofLimbs)

/-! ## Counts -/

/-- Whether a count (an exponent or a shift) is at least `2^63`, decided on its limbs: at run
time such a count is a limb cell, so a `Nat` comparison on it would be a slow-path call. -/
def countBig (s : Nat) : Bool :=
  let sl := toLimbs s
  1 < sl.size || (0 : UInt64) < getLimb sl 0 >>> 63

private abbrev toNatural (a : Nat) : IxMP.Natural :=
  IxMP.Natural.ofLimbs (toLimbs a)

/-! ## Arithmetic -/

/-- Slow path of `Nat.add`. -/
def add (a b : Nat) : Nat :=
  ofLimbs (IxMP.Natural.add (toNatural a) (toNatural b)).limbs

/-- Slow path of truncating `Nat.sub`. -/
def sub (a b : Nat) : Nat :=
  ofLimbs (IxMP.Natural.sub (toNatural a) (toNatural b)).limbs

/-- Slow path of `Nat.pred`. -/
def pred (a : Nat) : Nat :=
  ofLimbs (IxMP.Natural.pred (toNatural a)).limbs

/-- Slow path of `Nat.mul`. -/
def mul (a b : Nat) : Nat :=
  ofLimbs (IxMP.Natural.mul (toNatural a) (toNatural b)).limbs

/-- Slow path of `Nat.div` (`a / 0 = 0`). -/
def div (a b : Nat) : Nat :=
  ofLimbs (IxMP.Natural.div (toNatural a) (toNatural b)).limbs

/-- Slow path of `Nat.mod` (`a % 0 = a`). -/
def mod (a b : Nat) : Nat :=
  ofLimbs (IxMP.Natural.mod (toNatural a) (toNatural b)).limbs

/-- Slow path of `Nat.pow`. For an exponent of at least `2^63` (`countBig`) and a base `0` or `1`,
the result is the base. Any other base with such an exponent has a power of at least `2^63`
bits, which cannot be allocated: the library's arithmetic on the exponent stops. -/
def pow (a e : Nat) : Nat :=
  let al := toLimbs a
  if countBig e && al.size ≤ 1 && getLimb al 0 ≤ 1 then a
  else ofLimbs (IxMP.Natural.pow (IxMP.Natural.ofLimbs al) e).limbs

/-- Slow path of `Nat.gcd`. -/
def gcd (a b : Nat) : Nat :=
  ofLimbs (IxMP.Natural.gcd (toNatural a) (toNatural b)).limbs

/-! ## Comparisons -/

/-- Three-way comparison. -/
def cmp (a b : Nat) : Ordering :=
  IxMP.Natural.cmp (toNatural a) (toNatural b)

/-- Slow path of `Nat.beq`. -/
def beq (a b : Nat) : Bool :=
  IxMP.Natural.beq (toNatural a) (toNatural b)

/-- Slow path of `Nat.ble`. -/
def ble (a b : Nat) : Bool :=
  IxMP.Natural.ble (toNatural a) (toNatural b)

/-- Slow path of `Nat.blt`. -/
def blt (a b : Nat) : Bool :=
  IxMP.Natural.blt (toNatural a) (toNatural b)

/-! ## Bitwise operations and shifts -/

/-- Slow path of `Nat.land`. -/
def land (a b : Nat) : Nat :=
  let al := toLimbs a
  let bl := toLimbs b
  if al.size == 0 || bl.size == 0 then 0
  else ofLimbs (IxMP.Natural.land (IxMP.Natural.ofLimbs al) (IxMP.Natural.ofLimbs bl)).limbs

/-- Slow path of `Nat.lor`. Short-circuits zero operands in O(1) so dead `natLor x 0` guards
emitted by `Own.Plain.NatDemand` do not copy a large operand cell. -/
def lor (a b : Nat) : Nat :=
  let al := toLimbs a
  let bl := toLimbs b
  if bl.size == 0 then a
  else if al.size == 0 then b
  else ofLimbs (IxMP.Natural.lor (IxMP.Natural.ofLimbs al) (IxMP.Natural.ofLimbs bl)).limbs

/-- Slow path of `Nat.xor`. -/
def xor (a b : Nat) : Nat :=
  let al := toLimbs a
  let bl := toLimbs b
  if bl.size == 0 then a
  else if al.size == 0 then b
  else ofLimbs (IxMP.Natural.xor (IxMP.Natural.ofLimbs al) (IxMP.Natural.ofLimbs bl)).limbs

/-- Slow path of `Nat.shiftLeft`. Short-circuits a zero operand before inspecting the count so
`0 <<< s` does not touch `s` when `s ≥ 2^63`. -/
def shiftLeft (a s : Nat) : Nat :=
  let al := toLimbs a
  if al.size == 0 then 0
  else ofLimbs (IxMP.Natural.shiftLeft (IxMP.Natural.ofLimbs al) s).limbs

/-- Slow path of `Nat.shiftRight`. A count of at least `2^63` (`countBig`) shifts out every bit
of an operand of at most `2^57` limbs (at most `2^63` bits), so the result is `0` without
the library's arithmetic on the count. -/
def shiftRight (a s : Nat) : Nat :=
  let al := toLimbs a
  if countBig s && al.size ≤ 144115188075855872 then 0
  else ofLimbs (IxMP.Natural.shiftRight (IxMP.Natural.ofLimbs al) s).limbs

/-- Slow path of `Nat.log2` (`log2 0 = 0`). -/
def log2 (a : Nat) : Nat :=
  IxMP.Natural.log2Nat (toNatural a)

/-! ## Decimal conversion -/

/-- The decimal digits of a natural, most significant first (`"0"` for `0`). -/
def toDecimal (a : Nat) : String :=
  IxMP.Natural.toDecimal (toNatural a)

/-- Parse a non-empty string of ASCII decimal digits; `none` on anything else. -/
def ofDecimal (s : String) : Option Nat :=
  (IxMP.Natural.ofDecimal s).map fun n => ofLimbs n.limbs

/-! ## Manifest -/

/-- The Lean constant names of the entries over `Nat`, and of the two representation
primitives they are written over. -/
def entryConstNames : List String :=
  [ "IxCC.BigNat.NatEntry.add"
  , "IxCC.BigNat.NatEntry.sub"
  , "IxCC.BigNat.NatEntry.pred"
  , "IxCC.BigNat.NatEntry.mul"
  , "IxCC.BigNat.NatEntry.div"
  , "IxCC.BigNat.NatEntry.mod"
  , "IxCC.BigNat.NatEntry.pow"
  , "IxCC.BigNat.NatEntry.gcd"
  , "IxCC.BigNat.NatEntry.cmp"
  , "IxCC.BigNat.NatEntry.beq"
  , "IxCC.BigNat.NatEntry.ble"
  , "IxCC.BigNat.NatEntry.blt"
  , "IxCC.BigNat.NatEntry.land"
  , "IxCC.BigNat.NatEntry.lor"
  , "IxCC.BigNat.NatEntry.xor"
  , "IxCC.BigNat.NatEntry.shiftLeft"
  , "IxCC.BigNat.NatEntry.shiftRight"
  , "IxCC.BigNat.NatEntry.log2"
  , "IxCC.BigNat.NatEntry.toDecimal"
  , "IxCC.BigNat.NatEntry.ofDecimal"
  ]

/-- The two representation primitives (`IxCC.Nat.Rep`). -/
def repConstNames : List String :=
  [ "IxCC.NatRep.toLimbs", "IxCC.NatRep.ofLimbs" ]

end IxCC.BigNat.NatEntry
