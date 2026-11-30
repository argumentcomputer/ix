/-! EP1 `ep1-goldilocks-pfree`: `ep1-goldilocks` (CertiFRI's Goldilocks
multiplication, `7^n mod p` on full-range words) with one change: `ofUInt64`
decides `x ≥ p` and computes `x - p` without naming the constant `p`, which is
at least `2^63` (on the certified route a `UInt64` comparison is a `Nat`
comparison, and the literal `p` overflows it). It isolates the data's own
`natOverflow`s from the constant's.

`order`, `Goldilocks`, `one`, `mulHigh`, `reduce128` and `mul` are copied from
CertiFRI `9ae7dc7` (`CertiFriP3/Goldilocks.lean`), with the namespace changed
from `CertiFri.P3` to `Ep1GoldilocksPfree`; `sub_order_lt` and `ofUInt64` are
replaced as described. `powLoop`, `fold`, `entry` and `main` are the benchmark
wrapper of `ep1-goldilocks`; see `VARIANT.md`. -/

namespace Ep1GoldilocksPfree

/-- The order `p = 2^64 - 2^32 + 1` of the Goldilocks field. -/
def Goldilocks.order : Nat := 0xFFFFFFFF00000001

/-- An element of the Goldilocks field: its representative below the order, in
a machine word. -/
structure Goldilocks where
  /-- The representative of the element in `[0, p)`. -/
  val : UInt64
  /-- The representative is below the order. -/
  canonical : val < 0xFFFFFFFF00000001

namespace Goldilocks

/-- The order as a machine word. -/
local notation "P64" => (0xFFFFFFFF00000001 : UInt64)

/-- `2^64 - p = 2^32 - 1`, which is `2^64` modulo `p`. It is also the mask of
the low 32 bits of a word. -/
local notation "EPS" => (0xFFFFFFFF : UInt64)

/-- If adding `2^32 - 1` does not wrap, the word is below `p` (EP1 B0
deviation: replaces `sub_order_lt`; see `VARIANT.md`). -/
theorem lt_order_of_le_add {x : UInt64} (h : x ≤ x + EPS) : x < P64 := by
  have hx := x.toNat_lt
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add] at h
  have he : UInt64.toNat EPS = 0xFFFFFFFF := rfl
  have hp : UInt64.toNat P64 = 0xFFFFFFFF00000001 := rfl
  rw [UInt64.lt_iff_toNat_lt, hp]
  rw [he] at h
  omega

/-- If adding `2^32 - 1` wraps, the wrapped sum is `x - p`, which is below `p`
(EP1 B0 deviation; see `VARIANT.md`). -/
theorem add_lt_order_of_not_le {x : UInt64} (h : ¬ x ≤ x + EPS) : x + EPS < P64 := by
  have hx := x.toNat_lt
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add] at h
  have he : UInt64.toNat EPS = 0xFFFFFFFF := rfl
  have hp : UInt64.toNat P64 = 0xFFFFFFFF00000001 := rfl
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, hp, he]
  rw [he] at h
  omega

/-- The element a machine word represents: the word reduced modulo `p`. EP1 B0
deviation from CertiFRI: `x ≥ p` exactly when `x + (2^32 - 1)` wraps, and the
wrapped sum is then `x - p`, so neither the test nor the subtraction names the
constant `p`, which is at least `2^63`. The value is CertiFRI's. -/
@[inline] def ofUInt64 (x : UInt64) : Goldilocks :=
  if h : x ≤ x + EPS then ⟨x, lt_order_of_le_add h⟩ else ⟨x + EPS, add_lt_order_of_not_le h⟩

/-- The one of the field. -/
protected def one : Goldilocks := ofUInt64 1

/-- The high word of the 128-bit product of two words. The low word is the
wrapping product. The operands are split in halves of 32 bits; no partial sum
overflows a word. -/
@[inline] def mulHigh (a b : UInt64) : UInt64 :=
  let a0 := a &&& EPS
  let a1 := a >>> 32
  let b0 := b &&& EPS
  let b1 := b >>> 32
  let mid := a0 * b1 + ((a0 * b0) >>> 32)
  let mid2 := a1 * b0 + (mid &&& EPS)
  a1 * b1 + (mid >>> 32) + (mid2 >>> 32)

/-- The element represented by the 128-bit value `hi * 2^64 + lo`. With
`hi = hh * 2^32 + hl`, the value is `lo - hh + hl * (2^32 - 1)` modulo `p`,
because `2^64 = 2^32 - 1` and `2^96 = -1` modulo `p`. A borrow or a carry out
of a word is `2^64`, and is corrected by subtracting or adding `2^32 - 1`. -/
@[inline] def reduce128 (hi lo : UInt64) : Goldilocks :=
  let hh := hi >>> 32
  let hl := hi &&& EPS
  let t0 := if lo < hh then lo - hh - EPS else lo - hh
  let t1 := hl * EPS
  let t2 := t0 + t1
  ofUInt64 (if t2 < t1 then t2 + EPS else t2)

/-- Product. -/
protected def mul (a b : Goldilocks) : Goldilocks :=
  reduce128 (mulHigh a.val b.val) (a.val * b.val)

end Goldilocks

/-! ## Benchmark wrapper -/

/-- `acc * g^n`, by `n` products. -/
def powLoop : Nat → Goldilocks → Goldilocks → Goldilocks
  | 0, acc, _ => acc
  | n + 1, acc, g => powLoop n (Goldilocks.mul acc g) g

/-- The XOR of the high and low 32-bit halves of an element's word. -/
def fold (a : Goldilocks) : UInt64 :=
  (a.val >>> 32) ^^^ (a.val &&& 0xFFFFFFFF)

end Ep1GoldilocksPfree

/-- The pure benchmark entry: `7^n mod p` by `n` Goldilocks products, folded
to 32 bits (so the result itself is always below `2^32`). -/
def entry (n : Nat) : Nat :=
  (Ep1GoldilocksPfree.fold
    (Ep1GoldilocksPfree.powLoop n Ep1GoldilocksPfree.Goldilocks.one (Ep1GoldilocksPfree.Goldilocks.ofUInt64 7))).toNat

def main : List String → IO UInt32
  | [n] => do IO.println (toString (entry n.toNat!)); pure 0
  | _ => do IO.eprintln "usage: ep1-goldilocks-pfree N"; pure 1
