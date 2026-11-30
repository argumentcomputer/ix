/-! EP1 `ep1-goldilocks-small`: CertiFRI's Goldilocks multiplication (`mulHigh`,
then `reduce128`), iterated `n` times on operands below `2^31`. Every product
is below `2^62`, so every word the program computes, intermediate or stored,
is below `2^63`; only the constant `p` itself is not. On today's certified
route that constant is enough to raise `natOverflow` (`ofUInt64`'s `x < p` is
a `Nat` comparison with a literal at least `2^63`), so this variant does not
run either; `ep1-goldilocks-pfree-small` is the one that does.

`order`, `Goldilocks`, `sub_order_lt`, `ofUInt64`, `one`, `mulHigh`,
`reduce128` and `mul` are copied from CertiFRI `9ae7dc7`
(`CertiFriP3/Goldilocks.lean`), with the namespace changed from `CertiFri.P3`
to `Ep1GoldilocksSmall`, exactly as in `ep1-goldilocks`. `smallLoop`, `entry`
and `main` are the benchmark wrapper; see `VARIANT.md`. -/

namespace Ep1GoldilocksSmall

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

/-- A word at least `p` is below `2 * p`: one subtraction makes it canonical. -/
theorem sub_order_lt {x : UInt64} (h : ¬ x < P64) : x - P64 < P64 := by
  have hle : P64 ≤ x := UInt64.not_lt.mp h
  have hx := x.toNat_lt
  have hp : UInt64.toNat P64 = 0xFFFFFFFF00000001 := rfl
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hle]
  omega

/-- The element a machine word represents: the word reduced modulo `p`. -/
@[inline] def ofUInt64 (x : UInt64) : Goldilocks :=
  if h : x < P64 then ⟨x, h⟩ else ⟨x - P64, sub_order_lt h⟩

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

/-- `n` products of two operands below `2^31` taken from the bits of `x`, which
steps by `0x9E3779B9` per product, XORed into `acc`. The words stay below
`2^63` while `x` does, that is for `n < 3 * 10^9`. -/
def smallLoop : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | n + 1, x, acc =>
    let a := Goldilocks.ofUInt64 (x &&& 0x7FFFFFFF)
    let b := Goldilocks.ofUInt64 ((x >>> 16) &&& 0x7FFFFFFF)
    smallLoop n (x + 0x9E3779B9) (acc ^^^ (Goldilocks.mul a b).val)

end Ep1GoldilocksSmall

/-- The pure benchmark entry: the XOR of `n` small Goldilocks products (below
`2^62`). -/
def entry (n : Nat) : Nat :=
  (Ep1GoldilocksSmall.smallLoop n 12345 0).toNat

def main : List String → IO UInt32
  | [n] => do IO.println (toString (entry n.toNat!)); pure 0
  | _ => do IO.eprintln "usage: ep1-goldilocks-small N"; pure 1
