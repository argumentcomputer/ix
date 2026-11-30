/-! EP1 `ep1-ext3`: CertiFRI's cubic extension field `GoldilocksExt3` (a structure of three
`Goldilocks` coordinates, each a `UInt64` below `p`), with field elements also held in the
polymorphic `Prod` and `List` beside a `Prod Nat Nat` and a `List Nat` of the same program.

`Goldilocks` (`order`, the structure, `ext`, its `DecidableEq`, `sub_order_lt`, `ofUInt64`,
`zero`, `one`, its `Inhabited` and `Repr`, `add`, `sub`, `neg`, `mulHigh`, `reduce128`, `mul`)
and `GoldilocksExt3` (the structure, `zero`, `one`, `add`, `sub`, `mul`) are copied from CertiFRI
`9ae7dc7` (`CertiFriP3/Goldilocks.lean`, `CertiFriP3/GoldilocksExt3.lean`), with the namespace
changed from `CertiFri.P3` to `Ep1Ext3`. IxCC may not import CertiFRI, so this is a
self-contained copy. `gen`, `powLoop`, `pairLoop`, `split`, `sumList`, `lenNat`, the folds,
`entry` and `main` are the benchmark wrapper; see `VARIANT.md`. -/

namespace Ep1Ext3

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

/-- Elements with the same word are equal. -/
theorem ext {a b : Goldilocks} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq Goldilocks := fun a b =>
  if h : a.val = b.val then isTrue (ext h) else isFalse fun heq => h (heq ▸ rfl)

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

/-- The zero of the field. -/
protected def zero : Goldilocks := ofUInt64 0

/-- The one of the field. -/
protected def one : Goldilocks := ofUInt64 1

instance : Inhabited Goldilocks := ⟨Goldilocks.zero⟩

instance : Repr Goldilocks := ⟨fun a prec => reprPrec a.val prec⟩

/-- Sum. With `nb = p - b`, the sum is `a - nb` when that does not underflow
and `a + b` otherwise; neither overflows a word. -/
protected def add (a b : Goldilocks) : Goldilocks :=
  let nb := P64 - b.val
  if nb ≤ a.val then ofUInt64 (a.val - nb) else ofUInt64 (a.val + b.val)

/-- Difference: `a - b` when that does not underflow, `a + (p - b)` otherwise. -/
protected def sub (a b : Goldilocks) : Goldilocks :=
  if b.val ≤ a.val then ofUInt64 (a.val - b.val) else ofUInt64 (a.val + (P64 - b.val))

/-- Opposite: `p - a`, which the reduction sends to zero when `a` is zero. -/
protected def neg (a : Goldilocks) : Goldilocks :=
  ofUInt64 (P64 - a.val)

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

/-- An element `c0 + c1 * X + c2 * X^2` of the cubic trinomial extension
`Goldilocks[X] / (X^3 - X - 1)`. -/
structure GoldilocksExt3 where
  /-- The coordinate of `1`. -/
  c0 : Goldilocks
  /-- The coordinate of `X`. -/
  c1 : Goldilocks
  /-- The coordinate of `X^2`. -/
  c2 : Goldilocks
  deriving DecidableEq, Repr, Inhabited

namespace GoldilocksExt3

/-- The zero of the field. -/
protected def zero : GoldilocksExt3 :=
  ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- The one of the field. -/
protected def one : GoldilocksExt3 :=
  ⟨Goldilocks.one, Goldilocks.zero, Goldilocks.zero⟩

/-- Sum, coordinate by coordinate. -/
protected def add (a b : GoldilocksExt3) : GoldilocksExt3 :=
  ⟨a.c0.add b.c0, a.c1.add b.c1, a.c2.add b.c2⟩

/-- Difference, coordinate by coordinate. -/
protected def sub (a b : GoldilocksExt3) : GoldilocksExt3 :=
  ⟨a.c0.sub b.c0, a.c1.sub b.c1, a.c2.sub b.c2⟩

/-- Karatsuba product modulo `X^3 - X - 1` (6 base multiplications, 0
non-residue multiplications).

Using `X^3 = X + 1` and `X^4 = X^2 + X`:
* `c0 = a0*b0 + (a1*b2 + a2*b1)`
* `c1 = (a0*b1 + a1*b0) + (a1*b2 + a2*b1) + a2*b2`
* `c2 = (a0*b2 + a2*b0) + a1*b1 + a2*b2` -/
protected def mul (a b : GoldilocksExt3) : GoldilocksExt3 :=
  let p0 := a.c0.mul b.c0
  let p1 := a.c1.mul b.c1
  let p2 := a.c2.mul b.c2
  let p01 := ((a.c0.add a.c1).mul (b.c0.add b.c1)).sub (p0.add p1)
  let p02 := ((a.c0.add a.c2).mul (b.c0.add b.c2)).sub (p0.add p2)
  let p12 := ((a.c1.add a.c2).mul (b.c1.add b.c2)).sub (p1.add p2)
  ⟨p0.add p12, (p01.add p12).add p2, (p02.add p1).add p2⟩

end GoldilocksExt3

/-! ## Benchmark wrapper -/

/-- A fixed element whose coordinates are `7`, `p - 1` and `2^63`: two of its words are at
least `2^63`. -/
def gen : GoldilocksExt3 :=
  ⟨Goldilocks.ofUInt64 7, Goldilocks.ofUInt64 0xFFFFFFFF00000000, Goldilocks.ofUInt64 0x8000000000000000⟩

/-- `acc * g^n` in the extension, by `n` products. -/
def powLoop : Nat → GoldilocksExt3 → GoldilocksExt3 → GoldilocksExt3
  | 0, acc, _ => acc
  | n + 1, acc, g => powLoop n (acc.mul g) g

/-- A pair of base-field elements through the polymorphic `Prod`: `(a, b) ↦ (a * b, a + b)`,
`n` times. -/
def pairLoop : Nat → Goldilocks × Goldilocks → Goldilocks × Goldilocks
  | 0, p => p
  | n + 1, (a, b) => pairLoop n (a.mul b, a.add b)

/-- A `Prod Nat Nat` in the same program: the two halves of `n`. -/
def split (n : Nat) : Nat × Nat := (n / 2, n - n / 2)

/-- The sum of a list of base-field elements (`List Goldilocks`). -/
def sumList : List Goldilocks → Goldilocks
  | [] => Goldilocks.zero
  | a :: as => a.add (sumList as)

/-- The length of a `List Nat` in the same program. -/
def lenNat : List Nat → Nat
  | [] => 0
  | _ :: as => lenNat as + 1

/-- The XOR of a word's high and low 32-bit halves. -/
def foldWord (x : UInt64) : UInt64 := (x >>> 32) ^^^ (x &&& 0xFFFFFFFF)

def fold3 (a : GoldilocksExt3) : UInt64 :=
  foldWord a.c0.val ^^^ foldWord a.c1.val ^^^ foldWord a.c2.val

def foldPair (p : Goldilocks × Goldilocks) : UInt64 := foldWord p.1.val ^^^ foldWord p.2.val

end Ep1Ext3

/-- The pure benchmark entry: with `(a, b) = (n / 2, n - n / 2)`, `x = gen^a` in the extension
and `p` the pair `(gen.c1, gen.c2)` stepped `b` times, the XOR of the folded words of `x`, of
`p` and of the sum of their five coordinates, plus the length of `[a, b, n]` (below `2^33`). -/
def entry (n : Nat) : Nat :=
  let (a, b) := Ep1Ext3.split n
  let x := Ep1Ext3.powLoop a Ep1Ext3.GoldilocksExt3.one Ep1Ext3.gen
  let p := Ep1Ext3.pairLoop b (Ep1Ext3.gen.c1, Ep1Ext3.gen.c2)
  let s := Ep1Ext3.sumList [x.c0, x.c1, x.c2, p.1, p.2]
  (Ep1Ext3.fold3 x ^^^ Ep1Ext3.foldPair p ^^^ Ep1Ext3.foldWord s.val).toNat +
    Ep1Ext3.lenNat [a, b, n]

def main : List String → IO UInt32
  | [n] => do IO.println (toString (entry n.toNat!)); pure 0
  | _ => do IO.eprintln "usage: ep1-ext3 N"; pure 1
