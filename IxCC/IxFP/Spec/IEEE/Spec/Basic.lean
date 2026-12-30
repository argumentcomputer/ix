/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Spec.Round

/-!
# Architecture-neutral building blocks of the operations

The rational value of a decoded value, the IEEE 754 §6.3 zero-sign rule of
a sum, the rounding of an exact result (`finite`), the denormal-operand
flag of a list of operands, the square-root candidates and their choice by
direction, the sign-bit operations, the four-way comparison, truncation and
the specification form of float to integer, and the wide formats used for
the unbounded-exponent result of an operation (`Format.wide`).  The
operations themselves are in `IEEEFloat.Spec.Generic` (generic in an
architecture `Policy`) and in the architecture layers.
-/

namespace IEEEFloat

/-- The rational value of a value, `0` for non-finite values. -/
def Value.rat {f : Format} (v : Value f) : Rat := (v.toRat?).getD 0

namespace Spec

variable (f : Format) (rm : RoundingMode)

/-- The sign of an exact zero sum `x + y` (IEEE 754-2019 §6.3): if both
terms are zeros of the same sign, that sign; otherwise `+0`, except in
round-toward-negative where it is `-0`. -/
def sumZeroSign (x y : Value f) : Bool :=
  if x.isZero && y.isZero && x.sign == y.sign then x.sign else rm == .down

/-- A finite result: the exact rational `q`, with sign `zs` if it is zero. -/
def finite (q : Rat) (zs : Bool) : Bits f × Flags :=
  if q = 0 then (encode (Value.zero zs), {}) else roundBits f rm q

/-- The denormal-operand flag for a list of operands. -/
def denormalFlag (ops : List (Bits f)) : Flags := { denormal := ops.any Bits.isSubnormal }

def inf (s : Bool) : Bits f := encode (Value.inf s)
def zero (s : Bool) : Bits f := encode (Value.zero s)

/-- The square-root candidates of a finite positive rational `x` at
quantum `2^Q`: `lo = m · 2^Q` and `hi = (m+1) · 2^Q` with `lo² ≤ x < hi²`,
where `m = ⌊√x / 2^Q⌋ = isqrt ⌊x / 4^Q⌋`. -/
def sqrtCandidates (x : Rat) (Q : Int) : Rat × Rat × Nat :=
  let m := Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat
  (m * (2 : Rat) ^ Q, (m + 1) * (2 : Rat) ^ Q, m)

/-- Choose between the candidates at quantum `2^Q` by direction; nearest
compares `x` with the square of the midpoint (an exact tie cannot occur for
a representable `x`).  Returns the chosen multiple of `2^Q` and whether it
is exact. -/
def sqrtChoose (x : Rat) (Q : Int) : Rat × Bool :=
  let (lo, hi, m) := sqrtCandidates x Q
  let exact := lo * lo = x
  let r := if exact then lo else
    match rm with
    | .nearestEven | .nearestAway => if x < ((lo + hi) / 2) * ((lo + hi) / 2) then lo else hi
    | .towardZero | .down => lo
    | .up => hi
    | .odd => if m % 2 = 1 then lo else hi
  (r, exact)

/-- Square root of `x`, which must be **the value of a representable
positive finite number of `f`** (as in `sqrt`, its only caller).
`E = ⌊log₂ √x⌋ = ⌊⌊log₂ x⌋ / 2⌋`; the result is chosen at the quantum
`Q = max(E, emin) − (p − 1)` of its binade (fixed in the subnormal range),
so it is representable and is the correctly rounded square root.

The precondition is used twice.  The square root of a representable value
is never exactly a midpoint between two representable numbers, so the nearest
modes need no tie rule; and it is below the largest finite value, so
overflow cannot occur.  For other rationals neither holds, and the result
is not specified: on `tiny33`, `sqrtPos .nearestEven (81/64)` gives `1.25`
rather than the even neighbour `1` of the midpoint `9/8`, and
`sqrtPos .nearestEven 256` gives infinity without overflow or precision.

Tininess is after rounding: the root is chosen again at the
unbounded quantum `E − (p − 1)`, and the result is tiny when that is below
`2^emin`; underflow is raised when tiny and inexact.  (For binary16,
bfloat16, binary32 and binary64 the root is always normal.) -/
def sqrtPos (x : Rat) : Bits f × Flags :=
  let E := Int.fdiv (floorLog2 x) 2
  let (r, exact) := sqrtChoose rm x (f.quantumExp E)
  let tiny := decide ((sqrtChoose rm x (E - f.fracBits)).1 < (2 : Rat) ^ f.emin)
  ((roundBits f rm r).1, { precision := !exact, underflow := !exact && tiny })

/-! ## Sign-bit operations -/

/-- Negation (`xorps` with the sign mask): flips the sign bit only. -/
def neg (a : Bits f) : Bits f := a ^^^ Bits.signMask f

/-- Absolute value (`andps` with the complement of the sign mask). -/
def abs (a : Bits f) : Bits f := a &&& ~~~(Bits.signMask f)

/-! ## Comparisons -/

/-- The four-way IEEE comparison. -/
inductive Cmp where
  | lt | eq | gt | unordered
deriving DecidableEq, Repr, Inhabited

/-- Compare two encodings numerically (`-0 = +0`; a NaN is unordered). -/
def cmp (a b : Bits f) : Cmp :=
  let x := decode a
  let y := decode b
  if x.isNaN || y.isNaN then .unordered else
  let key (v : Value f) : Int × Rat :=
    match v with
    | .inf s => (if s then -1 else 1, 0)
    | v => (0, v.rat)
  let (kx, rx) := key x
  let (ky, ry) := key y
  if kx < ky then .lt else if ky < kx then .gt
  else if rx < ry then .lt else if ry < rx then .gt else .eq

/-- Truncation toward zero of a finite value. -/
def truncate (v : Value f) : Int := if v.sign then -((-v.rat).floor) else v.rat.floor

/-- Float to integer, specification form: truncate toward zero; `none`
when the input is a NaN or infinite, or the truncated value is outside
`[lo, hi]`. -/
def toInt? (lo hi : Int) (a : Bits f) : Option Int :=
  match decode a with
  | .finite .. => let t := truncate f (decode a); if lo ≤ t ∧ t ≤ hi then some t else none
  | _ => none

/-- Exchange the roles of the operands of a comparison result. -/
def Cmp.swap : Cmp → Cmp
  | .lt => .gt
  | .gt => .lt
  | .eq => .eq
  | .unordered => .unordered

@[simp] theorem Cmp.swap_swap (c : Cmp) : c.swap.swap = c := by cases c <;> rfl

end Spec

/-- A wide format with the same precision as `f` and an exponent range wide
enough that no operation on values of `f` overflows or underflows in it:
its bias `2^(e + 1 + log₂ p) − 1` is at least `2·bias + 2p + 2`, which covers
products and quotients of any two values of `f` (including subnormals) and
`fma`, with room to spare. -/
def Format.wide (f : Format) : Format := ⟨f.e + 2 + Nat.log2 f.p, f.p⟩

/-- The unbounded-exponent format of a conversion from `src` to `dst`: the
precision of `dst`, and an exponent range covering both `dst.wide` and
`src.wide`, so that no value of `src` (subnormals included) underflows or
overflows in it when rounded to the precision of `dst`.  (`dst.wide` alone
is too narrow when `src` has the wider exponent range: binary64 `2^-1022`
would underflow in `tiny33.wide`.) -/
def Format.convWide (src dst : Format) : Format := ⟨max src.wide.e dst.wide.e, dst.p⟩

/-- The unbounded-exponent format of the conversion of the integer `n` to
`f`: the precision of `f`, and an exponent range covering `f.wide` and
`|n|` (rounded up to the next power of two), so that rounding `n` cannot
overflow in it.  Its bias `2^(e − 1) − 1` is at least `2·(⌊log₂ |n|⌋ + 1)`.
For binary32 and binary64 and `|n| < 2^64` this is the exponent width of
`f.wide`. -/
def Format.intWide (f : Format) (n : Int) : Format :=
  ⟨max f.wide.e (Nat.log2 (Nat.log2 n.natAbs + 1) + 3), f.p⟩

/-- binary32 to binary64: the conversion's unbounded-exponent format is `binary64.wide`. -/
theorem Format.convWide_binary32_binary64 :
    Format.convWide .binary32 .binary64 = Format.binary64.wide := by decide

/-- binary64 to binary32: the precision of binary32 with the exponent range of
`binary64.wide`, which covers every binary64 value. -/
theorem Format.convWide_binary64_binary32 :
    Format.convWide .binary64 .binary32 = ⟨Format.binary64.wide.e, Format.binary32.p⟩ := by
  decide

/-- For an integer of magnitude below `2^64` (every 64-bit integer) the
unbounded-exponent format of `ofInt` is `f.wide`, when `f.wide` has at least
9 exponent bits (binary16 and wider). -/
theorem Format.intWide_of_lt (f : Format) (n : Int) (h : n.natAbs < 2 ^ 64)
    (hf : 9 ≤ f.wide.e) : f.intWide n = f.wide := by
  have hL : Nat.log2 n.natAbs < 64 := by
    rcases Nat.eq_zero_or_pos n.natAbs with h0 | h0
    · simp [h0]
    · exact (Nat.log2_lt (by lia)).2 h
  have h6 : Nat.log2 (Nat.log2 n.natAbs + 1) < 7 := (Nat.log2_lt (by lia)).2 (by lia)
  simp only [Format.intWide, Format.wide] at hf ⊢
  congr 1
  lia

theorem Format.intWide_binary32 (n : Int) (h : n.natAbs < 2 ^ 64) :
    Format.binary32.intWide n = Format.binary32.wide :=
  Format.intWide_of_lt _ n h (by decide)

theorem Format.intWide_binary64 (n : Int) (h : n.natAbs < 2 ^ 64) :
    Format.binary64.intWide n = Format.binary64.wide :=
  Format.intWide_of_lt _ n h (by decide)

/-- Exchange the two directed modes `up` and `down`; the other modes are
symmetric under negation. -/
def RoundingMode.swapDir : RoundingMode → RoundingMode
  | .up => .down
  | .down => .up
  | rm => rm

theorem RoundingMode.swapDir_swapDir (rm : RoundingMode) : rm.swapDir.swapDir = rm := by
  cases rm <;> rfl

namespace Value

variable {f : Format}

/-- Flip the sign of a value. -/
def flipSign : Value f → Value f
  | finite s be m => finite (!s) be m
  | inf s => inf (!s)
  | nan s m => nan (!s) m

end Value

end IEEEFloat
