import IxMP.Fixed.Ops

/-!
# Dedicated 21-multiply 384-bit squaring and Montgomery squaring (`IxMP.Fixed.Sqr384`)

Provides:
- `U768`: 768-bit unsigned integer represented as a pair of 384-bit halves `(lo, hi)`.
- `U384.mul`: schoolbook 384×384-bit widening multiplication (`36` `macU64` ops).
- `U384.sqr`: dedicated 21-multiply 384-bit squaring (`15` off-diagonal + `6` diagonal
  `macU64` ops, saving 42% of word multiplications over `U384.mul a a`).
- `montReduce384` and `montSqr384`: constant-time 384-bit Montgomery reduction and squaring.
-/

set_option autoImplicit false

namespace IxMP.Fixed

/-- 768-bit unsigned integer stored as low and high 384-bit halves (`lo + hi * 2^384`). -/
structure U768 where
  lo : U384
  hi : U384
  deriving Repr, DecidableEq, BEq

namespace U768

def zero : U768 := ⟨U384.zero, U384.zero⟩

def toNat (x : U768) : Nat :=
  x.lo.toNat + x.hi.toNat * 2 ^ 384

end U768

namespace U384

/-- Full 384×384-bit widening schoolbook multiplication (`U384 × U384 → U768`, 36 multiplies). -/
def mul (a b : U384) : U768 :=
  let (r0, t1, t2, t3, t4, t5, t6) := mulRow6 0 0 0 0 0 0 a.l0 b
  let (r1, t1, t2, t3, t4, t5, t6) := mulRow6 t1 t2 t3 t4 t5 t6 a.l1 b
  let (r2, t1, t2, t3, t4, t5, t6) := mulRow6 t1 t2 t3 t4 t5 t6 a.l2 b
  let (r3, t1, t2, t3, t4, t5, t6) := mulRow6 t1 t2 t3 t4 t5 t6 a.l3 b
  let (r4, t1, t2, t3, t4, t5, t6) := mulRow6 t1 t2 t3 t4 t5 t6 a.l4 b
  let (r5, r6, r7, r8, r9, r10, r11) := mulRow6 t1 t2 t3 t4 t5 t6 a.l5 b
  ⟨⟨r0, r1, r2, r3, r4, r5⟩, ⟨r6, r7, r8, r9, r10, r11⟩⟩

/-- Row 0 of the strictly-upper off-diagonal products: `a0 * (a1..a5)` (5 multiplies). -/
@[inline] def sqrOffRow0 (a : U384) : U384 :=
  let (t1, c0) := macU64 0 a.l0 a.l1 0
  let (t2, c1) := macU64 0 a.l0 a.l2 c0
  let (t3a, c2) := macU64 0 a.l0 a.l3 c1
  let (t4a, c3) := macU64 0 a.l0 a.l4 c2
  let (t5a, t6a) := macU64 0 a.l0 a.l5 c3
  ⟨t1, t2, t3a, t4a, t5a, t6a⟩

/-- Row 1 of the strictly-upper off-diagonal products: adds `a1 * (a2..a5)` (4 multiplies). -/
@[inline] def sqrOffRow1 (a : U384) (t3a t4a t5a t6a : UInt64) : U256 × UInt64 :=
  let (t3, c0) := macU64 t3a a.l1 a.l2 0
  let (t4, c1) := macU64 t4a a.l1 a.l3 c0
  let (t5b, c2) := macU64 t5a a.l1 a.l4 c1
  let (t6b, t7b) := macU64 t6a a.l1 a.l5 c2
  (⟨t3, t4, t5b, t6b⟩, t7b)

/-- Rows 2–4 of the strictly-upper off-diagonal products: adds `a2*(a3..a5)`, `a3*(a4..a5)`,
and `a4*a5` (6 multiplies). -/
@[inline] def sqrOffRow234 (a : U384) (t5b t6b t7b : UInt64) : U384 :=
  let (t5, c0) := macU64 t5b a.l2 a.l3 0
  let (t6, c1) := macU64 t6b a.l2 a.l4 c0
  let (t7c, t8c) := macU64 t7b a.l2 a.l5 c1
  let (t7, c2) := macU64 t7c a.l3 a.l4 0
  let (t8, t9d) := macU64 t8c a.l3 a.l5 c2
  let (t9, t10) := macU64 t9d a.l4 a.l5 0
  ⟨t5, t6, t7, t8, t9, t10⟩

/-- Stage 1 of `U384.sqr`: all 15 strictly-upper cross products `∑_{i<j} a_i*a_j * 2^(64*(i+j-1))`,
returned as 10 limbs `(lo : U384, hi : U256)` representing `lo + hi * 2^384`. -/
@[inline] def sqrOffDiag384 (a : U384) : U384 × U256 :=
  let r0 := sqrOffRow0 a
  let (r1, t7b) := sqrOffRow1 a r0.l2 r0.l3 r0.l4 r0.l5
  let r2 := sqrOffRow234 a r1.l2 r1.l3 t7b
  (⟨r0.l0, r0.l1, r1.l0, r1.l1, r2.l0, r2.l1⟩, ⟨r2.l2, r2.l3, r2.l4, r2.l5⟩)

/-- Stage 2 of `U384.sqr`: doubles the 10-limb off-diagonal sum with 1-bit carry out. -/
@[inline] def sqrDouble384 (lo : U384) (hi : U256) : U384 × U256 × UInt64 :=
  let (dLo, c0) := U384.addWithCarry lo lo 0
  let (dHi, c1) := U256.addWithCarry hi hi c0
  (dLo, dHi, c1)

/-- Low half of Stage 3 of `U384.sqr`: adds `a0^2`, `a1^2`, `a2^2` to `dLo.l0..l4 * 2^64`,
returning the low 384 bits and a 1-bit carry into limb 6 (3 multiplies). -/
@[inline] def sqrAddDiagLo (a : U384) (dLo : U384) : U384 × UInt64 :=
  let (r0, k0) := macU64 0 a.l0 a.l0 0
  let (r1, k1) := adcU64Bit dLo.l0 k0 0
  let (r2, k2) := macU64 dLo.l1 a.l1 a.l1 k1
  let (r3, k3) := adcU64Bit dLo.l2 k2 0
  let (r4, k4) := macU64 dLo.l3 a.l2 a.l2 k3
  let (r5, k5) := adcU64Bit dLo.l4 k4 0
  (⟨r0, r1, r2, r3, r4, r5⟩, k5)

/-- High half of Stage 3 of `U384.sqr`: adds `a3^2`, `a4^2`, `a5^2` to `(d6, dHi, d11)` and
the carry `k5` from `sqrAddDiagLo`, returning the high 384 bits (3 multiplies). -/
@[inline] def sqrAddDiagHi (a : U384) (d6 : UInt64) (dHi : U256) (d11 k5 : UInt64) : U384 :=
  let (r6, k6) := macU64 d6 a.l3 a.l3 k5
  let (r7, k7) := adcU64Bit dHi.l0 k6 0
  let (r8, k8) := macU64 dHi.l1 a.l4 a.l4 k7
  let (r9, k9) := adcU64Bit dHi.l2 k8 0
  let (r10, k10) := macU64 dHi.l3 a.l5 a.l5 k9
  ⟨r6, r7, r8, r9, r10, d11 + k10⟩

/-- Stage 3 of `U384.sqr`: combines the 6 diagonal squares with the doubled off-diagonal sum. -/
@[inline] def sqrAddDiag384 (a : U384) (dLo : U384) (dHi : U256) (d11 : UInt64) : U768 :=
  let (rLo, k5) := sqrAddDiagLo a dLo
  let rHi := sqrAddDiagHi a dLo.l5 dHi d11 k5
  ⟨rLo, rHi⟩

/-- Dedicated 21-multiply 384-bit squaring (`U384 → U768`). -/
def sqr (a : U384) : U768 :=
  let (offLo, offHi) := sqrOffDiag384 a
  let (dLo, dHi, d11) := sqrDouble384 offLo offHi
  sqrAddDiag384 a dLo dHi d11

end U384

/-- One 64-bit Montgomery reduction iteration over a full 768-bit `(lo, hi)` state:
adds `(lo.l0 * n0) * m` to `lo + hi * 2^384`, divides by `2^64`, and propagates the 1-bit carry
across the upper limbs. -/
@[inline] def montRedIter384 (lo hi : U384) (m : U384) (n0 : UInt64) : U384 × U384 :=
  let (r, c) := montRedStep384 lo hi.l0 m n0
  let (h0, k0) := adcU64Bit hi.l1 c 0
  let (h1, k1) := adcU64Bit hi.l2 k0 0
  let (h2, k2) := adcU64Bit hi.l3 k1 0
  let (h3, k3) := adcU64Bit hi.l4 k2 0
  let (h4, k4) := adcU64Bit hi.l5 k3 0
  (r, ⟨h0, h1, h2, h3, h4, k4⟩)

/-- Constant-time 384-bit Montgomery reduction of `x : U768`: for `x < m * 2^384` and
`(m.l0 * n0 + 1) % 2^64 = 0`, returns `r < m` with `r * 2^384 ≡ x [MOD m]`. -/
def montReduce384 (x : U768) (m : U384) (n0 : UInt64) : U384 :=
  let (lo, hi) := montRedIter384 x.lo x.hi m n0
  let (lo, hi) := montRedIter384 lo hi m n0
  let (lo, hi) := montRedIter384 lo hi m n0
  let (lo, hi) := montRedIter384 lo hi m n0
  let (lo, hi) := montRedIter384 lo hi m n0
  let (lo, hi) := montRedIter384 lo hi m n0
  ctCondSub384 lo hi.l0 m

/-- Constant-time 384-bit Montgomery squaring using the 21-multiply `U384.sqr` kernel:
for `a < m` and `(m.l0 * n0 + 1) % 2^64 = 0`, returns `r < m` with
`r * 2^384 ≡ a * a [MOD m]`. -/
def montSqr384 (a m : U384) (n0 : UInt64) : U384 :=
  montReduce384 (U384.sqr a) m n0

end IxMP.Fixed
