/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
Pure UInt64/UInt32 SoftFloat wrapper around extracted lean-hardware-float
X86Float.Fast kernels (Apache-2.0, Lean FRO, LLC).
-/

import IxFP.Spec
import IxFP.Word.X86Fast.Add
import IxFP.Word.X86Fast.Mul
import IxFP.Word.X86Fast.Div
import IxFP.Word.X86Fast.Sqrt
import IxFP.Word.X86Fast.Fma
import IxFP.Word.X86Fast.Cmp
import IxFP.Word.X86Fast.Conv
import IxFP.Word.X86Fast.Cvtt
import IxFP.Word.X86Fast.Wrap

/-!
# `IxFP.Word`: Pure `UInt32`/`UInt64` SoftFloat Layer

Imports **only** `Init` and `IxFP.Spec` (fenced by `IxCCTests.Fences.IxFPGuards`).
Provides executable `UInt32`/`UInt64` deterministic IEEE-754 RNE (`x86Policy`)
operations proved equivalent to `IxFP.Spec`:

* `add32`/`add64`, `sub32`/`sub64`, `mul32`/`mul64`, `div32`/`div64`,
  `sqrt32`/`sqrt64`, `fma32`/`fma64`
* `neg32`/`neg64`, `abs32`/`abs64`, `copysign32`/`copysign64`
* `cmp32`/`cmp64`, `ucomi32`/`ucomi64`, `comi32`/`comi64`
* `f32ToF64`, `f64ToF32`, `ofInt32`, `ofInt64`
* `toBits32`/`fromBits32`, `toBits64`/`fromBits64`
* `toInt64Exact32` / `toInt64Exact64` (wrapping `X86Float.Fast.cvttW`)
* `cvttW_eq_spec` proving in-range finite `float → int64` agrees identically
  with `Spec.toInt x86Policy f .towardZero true 64` (1-insn `cvttsd2si` /
  `cvttss2si` with zero NaN/OOB branches).
-/

namespace IxFP
namespace Word

open IEEEFloat X86Float X86Float.Fast IEEEFloat.Fast

/-! ## Precomputed Format Constants -/

def constsF32 : Consts := Consts.of Format.binary32
def constsF64 : Consts := Consts.of Format.binary64
def constsBF16 : Consts := Consts.of Format.bfloat16
def constsF16 : Consts := Consts.of Format.binary16

theorem good_f32 : Good Format.binary32 := by decide
theorem good_f64 : Good Format.binary64 := by decide
theorem good_bf16 : Good Format.bfloat16 := by decide
theorem good_f16 : Good Format.binary16 := by decide

/-! ## Bit Conversions (`toBits` / `fromBits`) -/

@[inline] def toBits32 (a : Bits Format.binary32) : UInt32 := UInt32.ofBitVec a
@[inline] def fromBits32 (u : UInt32) : Bits Format.binary32 := u.toBitVec
@[inline] def toBits64 (a : Bits Format.binary64) : UInt64 := UInt64.ofBitVec a
@[inline] def fromBits64 (u : UInt64) : Bits Format.binary64 := u.toBitVec

theorem fromBits32_toBits32 (a : Bits Format.binary32) : fromBits32 (toBits32 a) = a := rfl
theorem toBits32_fromBits32 (u : UInt32) : toBits32 (fromBits32 u) = u := rfl
theorem fromBits64_toBits64 (a : Bits Format.binary64) : fromBits64 (toBits64 a) = a := rfl
theorem toBits64_fromBits64 (u : UInt64) : toBits64 (fromBits64 u) = u := rfl

/-! ## Sign-Bit Operations (Branchless, Non-Quieting) -/

@[inline] def neg32 (a : UInt32) : UInt32 := a ^^^ 0x8000_0000
@[inline] def abs32 (a : UInt32) : UInt32 := a &&& 0x7FFF_FFFF
@[inline] def copysign32 (x y : UInt32) : UInt32 := (x &&& 0x7FFF_FFFF) ||| (y &&& 0x8000_0000)

@[inline] def neg64 (a : UInt64) : UInt64 := a ^^^ 0x8000_0000_0000_0000
@[inline] def abs64 (a : UInt64) : UInt64 := a &&& 0x7FFF_FFFF_FFFF_FFFF
@[inline] def copysign64 (x y : UInt64) : UInt64 :=
  (x &&& 0x7FFF_FFFF_FFFF_FFFF) ||| (y &&& 0x8000_0000_0000_0000)

theorem neg32_eq_spec (a : Bits Format.binary32) :
    fromBits32 (neg32 (toBits32 a)) = IEEEFloat.Spec.neg Format.binary32 a := by
  have hsm : Bits.signMask Format.binary32 = (0x8000_0000#32 : BitVec 32) := by
    apply BitVec.eq_of_toNat_eq; decide
  unfold fromBits32 neg32 toBits32 IEEEFloat.Spec.neg
  rw [hsm]; rfl

theorem abs32_eq_spec (a : Bits Format.binary32) :
    fromBits32 (abs32 (toBits32 a)) = IEEEFloat.Spec.abs Format.binary32 a := by
  have hsm : ~~~Bits.signMask Format.binary32 = (0x7FFF_FFFF#32 : BitVec 32) := by
    apply BitVec.eq_of_toNat_eq; decide
  unfold fromBits32 abs32 toBits32 IEEEFloat.Spec.abs
  rw [hsm]; rfl

theorem neg64_eq_spec (a : Bits Format.binary64) :
    fromBits64 (neg64 (toBits64 a)) = IEEEFloat.Spec.neg Format.binary64 a := by
  have hsm : Bits.signMask Format.binary64 = (0x8000_0000_0000_0000#64 : BitVec 64) := by
    apply BitVec.eq_of_toNat_eq; decide
  unfold fromBits64 neg64 toBits64 IEEEFloat.Spec.neg
  rw [hsm]; rfl

theorem abs64_eq_spec (a : Bits Format.binary64) :
    fromBits64 (abs64 (toBits64 a)) = IEEEFloat.Spec.abs Format.binary64 a := by
  have hsm : ~~~Bits.signMask Format.binary64 = (0x7FFF_FFFF_FFFF_FFFF#64 : BitVec 64) := by
    apply BitVec.eq_of_toNat_eq; decide
  unfold fromBits64 abs64 toBits64 IEEEFloat.Spec.abs
  rw [hsm]; rfl

/-! ## Binary32 (`UInt32`) Arithmetic Operations -/

@[inline] def add32 (a b : UInt32) : UInt32 × Flags :=
  let r := addS Format.binary32 constsF32 .nearestEven a.toUInt64 b.toUInt64
  (r.1.toUInt32, r.2)

@[inline] def sub32 (a b : UInt32) : UInt32 × Flags :=
  let r := subS Format.binary32 constsF32 .nearestEven a.toUInt64 b.toUInt64
  (r.1.toUInt32, r.2)

@[inline] def mul32 (a b : UInt32) : UInt32 × Flags :=
  let r := mulS Format.binary32 constsF32 .nearestEven a.toUInt64 b.toUInt64
  (r.1.toUInt32, r.2)

@[inline] def div32 (a b : UInt32) : UInt32 × Flags :=
  let r := divS Format.binary32 constsF32 .nearestEven a.toUInt64 b.toUInt64
  (r.1.toUInt32, r.2)

@[inline] def sqrt32 (a : UInt32) : UInt32 × Flags :=
  let r := sqrtSN constsF32 .nearestEven a.toUInt64
  (r.1.toUInt32, r.2)

@[inline] def fma32 (x y z : UInt32) : UInt32 × Flags :=
  let r := fmaU Format.binary32 constsF32 .nearestEven x.toUInt64 y.toUInt64 z.toUInt64
  (r.1.toUInt32, r.2)

@[inline] def cmp32 (a b : UInt32) : IEEEFloat.Spec.Cmp :=
  cmpU constsF32 a.toUInt64 b.toUInt64

@[inline] def f32ToF64 (a : UInt32) : UInt64 × Flags :=
  convertU Format.binary32 Format.binary64 constsF32 constsF64 .nearestEven a.toUInt64

@[inline] def f64ToF32 (a : UInt64) : UInt32 × Flags :=
  let r := convertU Format.binary64 Format.binary32 constsF64 constsF32 .nearestEven a
  (r.1.toUInt32, r.2)

@[inline] def ofInt32 (n : Int) : UInt32 × Flags :=
  let r := ofIntU Format.binary32 constsF32 .nearestEven n
  (r.1.toUInt32, r.2)

@[inline] def toInt64Exact32 (a : UInt32) : UInt64 × Flags :=
  cvttW constsF32 64 a.toUInt64

/-! ## Binary64 (`UInt64`) Arithmetic Operations -/

@[inline] def add64 (a b : UInt64) : UInt64 × Flags :=
  addS Format.binary64 constsF64 .nearestEven a b

@[inline] def sub64 (a b : UInt64) : UInt64 × Flags :=
  subS Format.binary64 constsF64 .nearestEven a b

@[inline] def mul64 (a b : UInt64) : UInt64 × Flags :=
  mulS Format.binary64 constsF64 .nearestEven a b

@[inline] def div64 (a b : UInt64) : UInt64 × Flags :=
  divS Format.binary64 constsF64 .nearestEven a b

@[inline] def sqrt64 (a : UInt64) : UInt64 × Flags :=
  sqrtSN constsF64 .nearestEven a

@[inline] def fma64 (x y z : UInt64) : UInt64 × Flags :=
  fmaU Format.binary64 constsF64 .nearestEven x y z

@[inline] def cmp64 (a b : UInt64) : IEEEFloat.Spec.Cmp :=
  cmpU constsF64 a b

@[inline] def ofInt64 (n : Int) : UInt64 × Flags :=
  ofIntU Format.binary64 constsF64 .nearestEven n

@[inline] def toInt64Exact64 (a : UInt64) : UInt64 × Flags :=
  cvttW constsF64 64 a

/-! ## Pure-Value Shorthands (Result Bits Only) -/

@[inline] def add32v (a b : UInt32) : UInt32 := (add32 a b).1
@[inline] def sub32v (a b : UInt32) : UInt32 := (sub32 a b).1
@[inline] def mul32v (a b : UInt32) : UInt32 := (mul32 a b).1
@[inline] def div32v (a b : UInt32) : UInt32 := (div32 a b).1
@[inline] def sqrt32v (a : UInt32) : UInt32 := (sqrt32 a).1
@[inline] def fma32v (x y z : UInt32) : UInt32 := (fma32 x y z).1

@[inline] def add64v (a b : UInt64) : UInt64 := (add64 a b).1
@[inline] def sub64v (a b : UInt64) : UInt64 := (sub64 a b).1
@[inline] def mul64v (a b : UInt64) : UInt64 := (mul64 a b).1
@[inline] def div64v (a b : UInt64) : UInt64 := (div64 a b).1
@[inline] def sqrt64v (a : UInt64) : UInt64 := (sqrt64 a).1
@[inline] def fma64v (x y z : UInt64) : UInt64 := (fma64 x y z).1

/-! ## Equivalence Theorems: `IxFP.Word` ↔ `IxFP.Spec` (`x86Policy`) -/

private theorem toNat_toUInt32_of_f32 (r : UInt64) (b : Bits Format.binary32)
    (h : BitVec.ofNat Format.binary32.width r.toNat = b) : r.toUInt32 = toBits32 b := by
  subst h; apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32]; rfl

private theorem toNat_toUInt64_of_f64 (r : UInt64) (b : Bits Format.binary64)
    (h : BitVec.ofNat Format.binary64.width r.toNat = b) : r = toBits64 b := by
  subst h; apply UInt64.toNat_inj.mp
  have hr : r.toNat < 2 ^ 64 := r.toBitVec.isLt
  show r.toNat = r.toNat % 2 ^ 64
  exact (Nat.mod_eq_of_lt hr).symm

private theorem f32_toUInt64_eq (a : Bits Format.binary32) :
    (toBits32 a).toUInt64 = a.toNat.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have ha64 : a.toNat < 2 ^ 64 := Nat.lt_trans ha (by decide)
  rw [UInt32.toNat_toUInt64]
  show a.toNat = a.toNat % 2 ^ 64
  exact (Nat.mod_eq_of_lt ha64).symm

private theorem f64_toUInt64_eq (a : Bits Format.binary64) :
    toBits64 a = a.toNat.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have ha : a.toNat < 2 ^ 64 := a.isLt
  show a.toNat = a.toNat % 2 ^ 64
  exact (Nat.mod_eq_of_lt ha).symm

private theorem pair64_of_ref (p : UInt64 × Flags) (q : Bits Format.binary64 × Flags)
    (h : (BitVec.ofNat Format.binary64.width p.1.toNat, p.2) = q) :
    p = (toBits64 q.1, q.2) := by
  cases p; cases q
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨toNat_toUInt64_of_f64 _ _ h.1, h.2⟩

private theorem pair32_of_ref (p : UInt64 × Flags) (q : Bits Format.binary32 × Flags)
    (h : (BitVec.ofNat Format.binary32.width p.1.toNat, p.2) = q) :
    (p.1.toUInt32, p.2) = (toBits32 q.1, q.2) := by
  cases p; cases q
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨toNat_toUInt32_of_f32 _ _ h.1, h.2⟩

theorem add64_eq_spec (a b : Bits Format.binary64) :
    add64 (toBits64 a) (toBits64 b) =
      let r := IEEEFloat.Spec.add x86Policy Format.binary64 .nearestEven a b
      (toBits64 r.1, r.2) := by
  unfold add64 constsF64
  rw [f64_toUInt64_eq a, f64_toUInt64_eq b]
  have h := addS_eq good_f64 .nearestEven a b
  rw [IEEEFloat.Ref.add_eq_spec] at h
  exact pair64_of_ref _ _ h

theorem sub64_eq_spec (a b : Bits Format.binary64) :
    sub64 (toBits64 a) (toBits64 b) =
      let r := IEEEFloat.Spec.sub x86Policy Format.binary64 .nearestEven a b
      (toBits64 r.1, r.2) := by
  unfold sub64 constsF64
  rw [f64_toUInt64_eq a, f64_toUInt64_eq b]
  have h := subS_eq good_f64 .nearestEven a b
  rw [IEEEFloat.Ref.sub_eq_spec] at h
  exact pair64_of_ref _ _ h

theorem mul64_eq_spec (a b : Bits Format.binary64) :
    mul64 (toBits64 a) (toBits64 b) =
      let r := IEEEFloat.Spec.mul x86Policy Format.binary64 .nearestEven a b
      (toBits64 r.1, r.2) := by
  unfold mul64 constsF64
  rw [f64_toUInt64_eq a, f64_toUInt64_eq b]
  have h := mulS_eq good_f64 .nearestEven a b
  rw [IEEEFloat.Ref.mul_eq_spec] at h
  exact pair64_of_ref _ _ h

theorem div64_eq_spec (a b : Bits Format.binary64) :
    div64 (toBits64 a) (toBits64 b) =
      let r := IEEEFloat.Spec.div x86Policy Format.binary64 .nearestEven a b
      (toBits64 r.1, r.2) := by
  unfold div64 constsF64
  rw [f64_toUInt64_eq a, f64_toUInt64_eq b]
  have h := divS_eq good_f64 .nearestEven a b
  rw [X86Float.SSE.ref_div_eq_spec] at h
  exact pair64_of_ref _ _ h

theorem sqrt64_eq_spec (a : Bits Format.binary64) :
    sqrt64 (toBits64 a) =
      let r := IEEEFloat.Spec.sqrt x86Policy Format.binary64 .nearestEven a
      (toBits64 r.1, r.2) := by
  unfold sqrt64 constsF64
  rw [f64_toUInt64_eq a]
  have h := sqrtSN_eq good_f64 (by decide) .nearestEven a
  rw [X86Float.SSE.ref_sqrt_eq_spec] at h
  exact pair64_of_ref _ _ h

theorem fma64_eq_spec (x y z : Bits Format.binary64) :
    fma64 (toBits64 x) (toBits64 y) (toBits64 z) =
      let r := IEEEFloat.Spec.fma x86Policy Format.binary64 .nearestEven x y z
      (toBits64 r.1, r.2) := by
  unfold fma64 constsF64
  rw [f64_toUInt64_eq x, f64_toUInt64_eq y, f64_toUInt64_eq z]
  have h := fmaU_eq good_f64 .nearestEven x y z
  rw [IEEEFloat.Ref.fma_eq_spec] at h
  exact pair64_of_ref _ _ h

theorem add32_eq_spec (a b : Bits Format.binary32) :
    add32 (toBits32 a) (toBits32 b) =
      let r := IEEEFloat.Spec.add x86Policy Format.binary32 .nearestEven a b
      (toBits32 r.1, r.2) := by
  unfold add32 constsF32
  rw [f32_toUInt64_eq a, f32_toUInt64_eq b]
  have h := addS_eq good_f32 .nearestEven a b
  rw [IEEEFloat.Ref.add_eq_spec] at h
  exact pair32_of_ref _ _ h

theorem sub32_eq_spec (a b : Bits Format.binary32) :
    sub32 (toBits32 a) (toBits32 b) =
      let r := IEEEFloat.Spec.sub x86Policy Format.binary32 .nearestEven a b
      (toBits32 r.1, r.2) := by
  unfold sub32 constsF32
  rw [f32_toUInt64_eq a, f32_toUInt64_eq b]
  have h := subS_eq good_f32 .nearestEven a b
  rw [IEEEFloat.Ref.sub_eq_spec] at h
  exact pair32_of_ref _ _ h

theorem mul32_eq_spec (a b : Bits Format.binary32) :
    mul32 (toBits32 a) (toBits32 b) =
      let r := IEEEFloat.Spec.mul x86Policy Format.binary32 .nearestEven a b
      (toBits32 r.1, r.2) := by
  unfold mul32 constsF32
  rw [f32_toUInt64_eq a, f32_toUInt64_eq b]
  have h := mulS_eq good_f32 .nearestEven a b
  rw [IEEEFloat.Ref.mul_eq_spec] at h
  exact pair32_of_ref _ _ h

theorem div32_eq_spec (a b : Bits Format.binary32) :
    div32 (toBits32 a) (toBits32 b) =
      let r := IEEEFloat.Spec.div x86Policy Format.binary32 .nearestEven a b
      (toBits32 r.1, r.2) := by
  unfold div32 constsF32
  rw [f32_toUInt64_eq a, f32_toUInt64_eq b]
  have h := divS_eq good_f32 .nearestEven a b
  rw [X86Float.SSE.ref_div_eq_spec] at h
  exact pair32_of_ref _ _ h

theorem sqrt32_eq_spec (a : Bits Format.binary32) :
    sqrt32 (toBits32 a) =
      let r := IEEEFloat.Spec.sqrt x86Policy Format.binary32 .nearestEven a
      (toBits32 r.1, r.2) := by
  unfold sqrt32 constsF32
  rw [f32_toUInt64_eq a]
  have h := sqrtSN_eq good_f32 (by decide) .nearestEven a
  rw [X86Float.SSE.ref_sqrt_eq_spec] at h
  exact pair32_of_ref _ _ h

theorem fma32_eq_spec (x y z : Bits Format.binary32) :
    fma32 (toBits32 x) (toBits32 y) (toBits32 z) =
      let r := IEEEFloat.Spec.fma x86Policy Format.binary32 .nearestEven x y z
      (toBits32 r.1, r.2) := by
  unfold fma32 constsF32
  rw [f32_toUInt64_eq x, f32_toUInt64_eq y, f32_toUInt64_eq z]
  have h := fmaU_eq good_f32 .nearestEven x y z
  rw [IEEEFloat.Ref.fma_eq_spec] at h
  exact pair32_of_ref _ _ h

theorem cmp32_eq_spec (a b : Bits Format.binary32) :
    cmp32 (toBits32 a) (toBits32 b) = IEEEFloat.Spec.cmp Format.binary32 a b := by
  unfold cmp32 constsF32
  rw [f32_toUInt64_eq a, f32_toUInt64_eq b, cmpU_eq good_f32, IEEEFloat.Ref.cmp_eq_spec]

theorem cmp64_eq_spec (a b : Bits Format.binary64) :
    cmp64 (toBits64 a) (toBits64 b) = IEEEFloat.Spec.cmp Format.binary64 a b := by
  unfold cmp64 constsF64
  rw [f64_toUInt64_eq a, f64_toUInt64_eq b, cmpU_eq good_f64, IEEEFloat.Ref.cmp_eq_spec]

theorem f32ToF64_eq_spec (a : Bits Format.binary32) :
    f32ToF64 (toBits32 a) =
      let r := IEEEFloat.Spec.convert x86Policy .nearestEven Format.binary32 Format.binary64 a
      (toBits64 r.1, r.2) := by
  unfold f32ToF64 constsF32 constsF64
  rw [f32_toUInt64_eq a]
  have h := convertU_eq good_f32 good_f64 .nearestEven a
  rw [IEEEFloat.Ref.convert_eq_spec] at h
  exact pair64_of_ref _ _ h

theorem f64ToF32_eq_spec (a : Bits Format.binary64) :
    f64ToF32 (toBits64 a) =
      let r := IEEEFloat.Spec.convert x86Policy .nearestEven Format.binary64 Format.binary32 a
      (toBits32 r.1, r.2) := by
  unfold f64ToF32 constsF64 constsF32
  rw [f64_toUInt64_eq a]
  have h := convertU_eq good_f64 good_f32 .nearestEven a
  rw [IEEEFloat.Ref.convert_eq_spec] at h
  exact pair32_of_ref _ _ h

/-- **Re-exported `cvttW_eq_spec`:** `cvttW` equals `Spec.toInt x86Policy f .towardZero true w`. -/
theorem cvttW_eq_spec {f : Format} (hf : Good f) (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64)
    (a : Bits f) :
    cvttW (Consts.of f) w a.toNat.toUInt64 =
      ((IEEEFloat.Spec.toInt x86Policy f .towardZero true w a).1.toNat.toUInt64,
        (IEEEFloat.Spec.toInt x86Policy f .towardZero true w a).2) :=
  X86Float.Fast.cvttW_eq_spec hf w h1 h2 a

/-- **In-range finite `float32 → int64` exactness:** agrees identically with
1-instruction `cvttss2si` (`Spec.toInt x86Policy .binary32 .towardZero true 64`),
with `invalid = false` (zero NaN/OOB branches required!). -/
theorem toInt64Exact32_eq_spec (a : Bits Format.binary32) :
    toInt64Exact32 (toBits32 a) =
      ((IEEEFloat.Spec.toInt x86Policy Format.binary32 .towardZero true 64 a).1.toNat.toUInt64,
        (IEEEFloat.Spec.toInt x86Policy Format.binary32 .towardZero true 64 a).2) := by
  unfold toInt64Exact32 constsF32
  rw [f32_toUInt64_eq a]
  exact X86Float.Fast.cvttW_eq_spec good_f32 64 (by decide) (by decide) a

/-- **In-range finite `float64 → int64` exactness:** agrees identically with
1-instruction `cvttsd2si` (`Spec.toInt x86Policy .binary64 .towardZero true 64`),
with `invalid = false` (zero NaN/OOB branches required!). -/
theorem toInt64Exact64_eq_spec (a : Bits Format.binary64) :
    toInt64Exact64 (toBits64 a) =
      ((IEEEFloat.Spec.toInt x86Policy Format.binary64 .towardZero true 64 a).1.toNat.toUInt64,
        (IEEEFloat.Spec.toInt x86Policy Format.binary64 .towardZero true 64 a).2) := by
  unfold toInt64Exact64 constsF64
  rw [f64_toUInt64_eq a]
  exact X86Float.Fast.cvttW_eq_spec good_f64 64 (by decide) (by decide) a

/-- When `a` is finite and its truncation fits in `[-2^63, 2^63 - 1]`,
`toInt64Exact64` returns `BitVec.ofInt 64 t` with `invalid = false`. -/
theorem toInt64Exact64_in_range (a : Bits Format.binary64) (t : Int)
    (ht : IEEEFloat.Spec.toInt? Format.binary64 (-(2 ^ 63 : Int)) (2 ^ 63 - 1) a = some t) :
    (toInt64Exact64 (toBits64 a)).1 = (BitVec.ofInt 64 t).toNat.toUInt64 ∧
    (toInt64Exact64 (toBits64 a)).2.invalid = false := by
  rw [toInt64Exact64_eq_spec, SSE.toInt_eq_toInt?, ht]
  exact ⟨rfl, rfl⟩

/-- When `a` is finite and its truncation fits in `[-2^63, 2^63 - 1]`,
`toInt64Exact32` returns `BitVec.ofInt 64 t` with `invalid = false`. -/
theorem toInt64Exact32_in_range (a : Bits Format.binary32) (t : Int)
    (ht : IEEEFloat.Spec.toInt? Format.binary32 (-(2 ^ 63 : Int)) (2 ^ 63 - 1) a = some t) :
    (toInt64Exact32 (toBits32 a)).1 = (BitVec.ofInt 64 t).toNat.toUInt64 ∧
    (toInt64Exact32 (toBits32 a)).2.invalid = false := by
  rw [toInt64Exact32_eq_spec, SSE.toInt_eq_toInt?, ht]
  exact ⟨rfl, rfl⟩

end Word
end IxFP
